"""Tells the moderator by e-mail that a submission waits (SPEC §14.6). Run by a timer, one pass each:

    python -m service.notify --state DIR --config FILE [--api URL] [--dry-run | --test]

It reads the public list of submissions (`/api/submissions` on 127.0.0.1), not the database: the process that
holds the mail password cannot reach a submitter's name, e-mail address or description at all.

FILE is JSON: `to`, `from`, `login`, `password`, and optionally `host` (smtp.fastmail.com), `port` (587) and
`tls` ("starttls"; "implicit" for port 465; "none" only for a server on 127.0.0.1). It never goes into a repository.

`--dry-run` prints the mail that would go out now, sends nothing and changes no state; it needs no FILE.
`--test` sends one test mail and changes no state.

Exit 1: the list could not be read or the mail not sent. The unit is then `failed`, which the server's
watchdog reports on a way that does not depend on this mail account.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import smtplib
import ssl
import sys
import time
import unicodedata
import urllib.request
from dataclasses import dataclass, field
from email.message import EmailMessage
from email.utils import format_datetime, make_msgid
from pathlib import Path
from typing import Any

SITE = "https://spheres.konradvoelkel.com"
HOST = "spheres.konradvoelkel.com"
SENDER = "mail@spheres.konradvoelkel.com"

GAP = dt.timedelta(hours=1)  # between two mails
DAY = dt.timedelta(days=1)
PER_DAY = 6  # mails in any 24 hours
REMIND = dt.timedelta(days=7)  # of silence while something still waits
RETRY = dt.timedelta(minutes=5)  # after a failed sending, doubled each time
RETRY_MAX = dt.timedelta(hours=1)

LISTED = 10  # submissions named in one mail
MAX_LIST = 32 << 20  # bytes of the public list
TRIES, PAUSE = 3, 10.0  # reading the list: a deploy restarts the service


class NotifyError(Exception):
    """What went wrong, in words that hold no address and no secret: they go to the journal."""


@dataclass(frozen=True)
class Config:
    to: str
    sender: str
    login: str
    password: str = field(repr=False)
    host: str = "smtp.fastmail.com"
    port: int = 587
    tls: str = "starttls"


@dataclass
class State:
    """`known`: the waiting submissions that a mail has announced, number -> date of arrival (a number
    alone could be used again). `sent`: the mails of the last 24 hours. `last`: the last mail."""

    known: dict[str, str] = field(default_factory=dict)
    sent: list[dt.datetime] = field(default_factory=list)
    last: dt.datetime | None = None
    failures: int = 0
    failed_at: dt.datetime | None = None


# ---- settings and state --------------------------------------------------------------
def read_config(path: Path) -> Config:
    try:
        d = json.loads(path.read_text(encoding="utf-8"))
        c = Config(
            to=d["to"],
            sender=d.get("from") or SENDER,
            login=d["login"],
            password=d["password"],
            host=d.get("host") or Config.host,
            port=int(d.get("port") or Config.port),
            tls=d.get("tls") or Config.tls,
        )
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as ex:
        # the class only: the message of a JSON error is harmless, that of others may quote the file
        raise NotifyError(
            f"settings unreadable ({type(ex).__name__})"
        ) from None
    if not all((c.to, c.login, c.password)):
        raise NotifyError("settings: to, login and password must be filled in")
    if c.tls not in ("starttls", "implicit", "none"):
        raise NotifyError("settings: tls is starttls, implicit or none")
    if c.tls == "none" and c.host != "127.0.0.1":
        raise NotifyError("settings: tls none is only for 127.0.0.1")
    return c


def _time(s: str) -> dt.datetime:
    t = dt.datetime.fromisoformat(s)
    if t.tzinfo is None:
        raise ValueError("a time without its zone")
    return t


def load_state(path: Path) -> State:
    """An unreadable state counts as none: the price is one mail about submissions already announced."""
    try:
        d = json.loads(path.read_text(encoding="utf-8"))
        return State(
            known={str(k): str(v) for k, v in d["known"].items()},
            sent=[_time(t) for t in d["sent"]],
            last=_time(d["last"]) if d["last"] else None,
            failures=int(d["failures"]),
            failed_at=_time(d["failed_at"]) if d["failed_at"] else None,
        )
    except FileNotFoundError:
        return State()
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as ex:
        print(
            f"notify: state unreadable ({type(ex).__name__}), starting anew",
            file=sys.stderr,
        )
        return State()


def save_state(path: Path, s: State) -> None:
    d = {
        "known": s.known,
        "sent": [t.isoformat() for t in s.sent],
        "last": s.last.isoformat() if s.last else None,
        "failures": s.failures,
        "failed_at": s.failed_at.isoformat() if s.failed_at else None,
    }
    tmp = path.with_suffix(".tmp")
    try:
        with tmp.open("w", encoding="utf-8") as fh:
            json.dump(d, fh, indent=1)
            fh.flush()
            os.fsync(fh.fileno())
        tmp.replace(path)
    except OSError as ex:
        raise NotifyError(f"state not writable ({type(ex).__name__})") from None


# ---- the list ------------------------------------------------------------------------
def fetch_pending(
    api: str, tries: int = TRIES, pause: float = PAUSE
) -> list[dict[str, Any]]:
    """The waiting submissions, oldest first."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    for left in range(tries - 1, -1, -1):
        try:
            with opener.open(api, timeout=20) as r:
                body = r.read(MAX_LIST + 1)
            if len(body) > MAX_LIST:
                raise NotifyError("the list of submissions is too long")
            rows = [
                {**s, "id": int(s["id"]), "created": str(s["created"])}
                for s in json.loads(body)
                if s["status"] == "pending"
            ]
            return sorted(rows, key=lambda s: s["id"])
        except (OSError, ValueError, KeyError, TypeError) as ex:
            if not left:
                raise NotifyError(
                    f"the list of submissions is unreadable ({type(ex).__name__})"
                ) from None
            time.sleep(pause)
    raise AssertionError("at least one try")


# ---- the mail ------------------------------------------------------------------------
def clean(value: object, limit: int = 120) -> str:
    """One line of plain text: no control or formatting characters, and nothing to click or to write to."""
    words = []
    for w in str(value).split():
        w = "".join(c for c in w if unicodedata.category(c)[0] != "C")
        if "@" in w:
            w = "[address]"
        elif "://" in w or w.lower().startswith("www."):
            w = "[link]"
        if w:
            words.append(w)
    text = " ".join(words)
    return text if len(text) <= limit else text[: limit - 1].rstrip() + "…"


def index(value: object) -> str:
    if not isinstance(value, dict):
        return ""
    return clean(", ".join(f"{k}={v}" for k, v in value.items()), 60)


def describe(s: dict[str, Any]) -> str:
    kind = "mistake reported" if s.get("about") else "new information"
    lines = [f"#{s['id']}  {clean(s['created'])[:10]}  {kind}"]
    cell = [
        clean(s.get("atlas") or "", 40),
        f"target {index(s['target'])}" if s.get("target") else "",
        f"source {index(s['source'])}" if s.get("source") else "",
        f"base {clean(s['base'], 60)}" if s.get("base") else "",
    ]
    for label, text in (
        ("Cell", "; ".join(c for c in cell if c)),
        ("Item", clean(s.get("item") or "", 80)),
        ("Reference", clean(s.get("reference") or "")),
    ):
        if text:
            lines.append(f"    {label + ':':<11}{text}")
    return "\n".join(lines)


def compose(
    waiting: list[dict[str, Any]], new: list[dict[str, Any]]
) -> tuple[str, str]:
    """Subject and text. The subject holds numbers only, never text of a submission."""
    n, shown = len(waiting), (new or waiting)[:LISTED]
    if new:
        subject = f"Atlas of Spheres: {len(new)} new, {n} waiting"
        head = (
            f"New submissions: {len(new)}. Waiting for a decision in all: {n}."
        )
    else:
        subject = f"Atlas of Spheres: reminder, {n} waiting"
        head = f"Nothing new, but submissions still wait for a decision: {n}."
    more = len(new or waiting) - len(shown)
    parts = [
        head,
        f"Decide: {SITE}/mod/",
        *(describe(s) for s in shown),
        *([f"and {more} more"] if more else []),
        "The description and the contact are only in the moderation.",
    ]
    return subject, "\n\n".join(parts) + "\n"


def message(
    c: Config, subject: str, text: str, at: dt.datetime
) -> EmailMessage:
    m = EmailMessage()
    try:
        m["From"], m["To"] = c.sender, c.to
    except ValueError:
        raise NotifyError("settings: an address is malformed") from None
    m["Subject"] = subject
    m["Date"] = format_datetime(at)
    m["Message-ID"] = make_msgid(domain=HOST)
    m["Auto-Submitted"] = "auto-generated"
    m.set_content(text)
    return m


def send(c: Config, m: EmailMessage) -> None:
    ctx = ssl.create_default_context()
    try:
        smtp = (
            smtplib.SMTP_SSL(
                c.host, c.port, local_hostname=HOST, timeout=30, context=ctx
            )
            if c.tls == "implicit"
            else smtplib.SMTP(c.host, c.port, local_hostname=HOST, timeout=30)
        )
        try:
            if c.tls == "starttls":
                smtp.starttls(context=ctx)  # raises where it is not offered
            smtp.login(c.login, c.password)
            smtp.send_message(m)
        finally:
            # not QUIT: the mail is accepted by now, and an error on leaving would send it again
            smtp.close()
    except (OSError, smtplib.SMTPException) as ex:
        # class and code: the server's answer can quote the addresses
        code = getattr(ex, "smtp_code", None)
        raise NotifyError(
            f"mail not sent ({type(ex).__name__}{f' {code}' if code else ''})"
        ) from None


# ---- one pass ------------------------------------------------------------------------
def due(
    s: State, waiting: list[dict[str, Any]], at: dt.datetime
) -> tuple[bool, list[dict[str, Any]]]:
    """Whether a mail goes out now, and which submissions no mail has named yet."""
    new = [w for w in waiting if s.known.get(str(w["id"])) != w["created"]]
    if not waiting:
        return False, new
    since = at - s.last if s.last else None
    if not new:
        return since is not None and since >= REMIND, new
    today = [t for t in s.sent if at - t < DAY]
    return (since is None or since >= GAP) and len(today) < PER_DAY, new


def run(
    api: str,
    state_dir: Path,
    config: Path | None,
    at: dt.datetime | None = None,
    dry_run: bool = False,
    pause: float = PAUSE,
) -> str:
    """One pass; returns what was done. Raises NotifyError when a mail is owed and did not go out."""
    at = at or dt.datetime.now(dt.UTC).replace(microsecond=0)
    path = state_dir / "notify.json"
    # read at each pass, so that a missing or broken file shows at once and not with the first submission
    c = read_config(config) if config and not dry_run else None
    s = load_state(path)
    waiting = fetch_pending(api, pause=pause)
    send_now, new = due(s, waiting, at)
    if dry_run:
        subject, text = compose(waiting, new)
        return (
            f"Subject: {subject}\n\n{text}" if send_now else "no mail due now"
        )
    if c is None:
        raise NotifyError("settings: no file given")

    here = {str(w["id"]): w["created"] for w in waiting}
    s.known = {k: v for k, v in s.known.items() if here.get(k) == v}
    s.sent = [t for t in s.sent if at - t < DAY]
    if not send_now:
        if not waiting:  # decided meanwhile: nothing is owed any more
            s.failures, s.failed_at = 0, None
        save_state(path, s)
        return (
            f"{len(waiting)} waiting, {len(new)} not announced yet, no mail due"
        )
    if s.failed_at:
        wait = min(RETRY * 2 ** min(s.failures - 1, 10), RETRY_MAX)
        if at - s.failed_at < wait:
            raise NotifyError(
                f"mail still owed after {s.failures} failed tries, the next one later"
            )
    save_state(
        path, s
    )  # before sending: without a place to note it, a mail would go out at every pass
    try:
        send(c, message(c, *compose(waiting, new), at))
    except NotifyError:
        s.failures, s.failed_at = s.failures + 1, at
        save_state(path, s)
        raise
    s.known, s.last, s.failures, s.failed_at = here, at, 0, None
    s.sent.append(at)
    save_state(path, s)
    return f"mail sent: {len(new)} new, {len(waiting)} waiting"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--state", type=Path, required=True)
    ap.add_argument("--config", type=Path)
    ap.add_argument("--api", default="http://127.0.0.1:4324/api/submissions")
    how = ap.add_mutually_exclusive_group()
    how.add_argument("--dry-run", action="store_true")
    how.add_argument("--test", action="store_true")
    args = ap.parse_args(argv)
    if not args.config and not args.dry_run:
        ap.error("--config is required unless --dry-run")
    try:
        if args.test:
            c = read_config(args.config)
            text = f"This is a test. Mails about waiting submissions arrive like this one.\n\n{SITE}/mod/\n"
            now = dt.datetime.now(dt.UTC)
            send(c, message(c, "Atlas of Spheres: test mail", text, now))
            print("test mail sent")
        else:
            print(run(args.api, args.state, args.config, dry_run=args.dry_run))
    except NotifyError as ex:
        print(f"notify: {ex}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
