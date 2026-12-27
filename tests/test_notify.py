"""The mail to the moderator (SPEC §14.6): when it goes out, what it holds, what happens when it does not.
The SMTP server is a fake on 127.0.0.1; no test sends a real mail."""

from __future__ import annotations

import base64
import datetime as dt
import email
import email.policy
import json
import socketserver
import threading
from collections.abc import Iterator
from http.server import ThreadingHTTPServer
from pathlib import Path
from typing import Any

import pytest

from service import notify, web
from service.store import Store, today

T0 = dt.datetime(2026, 12, 27, 12, 0, tzinfo=dt.UTC)
MINUTE, HOUR, DAY = (
    dt.timedelta(minutes=1),
    dt.timedelta(hours=1),
    dt.timedelta(days=1),
)


class FakeSMTP(socketserver.ThreadingTCPServer):
    daemon_threads = True

    def __init__(self) -> None:
        super().__init__(("127.0.0.1", 0), SMTPSession)
        self.mails: list[email.message.EmailMessage] = []
        self.commands: list[str] = []
        self.refuse_login = self.refuse_mail = False


class SMTPSession(socketserver.StreamRequestHandler):
    server: FakeSMTP

    def say(self, line: str) -> None:
        self.wfile.write(line.encode() + b"\r\n")

    def handle(self) -> None:
        self.say("220 fake")
        while line := self.rfile.readline().decode().strip():
            verb = line.split()[0].upper()
            self.server.commands.append(verb)
            if verb == "EHLO":
                self.say("250-fake")
                self.say("250 AUTH PLAIN")
            elif verb == "AUTH":
                ok = not self.server.refuse_login
                self.say("235 ok" if ok else "535 no login for me@example.org")
            elif verb == "MAIL" and self.server.refuse_mail:
                self.say("451 later")
            elif verb == "DATA":
                self.say("354 go on")
                data = b""
                while (part := self.rfile.readline()) != b".\r\n":
                    data += part
                self.server.mails.append(
                    email.message_from_bytes(data, policy=email.policy.default)
                )
                self.say("250 taken")
            else:
                self.say("250 ok")


class World:
    """The real public API on a store, a fake mail server, and a clock."""

    def __init__(self, tmp: Path, smtp: FakeSMTP, api: str, store: Store):
        self.tmp, self.smtp, self.api, self.store = tmp, smtp, api, store
        self.config = tmp / "mail.json"
        self.configure()

    def configure(self, **more: Any) -> None:
        d = {
            "to": "moderator@example.org",
            "from": "atlas@example.org",
            "login": "me@example.org",
            "password": "not-a-secret",
            "host": "127.0.0.1",
            "port": self.smtp.server_address[1],
            "tls": "none",
        }
        self.config.write_text(json.dumps({**d, **more}), encoding="utf-8")

    def submit(self, **more: Any) -> int:
        return self.store.add_submission(
            {
                "atlas": "classical",
                "target": '{"n": 3}',
                "source": '{"k": 7}',
                "reference": "Toda 1962",
                "description": "DESCRIPTION",
                "proposed_value": "VALUE",
                "locator": "LOCATOR",
                "name": "NAME",
                "email": "sender@example.net",
                **more,
            }
        )

    def run(self, at: dt.datetime, **more: Any) -> str:
        return notify.run(
            self.api, self.tmp, self.config, at=at, pause=0, **more
        )

    @property
    def subjects(self) -> list[str]:
        return [str(m["Subject"]) for m in self.smtp.mails]

    def text(self) -> str:
        return str(self.smtp.mails[-1].get_content())


@pytest.fixture
def world(tmp_path: Path) -> Iterator[World]:
    store = Store(tmp_path / "s.db")
    http = ThreadingHTTPServer(
        ("127.0.0.1", 0), web.make_handler(web.App(store, None))
    )
    smtp = FakeSMTP()
    for srv in (http, smtp):
        threading.Thread(
            target=srv.serve_forever, args=(0.01,), daemon=True
        ).start()
    url = f"http://127.0.0.1:{http.server_address[1]}/api/submissions"
    yield World(tmp_path, smtp, url, store)
    for srv in (http, smtp):
        srv.shutdown()
        srv.server_close()


# ---------- when ------------------------------------------------------------------------
def test_one_mail_for_a_submission_and_not_a_second(world: World) -> None:
    world.run(T0)
    assert not world.subjects, "nothing waits"
    world.submit()
    for i in range(1, 40):
        world.run(T0 + i * 5 * MINUTE)
    assert world.subjects == ["Atlas of Spheres: 1 new, 1 waiting"]


def test_more_within_the_hour_come_together(world: World) -> None:
    world.submit()
    world.run(T0)
    world.submit()
    world.submit()
    world.run(T0 + 5 * MINUTE)
    assert len(world.subjects) == 1
    world.run(T0 + HOUR)
    assert world.subjects[1:] == ["Atlas of Spheres: 2 new, 3 waiting"]
    assert "#1 " not in world.text(), "the first mail named it"


def test_a_flood_gives_few_mails_and_loses_nothing(world: World) -> None:
    for i in range(48):
        world.submit()
        world.run(T0 + i * 30 * MINUTE)
    assert len(world.subjects) == notify.PER_DAY
    world.run(T0 + DAY)
    assert world.subjects[-1].endswith("48 waiting")
    known = notify.load_state(world.tmp / "notify.json").known
    assert len(known) == 48
    assert "and " in world.text() and " more" in world.text()


def test_a_decided_submission_is_not_announced(world: World) -> None:
    world.store.decide(world.submit(), "rejected", "no")
    world.run(T0)
    assert not world.subjects


def test_a_reminder_after_a_week(world: World) -> None:
    sid = world.submit()
    world.run(T0)
    world.run(T0 + 7 * DAY - MINUTE)
    assert len(world.subjects) == 1
    world.run(T0 + 7 * DAY)
    world.run(T0 + 7 * DAY + HOUR)
    assert world.subjects[1:] == ["Atlas of Spheres: reminder, 1 waiting"]
    world.store.decide(sid, "rejected", "no")
    world.run(T0 + 30 * DAY)
    assert len(world.subjects) == 2


# ---------- what ------------------------------------------------------------------------
def test_the_mail_holds_nothing_private(world: World) -> None:
    world.submit(about="mistake", item="toda.x")
    world.run(T0)
    m, text = world.smtp.mails[0], world.text()
    for private in (
        "DESCRIPTION",
        "VALUE",
        "LOCATOR",
        "NAME",
        "sender@example.net",
    ):
        assert private not in m.as_string() + text
    assert m["To"] == "moderator@example.org"
    assert m["From"] == "atlas@example.org"
    assert m.get_content_type() == "text/plain"
    assert "https://spheres.konradvoelkel.com/mod/" in text
    assert "mistake reported" in text and "Toda 1962" in text
    assert "target n=3; source k=7" in text
    assert f"#1  {today()}  mistake" in text


def test_text_of_a_submission_stays_on_its_line(world: World) -> None:
    world.submit(
        reference="Toda\r\nBcc: x@example.net\r\n\r\nhttps://evil.example www.evil.example"
        "\u2028a\u202eb\x00c " + "z" * 500,
        item="i\r\n.\r\nSubject: other",
    )
    world.run(T0)
    m, text = world.smtp.mails[0], world.text()
    assert m["Bcc"] is None and m.get_all("Subject") == [
        "Atlas of Spheres: 1 new, 1 waiting"
    ]
    line = next(li for li in text.splitlines() if "Reference:" in li)
    assert "Toda Bcc: [address] [link] [link] abc zz" in line
    assert line.endswith("…") and "evil" not in text
    assert "i . Subject: other" in text
    assert not any(
        li.startswith(("Bcc", "Subject")) for li in text.splitlines()
    )


# ---------- when it fails -----------------------------------------------------------------
def test_a_failed_mail_is_owed_and_tried_again(world: World) -> None:
    world.submit()
    world.smtp.refuse_mail = True
    tried = 0
    for i in range(12):  # one hour of passes
        with pytest.raises(notify.NotifyError):
            world.run(T0 + i * 5 * MINUTE)
        tried = world.smtp.commands.count("MAIL")
    assert tried == 4, "after 0, 5, 15 and 35 minutes"
    world.smtp.refuse_mail = False
    world.submit()
    world.run(T0 + 75 * MINUTE)
    assert world.subjects == ["Atlas of Spheres: 2 new, 2 waiting"]
    world.run(T0 + 3 * HOUR)
    assert len(world.subjects) == 1


def test_the_error_names_no_address(world: World) -> None:
    world.submit()
    world.smtp.refuse_login = True
    with pytest.raises(notify.NotifyError) as ex:
        world.run(T0)
    assert str(ex.value) == "mail not sent (SMTPAuthenticationError 535)"


def test_no_password_without_encryption(world: World) -> None:
    world.submit()
    world.configure(tls="starttls")  # the fake server does not offer it
    with pytest.raises(notify.NotifyError, match="SMTPNotSupportedError"):
        world.run(T0)
    assert "AUTH" not in world.smtp.commands
    world.configure(host="mail.example.org", tls="none")
    with pytest.raises(notify.NotifyError, match="only for 127"):
        world.run(T0)


def test_no_mail_when_it_could_not_be_noted(
    world: World, monkeypatch: pytest.MonkeyPatch
) -> None:
    world.submit()

    def full(*args: Any) -> None:
        raise notify.NotifyError("state not writable")

    monkeypatch.setattr(notify, "save_state", full)
    with pytest.raises(notify.NotifyError, match="not writable"):
        world.run(T0)
    assert not world.smtp.commands


def test_a_lost_state_costs_one_mail(world: World) -> None:
    world.submit()
    world.run(T0)
    (world.tmp / "notify.json").write_text("{", encoding="utf-8")
    world.run(T0 + 5 * MINUTE)
    world.run(T0 + 10 * MINUTE)
    assert len(world.subjects) == 2


def test_a_broken_setup_shows_before_the_first_submission(
    world: World,
) -> None:
    world.config.write_text('{"to": "x@example.org"}', encoding="utf-8")
    with pytest.raises(notify.NotifyError, match=r"unreadable \(KeyError\)"):
        world.run(T0)
    world.configure()
    world.api = "http://127.0.0.1:1/api/submissions"
    with pytest.raises(notify.NotifyError, match="list of submissions"):
        world.run(T0)


# ---------- the program -------------------------------------------------------------------
def test_dry_run_sends_and_notes_nothing(
    world: World, capsys: pytest.CaptureFixture[str]
) -> None:
    world.submit()
    args = ["--state", str(world.tmp), "--api", world.api, "--dry-run"]
    assert notify.main(args) == 0
    assert (
        "Subject: Atlas of Spheres: 1 new, 1 waiting" in capsys.readouterr().out
    )
    assert not world.smtp.commands
    assert not (world.tmp / "notify.json").exists()


def test_the_test_mail(
    world: World, capsys: pytest.CaptureFixture[str]
) -> None:
    args = ["--state", str(world.tmp), "--config", str(world.config)]
    assert notify.main([*args, "--test"]) == 0
    assert world.subjects == ["Atlas of Spheres: test mail"]
    world.smtp.refuse_login = True
    assert notify.main([*args, "--test"]) == 1
    err = capsys.readouterr().err
    for secret in ("not-a-secret", "example.org"):
        assert secret not in err
        assert base64.b64encode(secret.encode()).decode() not in err
