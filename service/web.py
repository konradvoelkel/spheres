"""The public write path: submissions and votes (SPEC §14.1, §14.3, §14.4).

    uv run python -m service.web --state DIR --atlas-json PATH [--port 4324] [--origin https://spheres.konradvoelkel.com]

Listens on 127.0.0.1 only; Caddy sends /api/* here and serves everything else as files. Holds no
key and needs no way out. Writes no access log.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import threading
from http.server import BaseHTTPRequestHandler
from pathlib import Path
from typing import Any

from service.httputil import (
    HANDLER_TIMEOUT,
    BodyTooLarge,
    BoundedServer,
    client_of,
    esc,
    limit_key,
    page,
    parse_form,
    read_body,
    same_origin,
    send,
    send_json,
)
from service.limits import Limiter, Limits, forget_regularly
from service.store import Store

TOKEN = re.compile(r"^[0-9a-f]{32}$")
CELL = re.compile(r"^[-0-9._]{1,40}$")
MAX_BODY = 40_000
LIMITS = {
    "reference": 2000,
    "ref_id": 300,
    "description": 6000,
    "proposed_value": 2000,
    "proposed_status": 40,
    "locator": 300,
    "name": 200,
    "email": 200,
    "atlas": 40,
    "target": 200,
    "source": 200,
    "base": 60,
    "item": 80,
    "reason": 2000,
}
STATUSES = {
    "",
    "proved",
    "announced",
    "conditional",
    "conjecture",
    "open_unknown",
}
# Consent version 2 (Konrad, 2026-12-04, as hAInrich2 D30/D48): the sender is at least 18 and dedicates
# what they write to the public domain under CC0 1.0. Version 1 ("yes") is no longer accepted.
CONSENT = "2"
LICENCE = "CC0-1.0"


class Keys:
    """Valid vote keys: ids of the published dataset, a table id may carry '#<cell>'. Reloaded when
    the dataset file changes, so a deploy needs no restart."""

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.mtime: float | None = None
        self.items: dict[str, str] = {}
        self.atlases: set[str] = set()
        self.lock = threading.Lock()

    def refresh(self) -> None:
        with self.lock:
            try:
                m = self.path.stat().st_mtime
            except FileNotFoundError:
                return
            if m == self.mtime:
                return
            d = json.loads(self.path.read_text(encoding="utf-8"))
            items = {}
            for coll, kind in (
                ("entries", "entry"),
                ("families", "family"),
                ("rules", "rule"),
                ("tables", "table"),
                ("map_rules", "map_rule"),
            ):
                for it in d.get(coll) or []:
                    items[it["id"]] = kind
            self.items, self.atlases, self.mtime = (
                items,
                {a["id"] for a in d.get("atlases") or []},
                m,
            )

    def valid(self, key: str) -> bool:
        self.refresh()
        base, _, cell = key.partition("#")
        kind = self.items.get(base)
        if kind is None:
            return False
        return not cell or (kind == "table" and bool(CELL.match(cell)))


def parse_index(s: str) -> str | None:
    """'p=3,q=2' -> JSON object string; None if empty or malformed. A size n may be 'inf' (the stable group)."""
    s = (s or "").strip()
    if not s:
        return None
    out: dict[str, int | str] = {}
    for part in s.split(","):
        k, _, v = part.strip().partition("=")
        if (k.strip(), v.strip()) == ("n", "inf"):
            out["n"] = "inf"
            continue
        if not re.fullmatch(r"[a-z][a-z0-9]?", k.strip()) or not re.fullmatch(
            r"-?\d{1,3}", v.strip()
        ):
            return None
        out[k.strip()] = int(v)
    return json.dumps(out, sort_keys=True)


class App:
    def __init__(self, store: Store, keys: Keys, origin: str | None) -> None:
        self.store = store
        self.keys = keys
        self.origin = origin
        self.submit_limits = Limits(Limiter(10, 3600), Limiter(200, 86400))
        self.vote_limits = Limits(Limiter(200, 3600), Limiter(5000, 3600))

    # POST /api/submit (form, answered with a page)
    def submit(self, h: BaseHTTPRequestHandler) -> None:
        if not same_origin(h, self.origin):
            return send(
                h,
                403,
                page(
                    "Not accepted",
                    "<h1>Not accepted</h1><p>The form must be sent from this site.</p>",
                ),
                "text/html; charset=utf-8",
            )
        try:
            form = parse_form(read_body(h, MAX_BODY))
        except BodyTooLarge:
            return send(
                h,
                413,
                page(
                    "Too long",
                    "<h1>Too long</h1><p>Please shorten the text.</p>",
                ),
                "text/html; charset=utf-8",
            )
        if form.get("website"):  # honeypot: people do not see this field
            return send(
                h,
                200,
                page("Thank you", "<h1>Thank you</h1>"),
                "text/html; charset=utf-8",
            )
        if not self.submit_limits.take(limit_key(client_of(h))):
            return send(
                h,
                429,
                page(
                    "Later, please",
                    "<h1>Too many submissions</h1><p>Please try again later.</p>",
                ),
                "text/html; charset=utf-8",
            )
        f = {k: (form.get(k) or "").strip() for k in LIMITS}
        problems = [k for k, n in LIMITS.items() if len(f[k]) > n]
        if not f["reference"] or not f["description"]:
            problems.append("reference and description are required")
        if f["proposed_status"] not in STATUSES:
            problems.append("status")
        if form.get("consent") != CONSENT:
            problems.append(
                "the declaration above the button (at least 18, public domain, privacy notice); "
                "if you ticked it, reload the form: it has changed"
            )
        target, source = parse_index(f["target"]), parse_index(f["source"])
        if (f["target"] and target is None) or (f["source"] and source is None):
            problems.append("cell indices")
        if problems:
            body = (
                "<h1>Please check the form</h1><ul>"
                + "".join(f"<li>{esc(p)}</li>" for p in problems)
                + "</ul><p>Go back to keep what you typed.</p>"
            )
            return send(
                h,
                400,
                page("Please check the form", body),
                "text/html; charset=utf-8",
            )
        sid = self.store.add_submission(
            {
                "atlas": f["atlas"] or None,
                "target": target,
                "source": source,
                "base": f["base"] or None,
                "item": f["item"] or None,
                "reference": f["reference"],
                "ref_id": f["ref_id"] or None,
                "description": f["description"],
                "proposed_value": f["proposed_value"] or None,
                "proposed_status": f["proposed_status"] or None,
                "locator": f["locator"] or None,
                "name": f["name"] or None,
                "email": f["email"] or None,
                "consent": int(CONSENT),
                "licence": LICENCE,
            }
        )
        body = (
            f"<h1>Thank you</h1><p>Your submission <strong>#{sid}</strong> is in the moderation queue. "
            f'Its state is listed on <a href="/submissions/#s{sid}">the submissions page</a>.</p>'
            "<p>Until a moderator has looked at it, only its reference and target are public.</p>"
        )
        return send(h, 200, page("Thank you", body), "text/html; charset=utf-8")

    # POST /api/vote (JSON)
    def vote(self, h: BaseHTTPRequestHandler) -> None:
        if not same_origin(h, self.origin):
            return send_json(h, 403, {"error": "Request from another site."})
        try:
            data = json.loads(read_body(h, 4000) or b"{}")
        except (BodyTooLarge, json.JSONDecodeError):
            return send_json(h, 400, {"error": "Invalid request."})
        if not isinstance(data, dict):
            return send_json(h, 400, {"error": "Invalid request."})
        if not self.vote_limits.take(limit_key(client_of(h))):
            return send_json(
                h,
                429,
                {"error": "Too many votes right now. Please try again later."},
            )
        key, token, kind = (
            str(data.get("key", "")),
            str(data.get("token", "")),
            data.get("kind"),
        )
        reason = data.get("reason")
        if (
            not TOKEN.match(token)
            or kind not in ("confirm", "doubt", None)
            or not self.keys.valid(key)
        ):
            return send_json(h, 400, {"error": "Invalid request."})
        if reason is not None and (
            not isinstance(reason, str) or len(reason) > LIMITS["reason"]
        ):
            return send_json(h, 400, {"error": "Reason too long."})
        reason = (reason or "").strip() or None
        if (
            reason
            and kind == "doubt"
            and str(data.get("consent", "")) != CONSENT
        ):
            return send_json(
                h,
                400,
                {
                    "error": "A reason needs the declaration next to it (at least 18, public domain). Reload the page."
                },
            )
        counts = self.store.vote(
            key,
            token,
            kind,
            reason,
            LICENCE if reason and kind == "doubt" else None,
        )
        return send_json(h, 200, {"key": key, "counts": counts, "mine": kind})

    # GET /api/votes?keys=a,b
    def counts(self, h: BaseHTTPRequestHandler, query: dict[str, Any]) -> None:
        keys = [k for k in (query.get("keys") or "").split(",") if k][:300]
        keys = [k for k in keys if self.keys.valid(k)]
        return send_json(h, 200, self.store.counts(keys))

    def lists(self, h: BaseHTTPRequestHandler, kind: str) -> None:
        return send_json(h, 200, self.store.vote_list(kind))

    def submissions(self, h: BaseHTTPRequestHandler) -> None:
        return send_json(h, 200, self.store.public_submissions())


def make_handler(app: App) -> type[BaseHTTPRequestHandler]:
    class Handler(BaseHTTPRequestHandler):
        timeout = HANDLER_TIMEOUT

        def version_string(self) -> str:
            return "spheres"

        def log_message(
            self, *args: Any
        ) -> None:  # no access log (privacy notice)
            pass

        def do_POST(self) -> None:
            path = self.path.split("?", 1)[0]
            if path == "/api/submit":
                return app.submit(self)
            if path == "/api/vote":
                return app.vote(self)
            return send_json(self, 404, {"error": "Not found."})

        def do_GET(self) -> None:
            import urllib.parse

            path, _, qs = self.path.partition("?")
            query = dict(urllib.parse.parse_qsl(qs))
            if path == "/api/health":
                return send_json(self, 200, {"ok": True})
            if path == "/api/votes":
                return app.counts(self, query)
            if path == "/api/votes/confirmations":
                return app.lists(self, "confirm")
            if path == "/api/votes/doubts":
                return app.lists(self, "doubt")
            if path == "/api/submissions":
                return app.submissions(self)
            return send_json(self, 404, {"error": "Not found."})

    return Handler


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--state", type=Path, required=True)
    ap.add_argument(
        "--atlas-json",
        type=Path,
        required=True,
        help="the published dataset (docroot/atlas.json)",
    )
    ap.add_argument("--port", type=int, default=4324)
    ap.add_argument("--origin", default=None)
    args = ap.parse_args(argv)
    args.state.mkdir(parents=True, exist_ok=True)
    app = App(
        Store(args.state / "spheres.db"), Keys(args.atlas_json), args.origin
    )
    srv = BoundedServer(("127.0.0.1", args.port), make_handler(app), at_once=16)
    print(f"spheres web on 127.0.0.1:{args.port}", file=sys.stderr)
    forget_regularly([app.submit_limits, app.vote_limits])
    srv.serve_forever()
    return 0


if __name__ == "__main__":
    sys.exit(main())
