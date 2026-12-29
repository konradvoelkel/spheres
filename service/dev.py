"""Local runner: the built site, the public API and the moderation app on one port, with a fake
Claude unless --real-claude is given (that one costs money: ask Konrad first).

    uv run python -m service.dev [--port 8796] [--dist dist] [--state build/dev-state] [--repo .]

No basic auth here: /mod/ is open on 127.0.0.1 for local testing only. Every answer carries the
Content-Security-Policy of the live site, so the browser tests run under it.
"""

from __future__ import annotations

import argparse
import functools
import sys
import urllib.parse
from collections.abc import Callable
from http.server import SimpleHTTPRequestHandler
from pathlib import Path
from typing import Any

from service import drafting
from service.fake_claude import FakeClient
from service.httputil import HANDLER_TIMEOUT, BoundedServer
from service.mod import Mod, secret_of
from service.store import Ledger, Store
from service.web import App

# As the web server sends it (role spheres of the server repository): change both together, here first.
# The last two directives are the Trusted Types (SPEC §12.3): only web/assets/html.js writes HTML.
CSP = (
    "default-src 'none'; script-src 'self'; connect-src 'self'; style-src 'self'; "
    "style-src-attr 'unsafe-inline'; font-src 'self'; img-src 'self'; base-uri 'none'; "
    "form-action 'self'; frame-ancestors 'none'; "
    "require-trusted-types-for 'script'; trusted-types spheres"
)


def make_handler(
    app: App, mod: Mod, dist: Path
) -> Callable[..., SimpleHTTPRequestHandler]:
    class Handler(SimpleHTTPRequestHandler):
        timeout = HANDLER_TIMEOUT

        def log_message(self, *args: Any) -> None:
            pass

        def end_headers(self) -> None:
            self.send_header("Content-Security-Policy", CSP)
            super().end_headers()

        def do_GET(self) -> None:
            path = urllib.parse.urlsplit(self.path).path
            if path.startswith("/api/"):
                return self.api("GET")
            if path.startswith("/mod"):
                return mod.get(self, path)
            return super().do_GET()

        def do_POST(self) -> None:
            path = urllib.parse.urlsplit(self.path).path
            if path.startswith("/api/"):
                self.api("POST")
            elif path.startswith("/mod"):
                mod.post(self, path)
            else:
                self.send_error(405)

        def api(self, method: str) -> None:
            from service.web import make_handler as web_handler

            h = web_handler(app)
            getattr(h, "do_" + method)(self)

    return functools.partial(Handler, directory=str(dist))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", type=int, default=8796)
    ap.add_argument("--dist", type=Path, default=Path("dist"))
    ap.add_argument("--state", type=Path, default=Path("build/dev-state"))
    ap.add_argument("--repo", type=Path, default=Path())
    ap.add_argument(
        "--real-claude", type=Path, default=None, metavar="KEY_FILE"
    )
    args = ap.parse_args(argv)
    args.state.mkdir(parents=True, exist_ok=True)
    store = Store(args.state / "spheres.db")
    ledger = Ledger(args.state / "ledger.db")
    ledger.adopt(store.path)
    origin = f"http://127.0.0.1:{args.port}"
    app = App(store, origin)
    factory = (
        drafting.anthropic_client_factory(args.real_claude)
        if args.real_claude
        else FakeClient
    )
    mod = Mod(
        store,
        ledger,
        args.repo.resolve(),
        secret_of(args.state),
        factory,
        origin,
    )
    srv = BoundedServer(
        ("127.0.0.1", args.port), make_handler(app, mod, args.dist), at_once=32
    )
    print(
        f"dev: {origin}/ (site, /api, /mod; Claude {'REAL' if args.real_claude else 'fake'})",
        file=sys.stderr,
    )
    srv.serve_forever()
    return 0


if __name__ == "__main__":
    sys.exit(main())
