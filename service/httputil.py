"""Small helpers shared by the web and moderation processes: bodies, forms, origin checks, answers."""

from __future__ import annotations

import contextlib
import hmac
import html
import ipaddress
import json
import socket
import socketserver
import stat
import sys
import threading
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

SECURITY_HEADERS = {
    "X-Content-Type-Options": "nosniff",
    "Referrer-Policy": "no-referrer",
    "Cache-Control": "no-store",
}


def esc(s: object) -> str:
    return html.escape("" if s is None else str(s), quote=True)


class BodyTooLarge(Exception):
    pass


DRAIN_CEILING = 1 << 20  # bytes of an oversized body read and dropped


def read_body(h: BaseHTTPRequestHandler, limit: int) -> bytes:
    try:
        n = int(h.headers.get("Content-Length") or 0)
    except ValueError:
        n = 0
    if n < 0 or n > limit:
        # Read (a bounded part of) the body before answering 413: closing a socket with unread
        # data makes the kernel send a reset, and the client may never see the answer
        # (PLAYBOOK §3.10). The connection is closed after the answer either way.
        h.close_connection = True
        left = min(max(n, 0), DRAIN_CEILING)
        while left > 0:
            chunk = h.rfile.read(min(left, 65536))
            if not chunk:
                break
            left -= len(chunk)
        raise BodyTooLarge
    return h.rfile.read(n) if n else b""


def parse_form(body: bytes) -> dict[str, str]:
    try:
        pairs = urllib.parse.parse_qsl(
            body.decode("utf-8", errors="replace"),
            keep_blank_values=True,
            max_num_fields=60,
        )
    except ValueError:  # more fields than any form of ours has
        raise BodyTooLarge from None
    out: dict[str, str] = {}
    for k, v in pairs:
        out.setdefault(k, v)
    return out


def same_token(given: str, expected: str) -> bool:
    """Compared in constant time, as bytes: `compare_digest` raises on a string that is not ASCII."""
    return hmac.compare_digest(given.encode(), expected.encode())


def same_origin(h: BaseHTTPRequestHandler, origin: str | None) -> bool:
    """Browsers send Sec-Fetch-Site on every request; with Referrer-Policy no-referrer a form's Origin
    may be 'null', so Sec-Fetch-Site is the primary signal and Origin the fallback."""
    sfs = h.headers.get("Sec-Fetch-Site")
    if sfs is not None:
        return sfs == "same-origin"
    o = h.headers.get("Origin")
    return bool(origin) and o == origin


class BoundedServer(ThreadingHTTPServer):
    """At most `at_once` handler threads (compete's pattern, PLAYBOOK §4 "Dienst unter TasksMax"):
    the library starts one thread per connection without end, and a unit under TasksMax that
    reaches its limit fails instead of slowing down. Further connections wait in the kernel's
    listen queue. Handlers set `timeout`, so a client that stops sending frees its place."""

    daemon_threads = True
    request_queue_size = 64

    def __init__(self, address: Any, handler: Any, at_once: int = 16) -> None:
        self.places = threading.BoundedSemaphore(at_once)
        super().__init__(address, handler)

    def process_request(self, request: Any, client_address: Any) -> None:
        self.places.acquire()
        try:
            super().process_request(request, client_address)
        except BaseException:
            self.places.release()
            raise

    def handle_error(self, request: Any, client_address: Any) -> None:
        """One line with the error's class, no traceback: a traceback in the journal can carry
        request data (a submitter's text, an address)."""
        kind = sys.exc_info()[0]
        print(
            f"server: {kind.__name__ if kind else 'error'} while handling a request",
            file=sys.stderr,
        )

    def process_request_thread(self, request: Any, client_address: Any) -> None:
        try:
            super().process_request_thread(request, client_address)
        finally:
            self.places.release()


class BoundedUnixServer(BoundedServer):
    """The same behind a socket file instead of a port (compete's pattern). Who may connect is then
    a matter of the file's mode and group: on the server Caddy and nobody else. A port on 127.0.0.1
    would let every local service reach the moderation without basic auth."""

    address_family = socket.AF_UNIX

    def server_bind(self) -> None:
        path = Path(str(self.server_address))
        with contextlib.suppress(FileNotFoundError):
            # a stale socket from the last run; never another file
            if stat.S_ISSOCK(path.lstat().st_mode):
                path.unlink()
        # not HTTPServer's: a file has no host name or port
        socketserver.TCPServer.server_bind(self)
        path.chmod(0o660)
        self.server_name, self.server_port = "localhost", 0


HANDLER_TIMEOUT = (
    30  # seconds a client may stay silent; set as `timeout` on every handler
)


def limit_key(ip: str) -> str:
    """The rate limiters' key: an IPv4 address, or the /64 of an IPv6 address (one IPv6 line
    usually gets a whole /64, so counting single addresses would count nothing; hAInrich2 D26)."""
    try:
        a = ipaddress.ip_address(ip)
    except ValueError:
        return ip
    if a.version == 6:
        if a.ipv4_mapped:
            return str(a.ipv4_mapped)
        return str(ipaddress.ip_network(f"{a}/64", strict=False))
    return str(a)


def client_of(h: BaseHTTPRequestHandler) -> str:
    """Behind Caddy the peer is loopback and the client is in X-Forwarded-For; never stored."""
    peer = h.client_address[0] if h.client_address else ""
    if peer in ("127.0.0.1", "::1"):
        fwd = (h.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
        return fwd or peer
    return peer


def send(
    h: BaseHTTPRequestHandler,
    status: int,
    body: bytes,
    ctype: str,
    extra: dict[str, Any] | None = None,
) -> None:
    h.send_response(status)
    h.send_header("Content-Type", ctype)
    h.send_header("Content-Length", str(len(body)))
    for k, v in {**SECURITY_HEADERS, **(extra or {})}.items():
        h.send_header(k, v)
    h.end_headers()
    if h.command != "HEAD":
        h.wfile.write(body)


def send_json(h: BaseHTTPRequestHandler, status: int, obj: object) -> None:
    send(
        h,
        status,
        json.dumps(obj, ensure_ascii=False).encode("utf-8"),
        "application/json; charset=utf-8",
    )


def page(
    title: str, body: str, css: str = "/assets/style.css", head: str = ""
) -> bytes:
    return (
        f'<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">'
        f'<meta name="robots" content="noindex, nofollow"><title>{esc(title)} · Atlas of Spheres</title>'
        f'<link rel="stylesheet" href="{css}">{head}</head><body><header class="site"><a class="brand" href="/">Atlas of Spheres</a></header>'
        f'<main id="main" class="narrow">{body}</main></body></html>'
    ).encode()
