"""The service's HTTP edges (PLAYBOOK §3.10): oversized bodies, and what errors leave in the journal."""

from __future__ import annotations

import io
import socket
import threading
from email.message import Message
from http.server import BaseHTTPRequestHandler
from typing import Any

import pytest

from service import httputil


class _Handler:
    def __init__(self, length: int, body: bytes) -> None:
        self.headers = Message()
        self.headers["Content-Length"] = str(length)
        self.rfile = io.BytesIO(body)
        self.close_connection = False


def test_a_body_within_the_limit_is_read() -> None:
    h: Any = _Handler(5, b"hello")
    assert httputil.read_body(h, 10) == b"hello"


def test_an_oversized_body_is_drained_and_the_connection_closed() -> None:
    body = b"x" * 5000
    h: Any = _Handler(len(body), body)
    with pytest.raises(httputil.BodyTooLarge):
        httputil.read_body(h, 100)
    assert h.rfile.read() == b"" and h.close_connection


def test_draining_stops_at_the_ceiling() -> None:
    n = httputil.DRAIN_CEILING + 10
    h: Any = _Handler(n, b"y" * n)
    with pytest.raises(httputil.BodyTooLarge):
        httputil.read_body(h, 100)
    assert len(h.rfile.read()) == 10


def test_errors_are_logged_by_class_without_traceback(
    capsys: pytest.CaptureFixture[str],
) -> None:
    class Boom(BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            raise ValueError("secret submitter text")

    srv = httputil.BoundedServer(("127.0.0.1", 0), Boom)
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    try:
        host, port = srv.server_address[:2]
        with socket.create_connection((str(host), int(port))) as c:
            c.sendall(b"GET / HTTP/1.0\r\n\r\n")
            c.recv(100)
    finally:
        srv.shutdown()
        srv.server_close()
    err = capsys.readouterr().err
    assert "ValueError" in err
    assert "secret submitter text" not in err and "Traceback" not in err


def test_the_limiter_forgets_clients_of_past_windows() -> None:
    from service.limits import Limiter

    now = [0.0]
    lim = Limiter(2, 10.0, clock=lambda: now[0])
    for i in range(1000):
        assert lim.take(f"10.0.{i // 256}.{i % 256}")
    assert len(lim.events) == 1000
    now[0] = 25.0  # two windows later: one call sweeps the table
    assert lim.take("10.9.9.9")
    assert list(lim.events) == ["10.9.9.9"]
    assert lim.take("10.9.9.9") and not lim.take("10.9.9.9")


def test_addresses_are_forgotten_without_a_new_request() -> None:
    """The privacy notice: an address stays in memory for at most one day, also when nobody comes after it."""
    import time

    from service.limits import Limiter, Limits, forget_regularly

    now = [0.0]
    ls = Limits(
        Limiter(2, 10.0, clock=lambda: now[0]),
        Limiter(9, 10.0, clock=lambda: now[0]),
    )
    assert ls.take("10.0.0.1")
    ls.forget()
    assert "10.0.0.1" in ls.per_client.events  # still inside the window
    now[0] = 10.5
    forget_regularly([ls], every_s=0.01)
    end = time.monotonic() + 5
    while ls.per_client.events and time.monotonic() < end:
        time.sleep(0.01)
    assert not ls.per_client.events
