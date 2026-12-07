"""HTTP for the leads pipeline: a polite fetcher (per-host pause, retries, size limit, a generic
User-Agent, no personal data), and a replay fetcher that answers from recorded files for tests and dry
runs. Failures are domain errors (`FetchError`), reported per source, never contract violations."""

from __future__ import annotations

import hashlib
import json
import time
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Protocol

UA = "atlas-of-spheres-leads/1"  # generic: no name, no e-mail, no site address
# arXiv API terms: one request every 3 s, one connection (we never run requests in parallel)
MIN_GAP: Mapping[str, float] = {
    "export.arxiv.org": 3.1,
    "api.openalex.org": 0.2,
    "api.github.com": 1.0,
}
MAX_BYTES = 20 * 2**20
RETRY_CODES = (429, 500, 502, 503, 504)


class FetchError(Exception):
    """A request failed for good (after retries): the source reports it, the run goes on."""


class Fetcher(Protocol):
    requests: int

    def get(self, url: str, accept: str = "*/*") -> bytes: ...


def cache_name(url: str) -> str:
    """The file a recorded answer is kept in: a hash of the URL."""
    return hashlib.sha256(url.encode()).hexdigest()[:24]


@dataclass
class PoliteFetcher:
    sleep: Callable[[float], None] = time.sleep
    clock: Callable[[], float] = time.monotonic
    timeout: float = 60.0
    retries: int = 3
    extra_headers: Mapping[str, str] = field(default_factory=dict)
    requests: int = 0
    _last: dict[str, float] = field(default_factory=dict)

    def _pause(self, host: str) -> None:
        gap = MIN_GAP.get(host, 1.0)
        last = self._last.get(host)
        if last is not None:
            wait = last + gap - self.clock()
            if wait > 0:
                self.sleep(wait)
        self._last[host] = self.clock()

    def get(self, url: str, accept: str = "*/*") -> bytes:
        u = urllib.parse.urlsplit(url)
        if u.scheme != "https" or not u.hostname:
            raise FetchError(f"refusing {url!r}: https only")
        for attempt in range(self.retries + 1):
            self._pause(u.hostname)
            self.requests += 1
            req = urllib.request.Request(
                url,
                headers={
                    "User-Agent": UA,
                    "Accept": accept,
                    **self.extra_headers,
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as r:
                    data: bytes = r.read(MAX_BYTES + 1)
                if len(data) > MAX_BYTES:
                    raise FetchError(f"{url}: larger than {MAX_BYTES} bytes")
                return data
            except urllib.error.HTTPError as ex:
                if ex.code in RETRY_CODES and attempt < self.retries:
                    self.sleep(10.0 * (attempt + 1))
                    continue
                raise FetchError(f"{url}: HTTP {ex.code}") from None
            except (urllib.error.URLError, TimeoutError, OSError) as ex:
                if attempt < self.retries:
                    self.sleep(10.0 * (attempt + 1))
                    continue
                raise FetchError(f"{url}: {type(ex).__name__}: {ex}") from None
        raise FetchError(f"{url}: no answer")


@dataclass
class ReplayFetcher:
    """Answers from `dir/index.json` (URL -> file name, or -> {"status": 404}). An unknown URL is a
    FetchError, so a test notices a request it did not expect."""

    dir: Path
    requests: int = 0
    asked: list[str] = field(default_factory=list)

    def get(self, url: str, accept: str = "*/*") -> bytes:
        self.requests += 1
        self.asked.append(url)
        index = json.loads(
            (self.dir / "index.json").read_text(encoding="utf-8")
        )
        hit = index.get(url)
        if hit is None:
            raise FetchError(f"{url}: not recorded")
        if isinstance(hit, dict):
            raise FetchError(f"{url}: HTTP {hit.get('status', 500)}")
        return (self.dir / str(hit)).read_bytes()


@dataclass
class RecordingFetcher:
    """Wraps a fetcher and keeps every answer as a replayable file (to make fixtures by hand from a
    real run: record into a scratch directory, then edit or synthesize what goes into the repo)."""

    inner: Fetcher
    dir: Path
    requests: int = 0

    def get(self, url: str, accept: str = "*/*") -> bytes:
        self.dir.mkdir(parents=True, exist_ok=True)
        index_path = self.dir / "index.json"
        index = (
            json.loads(index_path.read_text(encoding="utf-8"))
            if index_path.exists()
            else {}
        )
        try:
            data = self.inner.get(url, accept)
        finally:
            self.requests = self.inner.requests
        name = cache_name(url)
        (self.dir / name).write_bytes(data)
        index[url] = name
        index_path.write_text(
            json.dumps(index, indent=1, sort_keys=True) + "\n", encoding="utf-8"
        )
        return data
