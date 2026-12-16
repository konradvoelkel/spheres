"""arXiv over the network: one request every three seconds, across processes."""

from __future__ import annotations

import fcntl
import re
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

UA = "atlas-of-spheres-literature/0.1 (+https://spheres.konradvoelkel.com)"
ARXIV_API = "https://export.arxiv.org/api/query"
ARXIV_PDF = "https://export.arxiv.org/pdf/"
ATOM = {
    "a": "http://www.w3.org/2005/Atom",
    "arxiv": "http://arxiv.org/schemas/atom",
    "os": "http://a9.com/-/spec/opensearch/1.1/",
}
# A 4xx other than "gone" is retried once after this pause before a paper is called unavailable: arXiv answered one
# PDF request with 406 on 2026-12-04 and the same request a minute later with the PDF. An `unavailable` paper whose
# reason was such an HTTP error gets a recheck job after RECHECK_HOURS.
RETRY_4XX_PAUSE = 30
GONE = (404, 410)
MAX_PDF = 60 * 2**20


def _throttle(cache: Path, gap: float = 3.1) -> None:
    stamp = cache / ".last-request"
    with (cache / ".throttle.lock").open("w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            last = float(stamp.read_text())
        except (OSError, ValueError):
            last = 0.0
        wait = last + gap - time.time()
        if wait > 0:
            time.sleep(wait)
        stamp.write_text(str(time.time()))


def http_get(url: str, cache: Path, limit: int = MAX_PDF) -> bytes:
    for attempt in range(4):
        _throttle(cache)
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        try:
            with urllib.request.urlopen(req, timeout=90) as r:
                data: bytes = r.read(limit + 1)
                if len(data) > limit:
                    raise SystemExit(f"lit: {url} is larger than {limit} bytes")
                return data
        except urllib.error.HTTPError as ex:
            if ex.code in (429, 500, 502, 503) and attempt < 3:
                time.sleep(10 * (attempt + 1))
                continue
            if 400 <= ex.code < 500 and ex.code not in GONE and attempt == 0:
                time.sleep(RETRY_4XX_PAUSE)
                continue
            raise
        except urllib.error.URLError:
            if attempt < 3:
                time.sleep(10 * (attempt + 1))
                continue
            raise
    raise AssertionError


def parse_atom(xml: bytes) -> tuple[int, list[dict[str, Any]]]:
    root = ET.fromstring(xml)
    total = int(root.findtext("os:totalResults", "0", ATOM) or 0)
    out = []
    for e in root.findall("a:entry", ATOM):
        raw = e.findtext("a:id", "", ATOM)
        m = re.search(r"arxiv\.org/abs/(.+?)(v\d+)?$", raw)
        if not m:
            continue
        out.append(
            {
                "arxiv": m.group(1),
                "version": m.group(2) or "",
                "title": " ".join(e.findtext("a:title", "", ATOM).split()),
                "abstract": " ".join(e.findtext("a:summary", "", ATOM).split()),
                "authors": [
                    " ".join(a.findtext("a:name", "", ATOM).split())
                    for a in e.findall("a:author", ATOM)
                ],
                "year": int(e.findtext("a:published", "0000", ATOM)[:4]),
                "categories": [
                    c.get("term") for c in e.findall("a:category", ATOM)
                ],
                "doi": e.findtext("arxiv:doi", None, ATOM),
                "journal_ref": e.findtext("arxiv:journal_ref", None, ATOM),
            }
        )
    return total, out


def _query(
    cache: Path, limit: int, **params: Any
) -> tuple[int, list[dict[str, Any]]]:
    url = f"{ARXIV_API}?{urllib.parse.urlencode(params)}"
    return parse_atom(http_get(url, cache, limit))


def search(
    query: str, cache: Path, start: int = 0, n: int = 100
) -> tuple[int, list[dict[str, Any]]]:
    """(how many works match, the next `n` of them)"""
    return _query(
        cache, 20 * 2**20, search_query=query, start=start, max_results=n
    )


def by_id(arxiv_id: str, cache: Path) -> tuple[int, list[dict[str, Any]]]:
    return _query(cache, MAX_PDF, id_list=arxiv_id)
