"""The text of a paper: from arXiv or a local PDF into the cache, extracted with pdftotext."""

from __future__ import annotations

import hashlib
import re
import subprocess
from pathlib import Path
from typing import Any

from . import arxiv
from .campaign import Campaign, today
from .names import fold, paper_id_for, same_work, split_name, title_key
from .notices import REASON
from .refusals import Refused, refused, stop_if_refused


def text_path(c: Campaign, p: dict[str, Any]) -> Path | None:
    f = p.get("fetched")
    return c.cache / f["text"] if f else None


def fetched_text(c: Campaign, p: dict[str, Any]) -> str:
    """The extracted text of a fetched paper; a paper not yet fetched is the user's error. Of a paper that refuses language models nothing is given."""
    if refused(c, p):
        raise SystemExit(f"lit: {p['id']} {REASON}; not read here")
    path = text_path(c, p)
    if path is None or not path.exists():
        raise SystemExit(
            f"lit: {p['id']} has no text yet; run `lit.py start {p['id']}`"
        )
    return path.read_text(encoding="utf-8", errors="replace")


def _cache_files(c: Campaign, stem: str) -> tuple[Path, Path]:
    """Where the PDF and its text go in the cache."""
    files = c.cache / "pdf" / f"{stem}.pdf", c.cache / "text" / f"{stem}.txt"
    for f in files:
        f.parent.mkdir(parents=True, exist_ok=True)
    return files


def _write(path: Path, data: bytes) -> None:
    """Whole or not at all."""
    tmp = path.with_suffix(".part")
    tmp.write_bytes(data)
    tmp.replace(path)


def fetch_local(c: Campaign, p: dict[str, Any], src: Path) -> dict[str, Any]:
    """Use a PDF from the local library (`lit.py start ID --pdf PATH`) instead of arXiv: for the works
    that have no arXiv version (classics, books, journal-only papers). The file is copied into the cache
    under its SHA-256, so the campaign never depends on where the library keeps it; the original path is
    recorded. The PDF is data: it is only read by pdftotext, never opened otherwise."""
    if not src.is_file():
        raise LookupError(f"no such file: {src}")
    data = src.read_bytes()
    if not data.startswith(b"%PDF"):
        raise LookupError(f"not a PDF: {src}")
    sha = hashlib.sha256(data).hexdigest()
    stem = f"local-{sha[:16]}"
    pdf, txt = _cache_files(c, stem)
    if not pdf.exists():
        _write(pdf, data)
    return _extract(
        c,
        p,
        pdf,
        txt,
        f"local:{src.name} (sha256 {sha[:12]})",
        local_path=str(src.resolve()),
    )


def _extract(
    c: Campaign,
    p: dict[str, Any],
    pdf: Path,
    txt: Path,
    source_version: str,
    local_path: str | None = None,
) -> dict[str, Any]:
    subprocess.run(
        ["pdftotext", "-enc", "UTF-8", str(pdf), str(txt)],
        check=True,
        timeout=300,
        stdin=subprocess.DEVNULL,
        capture_output=True,
    )
    text = txt.read_text(encoding="utf-8", errors="replace")
    try:
        stop_if_refused(c, p, text)
    except Refused:
        # the cache's own copies go, so that nobody reads them by accident
        pdf.unlink(missing_ok=True)
        txt.unlink(missing_ok=True)
        raise
    p["fetched"] = {
        "pdf": str(pdf.relative_to(c.cache)),
        "text": str(txt.relative_to(c.cache)),
        "sha256": hashlib.sha256(pdf.read_bytes()).hexdigest(),
        "pages": text.count("\f") or 1,
        "on": today(),
        "source_version": source_version,
    }
    if local_path:
        p["fetched"]["local_path"] = local_path
    return p


def _find_on_arxiv(c: Campaign, p: dict[str, Any]) -> dict[str, Any]:
    """The arXiv record of a work that is known by its bibliography entry only."""
    author = split_name(p["authors"][0])[1] if p.get("authors") else None
    q = f'ti:"{p["title"][:120]}"'
    if author is not None:
        q += f' AND au:"{author}"'
    _, rows = arxiv.search(q, c.cache, 0, 5)
    if not rows and author is not None:
        # arXiv keeps LaTeX in titles ("The $C_2$-equivariant $K(1)$-local sphere"), so the exact
        # phrase misses: ask for the first author and the three longest plain words instead
        words = sorted(
            set(re.findall(r"[A-Za-z]{4,}", fold(p["title"]))),
            key=lambda w: (-len(w), w),
        )[:3]
        if words:
            q = f'au:"{author}"' + "".join(f" AND ti:{w}" for w in words)
            _, rows = arxiv.search(q, c.cache, 0, 10)
    key = title_key(p["title"])
    for r in rows:
        if title_key(r["title"]) == key:
            return r
    for r in rows:
        if same_work(p, r):
            return r
    raise LookupError("no arXiv version found")


def _as_arxiv_paper(c: Campaign, ref: dict[str, Any]) -> dict[str, Any]:
    """The record of a cited work's arXiv version, which takes over the cited work's."""
    hit, old = _find_on_arxiv(c, ref), ref["id"]
    c.add_paper(
        title=hit["title"],
        authors=hit["authors"],
        year=ref.get("year"),
        depth=ref["depth"],
        via=ref["via"][0],
        arxiv=hit["arxiv"],
        version=hit["version"],
        abstract=hit["abstract"][:1500],
        categories=hit["categories"],
    )
    p = c.papers[paper_id_for(hit["arxiv"])]
    if old != p["id"] and (c.dir / "findings" / f"{old}.yaml").exists():
        raise LookupError(
            f"renamed {old} -> {p['id']}: rename its findings file"
        )
    if old != p["id"] and old in c.papers:
        c.absorb(ref, p)
    return p


def fetch(c: Campaign, p: dict[str, Any]) -> dict[str, Any]:
    """Download a paper from arXiv and extract its text, unless that is done; the paper's record, which is another
    one if a cited work turned out to be on arXiv. Raises `Refused` for a paper that language models are not to read."""
    path = text_path(c, p)
    if path is not None and path.exists():
        stop_if_refused(
            c, p, path.read_text(encoding="utf-8", errors="replace")
        )
        return p
    if not p.get("arxiv"):
        p = _as_arxiv_paper(c, p)
        if p["state"] not in ("new", "triaged", "reading", "unavailable"):
            return p  # read already (or skipped): nothing to fetch; cmd_start says so
    stop_if_refused(c, p, p.get("abstract") or "")
    if not p.get("version"):
        _, rows = arxiv.by_id(p["arxiv"], c.cache)
        if rows:
            p["version"] = rows[0]["version"]
    name = p["arxiv"] + (p.get("version") or "")
    pdf, txt = _cache_files(c, name.replace("/", "_"))
    if not pdf.exists():
        data = arxiv.http_get(arxiv.ARXIV_PDF + name, c.cache)
        if not data.startswith(b"%PDF"):
            raise LookupError(
                "arXiv did not return a PDF (source-only or withdrawn paper?)"
            )
        _write(pdf, data)
    return _extract(c, p, pdf, txt, f"arXiv:{name}")
