"""Files of papers on this machine: scan them, match them to references, name them (see scripts/literature/pdf_library.py).

A file is identified by its SHA-256 and by the text of its first pages, never by its old name. The files are data:
only poppler, djvulibre and tesseract read them, each as a program of its own.
"""

from __future__ import annotations

import hashlib
import os
import re
import subprocess
import tempfile
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
from typing import Any

from .names import fold, norm_arxiv, split_name, title_key

SUFFIXES = {".pdf", ".djvu", ".djv"}
KEEP = 9000  # characters of the first pages kept per file
HEAD = 2500  # characters in which a title page names its title and authors
STAMP = re.compile(
    r"arXiv:\s*([a-z\-]+(?:\.[A-Z]{2})?/\d{7}|\d{4}\.\d{4,5})(v\d+)?"
)
FILE_ARXIV = re.compile(
    r"^(?:arxiv-)?([a-z\-]+_\d{7}|\d{4}\.\d{4,5})(v\d+)?$", re.I
)

Scan = dict[str, dict[str, Any]]  # SHA-256 -> what is known of the file


def _run(*cmd: str) -> str:
    try:
        done = subprocess.run(
            cmd,
            capture_output=True,
            timeout=120,
            stdin=subprocess.DEVNULL,
            env={**os.environ, "OMP_THREAD_LIMIT": "1"},
        )
    except (OSError, subprocess.TimeoutExpired):
        return ""
    return done.stdout.decode("utf-8", "replace")


def sha256(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def _ocr(path: Path, kind: str, pages: int) -> str:
    """The first pages as tesseract reads them, for a scan without a text layer."""
    out = []
    with tempfile.TemporaryDirectory() as d:
        for n in range(1, min(3, pages or 1) + 1):
            image = Path(d) / f"{n}.pgm"
            if kind == "pdf":
                _run(
                    *("pdftoppm", "-r", "130", "-gray", "-singlefile"),
                    *("-f", str(n), "-l", str(n)),
                    *(str(path), str(image.with_suffix(""))),
                )
            else:
                _run(
                    *("ddjvu", "-format=pgm", "-scale=130", f"-page={n}"),
                    *(str(path), str(image)),
                )
            if image.exists():
                out.append(_run("tesseract", str(image), "-", "-l", "eng"))
    return "\f".join(out)


def read_file(path: Path) -> dict[str, Any] | None:
    """Kind, number of pages and first pages of a file, or None for what is neither PDF nor DjVu (a saved web page)."""
    with path.open("rb") as f:
        start = f.read(1024)
    title = ""
    if b"%PDF" in start:
        kind, info = "pdf", _run("pdfinfo", str(path))
        m = re.search(r"^Pages:\s+(\d+)", info, re.M)
        pages = int(m[1]) if m else 0
        m = re.search(r"^Title:[ \t]+(\S.*)$", info, re.M)
        title = m[1].strip() if m else ""
        text = _run("pdftotext", "-enc", "UTF-8", "-l", "3", str(path), "-")
    elif start.startswith(b"AT&T"):
        kind, n = "djvu", _run("djvused", "-e", "n", str(path)).strip()
        pages = int(n) if n.isdigit() else 0
        text = _run("djvutxt", "--page=1-5", str(path))
    else:
        return None
    if ocr := len(re.findall(r"[A-Za-z]{3,}", text)) < 25:
        text = _ocr(path, kind, pages)
    return {
        "kind": kind,
        "pages": pages,
        "title": title,
        "text": text[:KEEP],
        "ocr": ocr,
    }


def find_files(sources: Iterable[Path]) -> list[Path]:
    """Every PDF and DjVu file below the sources (links followed), each real file once."""
    found: dict[str, Path] = {}
    for source in sources:
        for folder, _, names in os.walk(source, followlinks=True):
            for name in names:
                path = Path(folder) / name
                if path.suffix.lower() in SUFFIXES and path.is_file():
                    found.setdefault(os.path.realpath(path), path)
    return sorted(found.values())


def scan(sources: Iterable[Path], old: Scan | None = None) -> Scan:
    """All files below the sources by SHA-256. A file whose size and time are as in `old` is not read again."""
    old = old or {}
    seen = {
        (path, tuple(stamp)): sha
        for sha, f in old.items()
        for path, stamp in f["paths"].items()
    }

    def one(path: Path) -> tuple[Path, list[int], str, dict[str, Any] | None]:
        stat = path.stat()
        stamp = [stat.st_size, stat.st_mtime_ns]
        sha = seen.get((str(path), tuple(stamp))) or sha256(path)
        known = old.get(sha)
        return path, stamp, sha, known or read_file(path)

    out: Scan = {}
    with ThreadPoolExecutor(min(14, os.cpu_count() or 1)) as pool:
        for path, stamp, sha, facts in pool.map(one, find_files(sources)):
            if facts is None:
                continue
            f = out.setdefault(sha, {**facts, "paths": {}})
            f["paths"][str(path)] = stamp
    return out


# -- matching


@cache
def squeeze(s: str) -> str:
    """Letters and digits only, so that the spaces a scan's text layer adds or loses do not matter."""
    return title_key(s).replace(" ", "")


def surnames(authors: Iterable[str]) -> list[str]:
    return [split_name(a)[1] for a in authors]


def arxiv_of(f: dict[str, Any]) -> tuple[str, str]:
    """(arXiv number, version) of a file: the stamp on its first page, else its file name; ('', '') without either."""
    if m := STAMP.search(f["text"][:HEAD]):
        return m[1], m[2] or ""
    for path in f["paths"]:
        if m := FILE_ARXIV.match(Path(path).stem):
            return m[1].replace("_", "/"), m[2] or ""
    return "", ""


def shows(f: dict[str, Any], work: dict[str, Any]) -> tuple[bool, bool]:
    """Whether the first page shows the work's title, and all its authors' surnames."""
    head = squeeze(f["text"][:HEAD])
    title = squeeze(work["title"])
    names = [squeeze(s) for s in surnames(work.get("authors") or [])]
    return (
        len(title) >= 12 and title in head,
        bool(names) and all(n in head for n in names),
    )


def opens_with(f: dict[str, Any], work: dict[str, Any]) -> bool:
    """Whether the file begins with the work's title and first author: stricter than `shows`, for lists that nobody
    checks line by line (an abstract or a bibliography on the first page names many other works)."""
    title = squeeze(work.get("title") or "")
    names = [squeeze(s) for s in surnames((work.get("authors") or [])[:1])]
    if len(title) < 24 or not names or not names[0]:
        return False
    if title not in squeeze(f["text"][:HEAD])[:450] and title != squeeze(
        f["title"]
    ):
        return False
    name, start = names[0], f["text"][:HEAD]
    if len(name) < 6:  # a short name is part of many words
        return name in title_key(start).split()
    return name in squeeze(start)


def version_read(ref: dict[str, Any]) -> str:
    """The arXiv version the reference's `read` (or `note`) says was read ('v4'), or ''. A number there must be the
    reference's own: notes also name the paper a bibliography was taken from."""
    own = norm_arxiv(ref.get("arxiv"))
    note = f"{ref.get('read') or ''} {ref.get('note') or ''}"
    for m in re.finditer(r"arXiv(?::([\w./-]+?))? ?(v\d+)", note):
        if own and norm_arxiv(m[1]) in ("", own):
            return m[2]
    return ""


def match_arxiv(ref: dict[str, Any], files: Scan) -> str | None:
    """The file of a reference with an arXiv number: number, and title or authors on the first page, must agree;
    the version that was read is taken before any other, then the newest."""
    number = norm_arxiv(ref.get("arxiv"))
    if not number:
        return None
    found = []
    for sha, f in files.items():
        arxiv, version = arxiv_of(f)
        if arxiv == number and any(shows(f, ref)):
            newest = int(version[1:] or 0) if version else 0
            found.append((version == version_read(ref), newest, sha))
    return max(found)[2] if found else None


def suggestions(ref: dict[str, Any], files: Scan) -> list[str]:
    """Files whose first page shows the reference's title and authors: for a person to look at, never taken alone
    (a review, a sequel or a paper that cites the work in its first lines looks the same)."""
    return [sha for sha, f in files.items() if all(shows(f, ref))]


# -- names


def _plain(title: str) -> str:
    """A title without TeX: `$\\mathbb{Z}/2$-homotopy` -> `Z/2-homotopy`."""
    t = re.sub(
        r"\\(?:math\w+|operatorname|text\w*|smallsetminus)\b\s*", "", title
    )
    t = re.sub(r"\\([A-Za-z]+)", r"\1", t)
    return re.sub(r"[${}^_\\]", "", t)


def _safe(s: str) -> str:
    """ASCII letters, digits and the punctuation every file system takes."""
    s = fold(s)
    for old, new in (("—", "-"), ("–", "-"), ("η", "eta"), ("β", "beta"), ("γ", "gamma"), ("π", "pi"), ("α", "alpha"), ("θ", "theta"), ("ℝ", "R"), ("’", "'")):  # fmt: skip
        s = s.replace(old, new)
    s = s.replace("/", "-").replace(":", " -")
    s = re.sub(r"[^A-Za-z0-9 .,'()\[\]+=&-]", "", s)
    return " ".join(s.split())


def file_name(ref: dict[str, Any], suffix: str, which: str = "") -> str:
    """`Author Year - Title [ReferenceKey].pdf`; two or three authors joined, then `et al.` Another version of the
    work says which in the brackets."""
    key = f"{ref['id']}, {_safe(which)}" if which else ref["id"]
    names = surnames(ref["authors"])
    who = f"{names[0]} et al." if len(names) > 3 else ", ".join(names)
    title = _safe(_plain(ref["title"]))
    if len(title) > 110:
        title = title[:110].rsplit(" ", 1)[0].rstrip(" ,.-")
    return f"{_safe(who)} {ref['year']} - {title.rstrip('.')} [{key}]{suffix}"
