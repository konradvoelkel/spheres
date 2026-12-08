#!/usr/bin/env python3
"""Literature campaign for the Atlas of Spheres (research/literature/README.md).

    uv run python scripts/lit.py status            what is done, what is next
    uv run python scripts/lit.py next              the one job to do now (read it, do it)
    uv run python scripts/lit.py init              authors from seeds.yaml (idempotent)
    uv run python scripts/lit.py crawl SLUG        an author's arXiv papers (network)
    uv run python scripts/lit.py triage-batch [N]  papers waiting for triage
    uv run python scripts/lit.py triage ID REL "why"   REL: high|medium|low|none
    uv run python scripts/lit.py start ID          claim, fetch, extract text, brief (network)
    uv run python scripts/lit.py grep ID [REGEX]   statement lines with their PDF page
    uv run python scripts/lit.py page ID N         one PDF page of the extracted text
    uv run python scripts/lit.py cell ATLAS k=v..  what the atlas holds at a cell
    uv run python scripts/lit.py vocab             atlas, base and technique ids
    uv run python scripts/lit.py check ID          validate findings, anchor quotes, queue cites,
                                                   draft the proposal, close the paper
    uv run python scripts/lit.py release ID        drop a claim (paper back to triaged)
    uv run python scripts/lit.py reopen ID "why"   a checked paper back to triaged, findings kept
    uv run python scripts/lit.py library           works without an arXiv version
    uv run python scripts/lit.py note "text"       a line in LOG.md
    uv run python scripts/lit.py sync-leads [--write]  match leads/leads.yaml to papers: hold back papers
                                                   whose lead is used/queued/taken/rejected/deferred,
                                                   write each lead's campaign_state (dry run by default)
    uv run python scripts/lit.py backup [DEST]     dated snapshot of this directory into DEST (or
                                                   $LIT_BACKUP_DIR), newest 20 kept, needs 1 GB free

State: research/literature/{papers,authors}.jsonl, written only by this tool. Downloads go to
LIT_CACHE (default: the first writable of the `cache` list in seeds.yaml) and are never executed.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import fcntl
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

ROOT = Path(__file__).resolve().parents[1]
# The atlas that `check` validates proposals against and `vocab`/`cell` read (the tests use a small one).
ATLAS_FILE = ROOT / "data" / "atlas.yaml"
LIT = Path(os.environ.get("LIT_DIR") or ROOT / "research" / "literature")
UA = "atlas-of-spheres-literature/0.1 (+https://spheres.konradvoelkel.com)"
ARXIV_API = "https://export.arxiv.org/api/query"
ARXIV_PDF = "https://export.arxiv.org/pdf/"
ATOM = {
    "a": "http://www.w3.org/2005/Atom",
    "arxiv": "http://arxiv.org/schemas/atom",
    "os": "http://a9.com/-/spec/opensearch/1.1/",
}
STATES = (
    "new",
    "triaged",
    "reading",
    "checked",
    "needs_konrad",
    "skipped",
    "unavailable",
)
RELEVANCE = ("high", "medium", "low", "none")
CLAIM_HOURS = 6
# A 4xx other than "gone" is retried once after this pause before a paper is called unavailable: arXiv answered one
# PDF request with 406 on 2026-12-04 and the same request a minute later with the PDF. An `unavailable` paper whose
# reason was such an HTTP error gets a recheck job after RECHECK_HOURS.
RETRY_4XX_PAUSE = 30
GONE = (404, 410)
RECHECK_HOURS = 24
MAX_PDF = 60 * 2**20


def today() -> str:
    return dt.date.today().isoformat()


def now() -> str:
    return dt.datetime.now(dt.UTC).replace(microsecond=0).isoformat()


# ---------------------------------------------------------------- names, ids, text

FOLD = str.maketrans(
    {
        "ø": "o",
        "Ø": "O",
        "æ": "ae",
        "Æ": "Ae",
        "ß": "ss",
        "đ": "d",
        "ł": "l",
        "Ł": "L",
        "ı": "i",
        "ð": "d",
        "þ": "th",
    }
)
PARTICLES = {
    "van",
    "von",
    "de",
    "der",
    "den",
    "del",
    "della",
    "di",
    "da",
    "du",
    "la",
    "le",
    "dos",
    "das",
    "ten",
    "ter",
}


def fold(s: str) -> str:
    s = unicodedata.normalize("NFKD", s.translate(FOLD))
    return "".join(c for c in s if not unicodedata.combining(c))


def split_name(name: str) -> tuple[str, str]:
    """('Given names', 'Surname') from 'Given Surname', 'G. Surname' or 'Surname, Given'."""
    name = " ".join(name.replace("~", " ").split())
    if "," in name:
        sur, given = (x.strip() for x in name.split(",", 1))
        return given, sur
    parts = name.split(" ")
    if len(parts) == 1:
        return "", parts[0]
    i = len(parts) - 1
    while i > 1 and parts[i - 1].lower() in PARTICLES:
        i -= 1
    return " ".join(parts[:i]), " ".join(parts[i:])


def author_slug(name: str) -> str:
    given, sur = split_name(name)
    sur = re.sub(r"[^a-z]+", "", fold(sur).lower())
    ini = re.sub(r"[^a-z]", "", fold(given).lower())[:1]
    return f"{sur}-{ini}" if ini else sur


def arxiv_query_for(name: str) -> str:
    given, sur = split_name(name)
    return f'"{sur}, {given}"' if given else f'"{sur}"'


GREEK = {
    "α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "epsilon", "ζ": "zeta",
    "η": "eta", "θ": "theta", "κ": "kappa", "λ": "lambda", "μ": "mu", "ν": "nu", "ξ": "xi",
    "π": "pi", "ρ": "rho", "σ": "sigma", "τ": "tau", "φ": "phi", "χ": "chi", "ψ": "psi",
    "ω": "omega", "Γ": "Gamma", "Δ": "Delta", "Θ": "Theta", "Λ": "Lambda", "Π": "Pi",
    "Σ": "Sigma", "Φ": "Phi", "Ψ": "Psi", "Ω": "Omega",
}  # fmt: skip
_TEX_FONT = re.compile(
    r"\\(?:mathbb|mathrm|mathcal|mathbf|mathit|mathsf|mathfrak|operatorname|text|textrm|textbf|textit|emph|bf|rm|it)\b\s*"
)


def title_key(title: str) -> str:
    """A title for matching: LaTeX and Unicode spellings of one title give one key, so arXiv's
    `$\\mathbb{R}$-motivic $v_1$-periodic` matches a reference list's `R-motivic v1-periodic`, and
    `$\\eta$`, `$η$` and `eta` agree."""
    t = "".join(GREEK.get(ch, ch) for ch in title)
    t = _TEX_FONT.sub("", t)
    t = re.sub(r"\\([A-Za-z]+)", r"\1", t)  # \eta -> eta
    t = re.sub(r"[$_^{}]", "", t)  # v_1 -> v1, A^1 -> A1, {R} -> R
    t = re.sub(
        r"(?<=\w)[-\u2010\u2011](?=\w)", "", t
    )  # non-existence = nonexistence, eta-inverted = η-inverted
    return " ".join(re.sub(r"[^a-z0-9]+", " ", fold(t).lower()).split())


def paper_id_for(
    arxiv: str | None,
    title: str = "",
    authors: list[str] | None = None,
    year: Any = None,
) -> str:
    if arxiv:
        return "arxiv-" + arxiv.replace("/", "_")
    sur = author_slug(authors[0]).split("-")[0] if authors else "anon"
    words = title_key(title).split()[:6]
    return f"ref-{sur}-{year or 'nd'}-" + "-".join(words)[:60].rstrip("-")


def norm_text(s: str) -> str:
    s = unicodedata.normalize("NFKC", s)
    s = re.sub(r"-\s*\n\s*", "", s)  # hyphenation at line ends
    s = (
        s.replace("’", "'")
        .replace("‘", "'")
        .replace("“", '"')
        .replace("”", '"')
    )
    s = s.replace("–", "-").replace("—", "-").replace("−", "-")
    return " ".join(s.split()).lower()


def anchor_quote(text: str, quote: str) -> int | None:
    """PDF page (1-based) where the quote occurs in the extracted text, or None. '...' splits the
    quote into fragments that must occur in order, each within 3000 characters of the last."""
    pages = text.split("\f")
    starts, pos = [], 0
    flat_parts = []
    for p in pages:
        n = norm_text(p)
        starts.append(pos)
        flat_parts.append(n)
        pos += len(n) + 1
    flat = " ".join(flat_parts)
    frags = [
        norm_text(f)
        for f in re.split(r"\.\.\.|…|\[\.\.\.\]", quote)
        if norm_text(f)
    ]
    if not frags or sum(len(f) for f in frags) < 20:
        return None
    i = 0
    while True:
        first = flat.find(frags[0], i)
        if first < 0:
            return None
        at, ok = first + len(frags[0]), True
        for f in frags[1:]:
            j = flat.find(f, at)
            if j < 0 or j - at > 3000:
                ok = False
                break
            at = j + len(f)
        if ok:
            return max(k for k, s in enumerate(starts) if s <= first) + 1
        i = first + 1


# ---------------------------------------------------------------- state


class Campaign:
    def __init__(self, lit: Path = LIT, cache: Path | None = None):
        self.dir = lit
        # The atlas whose references count as done (`next` never offers them for reading).
        self.atlas_file = ROOT / "data" / "atlas.yaml"
        self._known: dict[str, str] | None = None
        self.seeds = self._yaml(lit / "seeds.yaml") or {}
        self._cache = cache
        self.papers: dict[str, dict[str, Any]] = self._jsonl(
            lit / "papers.jsonl"
        )
        self.authors: dict[str, dict[str, Any]] = self._jsonl(
            lit / "authors.jsonl"
        )
        self._titles = {
            title_key(p["title"]): pid
            for pid, p in self.papers.items()
            if p.get("title")
        }
        for (
            pid,
            p,
        ) in self.papers.items():  # titles of absorbed cited works (absorb)
            for t in p.get("alias_titles", []):
                self._titles.setdefault(title_key(t), pid)
        # ids of records that another record took over (absorb, a cited work found on arXiv)
        self._alias_ids = {
            a: pid
            for pid, p in self.papers.items()
            for a in p.get("aliases", [])
        }

    # -- io
    @staticmethod
    def _yaml(path: Path) -> Any:
        if not path.exists():
            return None
        from ruamel.yaml import YAML

        return YAML(typ="safe", pure=True).load(
            path.read_text(encoding="utf-8")
        )

    @staticmethod
    def _jsonl(path: Path) -> dict[str, dict[str, Any]]:
        out = {}
        if path.exists():
            for line in path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    r = json.loads(line)
                    out[r["id"]] = r
        return out

    def save(self) -> None:
        for name, rows in (
            ("papers.jsonl", self.papers),
            ("authors.jsonl", self.authors),
        ):
            tmp = self.dir / (name + ".tmp")
            tmp.write_text(
                "".join(
                    json.dumps(rows[k], ensure_ascii=False, sort_keys=True)
                    + "\n"
                    for k in sorted(rows)
                ),
                encoding="utf-8",
            )
            tmp.replace(self.dir / name)

    def log(self, msg: str) -> None:
        with (self.dir / "LOG.md").open("a", encoding="utf-8") as f:
            f.write(f"- {now()} {msg}\n")

    @property
    def cache(self) -> Path:
        if self._cache is None:
            cands = (
                [os.environ["LIT_CACHE"]]
                if os.environ.get("LIT_CACHE")
                else list(self.seeds.get("cache") or [])
            )
            cands.append(str(Path.home() / ".cache" / "spheres-literature"))
            for c in cands:
                p = Path(os.path.expanduser(c))
                try:
                    p.mkdir(parents=True, exist_ok=True)
                    (p / ".probe").write_text("x")
                    (p / ".probe").unlink()
                    self._cache = p
                    break
                except OSError:
                    continue
            else:
                raise SystemExit("lit: no writable cache directory")
        return self._cache

    # -- config
    def cfg(self, key: str, default: Any = None) -> Any:
        return (self.seeds.get("limits") or {}).get(key, default)

    # -- authors
    def add_author(
        self,
        name: str,
        depth: int,
        via: str,
        queries: list[str] | None = None,
        aliases: list[str] | None = None,
        note: str | None = None,
    ) -> dict[str, Any] | None:
        if depth > self.cfg("max_author_depth", 2):
            return None
        slug = author_slug(name)
        a = self.authors.get(slug)
        qs = queries or [arxiv_query_for(name)]
        if a is None:
            a = self.authors[slug] = {
                "id": slug,
                "name": name,
                "depth": depth,
                "via": [via],
                "queries": qs,
                "aliases": aliases or [],
                "crawled": None,
                "papers": 0,
                "offtopic": 0,
            }
            if note:
                a["note"] = note
            return a
        if depth < a["depth"]:
            a["depth"] = depth
        if via not in a["via"] and len(a["via"]) < 12:
            a["via"].append(via)
        for q in qs:
            if q not in a["queries"] and len(a["queries"]) < 3:
                a["queries"].append(q)
        if len(name) > len(a["name"]):
            a["name"] = name
        return a

    # -- papers
    def find_paper(self, arxiv: str | None, title: str) -> str | None:
        if arxiv:
            pid = paper_id_for(arxiv)
            if pid in self.papers:
                return pid
        return self._titles.get(title_key(title)) if title else None

    def absorb(self, ref: dict[str, Any], p: dict[str, Any]) -> None:
        """A cited work whose arXiv version has another title ('... and the clutching construction', or an
        arXiv record that already existed): the arXiv record takes over its citations, depth and triage,
        and the cited work's record goes, so `next` does not offer it again (2026-12-06: the tmf book and
        Reznikov came back after their arXiv records were checked)."""
        for v in ref.get("via", []):
            if v not in p["via"] and len(p["via"]) < 12:
                p["via"].append(v)
        p["via_count"] = p.get("via_count", 1) + ref.get("via_count", 1) - 1
        p["depth"] = min(p["depth"], ref["depth"])
        for k in ("relevance", "relevance_reason", "cite_note"):
            if ref.get(k) and not p.get(k):
                p[k] = ref[k]
        if p["state"] == "new" and ref["state"] != "new":
            p["state"] = ref["state"]
        for a in [*ref.get("aliases", []), ref["id"]]:
            p.setdefault("aliases", []).append(a)
            self._alias_ids[a] = p["id"]
        if title_key(ref["title"]) != title_key(p["title"]):
            p.setdefault("alias_titles", []).append(ref["title"])
        del self.papers[ref["id"]]
        self._titles[title_key(ref["title"])] = p["id"]

    def add_paper(
        self,
        *,
        title: str,
        authors: list[str],
        year: Any,
        depth: int,
        via: str,
        arxiv: str | None = None,
        **extra: Any,
    ) -> dict[str, Any] | None:
        if depth > self.cfg("max_paper_depth", 3):
            return None
        pid = self.find_paper(arxiv, title)
        if not pid:
            # The title missed but the id it makes is taken (same first author, year and first six
            # title words, e.g. "J-homomorphism" against "J-homomorphisms"): the same work. Without
            # this the new record replaced the old one, and a checked paper went back to `new`
            # (2026-12-06: Mahowald 1970, Heard 2015, Miller 1981).
            guess = paper_id_for(arxiv, title, authors, year)
            pid = guess if guess in self.papers else self._alias_ids.get(guess)
            pid = pid if pid in self.papers else None
            if pid and title and title_key(title) not in self._titles:
                if title_key(title) != title_key(self.papers[pid]["title"]):
                    self.papers[pid].setdefault("alias_titles", []).append(
                        " ".join(title.split())
                    )
                self._titles[title_key(title)] = pid
        if pid:
            p = self.papers[pid]
            if arxiv and not p.get(
                "arxiv"
            ):  # a cited work that turned out to be on arXiv
                del self.papers[pid]
                p["id"], p["arxiv"] = paper_id_for(arxiv), arxiv
                p.setdefault("aliases", []).append(pid)
                for a in p["aliases"]:
                    self._alias_ids[a] = p["id"]
                self.papers[p["id"]] = p
                self._titles[title_key(p["title"])] = p["id"]
                for t in p.get("alias_titles", []):
                    self._titles[title_key(t)] = p["id"]
            p["depth"] = min(p["depth"], depth)
            if via not in p["via"]:
                p["via"].append(via) if len(p["via"]) < 12 else None
                p["via_count"] = p.get("via_count", 1) + 1
            for k, v in extra.items():
                if v and not p.get(k):
                    p[k] = v
            return p
        p = {
            "id": paper_id_for(arxiv, title, authors, year),
            "arxiv": arxiv,
            "title": " ".join(title.split()),
            "authors": authors,
            "year": year,
            "depth": depth,
            "via": [via],
            "via_count": 1,
            "state": "new",
            "added": today(),
        }
        p.update({k: v for k, v in extra.items() if v})
        self.papers[p["id"]] = p
        self._titles[title_key(p["title"])] = p["id"]
        return p

    def priority(self, p: dict[str, Any]) -> int:
        score = {0: 100, 1: 60, 2: 30}.get(p["depth"], 10)
        # relevance first (Konrad, 2026-12-06): the depth and keyword terms stay below 200, so every high paper comes
        # before every medium one and every medium before every low one
        score += {"high": 400, "medium": 200, "low": -20, "none": -500}.get(
            p.get("relevance") or "", 0
        )
        hay = fold((p.get("title", "") + " " + p.get("abstract", "")).lower())
        kw = sum(
            w
            for k, w in (self.seeds.get("keywords") or {}).items()
            if fold(k.lower()) in hay
        )
        score += min(kw, 60)
        cited = sum(1 for v in p["via"] if v.startswith("cited-by:")) + max(
            0, p.get("via_count", 1) - len(p["via"])
        )
        score += min(8 * cited, 40)
        if not p.get("arxiv"):
            score -= 15
        result: int = score
        return result


# ---------------------------------------------------------------- network


def _throttle(cache: Path, gap: float = 3.1) -> None:
    stamp = cache / ".last-request"
    with open(cache / ".throttle.lock", "w") as lk:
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


def arxiv_search(
    query: str, cache: Path, start: int = 0, n: int = 100
) -> tuple[int, list[dict[str, Any]]]:
    url = (
        ARXIV_API
        + "?"
        + urllib.parse.urlencode(
            {"search_query": query, "start": start, "max_results": n}
        )
    )
    return parse_atom(http_get(url, cache, 20 * 2**20))


# ---------------------------------------------------------------- commands


def cmd_init(c: Campaign, args: argparse.Namespace) -> int:
    n = 0
    for s in c.seeds.get("seeds") or []:
        before = len(c.authors)
        c.add_author(
            s["name"],
            0,
            "seed",
            queries=s.get("arxiv_queries"),
            aliases=s.get("aliases"),
            note=s.get("note"),
        )
        n += len(c.authors) - before
    for w in c.seeds.get("extra_works") or []:
        c.add_paper(
            title=w["title"],
            authors=w["authors"],
            year=w.get("year"),
            depth=0,
            via="seed",
            arxiv=w.get("arxiv"),
            note=w.get("note"),
        )
    c.save()
    c.log(f"init: {n} new seed authors")
    print(
        f"init: {n} new seed authors, {len(c.authors)} authors, {len(c.papers)} papers"
    )
    return 0


def on_topic(c: Campaign, cats: list[str]) -> bool:
    keep = set(c.seeds.get("keep_categories") or [])
    return not keep or any(x in keep for x in cats)


def cmd_crawl(c: Campaign, args: argparse.Namespace) -> int:
    a = c.authors.get(args.slug)
    if not a:
        print(f"lit: no author {args.slug}", file=sys.stderr)
        return 2
    seen, added, off = set(), 0, 0
    for q in a["queries"]:
        start = 0
        while True:
            total, rows = arxiv_search(f"au:{q}", c.cache, start)
            for r in rows:
                if r["arxiv"] in seen:
                    continue
                seen.add(r["arxiv"])
                if not on_topic(c, r["categories"]):
                    off += 1
                    continue
                before = len(c.papers)
                p = c.add_paper(
                    title=r["title"],
                    authors=r["authors"],
                    year=r["year"],
                    depth=a["depth"],
                    via=f"author:{a['id']}",
                    arxiv=r["arxiv"],
                    version=r["version"],
                    abstract=r["abstract"][:1500],
                    categories=r["categories"],
                    doi=r["doi"],
                    journal_ref=r["journal_ref"],
                )
                if p and r["version"] > (p.get("version") or ""):
                    p["version"] = r["version"]
                added += len(c.papers) - before
                if a["depth"] == 0 and p:  # coauthors of the seeds' works
                    for name in r["authors"]:
                        if author_slug(name) != a["id"]:
                            c.add_author(name, 1, f"coauthor:{a['id']}")
            start += len(rows)
            if not rows or start >= total:
                break
    a["crawled"], a["papers"], a["offtopic"] = today(), len(seen) - off, off
    c.save()
    msg = f"crawl {a['id']}: {len(seen)} arXiv hits, {off} off-topic, {added} new papers"
    c.log(msg)
    print(msg)
    return 0


def cmd_triage_batch(c: Campaign, args: argparse.Namespace) -> int:
    k, n = (int(x) for x in args.shard.split("/")) if args.shard else (0, 1)
    if not 0 <= k < n:
        print("lit: --shard K/N needs 0 <= K < N", file=sys.stderr)
        return 2
    rows = sorted(
        (
            p
            for p in c.papers.values()
            if p["state"] == "new"
            and int(hashlib.sha256(p["id"].encode()).hexdigest(), 16) % n == k
        ),
        key=lambda p: -c.priority(p),
    )[: args.n]
    for p in rows:
        print(
            f"## {p['id']}  (priority {c.priority(p)}, depth {p['depth']}, via {', '.join(p['via'][:3])})"
        )
        print(
            f"{p['title']} — {', '.join(p['authors'][:6])} ({p.get('year')}) {' '.join(p.get('categories', [])[:4])}"
        )
        if p.get("abstract"):
            print(p["abstract"][:700])
        print()
    print(
        f'({len(rows)} shown; decide each with: lit.py triage ID high|medium|low|none "reason")'
    )
    return 0


def cmd_triage(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers.get(args.id)
    if not p or args.rel not in RELEVANCE:
        print("lit: unknown paper or relevance", file=sys.stderr)
        return 2
    p["relevance"], p["relevance_reason"] = args.rel, args.reason
    p["state"] = "skipped" if args.rel == "none" else "triaged"
    c.save()
    c.log(f"triage {p['id']}: {args.rel} ({args.reason})")
    print(f"{p['id']}: {p['state']} ({args.rel})")
    return 0


def text_path(c: Campaign, p: dict[str, Any]) -> Path | None:
    f = p.get("fetched")
    return c.cache / f["text"] if f else None


def fetched_text(c: Campaign, p: dict[str, Any]) -> str:
    """The extracted text of a fetched paper; a paper not yet fetched is the user's error."""
    path = text_path(c, p)
    if path is None or not path.exists():
        raise SystemExit(
            f"lit: {p['id']} has no text yet; run `lit.py start {p['id']}`"
        )
    return path.read_text(encoding="utf-8", errors="replace")


def same_work(p: dict[str, Any], r: dict[str, Any]) -> bool:
    """A journal title that extends the arXiv title (or the other way round), by the same first author:
    'Smooth models of motivic spheres' and '... and the clutching construction'. At least three words in
    common, on a word boundary. When both records list two or more authors, the surnames must agree as sets:
    'Topological modular forms' (Douglas, Francis, Henriques, Hill; the book) is not '... and conformal nets'
    (Douglas, Henriques). A record with a single author (often a bibliography's first author only) is
    compared by that author alone."""
    a, b = sorted(
        (title_key(p.get("title") or ""), title_key(r.get("title") or "")),
        key=len,
    )
    if len(a.split()) < 3 or not (b == a or b.startswith(a + " ")):
        return False
    pa, ra = p.get("authors") or [], r.get("authors") or []
    if not pa or not ra:
        return False

    def sur(name: str) -> str:
        return fold(split_name(name)[1]).lower()

    if sur(pa[0]) != sur(ra[0]):
        return False
    if len(pa) > 1 and len(ra) > 1:
        return {sur(x) for x in pa} == {sur(x) for x in ra}
    return True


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
    pdf = c.cache / "pdf" / f"{stem}.pdf"
    txt = c.cache / "text" / f"{stem}.txt"
    pdf.parent.mkdir(parents=True, exist_ok=True)
    txt.parent.mkdir(parents=True, exist_ok=True)
    if not pdf.exists():
        tmp = pdf.with_suffix(".part")
        tmp.write_bytes(data)
        tmp.replace(pdf)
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


def fetch(c: Campaign, p: dict[str, Any]) -> dict[str, Any]:
    tp = text_path(c, p)
    if tp is not None and tp.exists():
        return p
    if not p.get("arxiv"):
        q = f'ti:"{p["title"][:120]}"'
        if p.get("authors"):
            q += f' AND au:"{split_name(p["authors"][0])[1]}"'
        _, rows = arxiv_search(q, c.cache, 0, 5)
        if not rows and p.get("authors"):
            # arXiv keeps LaTeX in titles ("The $C_2$-equivariant $K(1)$-local sphere"), so the exact
            # phrase misses: ask for the first author and the three longest plain words instead
            words = sorted(
                {w for w in re.findall(r"[A-Za-z]{4,}", fold(p["title"]))},
                key=lambda w: (-len(w), w),
            )[:3]
            if words:
                q = f'au:"{split_name(p["authors"][0])[1]}"' + "".join(
                    f" AND ti:{w}" for w in words
                )
                _, rows = arxiv_search(q, c.cache, 0, 10)
        hit = next(
            (r for r in rows if title_key(r["title"]) == title_key(p["title"])),
            None,
        ) or next((r for r in rows if same_work(p, r)), None)
        if not hit:
            raise LookupError("no arXiv version found")
        old = p["id"]
        c.add_paper(
            title=hit["title"],
            authors=hit["authors"],
            year=p.get("year"),
            depth=p["depth"],
            via=p["via"][0],
            arxiv=hit["arxiv"],
            version=hit["version"],
            abstract=hit["abstract"][:1500],
            categories=hit["categories"],
        )
        ref = p
        p = c.papers[paper_id_for(hit["arxiv"])]
        if old != p["id"] and (c.dir / "findings" / f"{old}.yaml").exists():
            raise LookupError(
                f"renamed {old} -> {p['id']}: rename its findings file"
            )
        if old != p["id"] and old in c.papers:
            c.absorb(ref, p)
        if p["state"] not in ("new", "triaged", "reading", "unavailable"):
            return p  # read already (or skipped): nothing to fetch; cmd_start says so
    if not p.get("version"):
        _, rows = parse_atom(
            http_get(
                ARXIV_API
                + "?"
                + urllib.parse.urlencode({"id_list": p["arxiv"]}),
                c.cache,
            )
        )
        if rows:
            p["version"] = rows[0]["version"]
    stem = p["arxiv"].replace("/", "_") + (p.get("version") or "")
    pdf = c.cache / "pdf" / f"{stem}.pdf"
    txt = c.cache / "text" / f"{stem}.txt"
    pdf.parent.mkdir(exist_ok=True)
    txt.parent.mkdir(exist_ok=True)
    if not pdf.exists():
        data = http_get(
            ARXIV_PDF + p["arxiv"] + (p.get("version") or ""), c.cache
        )
        if not data.startswith(b"%PDF"):
            raise LookupError(
                "arXiv did not return a PDF (source-only or withdrawn paper?)"
            )
        tmp = pdf.with_suffix(".part")
        tmp.write_bytes(data)
        tmp.replace(pdf)
    return _extract(
        c, p, pdf, txt, f"arXiv:{p['arxiv']}{p.get('version') or ''}"
    )


TEMPLATE = """\
# Findings for {id}: {title}
# Fill in per research/literature/README.md ("Reading a paper"); then: uv run python scripts/lit.py check {id}
paper: {id}
source_version: {sv}
read:
  by: ''            # model name of the reading session, e.g. claude-sonnet-5-5
  on: '{today}'
  coverage: full    # full | partial (then say which pages in `note`)
  note: ''
# Quote every string that contains ': ' or starts with a symbol (use '...' or >- blocks).
summary: ''         # 2-4 sentences: what the paper proves that touches homotopy groups of spheres
findings: []
cites: []
"""


def cmd_start(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers.get(args.id)
    if not p:
        print(f"lit: no paper {args.id}", file=sys.stderr)
        return 2
    if p["state"] not in ("triaged", "reading", "new", "unavailable"):
        print(f"lit: {p['id']} is {p['state']}", file=sys.stderr)
        return 2
    why = held_back(c, p) if p["state"] != "reading" else None
    if why and not args.force:
        print(
            f"lit: {p['id']} is held back ({why}); not read here (--force reads it anyway)",
            file=sys.stderr,
        )
        return 2
    if getattr(args, "pdf", None):
        try:
            p = fetch_local(c, p, Path(args.pdf).expanduser())
        except LookupError as ex:
            print(f"lit: {ex}", file=sys.stderr)
            return 2
        c.log(f"local pdf {p['id']}: {p['fetched']['local_path']}")
    try:
        p = fetch(c, p)
    except (LookupError, urllib.error.HTTPError) as ex:
        p["state"], p["unavailable_reason"], p["unavailable_at"] = (
            "unavailable",
            str(ex),
            now(),
        )
        if isinstance(ex, urllib.error.HTTPError):
            p["unavailable_code"] = ex.code
        else:
            p.pop("unavailable_code", None)
        c.save()
        c.log(f"unavailable {p['id']}: {ex}")
        print(f"{p['id']}: unavailable ({ex}); run `lit.py next` again")
        return 0
    for k in ("unavailable_reason", "unavailable_at", "unavailable_code"):
        p.pop(k, None)
    if p["id"] != args.id and p["state"] not in ("new", "triaged", "reading"):
        c.save()
        c.log(f"start {args.id}: is {p['id']}, already {p['state']}")
        print(
            f"{args.id} is {p['id']}, already {p['state']}; run `lit.py next` again"
        )
        return 0
    p["state"], p["claimed"] = (
        "reading",
        {"by": args.by or "agent", "at": now()},
    )
    fpath = c.dir / "findings" / f"{p['id']}.yaml"
    fpath.parent.mkdir(exist_ok=True)
    if not fpath.exists():
        fpath.write_text(
            TEMPLATE.format(
                id=p["id"],
                title=p["title"].replace("\n", " "),
                sv=p["fetched"]["source_version"],
                today=today(),
            ),
            encoding="utf-8",
        )
    c.save()
    c.log(
        f"start {p['id']} ({p['fetched']['source_version']}, {p['fetched']['pages']} pages)"
    )
    print(
        f"PAPER   {p['id']}: {p['title']} — {', '.join(p['authors'])} ({p.get('year')})"
    )
    print(
        f"VERSION {p['fetched']['source_version']}, {p['fetched']['pages']} PDF pages"
    )
    print(
        f"TEXT    {text_path(c, p)}   (pages separated by form feeds; `lit.py page {p['id']} N`)"
    )
    print(f"PDF     {c.cache / p['fetched']['pdf']}")
    print(
        f"WRITE   {fpath.relative_to(ROOT) if fpath.is_relative_to(ROOT) else fpath}"
    )
    print(f"THEN    uv run python scripts/lit.py check {p['id']}")
    print(f"\nStatements (lit.py grep {p['id']}):")
    _grep(c, p, None, limit=args.limit)
    return 0


DEFAULT_GREP = (
    r"^\s*(Theorem|Proposition|Corollary|Conjecture|Lemma|Question|Problem|Main Theorem)\b"
    r"|homotopy (group|shea)|stable stem|π_?\s*[\d{(]|\\pi_|\bstems?\b"
)


def _grep(
    c: Campaign, p: dict[str, Any], pattern: str | None, limit: int = 80
) -> None:
    rx = re.compile(pattern or DEFAULT_GREP, re.I)
    text = fetched_text(c, p)
    shown = 0
    for page, body in enumerate(text.split("\f"), 1):
        for line in body.splitlines():
            if rx.search(line):
                print(f"p{page:>3}: {line.strip()[:160]}")
                shown += 1
                if shown >= limit:
                    print("... (more; narrow with a REGEX or read pages)")
                    return


def cmd_grep(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers[args.id]
    _grep(c, p, args.regex, limit=args.limit)
    return 0


def cmd_page(c: Campaign, args: argparse.Namespace) -> int:
    pages = fetched_text(c, c.papers[args.id]).split("\f")
    for n in range(args.n, min(args.n + args.count, len(pages) + 1)):
        print(f"===== PDF page {n} of {len(pages)} =====")
        print(pages[n - 1])
    return 0


# -- the atlas


def load_atlas() -> Any:
    from atlas.loader import load_rt

    return load_rt(ATLAS_FILE)


def cmd_vocab(c: Campaign, args: argparse.Namespace) -> int:
    doc = load_atlas()
    for a in doc["atlases"]:
        print(f"atlas {a['id']}: bases {', '.join(a.get('bases') or [])}")
    voc = doc.get("vocabularies") or {}
    for k, items in voc.items():
        ids = (
            [str(i.get("id")) for i in items]
            if isinstance(items, list)
            else list(items)
        )
        print(f"{k}: {', '.join(ids)}")
    print(
        "references: "
        + ", ".join(
            f"{r['id']}" + (f" (arXiv {r['arxiv']})" if r.get("arxiv") else "")
            for r in doc["references"]
        )
    )
    return 0


def load_bundle() -> dict[str, Any]:
    """build/atlas-bundle.json, rebuilt when data/atlas.yaml is newer: it has every cell's candidates
    (entries, families, rules, tables, map rules), so a cell covered by a formula shows up too."""
    bundle, atlas = (
        ROOT / "build" / "atlas-bundle.json",
        ROOT / "data" / "atlas.yaml",
    )
    if not bundle.exists() or bundle.stat().st_mtime < atlas.stat().st_mtime:
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts" / "build_browser_data.py"),
                str(atlas),
                str(bundle),
            ],
            check=True,
            capture_output=True,
            timeout=600,
        )
    bundle_doc: dict[str, Any] = json.loads(bundle.read_text(encoding="utf-8"))
    return bundle_doc


def cmd_cell(c: Campaign, args: argparse.Namespace) -> int:
    want = {}
    for kv in args.keys:
        k, _, v = kv.partition("=")
        want[k] = int(v) if re.fullmatch(r"-?\d+", v) else v
    b = load_bundle()
    atlas = next((a for a in b["atlases"] if a["id"] == args.atlas), None)
    if atlas is None:
        print(
            f"lit: no atlas {args.atlas}; one of {', '.join(a['id'] for a in b['atlases'])}",
            file=sys.stderr,
        )
        return 2
    hits = 0
    for pg in atlas["pages"]:
        for cell in pg["cells"]:
            both = {
                **(cell.get("target") or {}),
                **(cell.get("source") or {}),
                **(cell.get("coords") or {}),
            }
            if not all(both.get(k) == v for k, v in want.items()):
                continue
            hits += 1
            print(
                f"cell {cell.get('target') or ''} {cell['source']}: {len(cell['cands'])} known value(s)"
            )
            for d in cell["cands"]:
                print(
                    f"  {d['plain']!s:<28} {d['origin']}:{d['origin_id']} bases={','.join(d['bases'])} level={d['level']} "
                    f"status={d['status']} verification={d['verification']}"
                )
            if not cell["cands"]:
                print("  nothing known (an open cell)")
    if not hits:
        print(
            "outside the atlas's displayed range; entries there are still possible. data/atlas.yaml has:"
        )
        doc = load_atlas()
        for e in doc["entries"]:
            if e["atlas"] == args.atlas and all(
                {**dict(e.get("target") or {}), **dict(e["source"])}.get(k) == v
                for k, v in want.items()
            ):
                print(
                    f"  entry {e['id']}: base={e['base']['id']} value={e['value'].get('plain')} status={e['status']}"
                )
    return 0


# -- check

FINDING_KINDS = (
    "value",
    "vanishing",
    "range",
    "conjecture",
    "map",
    "method",
    "other",
)
# conflicts_settled: the paper disagrees with the atlas (or with another source), and the literature has settled
# which is right; `compare.settled_by` names that source. It goes to a verifier, not to Konrad (2026-12-06).
COMPARE = (
    "new",
    "agrees",
    "refines",
    "conflicts",
    "conflicts_settled",
    "unclear",
)
SETTLED_ACTIONS = ("note", "propose_later", "needs_konrad")
ACTIONS = ("propose", "propose_later", "note", "needs_konrad")


def pub_year(p: dict[str, Any]) -> Any:
    """The year of the journal version if arXiv names one (as the atlas's references do), else the arXiv year."""
    m = re.search(r"\((19|20)(\d\d)\)", p.get("journal_ref") or "")
    return int(m.group(1) + m.group(2)) if m else p.get("year")


def ref_id_for(p: dict[str, Any]) -> str:
    surs = [
        re.sub(
            r"[^A-Za-z]", "", fold(split_name(a)[1]).title().replace(" ", "")
        )
        for a in p["authors"][:3]
    ]
    return (
        "".join(surs)
        + ("EtAl" if len(p["authors"]) > 3 else "")
        + str(pub_year(p) or "")
    )


def reference_item(
    p: dict[str, Any], doc: Any
) -> tuple[str, dict[str, Any] | None]:
    for r in doc["references"]:
        if p.get("arxiv") and str(r.get("arxiv") or "") == p["arxiv"]:
            return r["id"], None
    rid = ref_id_for(p)
    ids = {r["id"] for r in doc["references"]}
    base, i = rid, 1
    while rid in ids:
        i += 1
        rid = f"{base}{chr(96 + i)}"
    item = {
        "id": rid,
        "type": "article" if p.get("journal_ref") else "preprint",
        "authors": p["authors"],
        "title": p["title"],
        "year": pub_year(p),
    }
    if p.get("journal_ref"):
        item["venue"] = p["journal_ref"]
    if p.get("arxiv"):
        item["arxiv"] = p["arxiv"]
    if p.get("doi"):
        item["doi"] = p["doi"]
    item["note"] = (
        f"Read as {p['fetched']['source_version']} (literature campaign)."
    )
    return rid, item


def check_findings(
    c: Campaign, p: dict[str, Any], doc: dict[str, Any]
) -> tuple[list[str], list[dict[str, Any]], dict[str, Any] | None]:
    """Errors, the findings, and the contribution (or None)."""
    errs: list[str] = []
    fpath = c.dir / "findings" / f"{p['id']}.yaml"
    try:
        f = Campaign._yaml(fpath)
    except Exception as ex:  # noqa: BLE001 - a YAML error is the agent's to fix
        return [f"{fpath.name}: not valid YAML: {ex}"], [], None
    if not isinstance(f, dict):
        return [f"{fpath.name}: missing or not a mapping"], [], None
    if f.get("paper") != p["id"]:
        errs.append(f"paper: must be {p['id']}")
    if not (f.get("read") or {}).get("by"):
        errs.append("read.by: say which model read the paper")
    if not str(f.get("summary") or "").strip():
        errs.append("summary: empty")
    text = fetched_text(c, p)
    finds = f.get("findings") or []
    entries, seen = [], set()
    for i, x in enumerate(finds):
        w = f"findings[{i}]"
        if not isinstance(x, dict):
            errs.append(f"{w}: not a mapping")
            continue
        if x.get("id") in seen or not x.get("id"):
            errs.append(f"{w}.id: missing or repeated")
        seen.add(x.get("id"))
        if x.get("kind") not in FINDING_KINDS:
            errs.append(f"{w}.kind: one of {FINDING_KINDS}")
        for k in ("locator", "claim", "quote"):
            if not str(x.get(k) or "").strip():
                errs.append(f"{w}.{k}: empty")
        page = (
            anchor_quote(text, str(x.get("quote") or ""))
            if x.get("quote")
            else None
        )
        if x.get("quote") and page is None:
            errs.append(
                f"{w}.quote: not found in the extracted text; copy it verbatim from the text file "
                f"(garbled symbols included), use '...' to skip formulas"
            )
        x["pdf_page"] = page
        cmp = (x.get("compare") or {}).get("result")
        if cmp not in COMPARE:
            errs.append(
                f"{w}.compare.result: one of {COMPARE} (look first: lit.py cell ATLAS k=v ...)"
            )
        act = x.get("action")
        if act not in ACTIONS:
            errs.append(f"{w}.action: one of {ACTIONS}")
        if cmp == "conflicts" and act != "needs_konrad":
            errs.append(
                f"{w}.action: a conflict with the atlas is needs_konrad"
                " (or conflicts_settled, with the source that settles it)"
            )
        if cmp == "conflicts_settled":
            sb = (x.get("compare") or {}).get("settled_by")
            if (
                not isinstance(sb, dict)
                or not str(sb.get("locator") or "").strip()
                or not (
                    str(sb.get("ref") or "").strip()
                    or str(sb.get("work") or "").strip()
                )
            ):
                errs.append(
                    f"{w}.compare.settled_by: {{ref: atlas reference id, or work: 'Authors Year, Title', "
                    f"locator: where it is settled}}"
                )
            elif sb.get("ref") and str(sb["ref"]) not in {
                r["id"] for r in doc.get("references") or []
            }:
                errs.append(
                    f"{w}.compare.settled_by.ref: {sb['ref']!r} is not an atlas reference; use work: instead"
                )
            if act not in SETTLED_ACTIONS:
                errs.append(
                    f"{w}.action: a settled conflict is one of {SETTLED_ACTIONS}"
                    " (propose_later when the atlas or an erratum should record it)"
                )
        if act == "propose":
            e = x.get("entry")
            if not isinstance(e, dict):
                errs.append(
                    f"{w}.entry: an atlas entry is needed for action propose"
                )
                continue
            entries.append((w, x, e))
    for i, ct in enumerate(f.get("cites") or []):
        if (
            not isinstance(ct, dict)
            or not ct.get("title")
            or not ct.get("authors")
            or not isinstance(ct["authors"], list)
        ):
            errs.append(f"cites[{i}]: needs title and a list of authors")
    contribution = None
    if entries:
        rid, ref = reference_item(p, doc)
        changes = (
            [{"action": "add", "collection": "references", "item": ref}]
            if ref
            else []
        )
        for w, x, e in entries:
            e = json.loads(json.dumps(e))
            for ct in e.get("citations") or []:
                if ct.get("ref") in ("THIS", None):
                    ct["ref"] = rid
            if not e.get("citations"):
                e["citations"] = [{"ref": rid, "locator": x["locator"]}]
            v = e.get("verification") or {}
            if v.get("level") not in (None, "unverified"):
                errs.append(
                    f"{w}.entry.verification: the campaign proposes unverified entries only"
                )
            e["verification"] = {
                "level": "unverified",
                "by": "literature-campaign",
                "date": today(),
                "note": f"Quote anchored on PDF p. {x['pdf_page']} of {p['fetched']['source_version']} "
                f"({x['locator']}); statement not yet read by a verifier.",
            }
            e.setdefault("added", today())
            e.setdefault("lean", {"status": "none"})
            e.setdefault("techniques", [])
            changes.append(
                {"action": "add", "collection": "entries", "item": e}
            )
        contribution = {"changes": changes}
    return errs, finds, contribution


def body_hash(body: str) -> str:
    return hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]


def proposal_hand_edited(path: Path) -> bool:
    """Whether a proposal file differs from what `check` wrote: its body no longer matches the recorded hash, or
    it has none (written before the hash existed, so possibly edited)."""
    text = path.read_text(encoding="utf-8")
    m = re.search(r"^# generated-sha256: ([0-9a-f]+)\n", text, re.M)
    if not m:
        return True
    return body_hash(text[m.end() :]) != m.group(1)


def cmd_check(c: Campaign, args: argparse.Namespace) -> int:
    from atlas.contrib import ContributionError, apply
    from ruamel.yaml import YAML

    p = c.papers.get(args.id)
    if not p or not p.get("fetched"):
        print(
            f"lit: {args.id} is not started (lit.py start {args.id})",
            file=sys.stderr,
        )
        return 2
    doc = load_atlas()
    errs, finds, contribution = check_findings(c, p, doc)
    prop_path = c.dir / "proposals" / f"{p['id']}.yaml"
    if contribution and not errs:
        y = YAML()
        y.width = 4096
        buf = io.StringIO()
        y.dump(contribution, buf)
        try:
            res = apply(
                ATLAS_FILE.read_text(encoding="utf-8"),
                buf.getvalue(),
                ROOT / "schema" / "atlas.schema.json",
            )
            for fnd in res.errors:
                errs.append(
                    f"proposal: {fnd['code']} {fnd['path']}: {fnd['message']}"
                )
        except ContributionError as ex:
            errs.append(f"proposal: {ex}")
    if errs:
        p["check_errors"] = errs[:30]
        c.save()
        print(
            f"check {p['id']}: {len(errs)} problem(s); fix the findings file and run check again"
        )
        for e in errs:
            print(f"  - {e}")
        return 1
    kept = None
    if contribution:
        prop_path.parent.mkdir(exist_ok=True)
        y = YAML()
        y.width = 4096
        buf = io.StringIO()
        y.dump(contribution, buf)
        body = buf.getvalue()
        target = prop_path
        if prop_path.exists() and proposal_hand_edited(prop_path):
            # a verifier edited it: never overwrite, write the new draft beside it
            target = prop_path.with_suffix(".new.yaml")
            kept = prop_path.name
        rel = (
            target.relative_to(ROOT) if target.is_relative_to(ROOT) else target
        )
        with target.open("w", encoding="utf-8") as fh:
            fh.write(
                f"# Proposal from the literature campaign, {p['fetched']['source_version']}. Not applied.\n"
                f"# Verify each entry (README: Verifying), then: uv run python scripts/apply_contribution.py {rel}\n"
                f"# generated-sha256: {body_hash(body)}\n"
            )
            fh.write(body)
    # cited works and, from the seeds' and coauthors' works, their authors
    f = Campaign._yaml(c.dir / "findings" / f"{p['id']}.yaml")
    new_p = new_a = 0
    for ct in f.get("cites") or []:
        before = (len(c.papers), len(c.authors))
        q = c.add_paper(
            title=str(ct["title"]),
            authors=[str(a) for a in ct["authors"]],
            year=ct.get("year"),
            depth=p["depth"] + 1,
            via=f"cited-by:{p['id']}",
            arxiv=str(ct["arxiv"]) if ct.get("arxiv") else None,
            cite_note=ct.get("why"),
        )
        if q is not None and p["depth"] <= 1:
            for name in ct["authors"]:
                c.add_author(str(name), 2, f"cited-in:{p['id']}")
        new_p += len(c.papers) - before[0]
        new_a += len(c.authors) - before[1]
    p.pop("check_errors", None)
    p.pop("claimed", None)
    flagged = [x["id"] for x in finds if x.get("action") == "needs_konrad"]
    p["state"] = "needs_konrad" if flagged else "checked"
    p["findings"] = {
        "total": len(finds),
        "proposed": sum(1 for x in finds if x.get("action") == "propose"),
        "to_draft": [
            x["id"] for x in finds if x.get("action") == "propose_later"
        ],
        "needs_konrad": flagged,
        "settled_conflicts": [
            x["id"]
            for x in finds
            if (x.get("compare") or {}).get("result") == "conflicts_settled"
        ],
        "proposal": prop_path.name if contribution else None,
    }
    p["checked"] = today()
    c.save()
    msg = (
        f"check {p['id']}: {p['state']}, {len(finds)} findings ({p['findings']['proposed']} proposed, "
        f"{len(p['findings']['to_draft'])} to draft"
        f"{', needs Konrad: ' + ', '.join(flagged) if flagged else ''}), {new_p} new cited works, {new_a} new authors"
    )
    if kept:
        msg += f"; {kept} was edited by hand and is kept, the new draft is {prop_path.with_suffix('.new.yaml').name}"
    c.log(msg)
    print(msg)
    return 0


def cmd_release(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers[args.id]
    p.pop("claimed", None)
    if p["state"] == "reading":
        p["state"] = "triaged"
    c.save()
    c.log(f"release {p['id']}")
    return 0


def cmd_reopen(c: Campaign, args: argparse.Namespace) -> int:
    """A checked paper back to triaged, findings file kept: for a second reading under changed rules."""
    p = c.papers[args.id]
    p["state"] = "triaged"
    p.pop("claimed", None)
    c.save()
    c.log(f"reopen {p['id']}: {args.why}")
    return 0


MERGE_OUTCOMES = ("entered", "noted", "dropped")


def cmd_merged(c: Campaign, args: argparse.Namespace) -> int:
    """A verifier is done with a paper's findings: entered into the atlas, kept as a note only, or dropped."""
    p = c.papers.get(args.id)
    if not p or args.outcome not in MERGE_OUTCOMES:
        print(
            f"lit: unknown paper, or outcome not one of {', '.join(MERGE_OUTCOMES)}",
            file=sys.stderr,
        )
        return 2
    p["merged"] = {"outcome": args.outcome, "why": args.why, "date": today()}
    c.save()
    c.log(f"merged {p['id']}: {args.outcome} ({args.why})")
    print(f"{p['id']}: merged ({args.outcome})")
    return 0


def cmd_note(c: Campaign, args: argparse.Namespace) -> int:
    c.log("note: " + " ".join(args.text))
    return 0


def cmd_library(c: Campaign, args: argparse.Namespace) -> int:
    rows = sorted(
        (
            p
            for p in c.papers.values()
            if p["state"] == "unavailable"
            or (not p.get("arxiv") and p["state"] == "triaged")
        ),
        key=lambda p: -c.priority(p),
    )
    for p in rows[: args.n]:
        print(
            f"{c.priority(p):>4}  {p['id']}: {', '.join(p['authors'][:4])}, {p['title']} ({p.get('year')})"
            f"{'  [' + p['unavailable_reason'] + ']' if p.get('unavailable_reason') else ''}"
        )
    print(
        f"({len(rows)} works without an arXiv text; read one from a local copy with"
        " `lit.py start ID --pdf PATH`)"
    )
    return 0


# -- leads (research/literature/leads/leads.yaml): the includer lanes' own record of papers

# A lead whose includer_status starts with one of these words is handled outside this campaign, so its
# paper is not offered for reading; the first word wins when several leads name one paper. `open` leads
# (and any other word) hold nothing back.
LEAD_BLOCKING = ("used", "queued", "taken", "rejected", "deferred")
ARXIV_KEY = re.compile(
    r"(?:^|[\s{,])arxiv:\s*['\"]?([A-Za-z.\-]+/\d{7}|\d{4}\.\d{4,5})",
    re.MULTILINE,
)


def norm_arxiv(a: Any) -> str:
    """'arXiv:1407.8418v3' -> '1407.8418'; '' for no id."""
    s = str(a or "").strip()
    s = re.sub(r"^arxiv:\s*", "", s, flags=re.IGNORECASE)
    return re.sub(r"v\d+$", "", s)


def lead_kind(status: Any) -> tuple[str, str]:
    """('rejected', 'reason') from 'rejected: reason'; ('taken', 'taken-by-A') from 'taken-by-A';
    ('used', '') from 'used'."""
    s = " ".join(str(status or "").split())
    m = re.match(r"[a-z]+", s)
    kind = m.group(0) if m else ""
    head, colon, reason = s.partition(":")
    if colon:
        return kind, reason.strip() if head == kind else s
    return kind, "" if s == kind else s


def lead_text(lead: dict[str, str]) -> str:
    """'L001 rejected: reason', or 'L017 used'."""
    return f"{lead['id']} {lead['status']}" + (
        f": {lead['reason']}" if lead["reason"] else ""
    )


def _year(y: Any) -> int | None:
    m = re.match(r"\d{4}", str(y or ""))
    return int(m.group(0)) if m else None


def leads_path(c: Campaign) -> Path:
    return c.dir / "leads" / "leads.yaml"


def known_arxiv(c: Campaign) -> dict[str, str]:
    """arXiv ids that are in the atlas or on their way there, with where: the references of the atlas,
    of the queue's atlas snapshot and of every queue package's contribution.yaml."""
    if c._known is None:
        q = c.dir / "queue"
        files = [
            (c.atlas_file, "data/atlas.yaml"),
            (q / "atlas-snapshot.yaml", "queue/atlas-snapshot.yaml"),
        ]
        files += [
            (f, f"queue package {f.parent.name}")
            for f in sorted(q.glob("*/contribution.yaml"))
        ]
        known: dict[str, str] = {}
        for f, label in files:
            if f.exists():
                for a in ARXIV_KEY.findall(f.read_text(encoding="utf-8")):
                    known.setdefault(norm_arxiv(a), label)
        c._known = known
    return c._known


def held_back(c: Campaign, p: dict[str, Any]) -> str | None:
    """Why this paper is not to be read here (its lead is handled, or its arXiv id is already in the
    atlas or a queue package), or None."""
    lead = p.get("lead")
    if lead:
        return f"lead {lead_text(lead)}"[:160]
    a = norm_arxiv(p.get("arxiv"))
    where = known_arxiv(c).get(a) if a else None
    return f"arXiv {a} already in {where}" if where else None


def match_leads(
    c: Campaign, leads: list[Any]
) -> tuple[dict[str, tuple[str, str]], dict[str, str]]:
    """({lead id: (paper id, 'arxiv' | 'title')}, {lead id: why it is ambiguous}). A lead matches a paper
    by its arXiv id; failing that, by the same normalized title and the same year, and only if exactly one
    paper qualifies and no arXiv id contradicts it."""
    by_arxiv: dict[str, list[str]] = {}
    by_title: dict[str, list[str]] = {}
    for pid, p in c.papers.items():
        a = norm_arxiv(p.get("arxiv"))
        if a:
            by_arxiv.setdefault(a, []).append(pid)
        if p.get("title"):
            by_title.setdefault(title_key(p["title"]), []).append(pid)
    out: dict[str, tuple[str, str]] = {}
    amb: dict[str, str] = {}
    for lead in leads:
        lid = str(lead.get("id"))
        a = norm_arxiv(lead.get("arxiv"))
        hits = by_arxiv.get(a, []) if a else []
        if len(hits) == 1:
            out[lid] = (hits[0], "arxiv")
            continue
        if hits:
            amb[lid] = f"arXiv {a} is on {', '.join(sorted(hits))}"
            continue
        tk = title_key(str(lead.get("title") or ""))
        ly = _year(lead.get("year"))
        lsur = [
            fold(split_name(str(x))[1]).lower()
            for x in (lead.get("authors") or [])[:1]
        ]
        same, near, why = [], [], []
        for pid in by_title.get(tk, []) if tk else []:
            p = c.papers[pid]
            if str(p.get("relevance_reason") or "").startswith("duplicate of "):
                continue  # closed as a duplicate: its twin is the candidate
            pa, py = norm_arxiv(p.get("arxiv")), _year(p.get("year"))
            psur = [
                fold(split_name(x)[1]).lower()
                for x in (p.get("authors") or [])[:1]
            ]
            if a and pa and pa != a:
                why.append(f"{pid} has arXiv {pa}, the lead {a}")
            elif ly is not None and py is not None and ly == py:
                same.append(pid)
            elif (
                ly is not None
                and py is not None
                and abs(ly - py) <= 5
                and lsur
                and lsur == psur
            ):
                near.append(
                    pid
                )  # arXiv year against journal year, same first author
            else:
                why.append(f"{pid} is from {py}, the lead from {ly}")
        if len(same) == 1:
            out[lid] = (same[0], "title")
        elif not same and len(near) == 1 and not why:
            out[lid] = (near[0], "title")
        elif same or near or why:
            amb[lid] = f"title {str(lead.get('title'))[:60]!r} matches " + (
                ", ".join(sorted(same or near))
                if same or near
                else "; ".join(why)
            )
    return out, amb


def leads_yaml() -> Any:
    """Round-trip YAML as claim.py writes leads.yaml (width 120, an empty value for null), so loading and
    dumping keeps the file. Its own representer class: atlas.loader makes the shared one write `null`."""
    from ruamel.yaml import YAML
    from ruamel.yaml.representer import RoundTripRepresenter

    class LeadsRepresenter(RoundTripRepresenter):
        pass

    LeadsRepresenter.add_representer(
        type(None), RoundTripRepresenter.represent_none
    )
    y = YAML()
    y.Representer = LeadsRepresenter
    y.width = 120
    return y


@contextlib.contextmanager
def leads_locked(path: Path) -> Iterator[None]:
    """The lock that research/literature/queue/claim.py takes for leads.yaml."""
    with open(path.with_suffix(".lock"), "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        yield


def cmd_sync_leads(c: Campaign, args: argparse.Namespace) -> int:
    """Match leads to papers. A paper whose lead is used, queued, taken, rejected or deferred gets
    `lead: {id, status, reason}` and is not offered for reading (a lead back to open lifts it); each lead
    gets its paper's state in `campaign_state` (`none` for no paper here; ambiguous leads are left alone).
    Dry run unless --write; a second run changes nothing."""
    path = leads_path(c)
    if not path.exists():
        print(f"lit: no {path}", file=sys.stderr)
        return 2
    y = leads_yaml()
    with leads_locked(path):
        leads = y.load(path.read_text(encoding="utf-8")) or []
        matched, amb = match_leads(c, leads)
        rank = {k: i for i, k in enumerate(LEAD_BLOCKING)}
        want: dict[str, dict[str, str]] = {}
        shared: dict[str, list[str]] = {}
        for lead in leads:
            lid = str(lead.get("id"))
            if lid not in matched:
                continue
            pid = matched[lid][0]
            shared.setdefault(pid, []).append(lid)
            kind, reason = lead_kind(lead.get("includer_status"))
            if kind in rank and (
                pid not in want or rank[kind] < rank[want[pid]["status"]]
            ):
                want[pid] = {"id": lid, "status": kind, "reason": reason}
        mark = [
            pid
            for pid in sorted(want)
            if c.papers[pid].get("lead") != want[pid]
        ]
        unmark = [
            pid
            for pid, p in sorted(c.papers.items())
            if p.get("lead") and pid not in want
        ]
        states = []
        for lead in leads:
            lid = str(lead.get("id"))
            if lid in amb:
                continue
            new = (
                c.papers[matched[lid][0]]["state"] if lid in matched else "none"
            )
            if str(lead.get("campaign_state")) != new:
                states.append((lead, lead.get("campaign_state"), new))
        n_arxiv = sum(1 for _, how in matched.values() if how == "arxiv")
        print(
            f"sync-leads{'' if args.write else ' (dry run; --write applies it)'}: {len(leads)} leads, "
            f"{len(matched)} matched ({n_arxiv} by arXiv id, {len(matched) - n_arxiv} by title and year), "
            f"{len(amb)} ambiguous, {len(leads) - len(matched) - len(amb)} without a paper here"
        )
        print(
            f"papers held back by a lead: {len(want)} ({len(mark)} to mark, {len(unmark)} to unmark)"
        )
        for pid in mark:
            p, w = c.papers[pid], want[pid]
            print(
                f"  mark   {pid} ({p['state']}, {p.get('relevance', '-')}): {lead_text(w)[:110]}"
            )
        for pid in unmark:
            print(
                f"  unmark {pid}: lead {c.papers[pid]['lead']['id']} no longer holds it"
            )
        for pid, lids in sorted(shared.items()):
            if len(lids) > 1:
                print(f"  note   {pid} is the paper of {', '.join(lids)}")
        print(f"leads whose campaign_state changes: {len(states)}")
        for lead, old, new in states:
            print(f"  {lead.get('id')}: {old} -> {new}")
        if amb:
            print("ambiguous (left alone; decide by hand):")
            for lid, why in amb.items():
                print(f"  {lid}: {why}")
        if not args.write or not (mark or unmark or states):
            return 0
        for pid in mark:
            c.papers[pid]["lead"] = want[pid]
        for pid in unmark:
            del c.papers[pid]["lead"]
        c.save()
        if states:
            for lead, _, new in states:
                lead["campaign_state"] = new
            tmp = path.with_suffix(".yaml.tmp")
            with open(tmp, "w", encoding="utf-8") as fh:
                y.dump(leads, fh)
            tmp.replace(path)
    c.log(
        f"sync-leads: {len(mark)} papers marked, {len(unmark)} unmarked, "
        f"{len(states)} leads' campaign_state set, {len(amb)} ambiguous"
    )
    return 0


# -- backup of the local campaign data

BACKUP_KEEP = 20
BACKUP_MIN_FREE = 2**30
BACKUP_NAME = re.compile(
    r"literature-\d{4}-\d\d-\d\d-\d+(-\d+)?\.tar\.(zst|gz)"
)
BACKUP_SKIP = re.compile(r"(^|/)(\.lock|[^/]*\.lock|[^/]*\.tmp)$")


def _tar(src: Path, out: Path) -> str:
    """src (with its name as the top directory) into out; zstd through GNU tar where there is one, else
    gzip through tarfile. Lock and temporary files stay out. Returns the compression used."""
    if shutil.which("tar") and shutil.which("zstd"):
        subprocess.run(
            [
                "tar",
                "--zstd",
                "-cf",
                str(out),
                "--exclude=.lock",
                "--exclude=*.lock",
                "--exclude=*.tmp",
                "-C",
                str(src.parent),
                src.name,
            ],
            check=True,
            timeout=1800,
        )
        return "zstd"
    import tarfile

    with tarfile.open(out, "w:gz") as tf:
        tf.add(
            src,
            arcname=src.name,
            filter=lambda ti: None if BACKUP_SKIP.search(ti.name) else ti,
        )
    return "gzip"


def cmd_backup(c: Campaign, args: argparse.Namespace) -> int:
    """A dated snapshot of the campaign directory (gitignored, so nowhere else) into DEST, keeping the
    newest --keep snapshots there."""
    raw = args.dest or os.environ.get("LIT_BACKUP_DIR")
    if not raw:
        print("lit: backup needs DEST (or LIT_BACKUP_DIR)", file=sys.stderr)
        return 2
    if args.keep < 1:
        print("lit: --keep must be at least 1", file=sys.stderr)
        return 2
    dest = Path(raw).expanduser().resolve()
    src = c.dir.resolve()
    if dest.is_relative_to(src):
        print(f"lit: {dest} is inside {src}", file=sys.stderr)
        return 2
    if not dest.is_dir():
        if not dest.parent.is_dir():
            print(
                f"lit: neither {dest} nor its parent exists (is the disk mounted?)",
                file=sys.stderr,
            )
            return 2
        dest.mkdir()
    free = shutil.disk_usage(dest).free
    if free < args.min_free:
        print(
            f"lit: {dest} has {free / 2**30:.2f} GB free, less than {args.min_free / 2**30:.2f} GB; no backup",
            file=sys.stderr,
        )
        return 1
    stamp = dt.datetime.now().strftime("%Y-%m-%d-%H%M%S")
    leads = leads_path(c)
    with (
        leads_locked(leads)
        if leads.parent.is_dir()
        else contextlib.nullcontext()
    ):
        partial = dest / f".literature-{stamp}.partial"
        try:
            how = _tar(src, partial)
        except BaseException:
            partial.unlink(missing_ok=True)
            raise
    ext = "zst" if how == "zstd" else "gz"
    out, n = dest / f"literature-{stamp}.tar.{ext}", 1
    while out.exists():  # two backups within one second
        n += 1
        out = dest / f"literature-{stamp}-{n}.tar.{ext}"
    partial.replace(out)
    snaps = sorted(
        (f for f in dest.iterdir() if BACKUP_NAME.fullmatch(f.name)),
        key=lambda f: (f.stat().st_mtime, f.name),
    )
    old = snaps[: max(0, len(snaps) - args.keep)]
    for f in old:
        f.unlink()
    msg = (
        f"backup {out} ({out.stat().st_size / 2**20:.1f} MB, {how}); "
        f"{len(snaps) - len(old)} snapshots kept, {len(old)} removed"
    )
    c.log(msg)
    print(msg)
    return 0


# -- next and status


def jobs(c: Campaign) -> list[tuple[int, str, str]]:
    out = []
    stale = dt.datetime.now(dt.UTC) - dt.timedelta(hours=CLAIM_HOURS)
    for p in c.papers.values():
        if p["state"] == "reading":
            at = dt.datetime.fromisoformat(
                p.get("claimed", {}).get("at", "1970-01-01T00:00:00+00:00")
            )
            if p.get("check_errors"):
                out.append(
                    (
                        10_000,
                        "fix",
                        f"`lit.py check {p['id']}` failed last time. Fix "
                        f"research/literature/findings/{p['id']}.yaml (errors: lit.py check {p['id']}), then check again.",
                    )
                )
            elif at < stale:
                out.append(
                    (
                        9_000,
                        "resume",
                        f"{p['id']} was claimed at {at:%Y-%m-%d %H:%M} and never checked. "
                        f"Run `lit.py start {p['id']}` (keeps the findings file) and finish it.",
                    )
                )
    recheck = dt.datetime.now(dt.UTC) - dt.timedelta(hours=RECHECK_HOURS)
    for p in c.papers.values():
        if (
            p["state"] == "unavailable"
            and p.get("unavailable_code")
            and p["unavailable_code"] not in GONE
        ):
            at = dt.datetime.fromisoformat(
                p.get("unavailable_at", "1970-01-01T00:00:00+00:00")
            )
            if at < recheck and not held_back(c, p):
                out.append(
                    (
                        c.priority(p),
                        "recheck",
                        f"{p['id']} was unavailable ({p['unavailable_reason']}, "
                        f"{at:%Y-%m-%d %H:%M}). Run `lit.py start {p['id']}` again.",
                    )
                )
    for a in c.authors.values():
        if not a["crawled"]:
            out.append(
                (
                    200 - 60 * a["depth"] - min(len(a["via"]), 10),
                    "crawl",
                    f"Run `uv run python scripts/lit.py crawl {a['id']}` ({a['name']}, depth {a['depth']}).",
                )
            )
    new = [p for p in c.papers.values() if p["state"] == "new"]
    if new:
        best = max(c.priority(p) for p in new)
        out.append(
            (
                best,
                "triage",
                f"Run `lit.py triage-batch {c.cfg('triage_batch', 20)}` and decide each paper "
                f'with `lit.py triage ID REL "reason"` (README: Triage). {len(new)} papers wait.',
            )
        )
    readable = [
        p
        for p in c.papers.values()
        if p["state"] == "triaged" and not held_back(c, p)
    ]
    if readable:
        p = max(readable, key=c.priority)
        out.append(
            (
                c.priority(p),
                "read",
                f"Run `lit.py start {p['id']}` and read it (README: Reading a paper): "
                f"{p['title']} ({p.get('year')}), relevance {p.get('relevance')}.",
            )
        )
    return sorted(out, key=lambda j: -j[0])


def held_back_papers(c: Campaign) -> list[tuple[int, dict[str, Any], str]]:
    """Papers that would be read (triaged, or unavailable and due for a recheck) but are held back, best
    first, with why."""
    out = []
    for p in c.papers.values():
        if p["state"] in ("triaged", "unavailable"):
            why = held_back(c, p)
            if why:
                out.append((c.priority(p), p, why))
    return sorted(out, key=lambda t: -t[0])


def cmd_next(c: Campaign, args: argparse.Namespace) -> int:
    js = jobs(c)
    best = js[0][0] if js else None
    for score, p, why in held_back_papers(c)[:3]:
        if p["state"] == "triaged" and (best is None or score > best):
            print(f"HELD {p['id']} (score {score}), not offered: {why}")
    if not js:
        print(
            "DONE: nothing left to crawl, triage or read. Tell Konrad (lit.py status)."
        )
        return 0
    score, kind, text = js[0]
    print(f"JOB {kind} (score {score}): {text}")
    return 0


def cmd_status(c: Campaign, args: argparse.Namespace) -> int:
    from collections import Counter

    st = Counter(p["state"] for p in c.papers.values())
    rel = Counter(p.get("relevance", "-") for p in c.papers.values())
    dep = Counter(p["depth"] for p in c.papers.values())
    print(
        f"papers {len(c.papers)}: "
        + ", ".join(f"{k} {st[k]}" for k in STATES if st[k])
    )
    print("relevance: " + ", ".join(f"{k} {v}" for k, v in sorted(rel.items())))
    print("depth: " + ", ".join(f"{k}: {v}" for k, v in sorted(dep.items())))
    ac = Counter((a["depth"], bool(a["crawled"])) for a in c.authors.values())
    print(
        "authors: "
        + ", ".join(
            f"depth {d}: {ac[(d, True)]}/{ac[(d, True)] + ac[(d, False)]} crawled"
            for d in sorted({d for d, _ in ac})
        )
    )
    props = [
        p
        for p in c.papers.values()
        if (
            (p.get("findings") or {}).get("proposal")
            or (p.get("findings") or {}).get("to_draft")
            or (p.get("findings") or {}).get("settled_conflicts")
        )
        and not p.get("merged")
    ]
    print(
        f"papers waiting for a verifier (proposals, findings to draft, settled conflicts): {len(props)}"
        + (" (" + ", ".join(p["id"] for p in props[:8]) + ")" if props else "")
    )
    nk = [p["id"] for p in c.papers.values() if p["state"] == "needs_konrad"]
    print(
        f"needs Konrad: {len(nk)}"
        + (" (" + ", ".join(nk[:8]) + ")" if nk else "")
    )
    held = held_back_papers(c)
    hc = Counter(
        p["lead"]["status"] if p.get("lead") else "in atlas or queue"
        for _, p, _ in held
    )
    print(
        f"held back from reading (handled via leads, or already in the atlas or a queue package; "
        f"lit.py sync-leads): {len(held)} of the triaged and unavailable"
        + (
            " (" + ", ".join(f"{k} {v}" for k, v in sorted(hc.items())) + ")"
            if held
            else ""
        )
    )
    print("next jobs:")
    for score, kind, text in jobs(c)[:5]:
        print(f"  {score:>5} {kind}: {text[:150]}")
    return 0


@contextlib.contextmanager
def locked(lit: Path) -> Iterator[None]:
    lit.mkdir(parents=True, exist_ok=True)
    with open(lit / ".lock", "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        yield


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("status")
    sub.add_parser("next")
    sub.add_parser("init")
    sub.add_parser("vocab")
    s = sub.add_parser("crawl")
    s.add_argument("slug")
    s = sub.add_parser("triage-batch")
    s.add_argument("n", nargs="?", type=int, default=20)
    s.add_argument(
        "--shard",
        help="K/N: only the papers whose id hashes to K mod N (parallel triage)",
    )
    s = sub.add_parser("triage")
    s.add_argument("id")
    s.add_argument("rel")
    s.add_argument("reason")
    s = sub.add_parser("start")
    s.add_argument("id")
    s.add_argument("--by")
    s.add_argument("--limit", type=int, default=60)
    s.add_argument("--force", action="store_true")
    s.add_argument(
        "--pdf",
        help="read this local PDF instead of the arXiv version (works without one)",
    )
    s = sub.add_parser("sync-leads")
    s.add_argument("--write", action="store_true")
    s = sub.add_parser("backup")
    s.add_argument("dest", nargs="?")
    s.add_argument("--keep", type=int, default=BACKUP_KEEP)
    s.add_argument("--min-free", type=int, default=BACKUP_MIN_FREE)
    s = sub.add_parser("grep")
    s.add_argument("id")
    s.add_argument("regex", nargs="?")
    s.add_argument("--limit", type=int, default=200)
    s = sub.add_parser("page")
    s.add_argument("id")
    s.add_argument("n", type=int)
    s.add_argument("--count", type=int, default=1)
    s = sub.add_parser("cell")
    s.add_argument("atlas")
    s.add_argument("keys", nargs="*")
    s = sub.add_parser("check")
    s.add_argument("id")
    s = sub.add_parser("release")
    s.add_argument("id")
    s = sub.add_parser("reopen")
    s.add_argument("id")
    s.add_argument("why")
    s = sub.add_parser("library")
    s.add_argument("n", nargs="?", type=int, default=50)
    s = sub.add_parser("merged")
    s.add_argument("id")
    s.add_argument("outcome", help="entered | noted | dropped")
    s.add_argument("why")
    s = sub.add_parser("note")
    s.add_argument("text", nargs="+")
    args = ap.parse_args(argv)
    fn: Callable[[Campaign, argparse.Namespace], int] = globals()[
        "cmd_" + args.cmd.replace("-", "_")
    ]
    with locked(LIT):
        return fn(Campaign(LIT), args)


if __name__ == "__main__":
    sys.exit(main())
