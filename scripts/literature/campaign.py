"""The state of the campaign: papers.jsonl, authors.jsonl, LOG.md and the configuration seeds.yaml."""

from __future__ import annotations

import datetime as dt
import json
import os
from pathlib import Path
from typing import Any

from .names import arxiv_query_for, author_slug, fold, paper_id_for, title_key

ROOT = Path(__file__).resolve().parents[2]
LIT = Path(os.environ.get("LIT_DIR") or ROOT / "research" / "literature")


def today() -> str:
    return dt.datetime.now().astimezone().date().isoformat()


def now() -> str:
    return dt.datetime.now(dt.UTC).replace(microsecond=0).isoformat()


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
                p = Path(c).expanduser()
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
