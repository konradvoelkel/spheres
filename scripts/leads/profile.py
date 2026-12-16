"""What the atlas cares about, read off the atlas once per run: keywords (from the configuration),
authors and references, which items cite which reference, and the Lean side (formalization targets,
efforts, the TauCeti pin and the TauCeti declarations the atlas uses). Pure: the caller loads the files.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any

import deal
from literature.names import author_slug, norm_arxiv, title_key

from .model import Known, _inv

# en and em dashes join words like a hyphen ("Milnor–Witt"); `title_key` folds only hyphens
_DASHES = str.maketrans({"–": "-", "—": "-", "−": "-"})


@deal.post(lambda result: result == title_key(result))
def normalize(text: str) -> str:
    """A text for matching: `literature.names.title_key` after dashes became hyphens. Idempotent."""
    return title_key(text.translate(_DASHES))


_CAMEL = re.compile(r"(?<=[a-z0-9])(?=[A-Z])")


@deal.post(lambda result: result == " ".join(result.split()))
def lean_words(text: str) -> str:
    """Lean identifiers and commit titles as words: `subsingleton_homotopyGroup_sphere` ->
    `subsingleton homotopy group sphere`, `CWComplex` -> `cwcomplex` (an acronym stays whole)."""
    t = _CAMEL.sub(" ", text)
    return " ".join(re.sub(r"[^a-z0-9]+", " ", t.lower()).split())


@dataclass(frozen=True)
class Keyword:
    term: str  # as configured
    norm: str  # normalized
    weight: int
    atlases: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        _inv(1 <= self.weight <= 3, f"keyword weight 1-3: {self.term}")
        _inv(
            bool(self.norm) and self.norm == normalize(self.term),
            f"keyword normal form: {self.term}",
        )


@dataclass(frozen=True)
class Profile:
    keywords: tuple[Keyword, ...]
    lean_keywords: tuple[str, ...]  # as lean_words
    # author slug -> atlas reference ids
    authors: Mapping[str, tuple[str, ...]]
    # reference id -> ids of the atlas items that cite it
    items_by_ref: Mapping[str, tuple[str, ...]]
    # DOI (lower case) of an atlas reference, including arXiv DOIs -> reference id
    ref_dois: Mapping[str, str]
    # a Lean declaration name the atlas needs or uses -> what needs it (target items, efforts)
    lean_needs: Mapping[str, tuple[str, ...]]
    # TauCeti declarations the atlas's Lean files use (a removal breaks the next pin bump)
    tauceti_used: frozenset[str]
    tauceti_pin: str
    # mathlib PR number -> efforts that list it as still open
    mathlib_open_prs: Mapping[int, tuple[str, ...]]
    known: Known

    def __post_init__(self) -> None:
        refs = set(self.items_by_ref)
        _inv(
            all(v and set(v) <= refs for v in self.authors.values()),
            "every author maps to atlas references",
        )
        _inv(set(self.ref_dois.values()) <= refs, "DOIs map to references")
        _inv(
            all(k and v for k, v in self.lean_needs.items()),
            "Lean needs are named and needed by something",
        )
        _inv(
            len({k.norm for k in self.keywords}) == len(self.keywords),
            "keywords unique",
        )

    def author_weight(self, slug: str, core: int, other: int) -> int:
        return core if len(self.authors.get(slug, ())) >= 2 else other


def arxiv_doi(arxiv_id: str) -> str:
    return f"10.48550/arxiv.{arxiv_id}".lower()


def _refs_in(node: Any) -> Iterable[str]:
    """Every `ref:` value below a node (citations of entries, families, table cells, ...)."""
    if isinstance(node, dict):
        if isinstance(node.get("ref"), str):
            yield node["ref"]
        for v in node.values():
            yield from _refs_in(v)
    elif isinstance(node, list):
        for v in node:
            yield from _refs_in(v)


ITEM_COLLECTIONS = (
    "entries",
    "families",
    "rules",
    "map_rules",
    "tables",
    "problems",
    "errata",
    "notes",
)
_TAUCETI_NAME = re.compile(r"\bTauCeti\.[A-Za-z_][\w.']*[\w']")
_PULL = re.compile(r"github\.com/leanprover-community/mathlib4/pull/(\d+)")


def _keywords(cfg: Iterable[Any]) -> tuple[Keyword, ...]:
    out = []
    for k in cfg:
        if isinstance(k, str):
            k = {"term": k, "weight": 2}
        out.append(
            Keyword(
                str(k["term"]),
                normalize(str(k["term"])),
                int(k.get("weight", 2)),
                tuple(sorted(k.get("atlases") or ())),
            )
        )
    return tuple(out)


def short_name(decl: str) -> str:
    """`TauCeti.EuclideanSpace.foo` -> `foo`: patches and commit titles rarely show namespaces."""
    return decl.rsplit(".", 1)[-1]


@deal.ensure(
    lambda plain, config, lean_files, lakefile, result: (
        set(result.items_by_ref)
        == {r["id"] for r in plain.get("references") or []}
    )
)
def build_profile(
    plain: Mapping[str, Any],
    config: Mapping[str, Any],
    lean_files: Mapping[str, str],
    lakefile: str,
) -> Profile:
    """The profile from the atlas (plain data, validated), the configuration, the text of the
    atlas's Lean files (path -> text) and of `lean/lakefile.toml`."""
    refs = [r for r in plain.get("references") or [] if isinstance(r, dict)]
    ref_ids = {r["id"] for r in refs}
    authors: dict[str, set[str]] = {}
    ref_dois: dict[str, str] = {}
    arxiv_ids, dois, tkeys = set(), set(), set()
    for r in refs:
        for name in r.get("authors") or []:
            slug = author_slug(str(name))
            if slug:
                authors.setdefault(slug, set()).add(r["id"])
        a = norm_arxiv(r.get("arxiv"))
        if a:
            arxiv_ids.add(a)
            ref_dois[arxiv_doi(a)] = r["id"]
        if r.get("doi"):
            d = str(r["doi"]).lower()
            dois.add(d)
            ref_dois[d] = r["id"]
        if r.get("title"):
            tkeys.add(title_key(str(r["title"])))
    items: dict[str, set[str]] = {rid: set() for rid in ref_ids}
    for coll in ITEM_COLLECTIONS:
        for it in plain.get(coll) or []:
            if not isinstance(it, dict) or "id" not in it:
                continue
            for ref in _refs_in(it):
                if ref in items:
                    items[ref].add(str(it["id"]))
    needs: dict[str, set[str]] = {}
    for t in plain.get("formalization_targets") or []:
        for n in t.get("needs") or []:
            needs.setdefault(str(n), set()).add(str(t["item"]))
        for n in _TAUCETI_NAME.findall(str(t.get("why") or "")):
            needs.setdefault(n, set()).add(str(t["item"]))
    open_prs: dict[int, set[str]] = {}
    merged_prs: set[int] = set()
    for e in plain.get("efforts") or []:
        urls = [str(w.get("url") or "") for w in e.get("where") or []]
        prs = {int(m.group(1)) for u in urls for m in [_PULL.search(u)] if m}
        if e.get("status") == "mathlib_pr_open":
            for pr in prs:
                open_prs.setdefault(pr, set()).add(str(e["id"]))
        elif e.get("status") == "in_mathlib":
            merged_prs |= prs
    used = {
        n
        for path, text in lean_files.items()
        if path.startswith("lean/AtlasOfSpheres")
        for n in _TAUCETI_NAME.findall(text)
    }
    m = re.search(
        r'name\s*=\s*"TauCeti"[^\[]*?rev\s*=\s*"([^"]+)"', lakefile, re.S
    )
    return Profile(
        keywords=_keywords(config.get("keywords") or []),
        lean_keywords=tuple(
            sorted(
                {lean_words(str(k)) for k in config.get("lean_keywords") or []}
            )
        ),
        authors={k: tuple(sorted(v)) for k, v in sorted(authors.items())},
        items_by_ref={k: tuple(sorted(v)) for k, v in sorted(items.items())},
        ref_dois=dict(sorted(ref_dois.items())),
        lean_needs={k: tuple(sorted(v)) for k, v in sorted(needs.items())},
        tauceti_used=frozenset(used),
        tauceti_pin=m.group(1) if m else "",
        mathlib_open_prs={
            k: tuple(sorted(v)) for k, v in sorted(open_prs.items())
        },
        known=Known(
            arxiv_ids=frozenset(arxiv_ids),
            dois=frozenset(dois),
            title_keys=frozenset(tkeys),
            mathlib_prs=frozenset(merged_prs),
        ),
    )
