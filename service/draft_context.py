"""The dataset part of a Claude draft's prompt (SPEC §14.2): an excerpt chosen for one submission.

The whole `data/atlas.yaml` stopped fitting into the model's context in December 2026 (submission #1,
2026-12-17: 1 120 591 tokens > 1 000 000). The draft now sees, in this order and until a fixed budget is
used up:

1. the atlases and the ids of every vocabulary (bases, techniques, maps, …);
2. the item the submitter started from, in full, exactly as it stands in the file;
3. the items that already name the submission's source (its URL, DOI, arXiv id or `ref_id`), so the draft
   amends a record instead of writing a duplicate;
4. the items that name the submitter's item (efforts, notes, errata, rules about it);
5. the references the items above cite;
6. the other items of the same atlas, the same collection first;
7. an index of every id in the dataset that is not shown in full, so a new id does not collide and a
   `replace` names an item that exists.

Each part is cut at the budget, never the budget raised; what was left out is counted in the report, which
the moderation page shows. `tests/test_draft_context.py` builds the prompt for every item of the dataset and
fails if one is over `TOKEN_BUDGET`.
"""

from __future__ import annotations

import math
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

from atlas.loader import yaml_rt  # noqa: E402

# Estimated, not counted: counting needs the API. Submission #1's prompt was 2 249 000 characters and
# 1 120 591 tokens, 2.0 characters a token (LaTeX, Unicode and YAML punctuation are dense); 1.8 leaves a
# margin of about ten per cent.
CHARS_PER_TOKEN = 1.8
TOKEN_BUDGET = 150_000  # system prompt plus the submission; web fetches add at most 4 × 60 000 on top


def estimate_tokens(text: str) -> int:
    return math.ceil(len(text) / CHARS_PER_TOKEN)


COLLECTIONS = (
    "entries",
    "tables",
    "families",
    "rules",
    "map_rules",
    "sequences",
    "references",
    "notes",
    "problems",
    "errata",
    "efforts",
    "formalization_targets",
)
# the collections whose items belong to one atlas, and so have neighbours
ATLAS_COLLECTIONS = ("entries", "tables", "families", "rules", "sequences")


@dataclass
class Item:
    collection: str
    id: str
    atlas: str
    text: str  # exactly as in data/atlas.yaml, indented as a list item of its collection
    low: str = ""  # the text in lower case, for the search by source

    def __post_init__(self) -> None:
        self.low = self.text.lower()


@dataclass
class Dataset:
    """data/atlas.yaml cut into its items, once per text (parsing takes a few seconds)."""

    header: str  # atlases and the vocabulary ids
    items: list[Item]
    by_id: dict[str, Item]
    reference_ids: list[str]

    @classmethod
    def from_text(cls, text: str) -> Dataset:
        doc = yaml_rt().load(text)
        lines = text.splitlines(keepends=True)
        keys = list(doc.keys())
        starts = {k: doc.lc.key(k)[0] for k in keys}
        ends = {
            k: (starts[keys[i + 1]] if i + 1 < len(keys) else len(lines))
            for i, k in enumerate(keys)
        }
        items: list[Item] = []
        for coll in COLLECTIONS:
            seq: Any = doc.get(coll) or []
            for i, it in enumerate(seq):
                if not isinstance(it, dict) or "id" not in it:
                    continue
                a = seq.lc.item(i)[0]
                b = seq.lc.item(i + 1)[0] if i + 1 < len(seq) else ends[coll]
                # an item's text starts at its "- " line, which is the line of its first key
                items.append(
                    Item(
                        coll,
                        str(it["id"]),
                        str(it.get("atlas") or ""),
                        "".join(lines[a:b]).rstrip() + "\n",
                    )
                )
        header = ["atlases:\n"]
        a, b = starts["atlases"], ends["atlases"]
        header += lines[a + 1 : b]
        header.append("vocabularies (ids only):\n")
        for name, vals in (doc.get("vocabularies") or {}).items():
            ids = [
                str(v["id"])
                for v in vals or []
                if isinstance(v, dict) and "id" in v
            ]
            header.append(f"  {name}: [{', '.join(ids)}]\n")
        return cls(
            "".join(header).rstrip() + "\n",
            items,
            {it.id: it for it in items},
            [it.id for it in items if it.collection == "references"],
        )


@dataclass
class Excerpt:
    text: str
    report: dict[str, Any] = field(default_factory=dict)


URL = re.compile(r"https?://[^\s<>\"'`)\]]+")
DOI = re.compile(r"\b10\.\d{4,9}/[^\s<>\"'`]+")
ARXIV = re.compile(
    r"\b(\d{4}\.\d{4,5}|[a-z\-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?\b"
)


def source_needles(s: dict[str, Any]) -> list[str]:
    """Strings that identify the submission's source in the dataset: URLs (and, for code hosts, the
    repository), DOIs, arXiv ids. Short or generic strings are dropped."""
    blob = " ".join(
        str(s.get(k) or "")
        for k in ("ref_id", "reference", "locator", "description")
    )
    out: list[str] = []
    for u in URL.findall(blob):
        u = u.rstrip(".,;:")
        bare = re.sub(r"^https?://(www\.)?", "", u)
        out.append(bare)
        m = re.match(
            r"(github\.com|gitlab\.com|codeberg\.org)/[^/]+/[^/#?]+", bare
        )
        if m:
            out.append(m.group(0).removesuffix(".git"))
    out += [d.rstrip(".,;:") for d in DOI.findall(blob)]
    out += ARXIV.findall(blob)
    ref_id = str(s.get("ref_id") or "").strip()
    if ref_id and not ref_id.startswith("http"):
        out.append(ref_id)
    seen: dict[str, None] = {}
    for n in out:
        if len(n) >= 8 and n.lower() not in seen:
            seen[n.lower()] = None
    return list(seen)


def _mentions(text: str, ident: str) -> bool:
    """`ident` as a whole word of `text` (a substring test first: it is fast)."""
    return ident in text and (
        re.search(r"(?<![\w-])" + re.escape(ident) + r"(?![\w-])", text)
        is not None
    )


class _Builder:
    """Fills the excerpt part by part; a part that does not fit is cut, never the budget raised."""

    def __init__(self, ds: Dataset, budget_chars: int) -> None:
        self.ds = ds
        self.budget = budget_chars
        self.limit = budget_chars  # lowered while a part must leave room
        self.out: list[str] = []
        self.used = 0
        self.shown: set[str] = set()
        self.report: dict[str, Any] = {"shown": {}, "left_out": {}}

    def put(self, text: str) -> bool:
        if self.used + len(text) > self.limit:
            return False
        self.out.append(text)
        self.used += len(text)
        return True

    def section(self, name: str, title: str, its: list[Item]) -> None:
        its = [it for it in its if it.id not in self.shown]
        if not its:
            return
        if not self.put(f"\n# {title}\n"):
            self.report["left_out"][name] = len(its)
            return
        n = 0
        for it in its:
            if self.put(f"{it.collection}:\n{it.text}"):
                self.shown.add(it.id)
                n += 1
        self.report["shown"][name] = n
        if n < len(its):
            self.report["left_out"][name] = len(its) - n

    def cited_references(self) -> list[Item]:
        text = "\n".join(
            self.ds.by_id[i].text
            for i in self.shown
            if self.ds.by_id[i].collection != "references"
        )
        return [
            self.ds.by_id[r]
            for r in self.ds.reference_ids
            if r not in self.shown and _mentions(text, r)
        ]

    def rest(self) -> dict[str, list[str]]:
        rest: dict[str, list[str]] = {}
        for it in self.ds.items:
            if it.id not in self.shown:
                rest.setdefault(it.collection, []).append(it.id)
        return rest

    def index_lines(self) -> list[str]:
        return [INDEX_HEAD] + [
            f"{coll}: [{', '.join(ids)}]\n" for coll, ids in self.rest().items()
        ]

    def index(self) -> None:
        if not self.rest() or not self.put(INDEX_HEAD):
            return
        for coll, ids in self.rest().items():
            if self.put(f"{coll}: [{', '.join(ids)}]\n"):
                continue
            # as many ids as fit, then how many are missing
            room = self.budget - self.used - len(coll) - 40
            kept: list[str] = []
            for i in ids:
                if room < len(i) + 2:
                    break
                kept.append(i)
                room -= len(i) + 2
            missing = len(ids) - len(kept)
            self.put(f"{coll}: [{', '.join(kept)}, … {missing} more]\n")
            self.report["left_out"]["index_" + coll] = missing


INDEX_HEAD = (
    "\n# Every other id in the dataset (items not shown above; a `replace` of "
    "one of them needs its full text, which the moderator has)\n"
)


def build(ds: Dataset, s: dict[str, Any], budget_chars: int) -> Excerpt:
    """The excerpt for submission `s`, at most `budget_chars` characters long."""
    b = _Builder(ds, budget_chars)
    b.put("# The atlases and the ids of the vocabularies\n")
    if not b.put(ds.header):
        b.report["left_out"]["vocabularies"] = 1
    item = ds.by_id.get(str(s.get("item") or ""))
    if item:
        b.section("item", "The item the submitter started from", [item])
    needles = [n.lower() for n in source_needles(s)]
    b.report["source_needles"] = needles
    if needles:
        b.section(
            "same_source",
            "Items that already name the submission's source",
            [it for it in ds.items if any(n in it.low for n in needles)],
        )
    if item:
        b.section(
            "naming_item",
            f"Items that name `{item.id}`",
            [
                it
                for it in ds.items
                if it is not item and _mentions(it.text, item.id)
            ],
        )
    b.section(
        "cited_references",
        "The references the items above cite",
        b.cited_references(),
    )
    atlas = str(s.get("atlas") or (item.atlas if item else ""))
    if atlas:
        first = item.collection if item else "entries"
        same = [
            it
            for it in ds.items
            if it.atlas == atlas and it.collection in ATLAS_COLLECTIONS
        ]
        same.sort(key=lambda it: it.collection != first)  # stable sort
        # the index of what is not shown comes last but is worth more than one more neighbour
        b.limit = b.budget - sum(len(x) for x in b.index_lines())
        b.section("same_atlas", f"Other items of the atlas `{atlas}`", same)
        b.limit = b.budget
    b.index()
    b.report["chars"] = b.used
    return Excerpt("".join(b.out), b.report)


def summary(report: dict[str, Any]) -> str:
    """One line for the moderation page: what the draft saw."""
    if not report:
        return ""
    names = {
        "item": "the item",
        "same_source": "same source",
        "naming_item": "naming the item",
        "cited_references": "cited references",
        "same_atlas": "same atlas",
    }
    shown = ", ".join(
        f"{names.get(k, k)} {v}" for k, v in report.get("shown", {}).items()
    )
    left = sum(
        v
        for k, v in report.get("left_out", {}).items()
        if not k.startswith("index_")
    )
    tokens = report.get("est_tokens")
    head = f"about {tokens // 1000}k tokens" if tokens else ""
    return "; ".join(
        x
        for x in (
            head,
            f"in full: {shown}" if shown else "",
            f"{left} items left out for the budget (listed by id)"
            if left
            else "",
        )
        if x
    )
