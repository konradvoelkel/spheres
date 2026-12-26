"""A value for a cell of an atlas, where it comes from, and which of several is shown (SPEC §13.11)."""

from __future__ import annotations

import math
from collections.abc import Iterable
from dataclasses import asdict, dataclass, field
from typing import Any

import deal

from . import terms as T
from .coefficients import loc_key
from .kinds import Idx, cell_key

# announced: stated without proof (SPEC §2.2.1); weaker than proved, stronger than conditional
STATUS_ORDER = [
    "proved",
    "announced",
    "conditional",
    "conjecture",
    "open_unknown",
]
VERIF_ORDER = ["citation_checked", "unverified"]
ORIGIN_RANK = {
    "entry": 0,
    "table": 0,
    "family": 1,
    "rule_iso": 2,
    "rule_sum": 3,
    "transport": 4,
    "rule_vanishing": 5,
}

# a cell (`kinds.cell_key`), and the candidates of every (atlas, cell, level) with the pick per base (`Atlas.resolve`)
Key = tuple[Any, ...]
Table = dict[tuple[str, Key, str], dict[str, Any]]


def localization_label(loc: dict[str, Any] | None) -> str | None:
    """'2-complete', '(2,η)-complete', 'rational', 'characteristic inverted', '2, 3 inverted', or None
    for an integral value."""
    if not loc:
        return None
    if loc.get("kind") == "completion" and loc.get("eta"):
        return f"({loc.get('at')},η)-complete"
    if loc.get("kind") == "completion":
        return f"{loc.get('at')}-complete"
    if loc.get("kind") == "rationalization":
        return "rational"
    at = loc.get("at")
    if isinstance(at, list):
        return f"{', '.join(map(str, at))} inverted"
    return "characteristic inverted"


def same_localization(
    a: dict[str, Any] | None, b: dict[str, Any] | None
) -> bool:
    """Equal kind and place, and η completed in both or in neither (SPEC §13.29; the note does
    not count): a (2,η)-complete value is never silently a 2-complete one."""
    return loc_key(a) == loc_key(b)


def loc_rank(loc: dict[str, Any] | None) -> int:
    """0 integral, 1 localized, 2 completed at ℓ and η (SPEC §13.29: it says less than the
    ℓ-completion, so it ranks below it)."""
    if not loc:
        return 0
    return 2 if loc.get("eta") else 1


@deal.pre(lambda order, *vals: bool(vals) and all(v in order for v in vals))
@deal.ensure(
    lambda order, *vals, result: all(
        order.index(result) >= order.index(v) for v in vals
    )
)
def weaker(order: list[str], *vals: str) -> str:
    """The weakest of the values: a derived status or verification is never stronger."""
    return max(vals, key=order.index)


@dataclass
class Candidate:
    atlas: str
    target: Idx
    source: Idx
    level: str
    origin: str
    origin_id: str
    via: str | None
    status: str
    verification: str
    latex: str
    plain: str
    zero: bool
    sheaf: str | None
    n: int | None
    group_kind: str | None
    bases: list[str]
    specificity: dict[str, int] = field(default_factory=dict)
    techniques: list[dict[str, Any]] = field(default_factory=list[Any])
    hypotheses: list[str] = field(default_factory=list)
    note: str | None = None
    # the value as a concrete term (SPEC §15.2); None for a value kept as free text
    term: T.Term | None = field(default=None, compare=False)
    # None for an integral value; else {kind: completion|inversion, at: p|char} (SPEC §13.11)
    localization: dict[str, Any] | None = None
    # what is known of an open value (contains, surjects_onto, nonzero, order, note), templates filled (SPEC §2.3.1)
    bounds: dict[str, Any] | None = None
    # a table cell's own sources, where they differ from the table's (SPEC §13.10)
    citations: list[dict[str, Any]] | None = None
    # a transported value: the item it was first carried from, the maps it went along, and the
    # (atlas, cell key, level, base) slots it passed through, its first one included (the cycle guard)
    root: str | None = field(default=None, compare=False)
    chain: tuple[str, ...] = field(default=(), compare=False)
    trail: tuple[tuple[Any, ...], ...] = field(default=(), compare=False)

    @property
    def key(self) -> tuple[Any, ...]:
        return cell_key(self.target, self.source)

    @property
    def pos(self) -> tuple[Any, ...]:
        return (self.atlas, self.key, self.level)

    def to_json(self) -> dict[str, Any]:
        d = asdict(self)
        for k in ("specificity", "term", "root", "chain", "trail"):
            d.pop(k, None)
        for k in ("bounds", "citations"):
            if d.get(k) is None:
                d.pop(k, None)
        # a transported value names the item it was first carried from and the maps it went along
        # (the cells export, scripts/export_cells.py)
        if self.root:
            d["root"], d["chain"] = self.root, list(self.chain)
        # and the cell and base it started from, so that the site can name and link that group
        if self.trail:
            atlas, key, base = self.trail[0]
            cut = key.index("|")
            d["start"] = {
                "atlas": atlas,
                "target": dict(key[:cut]),
                "source": dict(key[cut + 1 :]),
                "base": base,
            }
        return d


def valueless(c: Candidate) -> bool:
    """An open item that gives no value, only "?" (perhaps with bounds)."""
    return c.plain.strip() == "?"


def order_width(c: Candidate) -> float:
    """How wide a range an open value gives for the order (SPEC §2.3.2): 0 where the order is known, infinite without one."""
    order = (c.bounds or {}).get("order") or {}
    return float(order.get("log_max", math.inf) - order.get("log_min", 0))


def incomplete(c: Candidate) -> bool:
    """A value with an unknown part, such as an extension with an unknown quotient (π^s_n.?)."""
    return not valueless(c) and "?" in c.plain


def rank_on(c: Candidate, b: str) -> tuple[int, int, int, int, int]:
    """Integral before localized, then a complete value before one with an unknown part (π^s_n.? over
    char 0 hid the classical stem over ℂ and GW(k), UX review 2026-12-06) before a "?" (a bound does
    not hide a value derived elsewhere, SPEC §13.11), then by origin, then a proved (or
    conjectured...) value before an announced one of the same origin (SPEC §2.2.1), then the most
    specific base first."""
    return (
        loc_rank(c.localization),
        2 if valueless(c) else 1 if incomplete(c) else 0,
        ORIGIN_RANK[c.origin],
        1 if c.status == "announced" else 0,
        c.specificity.get(b, 99),
    )


@deal.ensure(
    lambda cands, b, result: (
        sorted(result) == [i for i, c in enumerate(cands) if b in c.bases]
    )
)
def ranked(cands: list[Candidate], b: str) -> list[int]:
    """Indices of the candidates of one slot that hold on base b, best first (the resolver's
    order, SPEC §13.11). The first is the pick; the others are shown beside it, never dropped."""
    return sorted(
        (i for i, c in enumerate(cands) if b in c.bases),
        key=lambda i: (rank_on(cands[i], b), i),
    )


def resolved(cands: list[Candidate], table: Table) -> bool:
    """Every pick is a candidate of its slot on that base, and none there ranks higher."""
    if sum(len(slot["cands"]) for slot in table.values()) != len(cands):
        return False
    for pos, slot in table.items():
        cs: list[Candidate] = slot["cands"]
        if any(c.pos != pos for c in cs):
            return False
        bases = {b for c in cs for b in c.bases}
        if set(slot["pick"]) != bases:
            return False
        for b, i in slot["pick"].items():
            if b not in cs[i].bases:
                return False
            if any(
                rank_on(c, b) < rank_on(cs[i], b) for c in cs if b in c.bases
            ):
                return False
    return True


def covers(c: Candidate, base: str, requires: Iterable[str]) -> bool:
    """Whether the candidate holds on `base` wherever a value under the hypotheses `requires` does:
    on a base more special than its own (whose `requires` that base meets), or on its own base
    under no hypothesis beyond `requires` (SPEC §13.29: a value over algebraically closed fields of
    characteristic 0 says nothing about those of characteristic p)."""
    if base not in c.bases:
        return False
    if c.specificity.get(base, 0) > 0:
        return True
    return set(c.hypotheses) <= set(requires)


def carried_as(c: Candidate) -> tuple[Any, ...]:
    """What makes a derived candidate new: its slot, bases, localization, hypotheses and value."""
    return (
        c.pos,
        tuple(c.bases),
        loc_key(c.localization),
        tuple(sorted(c.hypotheses)),
        c.plain,
    )


def passed(c: Candidate) -> set[tuple[Any, ...]]:
    """The (atlas, cell key, base) a value has been at: a transported one its trail, any other the
    cell it is written in, over each of its bases."""
    if c.trail:
        return set(c.trail)
    return {(c.atlas, c.key, b) for b in c.bases}


def unique(cands: list[Candidate]) -> list[Candidate]:
    """One candidate per cell position, set of bases, localization and hypotheses (the first one):
    a value carried after completion never hides an integral one carried along another map, nor a
    value a base rule carries under one hypothesis one it carries under another (SPEC §13.29)."""
    seen, out = set(), []
    for c in cands:
        k = (
            c.pos,
            tuple(c.bases),
            loc_key(c.localization),
            tuple(sorted(c.hypotheses)),
        )
        if k not in seen:
            seen.add(k)
            out.append(c)
    return out
