"""How much of its goal each atlas fills: the numbers of /progress/ (SPEC §13.35).

A goal is a finite window of cells per atlas. The goals are larger than the windows the site shows, so the atlas is
expanded here once more with a larger `display`: families, rules and maps then speak about the new cells too. Every
cell gets one letter, the best thing known about it (MEANING).

Left out, because they would make the numbers look better than they are: groups that are 0 for reasons of dimension,
spheres of dimension 1 and SO(2), and all but one of the copies of a stable group.
"""

from __future__ import annotations

import copy
from collections import Counter, defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from . import terms as T
from .kinds import KINDS, cell_key
from .model import Atlas

# best first
MEANING = {
    "L": "the whole group, proved in Lean",
    "W": "the whole group, proved in the literature, read at its source (citation_checked)",
    "U": "the whole group, proved in the literature, not yet read at its source (unverified)",
    "b": "partly: the whole group, but only over some base fields or under a hypothesis on the field",
    "e": "partly: a value with an unknown piece (an extension, a summand, a group that is not known)",
    "p": "partly: only at some primes, or with a prime inverted",
    "a": "announced or conjectured, not proved",
    "t": "only a trace: the group contains something, or is not 0",
    ".": "open: nothing (a rational value alone counts as nothing, as in the grids)",
}
LETTERS = "".join(MEANING)
WHOLE = "LWU"
GENERAL: dict[str, str] = {
    "motivic_unstable": "perfect_field",
    "motivic_stable": "perfect_field",
    "eta_periodic": "perfect_field",
    "classical_unstable": "integral",
    "classical_stable": "integral",
    "c2_unstable": "C2",
    "c2_stable": "C2",
    "etale": "l_adic",
    "classical_su": "integral",
    "classical_so": "integral",
    "classical_sp": "integral",
}
# a hypothesis that the atlas itself makes
GIVEN: dict[str, set[str]] = {"eta_periodic": {"char_ne_2"}}
# symbols that are made from a classical stable stem: they are known when the stem is
FROM_STEM = {"W_half_pi_s", "pi_s_odd", "pi_s_away_char"}

Coords = dict[str, int]
Where = Callable[[Coords], bool]


def triangle(c: Coords) -> bool:
    return 0 <= c["w"] <= c["s"]


def unstable_spheres(p: int, q: int, m: int) -> Where:
    return lambda c: (
        2 <= c["p"] <= p
        and 0 <= c["q"] <= min(q, c["p"] - 1)
        and 0 <= c["m"] <= m
        and 0 <= c["b"] <= c["q"] + 4
    )


# the first n for which pi_i of the n-th group (or pi_{n+k}(S^n)) is stable: one cell stands for all stable ones
FIRST_STABLE: dict[str, Callable[[Coords], int]] = {
    "classical_unstable": lambda c: c["k"] + 2,
    "etale": lambda c: c["k"] + 2,
    "classical_su": lambda c: max(2, c["i"] // 2 + 1),
    "classical_so": lambda c: max(3, c["i"] + 2),
    "classical_sp": lambda c: max(1, (c["i"] - 2) // 4 + 1),
}


def rows(aid: str, low: int, axis: str, first: int, last: int) -> Where:
    """Every unstable row, and one row for the stable groups."""
    return lambda c: (
        first <= c[axis] <= last and low <= c["n"] <= FIRST_STABLE[aid](c)
    )


def line(axis: str, last: int) -> Where:
    return lambda c: 0 <= c[axis] <= last


def box(p: int, q: int, m: int) -> dict[str, int]:
    return {"p_max": p, "q_max": q, "m_max": m, "t_max": 4}


@dataclass(frozen=True)
class Goal:
    """The window of one atlas. `axes`: the coordinates a cell is drawn at, the column first (for four axes the third);
    `display`: what the atlas is expanded to, the goal and enough around it for the maps between the atlases."""

    where: Where
    axes: tuple[str, ...]
    display: dict[str, int]
    text: str
    why: str


STEMS, UNSTABLE, WEIGHTED, DEGREES = 128, 64, 32, 32
TRIANGLE = r"$\pi_{s,w}$ with $0\le w\le s\le32$"
SPHERES = r"$S^{p,q}$ with $2\le p\le8$, $q\le4$, $q<p$; stems 0 to 8, weights from 0 to $q+4$"
GROUP_WHY = "Beyond the published tables, which end at degree 23."

GOALS: dict[str, Goal] = {
    "classical_stable": Goal(
        line("k", STEMS),
        ("k",),
        {"k_max": STEMS},
        "stems 0 to 128",
        "A round number well beyond the stems that are known.",
    ),
    "classical_unstable": Goal(
        rows("classical_unstable", 2, "k", 0, UNSTABLE),
        ("k", "n"),
        {"n_max": UNSTABLE + 2, "k_max": UNSTABLE + 9},
        r"stems 0 to 64, $n\ge2$",
        "Twice as far as the known tables, which end at stem 31.",
    ),
    "etale": Goal(
        rows("etale", 2, "k", 0, UNSTABLE),
        ("k", "n"),
        {"n_max": UNSTABLE + 2, "k_max": UNSTABLE},
        r"stems 0 to 64, $n\ge2$",
        "As for the classical atlas: its groups are the completions of the classical ones.",
    ),
    "motivic_stable": Goal(
        lambda c: triangle(c) and c["s"] <= WEIGHTED,
        ("s", "w"),
        {"m_max": 2 * WEIGHTED, "w_max": WEIGHTED},
        TRIANGLE,
        "For $w>s$ the group is 0 (Morel). Negative weights are left out.",
    ),
    "motivic_unstable": Goal(
        unstable_spheres(8, 4, 8),
        ("p", "q", "m", "b"),
        box(14, 7, 8),
        SPHERES,
        "Small, because every stem has 195 groups.",
    ),
    "eta_periodic": Goal(
        line("m", STEMS),
        ("m",),
        {"m_max": STEMS},
        "stems 0 to 128",
        "As for the classical stable stems: the formula for the group contains them.",
    ),
    "c2_stable": Goal(
        lambda c: triangle(c) and c["s"] <= WEIGHTED,
        ("s", "w"),
        {"m_max": WEIGHTED, "w_max": WEIGHTED},
        TRIANGLE,
        "The window of the motivic atlas, so that the two can be compared.",
    ),
    "c2_unstable": Goal(
        unstable_spheres(8, 4, 8),
        ("p", "q", "m", "b"),
        box(8, 4, 8),
        SPHERES,
        "The window of the motivic atlas.",
    ),
    "classical_su": Goal(
        rows("classical_su", 2, "i", 3, DEGREES),
        ("i", "n"),
        {"n_max": DEGREES // 2 + 2, "i_max": DEGREES},
        r"degrees 3 to 32, $n\ge2$",
        GROUP_WHY,
    ),
    "classical_so": Goal(
        rows("classical_so", 3, "i", 1, DEGREES),
        ("i", "n"),
        {"n_max": DEGREES + 2, "i_max": DEGREES},
        r"degrees 1 to 32, $n\ge3$",
        GROUP_WHY,
    ),
    "classical_sp": Goal(
        rows("classical_sp", 1, "i", 3, DEGREES),
        ("i", "n"),
        {"n_max": DEGREES // 4 + 1, "i_max": DEGREES},
        r"degrees 3 to 32, $n\ge1$",
        GROUP_WHY,
    ),
}


def best(letters: list[str]) -> str:
    return min(letters, key=LETTERS.index, default=".")


class Counting:
    """The atlas expanded to its goals, and the letter of each cell."""

    def __init__(self, plain: dict[str, Any], lean: dict[str, Any]) -> None:
        self.lean_cells: set[tuple[str, Any]] = set()
        per_item: dict[str, list[bool]] = {}
        for s in lean["statements"]:
            done = (
                s["audit"] == "proved"
                if lean["audited"]
                else s["proof"] == "edited"
            )
            per_item.setdefault(s["item"], []).append(done)
            if s.get("cell") and done:
                c = s["cell"]
                key = cell_key(c.get("target") or {}, c.get("source") or {})
                self.lean_cells.add((s["item"], key))
        self.lean_items = {i for i, ok in per_item.items() if all(ok)}
        plain = copy.deepcopy(plain)
        for a in plain["atlases"]:
            if a["id"] in GOALS:
                a["display"].update(GOALS[a["id"]].display)
        self.A = Atlas(plain)
        self.table = self.A.resolve(self.A.candidates())
        self.memo: dict[tuple[str, Any], str] = {}

    def cands(self, aid: str, key: Any) -> list[Any]:
        return [
            c
            for level in ("sheaf", "sections")
            for c in self.table.get((aid, key, level), {"cands": []})["cands"]
        ]

    def letter(self, aid: str, key: Any) -> str:
        """The best of the cell's values."""
        if (aid, key) not in self.memo:
            self.memo[aid, key] = "."  # a value that names its own cell
            self.memo[aid, key] = best(
                [self.value(aid, c) for c in self.cands(aid, key)]
            )
        return self.memo[aid, key]

    def named(self, term: Any) -> list[str]:
        """The letters of the cells that a value names (`pi^s_3 + Z/2`)."""
        out: list[str] = []
        stack = [term]
        while stack:
            x = stack.pop()
            if isinstance(x, T.Sym):
                ref = self.A.cell_ref(x)
                if ref is None and x.id in FROM_STEM:
                    ref = (
                        "classical_stable",
                        cell_key({}, {"k": int(x.idx[0])}),
                    )
                if ref is not None:
                    out.append(self.letter(*ref))
            elif isinstance(x, T.Sum):
                stack += list(x.parts)
            elif isinstance(x, T.Ext):
                stack += [x.sub, x.quot]
            elif isinstance(x, T.Quot | T.Pow | T.Compl):
                stack.append(x.base)
        return out

    def has_extension(self, term: Any) -> bool:
        stack = [term]
        while stack:
            x = stack.pop()
            if isinstance(x, T.Ext):
                return True
            if isinstance(x, T.Sum):
                stack += list(x.parts)
            elif isinstance(x, T.Quot | T.Pow | T.Compl):
                stack.append(x.base)
        return False

    def value(self, aid: str, c: Any) -> str:
        loc = c.localization
        if loc and loc.get("kind") == "rationalization":
            return "."
        if c.plain.strip() == "?":
            return "t" if c.bounds else "."
        if c.status != "proved":
            return "a" if c.status != "open_unknown" else "."
        term = c.term if c.term is not None else self.A.plain_term(c.plain)
        names = self.named(term) if term is not None else []
        if (
            names
            and isinstance(term, T.Sym)
            and term.id not in FROM_STEM
            and names[0] not in WHOLE
        ):
            return names[0]  # only another name of a cell that is not known
        if loc:
            return "p"
        if (
            "?" in c.plain
            or (term is not None and self.has_extension(term))
            or any(n not in WHOLE for n in names)
        ):
            return "e"
        general = GENERAL[aid]
        free = set(c.hypotheses) <= GIVEN.get(aid, set()) or self.A.satisfies(
            general, c.hypotheses
        )
        if general not in c.bases or not free:
            return "b"
        if not names and self.in_lean(c):
            return "L"
        if c.verification != "citation_checked" or "U" in names:
            return "U"
        return "W"

    def in_lean(self, c: Any) -> bool:
        """As on the site (web/site/grid-data.mjs, leanOf): the cell's own statement, or the item's."""
        if (c.origin_id, c.key) in self.lean_cells:
            return True
        carried = c.via or c.origin in ("transport", "rule_iso", "rule_sum")
        return not carried and c.origin_id in self.lean_items

    def atlas(self, aid: str) -> list[tuple[Coords, Any, str]]:
        """Every cell of the goal: coordinates, key, letter."""
        kind = self.A.kind(aid)
        own = [
            (KINDS[kind].coords(t, s), cell_key(t, s))
            for t, s in self.A.window(aid)
        ]
        first = FIRST_STABLE.get(aid)
        axis = "k" if aid in ("classical_unstable", "etale") else "i"
        stable: dict[int, list[str]] = {}
        if first:
            for c, key in own:
                if c["n"] >= first(c):
                    stable.setdefault(c[axis], []).append(self.letter(aid, key))
        out: list[tuple[Coords, Any, str]] = []
        for c, key in own:
            if not GOALS[aid].where(c):
                continue
            x = self.letter(aid, key)
            if first and c["n"] == first(c):
                x = best(stable[c[axis]])
            out.append((c, key, x))
        return out


def letter_rows(
    axes: tuple[str, ...], cells: list[tuple[Coords, Any, str]]
) -> list[list[int | str]]:
    """The cells row by row: [the row's coordinates, its first column, one letter per column]. With four axes
    (p, q, m, b) a row is a weight b on a sphere, its columns the stems m."""
    column = axes[2] if len(axes) == 4 else axes[0]
    others = [x for x in axes if x != column]
    by_row: dict[tuple[int, ...], dict[int, str]] = defaultdict(dict)
    for c, _, letter in cells:
        by_row[tuple(c[x] for x in others)][c[column]] = letter
    out: list[list[int | str]] = []
    for row, at in sorted(by_row.items()):
        first, last = min(at), max(at)
        assert len(at) == last - first + 1, "a row of a goal has no holes"
        letters = "".join(at[x] for x in range(first, last + 1))
        out.append([*row, first, letters])
    return out


def no_gap_to(rows: list[list[Any]]) -> int | None:
    """The last column up to which every group is wholly known; None if already the first one has a gap."""
    columns: dict[int, str] = defaultdict(str)
    for *_, first, letters in rows:
        for i, letter in enumerate(letters):
            columns[first + i] += letter
    reach = None
    for x in sorted(columns):
        if not set(columns[x]) <= set(WHOLE):
            break
        reach = x
    return reach


def report(plain: dict[str, Any], lean: dict[str, Any]) -> list[dict[str, Any]]:
    """One record per atlas with a goal, in the order of GOALS. `lean`: lean_report.report."""
    here = {a["id"] for a in plain["atlases"]} & set(GOALS)
    if not here:
        return []
    counting = Counting(plain, lean)
    out = []
    for aid, goal in GOALS.items():
        if aid not in here:
            continue
        cells = counting.atlas(aid)
        found = Counter(letter for _, _, letter in cells)
        rows_ = letter_rows(goal.axes, cells)
        out.append(
            {
                "atlas": aid,
                "goal": goal.text,
                "why": goal.why,
                "groups": len(cells),
                "wholly_known": sum(found[x] for x in WHOLE),
                "no_gap_to": no_gap_to(rows_),
                "counts": {x: found[x] for x in LETTERS if found[x]},
                "axes": list(goal.axes),
                "rows": rows_,
            }
        )
    return out
