"""The part of the negative cone in Ext over C2 (scripts/tables/ext_c2.py), and the printed tables of Guillou-Isaksen against it."""

from __future__ import annotations

import json
import os
import re
import sys
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from typing import Any

import pytest
from atlas import checks_ext
from atlas import terms as T
from atlas.compare import cell_resolver
from conftest import real_atlas, real_table

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "tables"))

import ext_c2 as C2  # noqa: E402
import ext_motivic_r as R  # noqa: E402

DATA = ROOT / "data" / "ext"
DOC = json.loads((DATA / "c2-2.json").read_text(encoding="utf-8"))
PRINTED = {
    t["table"]: t
    for t in json.loads((DATA / "c2-guillou-isaksen.json").read_text())[
        "tables"
    ]
}
ROWS: dict[tuple[int, int, int], list[list[Any]]] = defaultdict(list)
for row in DOC["rows"]:
    ROWS[row[1], row[2], row[0]].append(row)
SMALL = 34

# stem, filtration, weight of the letters
LETTERS = {
    "h_0": (0, 1, 0),
    "h_1": (1, 1, 1),
    "h_2": (3, 1, 2),
    "h_3": (7, 1, 4),
    "h_4": (15, 1, 8),
    "h_5": (31, 1, 16),
    "P": (8, 4, 4),
    "c_0": (8, 3, 5),
    "c_1": (19, 3, 11),
    "d_0": (14, 4, 8),
    "e_0": (17, 4, 10),
    "f_0": (18, 4, 10),
    "g": (20, 4, 12),
    "i": (23, 7, 12),
    "j": (26, 7, 14),
    "k": (29, 7, 16),
    "r": (30, 6, 16),
    r"\rho": (-1, 0, -1),
    r"\tau": (0, 0, -1),
}


class Term:
    """A printed monomial: 'g' (gamma), 'Q' or '' (no negative cone), the powers of rho and tau below it, and the letters."""

    def __init__(self, tex: str) -> None:
        kind = re.search(r"\\gamma|Q", tex)
        self.kind = "" if kind is None else "Q" if kind[0] == "Q" else "g"
        below = re.search(r"\\frac\{[^}]*\}\{((?:[^{}]|\{\d+\})*)\}", tex)
        den = below[1] if below else ""
        self.rho, self.tau = (
            int(m[1] or 1)
            if (m := re.search(x + r"(?:\^\{(\d+)\})?", den))
            else 0
            for x in (r"\\rho", r"\\tau")
        )
        rest = re.sub(
            r"\\frac\{[^}]*\}\{(?:[^{}]|\{\d+\})*\}|\\cdot|Q", "", tex
        )
        self.letters: Counter[str] = Counter()
        for word in rest.split():
            letter, _, power = word.partition("^")
            self.letters[letter] += int(power.strip("{}") or 1)

    def place(self) -> tuple[int, int, int]:
        """Stem, filtration, coweight."""
        s, f, w = (
            sum(LETTERS[x][i] * n for x, n in self.letters.items())
            for i in range(3)
        )
        c = s - w - (1 + self.tau if self.kind == "g" else 0)
        q = self.kind == "Q"
        return s + self.rho + q, f - q, c


def name_of(name: str) -> tuple[str, int, Counter[str]]:
    """A name of the file in the same form, tau^a x under gamma cleared."""
    kind, tau, rest = "Q", 0, name[2:-1]
    if m := re.match(r"g/t(?:\^(\d+))? ?(.*)", name):
        kind, tau, rest = "g", int(m[1] or 1), m[2]
    out: Counter[str] = Counter()
    for word in rest.split():
        letter, _, power = word.partition("^")
        out[re.sub(r"(\w)(\d)", r"\1_\2", letter)] += int(power or 1)
    if kind == "g" and (a := out.pop("t", 0)):
        tau -= a
    return kind, tau, out


# the same class over C under another name: Isaksen-Wang-Xu write Delta h_2^2 for r, and h_0^2 g = h_0 h_2 e_0
SAME = {"r": "D h_2^2", "h_0^2 g": "h_0 h_2 e_0"}


def terms(tex: str) -> list[Term]:
    return [Term(x) for x in tex.split(" + ")]


def named(x: Term, names: list[str]) -> bool:
    for theirs, ours in SAME.items():
        if x.letters == Term(theirs).letters:
            x.letters = Term(ours).letters
    return any(
        name_of(part) == (x.kind, x.tau if x.kind == "g" else 0, x.letters)
        for n in names
        for part in n.split(" or ")
    )


MISPRINTS = {("11.3", (30, 15, 8))}


@pytest.mark.parametrize("n", sorted(PRINTED))
def test_the_degrees_of_the_printed_tables(n: str) -> None:
    """A differential d_r goes to (s - 1, f + r, c - 1), a Bockstein differential to (s - 1, f + 1, c - 1)."""
    t = PRINTED[n]
    at = {c: i for i, c in enumerate(t["columns"])}
    wrong = set()
    for r in t["rows"]:
        s, f, c = place = tuple(r[:3])
        assert {x.place() for x in terms(r[at["source"]])} == {place}, r
        goal = {
            "9.1": (s - 1, f + 1, c - 1),
            "10.1": (s, f + 1, c),
            "10.2": (s + 1, f + 1, c),
            "11.3": (s - 1, f + 2, c - 1),
            "11.4": (s - 1, f + 3, c - 1),
        }[n]
        if {x.place() for x in terms(r[at["target"]])} != {goal}:
            wrong.add((n, place))
    assert wrong == {x for x in MISPRINTS if x[0] == n}


def rows_with(x: Term, place: tuple[int, int, int]) -> list[list[Any]]:
    """The towers that have a printed class: rho kills its multiple by rho^j."""
    s, f, c = place
    return [
        r
        for r in ROWS[s - x.rho, f, c]
        if named(x, r[5]) and (r[4] is None or r[4] > x.rho)
    ]


def test_the_printed_bockstein_differentials() -> None:
    """Table 9.1: x/rho^r has d_r, so the tower on x has exactly r classes; and the target has the printed name."""
    for s, f, c, source, page, target, _ in PRINTED["9.1"]["rows"]:
        (x,), y = terms(source), terms(target)[-1]
        assert x.rho == page
        if s - page > DOC["stems_to"]:
            continue
        (row,) = [
            r for r in ROWS[s - page, f, c] if named(x, r[5]) and r[4] == page
        ]
        assert named(y, row[6]), source


@pytest.mark.parametrize(("n", "i"), [("10.1", 0), ("10.2", 1)])
def test_the_printed_hidden_extensions(n: str, i: int) -> None:
    """h_i times the printed source is a class that rho kills, with the printed name."""
    for s, f, c, source, target in PRINTED[n]["rows"]:
        (x,), (y,) = terms(source), terms(target)
        ((stem, number, k),) = [
            z
            for r in rows_with(x, (s, f, c))
            for z in r[7 + i]
            if z[2] == x.rho
        ]
        assert stem == s + i and k == x.rho
        (goal,) = [r for r in ROWS[stem, f + 1, c] if r[3] == number]
        assert named(y, goal[5]), source


def test_the_families_of_hidden_extensions() -> None:
    """The first four rows of Table 10.1 stand for a family each: h_0 (x/rho^j) is not zero, one step of 16, 8, 4 and 4 coweights after the other."""
    for (s, f, c, source, _), step in zip(
        PRINTED["10.1"]["rows"], (16, 8, 4, 4), strict=False
    ):
        (x,) = terms(source)
        for d in range(c, DOC["coweights"][0] - 1, -step):
            assert any(
                k == x.rho for r in ROWS[s - x.rho, f, d] for _, _, k in r[7]
            ), (s, f, d)


def test_every_class_of_the_printed_adams_differentials_exists() -> None:
    for n in ("11.3", "11.4"):
        for *place, source, target in PRINTED[n]["rows"]:
            if (n, tuple(place)) in MISPRINTS:
                continue
            for x in terms(source) + terms(target):
                assert not x.kind or rows_with(x, x.place()), (n, place)


def test_two_points_that_the_paper_leaves_open() -> None:
    """Section 9, p. 31: gamma/tau^7 h_0^3 h_4^2 is not hit by d_9, since d_10 is the differential on gamma/(rho^10 tau) h_2 c_1. Theorem 10.8:
    there are hidden h_1-extensions from the degrees (29, 4, -2) and (29, 4, 6)."""
    (row,) = ROWS[22, 4, 7]
    assert row[4:6] == [10, ["g/t h2 c1"]]
    for c in (-2, 6):
        (x,), (y,) = ROWS[22, 4, c], ROWS[30, 5, c]
        assert [30, 0, 7] in x[8]
        assert name_of(y[5][0])[2] == Counter({"h_0": 3, "h_4": 2})


@pytest.fixture(scope="module")
def stages() -> list[list[R.Generator]]:
    return R.resolution(SMALL)


def test_the_e1_page_is_the_one_from_the_table_over_c(
    stages: list[list[R.Generator]],
) -> None:
    """Each class of E_1 that rho kills starts a tower or is the target of one differential. Their number is counted in the resolution over R, and
    from our table over C: gamma/tau^k x for x free over F2[tau], Q(tau^a y) for the others."""
    cone, places = C2.Cone(stages, SMALL), C2.Names().places
    found: Counter[tuple[int, int, int]] = Counter()
    for c in range(-9, 13):
        for f in range(len(stages) - 1):
            for b in cone.towers(f, c):
                found[b.stem, f, c] += 1
                if b.target:
                    found[b.target] += 1
    for p in set(found) | set(places):
        if p[0] + p[1] < SMALL - 1 and -8 <= p[2] <= 11:
            assert found[p] == places[p], p


def test_a_small_range_again(stages: list[list[R.Generator]]) -> None:
    """The stored towers whose end is inside a resolution to stem + filtration 34."""
    cone = C2.Cone(stages, SMALL)
    for (s, f, c), rows in ROWS.items():
        if s + f >= SMALL - 1 or any(
            r[4] is None or s + f + r[4] > SMALL for r in rows
        ):
            continue
        now = [b.length for b in cone.towers(f, c) if b.stem == s]
        assert now == [r[4] for r in rows], (s, f, c)


def test_negative_coweights_are_the_rho_torsion_over_r(
    stages: list[list[R.Generator]],
) -> None:
    """In coweight c <= -2 no generator is left out, and tau^64 does not matter: the towers are the rho-torsion of Ext over R in coweight c + 64, one
    filtration higher (a tower that ends at y is the summand of y; the differential lowers the coweight by 1)."""
    cone = C2.Cone(stages, SMALL)
    for c in (-2, -3, -5, -9):
        over_r = R.Cochains(stages, c + 1 + C2.PERIOD)
        for f in range(12):
            bars = Counter(
                (over_r.stem(f, g), r) for g, _, _, r in over_r.bars(f) if r
            )
            assert bars == Counter(
                (b.stem, b.length) for b in cone.towers(f, c) if b.target
            )


@pytest.mark.skipif(
    not os.environ.get("EXT_FULL"), reason="two minutes: EXT_FULL=1"
)
def test_the_file_is_what_the_program_writes() -> None:
    assert C2.FILE.read_text() == C2.dump(C2.table(R.resolution(C2.TOP)))


@cache
def counts() -> dict[tuple[int, int], tuple[int | None, int | None]]:
    return {(s, c): (r, n) for c, s, r, n in DOC["counts"]}


def test_the_groups_of_the_atlas_have_at_most_the_order_of_ext() -> None:
    """Every finite C2-equivariant stable stem of the atlas in the range, integral or completed at 2: at most one factor 2 for each class."""
    A, cells = real_atlas(), real_table()
    resolver = cell_resolver(A, cells, "C2")
    lengths: dict[tuple[int, int], set[int]] = defaultdict(set)
    for (aid, _, level), slot in cells.items():
        if A.kind(aid) != "c2_stable" or level != "sections":
            continue
        for c in slot["cands"]:
            s, w = c.source["s"], c.source["w"]
            loc = c.localization
            if (
                None in counts().get((s, s - w), (None, None))
                or (loc and loc.get("kind") != "completion")
                or c.status == "open_unknown"
            ):
                continue
            term = A.plain_term(str(c.plain)) if c.plain else None
            nf = term and T.normalize(term, A.voc, resolver)
            n = checks_ext.two_length(nf) if isinstance(nf, T.NF) else None
            if n is not None:
                lengths[s, s - w].add(n)
    equal = 0
    for at, ns in lengths.items():
        over_r, cone = counts()[at]
        assert over_r is not None and cone is not None
        assert len(ns) == 1 and max(ns) <= over_r + cone, (at, ns)
        equal += ns == {over_r + cone}
    assert len(lengths) >= 200 and equal >= 150
