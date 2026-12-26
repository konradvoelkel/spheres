"""Products in Ext over R (scripts/tables/ext_motivic_r_products.py), and the groups that the Adams spectral sequence over R forces
(scripts/tables/ext_motivic_r_adams.py, scripts/tables/ext_motivic_r_groups.py) against the groups that the atlas has from C2."""

from __future__ import annotations

import json
import re
import sys
from functools import cache
from itertools import combinations
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import ext_motivic_r as R  # noqa: E402
import ext_motivic_r_adams as A  # noqa: E402
import ext_motivic_r_groups as G  # noqa: E402
import ext_motivic_r_products as P  # noqa: E402

DOC = json.loads(A.FILE.read_text())
ROWS = {(r[0], r[1]): r[2:] for r in DOC["rows"]}


def exponents(plain: str) -> list[int]:
    out: list[int] = []
    for q, k in re.findall(r"Z/(\d+)\)?(?:\^(\d+))?", plain):
        out += [int(q).bit_length() - 1] * int(k or 1)
    return sorted(out, reverse=True)


@cache
def atlas_groups(names: tuple[str, ...]) -> dict[tuple[int, int], list[int]]:
    """By coweight and stem."""
    text = (ROOT / "data" / "atlas.yaml").read_text()
    out = {}
    for name in names:
        item = text.split(f"  - id: {name}\n")[1].split("\n  - id: ")[0]
        for s, w, plain in re.findall(
            r"source: \{s: (-?\d+), w: (-?\d+)\}, value: \{latex: [^ ]+, plain: ([^}]*)\}",
            item.replace("\n        value:", ", value:"),
        ):
            if "Z_2" not in plain and "?" not in plain:
                out[int(s) - int(w), int(s)] = exponents(plain)
    return out


# stem, filtration, weight; P is the operator
GENERATOR = {
    "rho": (-1, 0, -1),
    "t": (0, 0, -1),
    "P": (8, 4, 4),
    "h0": (0, 1, 0),
    "h1": (1, 1, 1),
    "h2": (3, 1, 2),
    "h3": (7, 1, 4),
    "h4": (15, 1, 8),
    "c0": (8, 3, 5),
    "c1": (19, 3, 11),
    "d0": (14, 4, 8),
    "e0": (17, 4, 10),
    "f0": (18, 4, 10),
    "g": (20, 4, 12),
    "i": (23, 7, 12),
    "j": (26, 7, 14),
    "k": (29, 7, 16),
}


def degrees_of(text: str) -> set[tuple[int, ...]]:
    """The degrees of the monomials of a name such as `rho^4 (f0 or t h1^3 h4) + t e0`."""
    out = set()
    for front, inner, plain in re.findall(
        r"([^()+]*)\(([^()]*)\)|([^()+]+)", text.replace(" + ", "+")
    ):
        for monomial in inner.split(" or ") if inner else [plain]:
            total = [0, 0, 0]
            for factor in (front + " " + monomial).split():
                name, _, power = factor.partition("^")
                for i, x in enumerate(GENERATOR[name]):
                    total[i] += x * int(power or 1)
            out.add(tuple(total))
    return out


def test_the_differentials_have_the_right_degrees() -> None:
    """The class lies in its place, the value one stem back and r filtrations up, in the same weight."""
    column = {c: i for i, c in enumerate(DOC["differential_columns"])}
    for row in DOC["differentials"]:
        r, c, s, f = (
            row[column[x]] for x in ("page", "coweight", "stem", "filtration")
        )
        assert degrees_of(row[column["class"]]) == {(s, f, s - c)}, row
        assert degrees_of(row[column["value"]]) == {(s - 1, f + r, s - c)}, row
    assert {r[0] for r in DOC["differentials"]} == {2, 3}


def test_nothing_is_cut_off() -> None:
    """Which torsion classes of Ext the bounds of the program leave out, in the cells of the groups and in those that a differential joins to them. A bar
    from y to rho^r x is a summand of Ext in the stems of y to that of x, one filtration above y."""
    text = (ROOT / "data" / "ext" / "motivic-r-2.json").read_text()
    bars = [
        (s - w - 1, s, s - 1 + r, f + 1)
        for s, f, w, r, _ in json.loads(text)["rows"]
    ]

    def classes(c: int, s: int) -> set[tuple[int, int]]:
        """Stem and filtration of the generators."""
        return {(t, f) for d, low, t, f in bars if d == c and low <= s <= t}

    def lost(c: int, s: int) -> set[tuple[int, int]]:
        return {
            (t, f) for t, f in classes(c, s) if t + f > A.TOTAL or f > A.LAST
        }

    assert max(f for x in ROWS for _, f in classes(*x)) == 13
    assert not any(lost(*x) for x in ROWS)
    # a differential into one of the cells comes from filtration <= 11
    for c, s in ROWS:
        assert all(f > 11 for _, f in lost(c + 1, s + 1)), (c, s)
    # a differential out of one of the cells
    out = {(c, s) for c, s in ROWS if s > 1 and lost(c - 1, s - 1)}
    assert out == {(8, 22), (8, 23), (8, 24)}
    assert not any(classes(*x) for x in out)


BLIND = ("r_stems_by_realization", "r_stems_12_13_by_realization")


def test_the_known_groups_come_out() -> None:
    """The blind test: in every cell that the atlas has from C2, the known group is among the possible ones; in 92 of 95 it is the only one."""
    known = {k: v for k, v in atlas_groups(BLIND).items() if k in ROWS}
    known[7, 15] = [6, 3, 3, 1, 1]  # motivic_stable_pi_15_8_r
    assert len(known) == 95
    for cell, group in known.items():
        order, _, possible, _ = ROWS[cell]
        assert order == sum(group), cell
        assert group in possible, cell
    several = {cell for cell in known if len(ROWS[cell][2]) > 1}
    assert several == {(7, 12), (7, 13), (7, 14)}


# the rows of Table 14 by coweight and stem of the source; none of them has a multiple by rho
HIDDEN_RHO = [
    *[(7, 15), (7, 17), (8, 15), (8, 15), (10, 15), (10, 15)],
    *[(10, 23), (11, 15), (11, 17), (11, 18), (11, 23)],
]


def rank_of_rho(c: int, s: int) -> int:
    """The logarithm of the order of the image of rho on the group."""
    rank: int = ROWS[c, s][1]
    return rank + HIDDEN_RHO.count((c, s))


@cache
def over_c() -> dict[tuple[int, int], tuple[int, ...]]:
    """The groups over C in the stems 1 to 22 by coweight and stem, to coweight 11; 0 is left out."""
    text = (ROOT / "data" / "ext" / "motivic-c-adams-2.json").read_text()
    return {
        (s - w, s): tuple(sorted(group, reverse=True))
        for s, some in json.loads(text)["rows"]
        for first, last, group in some
        for w in range(s - 11 if last is None else max(last, s - 11), first + 1)
    }


def test_the_orders_fit_the_stems_over_c() -> None:
    """0 -> coker(rho) -> pi over C -> ker(rho) -> 0 (Belmont-Isaksen, Corollary 3.8), with the rank of rho from the page and Table 14. A row that Table 14
    leaves out would make the left side too small."""
    seen = 0
    for c, s in ROWS:
        if {(c, s + 1), (c - 1, s)} <= set(ROWS) and s <= 22:
            coker = ROWS[c, s][0] - rank_of_rho(c, s + 1)
            ker = ROWS[c - 1, s][0] - rank_of_rho(c - 1, s)
            assert coker + ker == sum(over_c().get((c, s), ())), (c, s)
            seen += 1
    assert seen == 124


@cache
def partitions(n: int, largest: int = 99) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    return [
        (k, *rest)
        for k in range(min(n, largest), 0, -1)
        for rest in partitions(n - k, k)
    ]


@cache
def is_extension(
    whole: tuple[int, ...], sub: tuple[int, ...], quotient: tuple[int, ...]
) -> bool:
    """Whether a finite abelian 2-group of the type `whole` has a subgroup of the type `sub` with this quotient: whether the Littlewood-Richardson
    coefficient is not 0 (Hall). Looks for a skew tableau, row by row from the right."""
    if sum(whole) != sum(sub) + sum(quotient) or len(sub) > len(whole):
        return False
    inner = sub + (0,) * (len(whole) - len(sub))
    if any(a < b for a, b in zip(whole, inner, strict=True)):
        return False
    places = [
        (i, j)
        for i, n in enumerate(whole)
        for j in range(n - 1, inner[i] - 1, -1)
    ]
    filled: dict[tuple[int, int], int] = {}
    count = [len(whole) * 99, *(0 for _ in quotient)]

    def fill(k: int) -> bool:
        if k == len(places):
            return True
        i, j = places[k]
        for v in range(
            filled.get((i - 1, j), 0) + 1,
            filled.get((i, j + 1), len(quotient)) + 1,
        ):
            if count[v] < quotient[v - 1] and count[v - 1] > count[v]:
                count[v] += 1
                filled[i, j] = v
                done = fill(k + 1)
                count[v] -= 1
                del filled[i, j]
                if done:
                    return True
        return False

    return fill(0)


def fits_over_c(groups: dict[tuple[int, int], list[tuple[int, ...]]]) -> bool:
    """Whether images, kernels and cokernels of rho can be chosen that fit the groups over R and over C, as far as one pair at a time shows. Uses the
    orders and Table 14, and none of the rules."""
    cells = [(c, s) for c, s in groups if (c, s + 1) in groups]
    image = {(c, s): partitions(rank_of_rho(c, s + 1)) for c, s in cells}
    coker = {
        (c, s): partitions(ROWS[c, s][0] - rank_of_rho(c, s + 1))
        for c, s in cells
    }
    ker = {
        (c, s): partitions(ROWS[c, s][0] - rank_of_rho(c, s)) for c, s in groups
    }
    some = [
        (ker, (c, s + 1), image, (c, s), groups[c, s + 1]) for c, s in cells
    ]
    some += [(image, x, coker, x, groups[x]) for x in cells]
    some += [
        (coker, (c, s), ker, (c - 1, s), [over_c().get((c, s), ())])
        for c, s in cells
        if (c - 1, s) in groups and s <= 22
    ]
    changed = True
    while changed:
        changed = False
        for first, x, second, y, whole in some:
            pairs = [
                (p, q)
                for p in first[x]
                for q in second[y]
                if any(is_extension(g, p, q) for g in whole)
            ]
            left, right = {p for p, _ in pairs}, {q for _, q in pairs}
            if len(left) < len(first[x]) or len(right) < len(second[y]):
                changed = True
                first[x], second[y] = sorted(left), sorted(right)
            if not pairs:
                return False
    return True


def test_the_groups_fit_the_groups_over_c() -> None:
    """The long exact sequence of rho as a test of the groups, not only of their orders; three wrong groups fail."""
    groups = {x: [tuple(g) for g in r[2]] for x, r in ROWS.items()}
    assert fits_over_c(groups)
    for x, wrong in {
        (8, 15): (2, 1, 1, 1),
        (9, 19): (3, 2, 1, 1, 1),
        (11, 20): (4, 2, 1, 1, 1),
    }.items():
        assert sum(wrong) == ROWS[x][0]
        assert not fits_over_c(groups | {x: [wrong]}), x


def test_the_classical_stems_of_rule_6() -> None:
    """Their orders against E_infinity in `low-stems-2.json`; coweight 11 also uses that the group is cyclic."""
    low = json.loads((ROOT / "data" / "ext" / "low-stems-2.json").read_text())
    for stem, group in G.CLASSICAL.items():
        assert sum(group) == sum(r[0] == stem for r in low["rows"]), stem


@pytest.fixture(scope="module")
def small() -> P.Algebra:
    return P.Algebra(P.Resolution(30), 9, 9, 25)


def test_products_commute_and_agree_with_h0_and_h1(small: P.Algebra) -> None:
    """The chain maps against the products by h_0 and h_1 of `ext_motivic_r.py`, and x y against y x."""
    for (c, s, f, _), (x, _) in small.classes.items():
        if s + f > 23:
            continue
        for i, h in ((0, (0, 0, 1, 0)), (1, (0, 1, 1, 0))):
            g = small.basis[c].groups
            y = small.maps[h].times(x, f, c) ^ g.product(i, x, f)
            assert not R.Reduced(g.boundaries(f + 1, s + i)).rest(y)
    seen = 0
    for a, b in combinations(small.maps, 2):
        c, s, f = a[0] + b[0], a[1] + b[1], a[2] + b[2]
        if c <= 9 and s + f <= 25:
            y = small.maps[a].times(small.classes[b][0], b[2], b[0])
            z = small.maps[b].times(small.classes[a][0], a[2], a[0])
            zero = R.Reduced(small.basis[c].groups.boundaries(f, s))
            assert not zero.rest(y ^ z), (a, b)
            seen += zero.rest(y) != 0
    assert seen > 50


def test_printed_relations(small: P.Algebra) -> None:
    """Relations of Belmont and Isaksen between products that the rho-Bockstein spectral sequence hides."""
    adams = A.Adams(small)
    for left, right in {
        "h1 th2^2": "r c0",  # Table 8
        "h1 t2h2": "r^2 th2^2",  # Table 8
        "t2h2 c0": "r^3 d0",  # Lemma 7.19
        "h1 t2h2 th2^2": "r^4 d0",  # Lemma 7.12
    }.items():
        assert adams.read(left) == adams.read(right), left
        assert adams.read(left)[0]
    # Lemma 7.18; t^4 h3 is defined up to rho^8 h4, which this sees
    v, d = adams.read("h1 h1 t4h3 + t2h2 t2h2 h2")
    assert v == adams.read("r^5 th0h3^2")[0]
    assert d == (7, 9, 3)


def test_the_class_of_tau_eta(small: P.Algebra) -> None:
    """Rule 8 takes the first class of this degree: the one that rho^2 kills."""
    adams = A.Adams(small)
    v, d = adams.read("th1")
    assert (d, v) == G.TAU_ETA
    assert adams.read("r^2 th1")[0] == 0
    assert adams.read("r^4 h2")[0]


def test_the_groups_that_the_atlas_enters() -> None:
    """`r_stems_adams_8_11` has the cells of the coweights 8 to 11 from stem 14 on, each with one possibility."""
    cells = atlas_groups(("r_stems_adams_8_11",))
    assert set(cells) == {x for x in ROWS if x[0] >= 8 and x[1] >= 14}
    for cell, group in cells.items():
        assert ROWS[cell][2] == [group], cell
