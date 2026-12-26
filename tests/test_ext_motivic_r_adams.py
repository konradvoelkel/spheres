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


def test_the_orders_fit_the_stems_over_c() -> None:
    """0 -> coker(rho) -> pi over C -> ker(rho) -> 0 (Belmont-Isaksen, Corollary 3.8), with the rank of rho from the page and Table 14. In stems s <= 2c - 1 the group
    over C has the order of the classical stem."""
    classical = {14: 2, 15: 6, 16: 2, 17: 4, 18: 4, 19: 4, 20: 3, 21: 2}
    hidden = {(c, s): 0 for c in A.CELLS for s in range(40)}
    for c, s in [
        *[(7, 15), (7, 17), (8, 15), (8, 15), (10, 15), (10, 15)],
        *[(10, 23), (11, 15), (11, 17), (11, 18), (11, 23)],
    ]:
        hidden[c, s] += 1

    for c in range(8, 12):
        for s, log in classical.items():
            if s > 2 * c - 1:
                continue
            coker = ROWS[c, s][0] - ROWS[c, s + 1][1] - hidden[c, s + 1]
            ker = ROWS[c - 1, s][0] - ROWS[c - 1, s][1] - hidden[c - 1, s]
            assert coker + ker == log, (c, s)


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
