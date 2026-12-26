"""Products in Ext over R (scripts/tables/ext_motivic_r_products.py), and the groups that the Adams spectral sequence over R forces
(scripts/tables/ext_motivic_r_adams.py) against the groups that the atlas has from C2."""

from __future__ import annotations

import json
import re
import sys
from functools import cache
from itertools import combinations
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import ext_motivic_r as R  # noqa: E402
import ext_motivic_r_adams as A  # noqa: E402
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


BLIND = ("r_stems_by_realization", "r_stems_12_13_by_realization")


def test_the_known_groups_come_out() -> None:
    """The blind test: in every cell that the atlas has from C2, the group without further extensions is the known one, and it is among the possible."""
    known = {k: v for k, v in atlas_groups(BLIND).items() if k in ROWS}
    known[7, 15] = [6, 3, 3, 1, 1]  # motivic_stable_pi_15_8_r
    assert len(known) == 95
    forced = 0
    for cell, group in known.items():
        order, _, plain, possible, _ = ROWS[cell]
        assert order == sum(group), cell
        assert plain == group, cell
        assert not possible or group in possible, cell
        forced += possible == [group]
    assert forced == 71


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


def test_the_group_of_a_presentation() -> None:
    assert A.group([0, 0]) == (1, 1)
    assert A.group([0b10, 0]) == (2,)
    assert A.group([0b110, 0, 0]) == (2, 1)
    assert A.group([0b010, 0b100, 0]) == (3,)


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


def test_the_groups_that_the_atlas_enters() -> None:
    """`r_stems_adams_8_11` has the groups with one possibility, `r_stems_adams_8_11_orders` orders where there are several or too many."""
    text = (ROOT / "data" / "atlas.yaml").read_text()
    item = "".join(
        text.split(f"  - id: {name}\n")[1].split("\n  - id: ")[0]
        for name in ("r_stems_adams_8_11", "r_stems_adams_8_11_orders")
    )
    cells: dict[tuple[int, int], Any] = {}
    for s, w, rest in re.findall(
        r"source: \{s: (-?\d+), w: (-?\d+)\},? *\n? *value: (.*)", item
    ):
        cells[int(s) - int(w), int(s)] = rest
    assert len(cells) == 46
    for cell, rest in cells.items():
        order, _, _, possible, _ = ROWS[cell]
        if "log_min" in rest:
            assert len(possible) != 1
            assert f"log_min: {order}, log_max: {order}" in rest
        else:
            plain = re.search(r"plain: ([^}]*)\}", rest)
            assert plain
            assert possible == [exponents(plain[1])]
