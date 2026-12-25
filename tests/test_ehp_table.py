"""The orders of the 2-primary unstable groups through the 19-stem against the EHP spectral sequence of Behrens (2012)."""

from __future__ import annotations

from math import log2, prod
from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_plain

ROOT = Path(__file__).parents[1]

# Table 6.5.4 (arXiv 1009.1125v2, pp. 63-65), column by column. "2*1<2" is a class of order 2^2 in filtration 1 that is
# hit from filtration 2; without "<" the class survives to the stable stem. The lines between infinite cyclic groups are
# left out. A final "+" marks the two lines that Table 6.5.4 leaves out and Table 6.5.1 (p. 60) has.
TABLE = {
    1: "1",
    2: "1",
    3: "1 2 3",
    4: "2*1<2 2<4 3<5",
    5: "1<2 2<4 3<5",
    6: "1<2 3 2*3<4",
    7: "4 5 6 7",
    8: "2 5 2*5<6 6<8 7<9",
    9: "1 2 3 6<8 7<9",
    10: "1<8 1 2<9 3*3<4 4<10 7<11 2*7<8",
    11: "1 1<2 1<2 2<4 2 2<4 3<6 3<5 3<4 4 5<9",
    12: "2*1<2 1<2 1<2 2<4 2<4 3<5 3<6 3<5 3<4 3*5<6 2*9<10 10<12 11<13",
    13: "1<2 1<2 2<4 3<4 3<5 3<4 3<4 4<8 7<11 10<12 11<13",
    14: "1<2 2<4 3<13 2*3<4 3<5 5<9 5<14 6<15 6 7 3*7<8 2*11<12",
    15: "1<2 2 4 5 6<8 6<8 6 7<9 7<10 8 12",
    16: "1<8 2 3<4 2*5<6+ 5<8 6<8 7<9 7<9 7<10 3*9<10 13 2*13<14 14<16 15<17",
    17: "1 1<4 2<4 2 3<4 3<5 3<4 3<4 3 5<6 6<8 7<9 11 14<16 15<17",
    18: "1<8 1 1<2 1<2 2<4 2<9 3<5 3*3<4 3<4 3<4 4<10 5<6 7<12 2*7<8 9 9<16 10 10<17 3*11<12+ 11 12<18 15<19 2*15<16",
    19: "1 1<2 1<2 1<2 2<4 2 3<4 3<6 3<4 3<4 4 5 5<6 5<6 5<6 10<12 10<12 11<13 11<14 13<17",
}


def exponent(k: int, n: int, printed: bool = False) -> int:
    """The 2-exponent of the order of pi_(n+k)(S^n): on S^n live the filtrations below n."""
    total = 0
    for word in TABLE[k].split():
        if printed and word.endswith("+"):
            continue
        size, _, rest = word.rstrip("+").rpartition("*")
        target, _, source = rest.partition("<")
        if int(target) < n and (not source or int(source) >= n):
            total += int(size or 1)
    return total


@pytest.fixture(scope="module")
def orders() -> dict[tuple[int, int], list[int]]:
    data: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    out: dict[tuple[int, int], list[int]] = {
        (k, n): [] for k in TABLE for n in range(2, k + 3)
    }
    for t in data["element_tables"]:
        if not t["id"].startswith("unstable_elements_stem"):
            continue
        for e in t["elements"]:
            n = e["target"]["n"]
            key = (e["source"]["i"] - n, n)
            if e.get("basis") and key in out:
                out[key].append(
                    0 if e["order"] == "infinite" else int(e["order"])
                )
    return out


def test_orders_are_those_of_the_ehp_table(
    orders: dict[tuple[int, int], list[int]],
) -> None:
    finite = {
        key: round(log2(prod(o))) for key, o in orders.items() if 0 not in o
    }
    assert len(finite) == 199
    assert finite == {(k, n): exponent(k, n) for k, n in finite}


def test_the_two_lines_missing_in_print(
    orders: dict[tuple[int, int], list[int]],
) -> None:
    """Erratum `behrens_2012_table_6_5_4`."""
    wrong = {
        key: (exponent(*key, printed=True), round(log2(prod(o))))
        for key, o in orders.items()
        if 0 not in o and exponent(*key, printed=True) != round(log2(prod(o)))
    }
    assert wrong == {(16, 6): (3, 5), (18, 12): (7, 10)}
