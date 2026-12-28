"""Ext over A(2) over R (scripts/tables/ext_motivic_r_a2.py) against the tables of Emming, arXiv 2509.11266v2, and Ext over A(1)."""

from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "tables"))

import ext_motivic_r_a2 as A2  # noqa: E402

STORED = json.loads((ROOT / "data" / "ext" / "motivic-r-A2-2.json").read_text())
COWEIGHT = STORED["coweight_to"]
COUNT = {tuple(r[:4]): r[4] for r in STORED["rows"]}

# Table 8 (pp. 15-16), all 70 rows: degree (s, f, w) of x and the r with d_r(x) != 0
TABLE_8 = [
    (0, 0, -1, 1),
    (32, 7, 17, 1),
    (35, 7, 19, 1),
    (0, 0, -2, 2),
    (25, 5, 13, 2),
    (31, 8, 15, 2),
    (6, 2, 1, 3),
    (8, 4, 4, 3),
    (9, 4, 3, 3),
    (25, 5, 9, 3),
    (26, 6, 14, 3),
    (30, 6, 13, 3),
    (30, 6, 15, 3),
    (31, 8, 13, 3),
    (32, 7, 17, 3),
    (35, 7, 17, 3),
    (35, 7, 19, 3),
    (37, 8, 17, 3),
    (39, 9, 19, 3),
    (40, 8, 19, 3),
    (41, 10, 19, 3),
    (41, 10, 21, 3),
    (52, 11, 27, 3),
    (0, 0, -4, 4),
    (14, 6, 7, 4),
    (15, 3, 6, 4),
    (17, 6, 9, 4),
    (20, 7, 10, 4),
    (23, 7, 12, 4),
    (26, 6, 10, 4),
    (33, 8, 14, 4),
    (34, 10, 14, 4),
    (41, 12, 18, 4),
    (14, 4, 4, 5),
    (14, 4, 6, 5),
    (17, 4, 4, 5),
    (17, 4, 6, 5),
    (25, 8, 12, 5),
    (27, 7, 7, 5),
    (27, 7, 11, 5),
    (34, 9, 11, 5),
    (34, 9, 15, 5),
    (35, 10, 18, 5),
    (35, 11, 15, 5),
    (42, 13, 19, 5),
    (1, 1, -3, 6),
    (11, 5, 4, 6),
    (12, 3, 2, 6),
    (12, 3, 4, 6),
    (15, 3, 2, 6),
    (17, 6, 7, 6),
    (23, 7, 4, 6),
    (23, 7, 10, 6),
    (23, 9, 7, 6),
    (30, 6, 14, 6),
    (31, 8, 6, 6),
    (31, 11, 12, 6),
    (39, 12, 14, 6),
    (40, 8, 18, 6),
    (2, 2, -2, 7),
    (6, 2, -1, 7),
    (8, 3, 1, 7),
    (11, 5, -4, 7),
    (17, 6, -1, 7),
    (17, 6, 1, 7),
    (19, 9, 4, 7),
    (25, 10, 7, 7),
    (25, 10, 9, 7),
    (18, 4, 4, 8),
    (6, 2, -2, 10),
]


@pytest.mark.parametrize(("s", "f", "w", "r"), TABLE_8)
def test_table_8(s: int, f: int, w: int, r: int) -> None:
    """d_r(x) = rho^r y gives a generator y killed by rho^r, r - 1 stems above x and in the coweight one lower."""
    assert COUNT[s - w - 1, s - 1 + r, f + 1, r] >= 1


def test_a_smaller_run() -> None:
    top = 40
    want = [
        r
        for r in STORED["rows"]
        if r[1] + r[2] <= (top if r[3] else top - A2.EDGE)
    ]
    got = A2.rows(top, COWEIGHT)
    assert got == want


def test_free_part() -> None:
    """After inverting rho, Ext is the classical Ext over A(1), with stem and coweight t, tensored with F2[tau^8]."""
    a1 = Counter[tuple[int, int]]()
    for f in range(12):  # h0^f (f), a h0^f (4, f + 3), b = (8, 4), h1, h1^2
        for b in range(4):
            for s, g in [(0, 0), (4, 3)]:
                a1[s + 8 * b, g + f + 4 * b] += 1
    for b in range(4):
        a1[1 + 8 * b, 1 + 4 * b] += 1
        a1[2 + 8 * b, 2 + 4 * b] += 1
    free = Counter[tuple[int, int]]()
    for (c, _, f, r), n in COUNT.items():
        if r == 0:
            free[c, f] += n
    for c in range(13):
        for f in range(10):
            assert free[c, f] == sum(
                a1[c - 8 * k, f] for k in range(c // 8 + 1)
            ), (c, f)
