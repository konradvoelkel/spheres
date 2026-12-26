"""The edge of the classical Adams E_2 page at 2 (Adams, lectures of 1961, p. 61; Ravenel 2003, Theorem 3.4.5(a)) in the
large table: in filtration f the first class of positive stem stands in stem 2f - eps."""

from __future__ import annotations

import csv
import gzip
from pathlib import Path

TABLE = Path(__file__).parents[1] / "data/ext/motivic-c-large.csv.gz"


def edge(f: int) -> int:
    return 2 * f - (1, 1, 2, 3)[f % 4]


def test_the_edge_is_where_adams_put_it() -> None:
    first: dict[int, int] = {}
    with gzip.open(TABLE, "rt") as lines:
        for r in csv.DictReader(lines):
            f, stem = int(r["filtration"]), int(r["stem"])
            if r["tau_torsion"] == "" and stem > 0:
                first[f] = min(stem, first.get(f, stem))
    assert {f: first[f] for f in range(1, 91)} == {
        f: edge(f) for f in range(1, 91)
    }


def test_adams_s_own_form() -> None:
    # f(4n) = 12n-1, f(4n+1) = 12n+2, f(4n+2) = 12n+4, f(4n+3) = 12n+6 for t = stem + s; s = 1 is n = 0
    for s in range(1, 91):
        n, r = divmod(s, 4)
        assert edge(s) + s == 12 * n + (-1, 2, 4, 6)[r]
