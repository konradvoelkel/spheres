"""`data/ext/mod-tau-2.json`, the cofibre of tau, against the table over C in the repository and against itself."""

from __future__ import annotations

import csv
import gzip
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"
DATA: dict[str, Any] = json.loads((EXT / "mod-tau-2.json").read_text())
ROWS: list[list[Any]] = DATA["rows"]
SHIFT = ((0, 0), (1, 1), (3, 2))


def test_classes_come_from_the_table_over_c() -> None:
    """Each name is a class over C in the right degree, and together with the towers left out the number of classes is right."""
    kill: dict[tuple[int, int, int, str], int | None] = {}
    with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as file:
        for r in csv.DictReader(file):
            m = int(r["tau_torsion"]) if r["tau_torsion"] else None
            kill[
                int(r["stem"]),
                int(r["filtration"]),
                int(r["weight"]),
                r["index"],
            ] = m
    dimension: Counter[tuple[int, int, int]] = Counter()
    for (n, f, w, _), m in kill.items():
        dimension[n, f, w] += 1
        if m is not None:
            dimension[n + 1, f - 1, w - m] += 1
    last = DATA["last_stem"]
    tower = max(r[1] for r in ROWS if r[0] == 0)
    total = sum(
        d
        for (n, f, _), d in dimension.items()
        if n <= last and (n or f <= tower)
    )
    assert total == DATA["classes"] == len(ROWS) + DATA["classes_left_out"]
    shown = Counter((n, f, w) for n, f, w, *_ in ROWS)
    assert all(k <= dimension[key] for key, k in shown.items())
    for n, f, w, name, *_ in ROWS:
        for part in name.split("+"):
            if part[0] == "i":
                assert (n, f, w, part[1:]) in kill
            else:
                assert any(
                    kill.get((n - 1, f + 1, w + m, part[1:])) == m
                    for m in range(1, 40)
                )


def test_names_are_independent() -> None:
    for key, names in by_degree().items():
        pivots: dict[str, frozenset[str]] = {}
        for x in names:
            while x and max(x) in pivots:
                x ^= pivots[max(x)]
            assert x, key
            pivots[max(x)] = x


def by_degree() -> dict[tuple[int, int, int], list[frozenset[str]]]:
    out = defaultdict(list)
    for n, f, w, name, *_ in ROWS:
        out[n, f, w].append(frozenset(name.split("+")))
    return out


def test_differentials_and_products_have_the_right_degrees() -> None:
    targets = []
    for n, f, w, _, *products, page, target, _ in ROWS:
        for (dn, dw), terms in zip(SHIFT, products, strict=True):
            assert all(ROWS[t][:3] == [n + dn, f + 1, w + dw] for t in terms)
        assert (page == 0) == (target is None)
        if page:
            assert page >= 2 and ROWS[target][:3] == [n - 1, f + page, w]
            assert ROWS[target][7] == 0  # a target supports nothing
            targets.append(target)
    assert len(targets) == len(set(targets))


def test_d2_commutes_with_the_products() -> None:
    """d_2(h x) = h d_2(x), for h = h_0, h_1, h_2; a check that uses nothing of how the basis was found."""
    d2 = [{r[8]} if r[7] == 2 else set() for r in ROWS]
    compared = 0
    for k, row in enumerate(ROWS):
        for i in range(3):
            if row[0] + SHIFT[i][0] > DATA["last_stem"]:
                continue
            left: set[int] = set()
            for t in row[4 + i]:
                left ^= d2[t]
            right: set[int] = set()
            for t in d2[k]:
                right ^= set(ROWS[t][4 + i])
            assert left == right, (row, i)
            compared += bool(left)
    assert compared > 100


def test_known_differentials() -> None:
    """d_2(h_4) = h_0 h_3^2, d_3(h_0 h_4) = h_0 d_0, and h_3^2, d_0 survive."""
    at = {tuple(r[:3]): r for r in ROWS}
    h4 = at[15, 1, 8]
    assert h4[7] == 2 and ROWS[h4[8]][:3] == [14, 3, 8]
    h0h4 = ROWS[h4[4][0]]
    assert h0h4[7] == 3 and ROWS[h0h4[8]][:3] == [14, 5, 8]
    assert at[14, 2, 8][7] == at[14, 4, 8][7] == 0
