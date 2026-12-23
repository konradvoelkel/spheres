"""The cofibre of tau (`data/ext/mod-tau-2.json`) and those of 2, eta and nu modulo tau, against the table over C and each other."""

from __future__ import annotations

import csv
import gzip
import json
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import pytest

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"
DATA: dict[str, Any] = json.loads((EXT / "mod-tau-2.json").read_text())
ROWS: list[list[Any]] = DATA["rows"]
SHIFT = ((0, 0), (1, 1), (3, 2))
SMALL: dict[str, dict[str, Any]] = {
    x: json.loads((EXT / f"mod-tau-cofibre-{x}.json").read_text())
    for x in ("2", "eta", "nu")
}
ALL = [DATA, *SMALL.values()]
every = pytest.mark.parametrize("data", ALL, ids=["sphere", *SMALL])
small = pytest.mark.parametrize("name", SMALL)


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


@every
def test_names_are_independent(data: dict[str, Any]) -> None:
    for key, names in by_degree(data).items():
        pivots: dict[str, frozenset[str]] = {}
        for x in names:
            while x and max(x) in pivots:
                x ^= pivots[max(x)]
            assert x, key
            pivots[max(x)] = x


def by_degree(
    data: dict[str, Any],
) -> dict[tuple[int, int, int], list[frozenset[str]]]:
    out = defaultdict(list)
    for n, f, w, name, *_ in data["rows"]:
        out[n, f, w].append(frozenset(name.split("+")))
    return out


@every
def test_differentials_and_products_have_the_right_degrees(
    data: dict[str, Any],
) -> None:
    rows = data["rows"]
    targets = []
    for n, f, w, _, *products, page, target, _, _ in rows:
        for (dn, dw), terms in zip(SHIFT, products, strict=True):
            assert all(rows[t][:3] == [n + dn, f + 1, w + dw] for t in terms)
        assert (page == 0) == (target is None)
        if page:
            assert page >= 2 and rows[target][:3] == [n - 1, f + page, w]
            assert rows[target][7] == 0  # a target supports nothing
            targets.append(target)
    assert len(targets) == len(set(targets))


@every
def test_d2_commutes_with_the_products(data: dict[str, Any]) -> None:
    """d_2(h x) = h d_2(x), for h = h_0, h_1, h_2; a check that uses nothing of how the basis was found."""
    rows = data["rows"]
    d2 = [{r[8]} if r[7] == 2 else set() for r in rows]
    compared = 0
    for k, row in enumerate(rows):
        for i in range(3):
            if row[0] + SHIFT[i][0] > DATA["last_stem"]:
                continue
            left: set[int] = set()
            for t in row[4 + i]:
                left ^= d2[t]
            right: set[int] = set()
            for t in d2[k]:
                right ^= set(rows[t][4 + i])
            assert left == right, (row, i)
            compared += bool(left)
    # few for S/2, where most products lie in the towers left out; the map to the top cell is the stronger test there
    assert compared >= 10


def test_known_differentials() -> None:
    """d_2(h_4) = h_0 h_3^2, d_3(h_0 h_4) = h_0 d_0, and h_3^2, d_0 survive."""
    at = {tuple(r[:3]): r for r in ROWS}
    h4 = at[15, 1, 8]
    assert h4[7] == 2 and ROWS[h4[8]][:3] == [14, 3, 8]
    h0h4 = ROWS[h4[4][0]]
    assert h0h4[7] == 3 and ROWS[h0h4[8]][:3] == [14, 5, 8]
    assert at[14, 2, 8][7] == at[14, 4, 8][7] == 0


def cells(name: str) -> list[tuple[frozenset[str], frozenset[str]]]:
    """For each row of a small complex its parts on the bottom and the top cell, as sums of rows N or multiples N^k."""
    out = []
    for r in SMALL[name]["rows"]:
        bottom: set[str] = set()
        top: set[str] = set()
        for t in r[3].split("+"):
            (bottom if t[0] == "b" else top).symmetric_difference_update(
                t[1:].split("/")
            )
        out.append((frozenset(bottom), frozenset(top)))
    return out


def degree(name: str) -> tuple[int, int, int]:
    row, k = (*map(int, name.split("^")), 0)[:2]
    n, f, w = ROWS[row][:3]
    return n + k, f + k, w + k


@small
def test_the_cells_have_the_right_degrees(name: str) -> None:
    n0, w0 = SMALL[name]["top_cell"]
    for r, (bottom, top) in zip(SMALL[name]["rows"], cells(name), strict=True):
        assert all(degree(x) == (r[0], r[1], r[2]) for x in bottom)
        assert all(degree(x) == (r[0] - n0, r[1], r[2] - w0) for x in top)


@small
def test_the_map_to_the_top_cell_commutes_with_d2(name: str) -> None:
    """d_2 on the cofibre of tau and on the small complex come from different matrices."""
    compared = 0
    parts = cells(name)
    for k, r in enumerate(SMALL[name]["rows"]):
        left: set[str] = set()
        for x in parts[k][1]:
            row, _, power = x.partition("^")
            if ROWS[int(row)][7] == 2:
                target = ROWS[int(row)][8]
                left ^= {f"{target}^{power}" if power else str(target)}
        right = parts[r[8]][1] if r[7] == 2 else frozenset()
        assert left == right, r
        compared += bool(left)
    assert compared > 50


@small
def test_the_first_classes(name: str) -> None:
    """The unit of the top cell does not lift; what lifts first is known."""
    n0, w0 = SMALL[name]["top_cell"]
    dimension = {k: len(v) for k, v in by_degree(SMALL[name]).items()}
    assert dimension[0, 0, 0] == 1
    # v_1 on the cofibre of 2, 2 on the top cell of eta, 4 on that of nu
    unit = {"2": (2, 1, 1), "eta": (2, 1, 1), "nu": (4, 2, 2)}[name]
    assert dimension[unit] == 1
    assert (n0, 0, w0) not in dimension


@every
def test_what_is_not_proved_is_marked(data: dict[str, Any]) -> None:
    """To stem 94 every differential is known; the one class in stem 95 and the one after it are marked."""
    marked = [r for r in data["rows"] if r[10] is not None]
    assert all(r[7] == 0 and r[10] == 14 and r[0] >= 95 for r in marked)
    assert len(marked) <= 1
