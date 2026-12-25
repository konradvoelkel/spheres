"""The printed tables over R (data/ext/motivic-r-belmont-isaksen.json): every monomial has the degree its place asks for."""

from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
DOC = json.loads((ROOT / "data/ext/motivic-r-belmont-isaksen.json").read_text())
TABLES = {t["table"]: t for t in DOC["tables"]}

# stem, filtration, weight; P is the operator, which adds (8, 4, 4)
DEGREE = {
    r"\rho": (-1, 0, -1),
    r"\tau": (0, 0, -1),
    "P": (8, 4, 4),
    "h_0": (0, 1, 0),
    "h_1": (1, 1, 1),
    "h_2": (3, 1, 2),
    "h_3": (7, 1, 4),
    "h_4": (15, 1, 8),
    "c_0": (8, 3, 5),
    "c_1": (19, 3, 11),
    "d_0": (14, 4, 8),
    "e_0": (17, 4, 10),
    "f_0": (18, 4, 10),
    "g": (20, 4, 12),
    "i": (23, 7, 12),
    "j": (26, 7, 14),
}
type Trideg = tuple[int, int, int]


def one(term: str) -> Trideg:
    term = term.replace(r"(\tau h_1)^2", r"\tau^2 h_1^2").replace(r"\cdot", " ")
    total = [0, 0, 0]
    for factor in term.split():
        m = re.fullmatch(r"(\\?[a-zP]+(?:_\d)?)(?:\^\{?(\d+)\}?)?", factor)
        assert m, factor
        for i, x in enumerate(DEGREE[m[1]]):
            total[i] += x * int(m[2] or 1)
    return total[0], total[1], total[2]


def degree(text: str) -> Trideg:
    found = {one(t) for t in text.split(" + ")}
    assert len(found) == 1, text
    return found.pop()


def rows(n: int) -> list[dict[str, str | int]]:
    t = TABLES[n]
    return [dict(zip(t["columns"], r, strict=True)) for r in t["rows"]]


def test_the_sizes_are_those_of_the_paper() -> None:
    sizes = {n: len(t["rows"]) for n, t in TABLES.items()}
    adams = {12: 10, 13: 3, 14: 11, 15: 5, 16: 7, 17: 10}
    assert sizes == {4: 7, 5: 55, 7: 47, 8: 28} | adams


def test_the_misprint_has_the_wrong_degree() -> None:
    (m,) = DOC["misprints"]
    place = tuple(m["place"])
    assert degree(m["printed"]) != place == degree(m["entered"])
    assert [
        r["source"]
        for r in rows(m["table"])
        if r["weight"] == place[2] and r["stem"] == place[0]
    ] == [m["entered"]]


def test_the_periodic_differentials_agree_with_the_long_table() -> None:
    """Table 5 has those of Table 4 but one, a product that is no generator."""
    both = {tuple(r) for r in TABLES[4]["rows"]}
    assert [r[3] for r in both - {tuple(r) for r in TABLES[5]["rows"]}] == [
        "P c_0 d_0"
    ]


@pytest.mark.parametrize("n", sorted(TABLES))
def test_the_degrees(n: int) -> None:
    t = TABLES[n]
    for r in rows(n):
        s, f, w = place = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        assert degree(str(r["source"])) == place, r
        assert s - w <= t["coweight_to"], r
        s1, f1, w1 = degree(str(r["target"]))
        kind = t["kind"]
        if t["spectral_sequence"] == "rho_bockstein":
            if kind == "differential":  # printed without rho^r
                k = int(r["page"])
                assert (s1, f1, w1) == (s - 1 + k, f + 1, w + k), r
            else:
                up = 0 if kind == "h0" else 1
                assert (s1, f1, w1) == (s + up, f + 1, w + up), r
        elif kind == "differential":
            assert (s1, f1, w1) == (s - 1, f + t["page"], w), r
        else:
            up, more = {"rho": (-1, 0), "h": (0, 1), "eta": (1, 1)}.get(
                kind, (0, 0)
            )
            assert (s1, w1) == (s + up, w + up), r
            assert f1 > f + more, r  # hidden
