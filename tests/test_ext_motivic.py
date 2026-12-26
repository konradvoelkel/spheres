"""The Ext tables over the classical and the C-motivic Steenrod algebra (`scripts/tables/ext_motivic.py`, `data/ext/`)."""

from __future__ import annotations

import collections
import hashlib
import json
import os
import sys
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import ext_motivic as em  # noqa: E402
from ext_certificate import Resolution  # noqa: E402

DATA = ROOT / "data" / "ext"
FAST = 30


def load(name: str) -> dict[str, Any]:
    out: dict[str, Any] = json.loads((DATA / name).read_text(encoding="utf-8"))
    return out


def motivic() -> dict[str, Any]:
    return load("motivic-c-2.json")


def classical() -> dict[str, Any]:
    return load("classical-2.json")


def upto(
    table: dict[str, Any], tmax: int, motivic_rows: bool
) -> list[tuple[Any, ...]]:
    """The rows with stem + f <= tmax, with products renumbered, to compare tables of different range."""
    rows = table["rows"]
    keep = [n for n, r in enumerate(rows) if r[0] + r[1] <= tmax]
    new = {n: k for k, n in enumerate(keep)}
    first = 5 if motivic_rows else 3
    out = []
    for n in keep:
        r = rows[n]
        prods = [
            [[new[row], p] for row, p in r[first + h] if row in new]
            for h in range(3)
        ]
        out.append((*r[:first], *prods))
    return out


@pytest.fixture(scope="module")
def fast_table() -> dict[str, Any]:
    return em.motivic_table(FAST)


def test_the_stored_rows_match_their_checksum() -> None:
    for name in ("classical-2.json", "motivic-c-2.json"):
        t = load(name)
        digest = hashlib.sha256(
            json.dumps(t["rows"], separators=(",", ":")).encode()
        ).hexdigest()
        assert digest == t["rows_sha256"], name


def test_the_files_are_what_the_program_writes_in_a_short_range(
    fast_table: dict[str, Any],
) -> None:
    assert upto(motivic(), FAST, True) == upto(fast_table, FAST, True)
    assert upto(classical(), FAST, False) == upto(
        em.classical_table(fast_table), FAST, False
    )


@pytest.mark.skipif(not os.environ.get("EXT_FULL"), reason="43 s; EXT_FULL=1")
def test_the_files_are_what_the_program_writes() -> None:
    for name, text in em.build(algebras=["A"]).items():
        assert (DATA / name).read_text(encoding="utf-8") == text


def test_no_negative_power_of_tau_anywhere() -> None:
    t = motivic()
    assert t["statistics"]["least_exponent_of_tau"] == 0
    assert all(p >= 0 for r in t["rows"] for h in r[5:] for _, p in h)
    assert all(r[3] is None or r[3] >= 1 for r in t["rows"])


def test_tau_one_is_the_classical_table_with_its_products() -> None:
    """The free classes are Ext of the Steenrod algebra, computed independently by `ext_certificate.py` (no weights)."""
    top = FAST
    res = Resolution(top)
    expected = collections.Counter(
        (t - s, s)
        for s, gens in enumerate(res.gens)
        for t in gens
        if s > 0 or t == 0
    )
    cl = classical()
    found = collections.Counter(
        (r[0], r[1]) for r in cl["rows"] if r[0] + r[1] <= top
    )
    assert found == expected
    free = collections.Counter(
        (r[0], r[1])
        for r in motivic()["rows"]
        if r[3] is None and r[0] + r[1] <= top
    )
    assert free == expected
    # the ranks of the products with h_i, which do not depend on a basis
    for h in range(3):
        ours = _ranks(cl["rows"], 3 + h, top)
        theirs = _ranks_resolution(res, h, top)
        assert ours == theirs, h


def _rank(vectors: list[int]) -> int:
    ech: dict[int, int] = {}
    for v in vectors:
        while v:
            b = v.bit_length() - 1
            if b not in ech:
                ech[b] = v
                break
            v ^= ech[b]
    return len(ech)


def _ranks(
    rows: list[list[Any]], col: int, top: int
) -> dict[tuple[int, int], int]:
    local: dict[int, int] = {}
    seen: dict[tuple[int, int], int] = collections.defaultdict(int)
    for n, r in enumerate(rows):
        local[n] = seen[r[0], r[1]]
        seen[r[0], r[1]] += 1
    out: dict[tuple[int, int], list[int]] = collections.defaultdict(list)
    for r in rows:
        if r[0] + r[1] > top:
            continue
        v = 0
        for row, _ in r[col]:
            if rows[row][0] + rows[row][1] <= top:
                v ^= 1 << local[row]
        out[r[0], r[1]].append(v)
    return {k: _rank(v) for k, v in out.items()}


def _ranks_resolution(
    res: Resolution, h: int, top: int
) -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], list[int]] = collections.defaultdict(list)
    place: dict[tuple[int, int], dict[int, int]] = collections.defaultdict(dict)
    for s, gens in enumerate(res.gens):
        for i, t in enumerate(gens):
            place[s, t][i] = len(place[s, t])
    for s, gens in enumerate(res.gens):
        for j, t in enumerate(gens):
            if t > top or (s == 0 and t) or (s > 0 and t == 0):
                continue
            v = 0
            if s + 1 < len(res.diff):
                for k, terms in enumerate(res.diff[s]):
                    if (j, em.HOPF[h]) in terms and res.gens[s + 1][k] <= top:
                        v ^= 1 << place[s + 1, res.gens[s + 1][k]][k]
            out[t - s, s].append(v)
    return {k: _rank(v) for k, v in out.items()}


def test_the_classes_with_s_plus_f_equal_2w_are_the_classical_table_doubled() -> (
    None
):
    """Isaksen-Wang-Xu, arXiv 2001.04511v3, Theorem 2.13: (stem, f) goes to (2 stem + f, f, stem + f)."""
    top = em.TOP
    chow = collections.Counter(
        (r[0], r[1]) for r in motivic()["rows"] if r[0] + r[1] == 2 * r[2]
    )
    doubled = collections.Counter(
        (2 * r[0] + r[1], r[1])
        for r in classical()["rows"]
        if 2 * (r[0] + r[1]) <= top
    )
    assert (
        collections.Counter(
            {k: v for k, v in chow.items() if k[0] + k[1] <= top}
        )
        == doubled
    )


def test_table_8_of_stable_stems_has_a_class_in_every_degree() -> None:
    rows = json.loads(
        (DATA / "stable-stems-table8.json").read_text(encoding="utf-8")
    )["rows"]
    assert len(rows) == 171
    have = {(r[0], r[1], r[2]) for r in motivic()["rows"]}
    inside = [e for e in rows if e["stem"] + e["f"] <= em.TOP]
    assert len(inside) == 76
    assert [
        e["name"] for e in inside if (e["stem"], e["f"], e["w"]) not in have
    ] == []


def test_the_first_classes_killed_by_tau() -> None:
    t = motivic()
    rows = t["rows"]
    killed = [(r[0], r[1], r[2], r[3]) for r in rows if r[3] is not None]
    assert killed[0] == (
        4,
        4,
        4,
        1,
    )  # h1^4 (Dugger-Isaksen): the first class killed by tau
    by = {(r[0], r[1], r[2]): n for n, r in enumerate(rows) if r[3] is None}
    h0, h1, h2 = (by[0, 1, 0], by[1, 1, 1], by[3, 1, 2])
    assert list(rows[h0][6]) == []  # h0 h1 = 0
    assert rows[h1][6] and rows[rows[h1][6][0][0]][:3] == [2, 2, 2]  # h1^2
    # h0^2 h2 = tau h1^3, in weight 2
    h02 = rows[h0][5][0][0]
    assert rows[h02][:3] == [0, 2, 0]
    assert [[rows[row][:3], p] for row, p in rows[h02][7]] == [[[3, 3, 3], 1]]
    assert rows[h2][5] and rows[rows[h2][5][0][0]][:3] == [3, 2, 2]
