"""The homotopy groups of kq and kgl over fields (SPEC §13.62), against the rings and tables they are written out from."""

from __future__ import annotations

from collections import Counter
from functools import cache
from typing import Any

import pytest
from atlas.kinds import cell_key
from conftest import real_table

KQ, KGL = 1, 2
WINDOW = [(m + w, w) for w in range(-6, 19) for m in range(-1, 25)]


@cache
def slots() -> dict[Any, list[Any]]:
    """The candidates of a cell, from all its slots: sheaves, sections, completions."""
    out: dict[Any, list[Any]] = {}
    for (atlas, key, _), slot in real_table().items():
        if atlas == "motivic_spectra":
            out.setdefault(key, []).extend(slot["cands"])
    return out


def values(e: int, base: str, s: int, w: int) -> set[tuple[str, int | None]]:
    """The groups that the candidates of a cell give on a base: (plain, prime of the completion)."""
    key = cell_key({"e": e}, {"s": s, "w": w})
    return {
        ("0" if c.zero else c.plain, (c.localization or {}).get("at"))
        for c in slots().get(key, [])
        if base in c.bases and c.status == "proved" and (c.zero or not c.sheaf)
    }


def kq_over_c() -> dict[tuple[int, int], Counter[str]]:
    """The monomials tau^a h1^r (2v1^2)^i v1^(4j), i at most 1, of the ring of Belmont, Isaksen and Kong, Theorem 3.3,
    with the relation h1 (2v1^2) = 0: tau in (0,-1), h1 in (1,1), 2v1^2 in (4,2), v1^4 in (8,4)."""
    out: dict[tuple[int, int], Counter[str]] = {}
    for a in range(60):
        for r in range(60):
            for i in (0, 1):
                for j in range(8):
                    if (a and r >= 3) or (r and i):
                        continue
                    at = (r + 4 * i + 8 * j, r - a + 2 * i + 4 * j)
                    out.setdefault(at, Counter())["Z/2" if r else "Z_2"] += 1
    return out


@pytest.mark.parametrize("e", [KQ, KGL])
def test_over_c_every_cell_is_the_ring(e: int) -> None:
    ring = (
        kq_over_c()
        if e == KQ
        else {
            (2 * b, b - a): Counter({"Z_2": 1})
            for a in range(60)
            for b in range(60)
        }
    )
    seen = 0
    for s, w in WINDOW:
        if s < w:
            continue
        found = {v for v, at in values(e, "C", s, w) if at == 2 or v == "0"}
        want = ring.get((s, w), Counter())
        assert want.total() <= 1
        assert found == ({*want} or {"0"}), (s, w)
        seen += 1
    assert seen > 400


# Friedlander's table, as Morris prints it (Table 1): n modulo 8, for n > 0
KO = ["Z/2", "(Z/2)^2", "Z/2", None, "0", "0", "0", None]
KSP = ["0", "0", "0", None, "Z/2", "(Z/2)^2", "Z/2", None]


def over_fq(e: int, s: int, w: int) -> set[str]:
    """The groups over a finite field, without the general formulas in Milnor and Quillen K-theory."""
    return {
        v.replace(" ", "") for v, _ in values(e, "F_q", s, w) if "K^" not in v
    }


def test_over_a_finite_field() -> None:
    for s, w in WINDOW:
        n = s - 2 * w
        if w < 0 or n < 1:
            continue
        cyclic = f"Z/(q^{(n + 1) // 2}-1)"
        got = over_fq(KGL, s, w)
        assert got == {cyclic if n % 2 else "0"}, (s, w)
        if w % 2 or (n == 1 and w % 4 == 0):
            continue
        want = (KSP if w % 4 else KO)[n % 8]
        got = over_fq(KQ, s, w)
        assert got == {want or cyclic}, (s, w)


def test_kgl_over_a_finite_field_in_negative_weights() -> None:
    """Only the slices j >= 0: H^(1,j-w) = Z/(q^(j-w)-1) in the stem 2j-1. On the line s = w the value is K^M_-w."""
    for s, w in WINDOW:
        if w < 0 and s > w:
            want = f"Z/(q^{(s + 1) // 2 - w}-1)" if s % 2 and s >= -1 else "0"
            assert over_fq(KGL, s, w) == {want}, (s, w)
