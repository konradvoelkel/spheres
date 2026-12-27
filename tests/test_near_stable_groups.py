"""The last unstable groups: `near_stable_groups_stems_35_87`, Baer's orders for n >= 36 and Toda's stems k = 4r - 2.

The first part checks the statements on Ext that the sketch of the table uses: the homology of the subcomplexes Λ(n) of
the lambda algebra (Ravenel, Complex Cobordism, 3.3.1 to 3.3.5) and of its quotients for stunted projective spaces.
"""

import re
from functools import lru_cache
from pathlib import Path

from atlas.loader import load_plain

TABLES = {
    t["id"]: t
    for t in load_plain(
        Path(__file__).resolve().parent.parent / "data" / "atlas.yaml"
    )["tables"]
}

Mono = tuple[int, ...]
Vec = frozenset[Mono]


def binom(a: int, b: int) -> bool:
    return 0 <= b <= a and (a & b) == b


@lru_cache(None)
def admissible(m: Mono) -> Vec:
    """A monomial as a sum of admissible ones, by (3.3.1)."""
    for t in range(len(m) - 1):
        i, n = m[t], m[t + 1] - 2 * m[t] - 1
        if n >= 0:
            out: Vec = frozenset()
            for j in range(n):
                if binom(n - j - 1, j):
                    out ^= admissible(
                        (*m[:t], i + n - j, 2 * i + 1 + j, *m[t + 2 :])
                    )
            return out
    return frozenset([m])


@lru_cache(None)
def d(m: Mono) -> Vec:
    """The differential, by (3.3.2)."""
    out: Vec = frozenset()
    for t, n in enumerate(m):
        for j in range(1, n + 1):
            if binom(n - j, j):
                out ^= admissible((*m[:t], n - j, j - 1, *m[t + 1 :]))
    return out


@lru_cache(None)
def monomials(s: int, stem: int, top: int) -> tuple[Mono, ...]:
    if s == 0:
        return ((),) if stem == 0 else ()
    return tuple(
        (i, *r)
        for i in range(min(top, stem) + 1)
        for r in monomials(s - 1, stem - i, 2 * i)
    )


def basis(s: int, stem: int, lo: int, hi: int) -> list[Mono]:
    """Monomials with lo <= first index < hi: Λ(hi)/Λ(lo)."""
    return [m for m in monomials(s, stem, hi - 1) if (m[0] if m else 0) >= lo]


def reduce(v: Vec, pivots: dict[Mono, Vec]) -> Vec:
    while v and max(v) in pivots:
        v ^= pivots[max(v)]
    return v


def boundaries(s: int, stem: int, lo: int, hi: int) -> dict[Mono, Vec]:
    """An echelon basis of the boundaries in filtration s."""
    piv: dict[Mono, Vec] = {}
    for m in basis(s - 1, stem + 1, lo, hi) if s else []:
        v = reduce(frozenset(x for x in d(m) if x[0] >= lo), piv)
        if v:
            piv[max(v)] = v
    return piv


def homology(s: int, stem: int, lo: int, hi: int) -> list[Vec]:
    """Cycles that are a basis of the homology."""
    piv: dict[Mono, tuple[Vec, Vec]] = {}
    seen = boundaries(s, stem, lo, hi)
    out = []
    for m in basis(s, stem, lo, hi):
        v, w = frozenset(x for x in d(m) if x[0] >= lo), frozenset([m])
        while v and max(v) in piv:
            a, b = piv[max(v)]
            v, w = v ^ a, w ^ b
        if v:
            piv[max(v)] = (v, w)
            continue
        w = reduce(w, seen)
        if w:
            seen[max(w)] = w
            out.append(w)
    return out


def test_the_whitehead_product_with_nu_is_in_filtration_3() -> None:
    spheres = [r - 2 for r in range(35, 88) if r % 8 in (3, 7) and r != 63]
    for n in [9, 17, 21, 25, *spheres]:
        r = n + 2
        for s in (0, 1, 2):
            assert not homology(s, r, 0, n)  # 2π has filtration at least 4
            if s < 2:
                assert not homology(
                    s, r + 1, 0, n
                )  # no differential into filtration 3
        assert all(m[0] < n for m in d((n, 3)))
        assert reduce(d((n, 3)), boundaries(3, r, 0, n))
    for n in (13, 29, 61):  # n + 3 a power of 2: [ν, ι] = 0
        assert not reduce(d((n, 3)), boundaries(3, n + 2, 0, n))


def test_the_kernels_for_r_6_mod_8_are_cyclic() -> None:
    for n0, off, length in ((3, 4, 4), (5, 2, 3), (6, 1, 2)):
        for n in (n0 + 8, n0 + 32):
            stem, hi = n + off, n + off + 3
            got = [homology(s, stem, n, hi) for s in range(1, length + 3)]
            assert [len(h) for h in got] == [1] * length + [0, 0]
            for s in range(
                length - 1
            ):  # each class is λ_0 times the one before
                v: Vec = frozenset()
                for m in got[s][0]:
                    v ^= frozenset(x for x in admissible((*m, 0)) if x[0] >= n)
                assert reduce(v, boundaries(s + 2, stem, n, hi))


def summands(plain: str) -> list[int]:
    out: list[int] = []
    for a in plain.split(" + "):
        m = re.fullmatch(r"\(?Z/(\d+)\)?(?:\^(\d+))?", a)
        if m:
            out += [int(m[1])] * int(m[2] or 1)
    return sorted(out)


def exponent(p: int, plain: str) -> int:
    e = 0
    for q in summands(plain):
        while q % p == 0:
            q //= p
            e += 1
    return e


def groups(table: str) -> dict[tuple[int, int], str]:
    """(n, stem) -> group."""
    return {
        (c["target"]["n"], c["source"]["i"] - c["target"]["n"]): c["value"][
            "plain"
        ]
        for c in TABLES[table]["cells"]
    }


THOMEIER = groups("thomeier_near_stable_stems_34_89")
NEAR = groups("near_stable_groups_stems_35_87")
LAST_PAGE = groups("unstable_last_page_groups_stems_36_45")
COMPARED = groups("unstable_compared_groups_stems_34_49")
ALL_SPHERES = groups("unstable_groups_stems_33_50")


def test_orders_as_in_thomeiers_theorems() -> None:
    """Satz 1.4, 1.7 and 1.8: the order over that of the stable group."""
    assert len(NEAR) == 57 and not set(NEAR) & set(THOMEIER)
    for (n, r), g in NEAR.items():
        if r % 8 in (3, 7):
            factor, stable = (1, 0), THOMEIER[r, r]
            assert summands(g) == sorted([*summands(stable), 2])
        elif r == 62:
            factor, stable = (
                {63: (1, 0), 62: (2, 0), 61: (3, 0)}[n],
                "(Z/2)^4 + Z/3",
            )
        else:
            factor, stable = {2: (6, 1), 3: (4, 0), 4: (4, 0)}[r - n], ""
            e2 = exponent(2, THOMEIER[r + 1, r]) - 1
            assert exponent(2, g) == e2 + 4 + 2 * (n == r - 2)
            assert exponent(3, g) == exponent(3, THOMEIER[r + 1, r]) + factor[1]
            continue
        assert exponent(2, g) == exponent(2, stable) + factor[0]
        assert exponent(3, g) == exponent(3, stable)


def test_the_same_rules_give_older_groups() -> None:
    two: dict[tuple[int, int], str] = {}
    for t in (
        "mimura_stems_21_22",
        "mimura_mori_oda_stems_23_24",
        "oda_stems_25_31",
    ):
        two |= groups(t)
    for r in (23, 27):
        for n in (r - 4, r - 3, r - 2):
            assert summands(two[n, r]) == sorted([*summands(two[r, r]), 2])
    stable = summands(two[24, 22])
    assert summands(two[20, 22]) == sorted([*stable, 16, 4])
    assert (
        summands(two[19, 22]) == summands(two[18, 22]) == sorted([*stable, 16])
    )
    assert [two[n, 30] for n in (31, 30, 29)] == ["Z/4", "Z/8", "Z/16"]


# Baer, arXiv 2609.23984v1, Tables 4 and 5: the exponent of 2, upper/lower, for n = 36, 37, ..., min(s + 1, 50) (Z: infinite)
BAER = {
    36: "3 2",
    37: "4 3 Z",
    38: "9 6 5 4",
    39: "10 10 9 9 Z",
    40: "7 7 9 8 9 8",
    41: "5 5 5 6 7 6 Z",
    42: "11/10 8 8 8 11 8 7 6",
    43: "7/6 5 5 4 4 4 3 3 Z",
    44: "8 6 7 3 3 3 5 4 5 4",
    45: "11 11 10 9 9 8 8 9 9 8 Z",
    46: "12/11 9 10 10 13/12 9 8 8 10 7 6 5",
    47: "11/10 11 11 13 15/14 13 12 11 11 11 10 10 Z",
    48: "8 8 11 10 13 10 11 7 6 6 8 7 8 7",
    49: "7 5 5 6 7 6 4 3 2 2 2 3 4 3 Z",
    50: "14/12 8 6 6 9 6 6 6 9/8 6 6 6 9 6 5",
}


def test_baers_orders_from_s36_on() -> None:
    orders = {
        (c["target"]["n"], c["source"]["i"] - c["target"]["n"]): c["value"][
            "bounds"
        ]["order"]
        for c in TABLES["baer_orders_stems_33_50"]["cells"]
        if c["target"]["n"] >= 36
    }
    compared = 0
    for s, row in BAER.items():
        for n, entry in enumerate(row.split(), 36):
            if entry == "Z":
                assert THOMEIER[n, s].startswith("Z")
                continue
            hi, lo = int(entry.split("/")[0]), int(entry.split("/")[-1])
            group = (
                NEAR.get((n, s))
                or THOMEIER.get((n, s))
                or LAST_PAGE.get((n, s))
                or COMPARED.get((n, s))
                or ALL_SPHERES.get((n, s))
            )
            if group:
                assert lo <= exponent(2, group) <= hi, (n, s)
                compared += 1
            else:
                b = orders.pop((n, s))
                assert (b["log_min"], b["log_max"]) == (lo, hi)
    assert compared == 126 and not orders


def test_todas_alpha_family_is_a_summand() -> None:
    """k = 4r - 2: a cyclic summand of the order of A (Toda 2003, (4.3.4), corrected)."""
    got = groups("toda_2003_3_primary_stems_58_79")
    for (n, k), g in got.items():
        m, r = (n - 1) // 2, (k + 2) // 4
        if k % 4 != 2 or m > r - 1:
            continue
        nu = next(v for v in range(9) if r % 3 ** (v + 1))
        assert 3 ** (min(nu, r - 1 - m, m - 1) + 1) in summands(g), (n, k)
