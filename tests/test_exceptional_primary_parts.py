"""E7 and E8 put together from their primary parts, and the orders at 5 and 7 against a formula."""

from __future__ import annotations

import re
from collections import Counter
from math import factorial

from conftest import real_plain

type Group = Counter[int]  # prime powers; 0 stands for a summand Z or Z_p
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def group(plain: str, primes: tuple[int, ...] = PRIMES) -> Group:
    out: Group = Counter()
    for term in [] if plain == "0" else plain.split(" + "):
        m = re.fullmatch(r"\(?Z(?:_\d+|/(\d+))?\)?(?:\^(\d+))?", term)
        assert m, plain
        n = int(m[1] or 0)
        if n == 0:
            out[0] += int(m[2] or 1)
        for p in primes:
            q = 1
            while n and n % p == 0:
                n, q = n // p, q * p
            if q > 1:
                out[q] += int(m[2] or 1)
    return out


def cells(table: str, n: int) -> dict[int, str]:
    t = next(t for t in real_plain()["tables"] if t["id"] == table)
    return {
        c["source"]["i"]: c["value"]["plain"]
        for c in t["cells"]
        if c["target"]["n"] == n
    }


def test_integral_groups_are_the_sum_of_their_parts() -> None:
    for n, table, large in (
        (
            7,
            "e7_integral_from_primary_parts",
            "mimura_nishida_toda_1977_e7_p_geq_5",
        ),
        (
            8,
            "e8_integral_from_primary_parts",
            "mimura_nishida_toda_1977_e8_p_geq_7",
        ),
    ):
        parts = [
            cells(t, n)
            for t in (
                "kachi_1968_e678_two_primary",
                "kachi_mimura_1999_three_primary",
                large,
            )
        ]
        for i, plain in cells(table, n).items():
            groups = [group(part[i]) for part in parts]
            free = {g.pop(0, 0) for g in groups}
            total = group(plain)
            assert {total.pop(0, 0)} == free, (n, i)
            assert total == sum(groups, Counter()), (n, i)


def test_primes_from_11_on_are_those_of_mimura_toda() -> None:
    for n, table in (
        (7, "mimura_nishida_toda_1977_e7_p_geq_5"),
        (8, "mimura_nishida_toda_1977_e8_p_geq_7"),
    ):
        old, new = cells("mimura_toda_1970_p_geq_11", n), cells(table, n)
        # degree 74 of E8 is misprinted in the source and stands only in the table concluded by the atlas
        assert new.keys() - old.keys() == ({74} if n == 8 else set())
        assert old.keys() <= new.keys()
        for i in old:
            assert group(new[i], PRIMES[4:]) == group(old[i]), (n, i)


def su_exponent(p: int, n: int, k: int) -> int:
    """The exponent of p in the v1-periodic group of SU(n) in degree 2k: the least one of j! S(k, j), n <= j <= k."""
    row = [1] + [0] * k
    for _ in range(k):
        row = [0] + [j * row[j] + row[j - 1] for j in range(1, k + 1)]

    def nu(m: int) -> int:
        e = 0
        while m % p == 0:
            m, e = m // p, e + 1
        return e

    return min(nu(factorial(j) * row[j]) for j in range(n, k + 1) if row[j])


def test_orders_at_7_against_su() -> None:
    """The factor B(3, 15, ...) of E7 and E8 at 7 is one of SU(14) and SU(20)."""
    e7, e8 = (
        cells("mimura_nishida_toda_1977_e7_p_geq_5", 7),
        cells("mimura_nishida_toda_1977_e8_p_geq_7", 8),
    )
    assert 7 ** su_exponent(7, 14, 19) == 49
    assert group(e7[38], (7,)) == {49: 1}
    for i in (50, 62, 74):
        assert group(e8[i], (7,)) == {7 ** su_exponent(7, 20, i // 2): 1}


def test_e8_in_degree_74_from_the_factors() -> None:
    """The primes from 11 on, from the sphere bundles and spheres of Mimura and Toda's Table 1, corrected."""
    k = 37
    dims = (2, 8, 12, 14, 18, 20, 24, 30)  # S^(2m-1)
    found: Group = Counter()
    for p in PRIMES[4:]:
        q = p - 1
        for m in dims:
            if m - q in dims:
                continue  # the upper sphere of a bundle
            i, rest = divmod(k - m + 1, q)
            if rest or i < 1:
                continue
            bundle = m + q in dims
            # B_n(p): Z/p^2 from i = 2 on (Theorem 3.2); over S^3 only alpha_i of S^3
            found[p * p if bundle and i >= 2 and m > 2 else p] += 1
    e8 = cells("mimura_nishida_toda_1977_e8_p_geq_7", 8)
    assert found == group(e8[74], PRIMES[4:])
