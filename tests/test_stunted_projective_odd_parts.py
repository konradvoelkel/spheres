"""The 3-primary groups of SU(n) and Sp(n) in odd degrees from K-theory: pi_{2m-1}(SU(n)) is the stable group in degree 2m of
the suspension of CP^infinity/CP^{n-1}, and its part in the image of J is a cokernel of Adams operations."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cache

from test_harris_splittings import Group, groups
from test_imanishi_odd_parts import PRIMES, sp, su

type Vector = list[Fraction]
INFINITE = 10**9


def nu(x: Fraction) -> int:
    """The exponent of 3 in x."""
    if x == 0:
        return INFINITE
    a, b, e = x.numerator, x.denominator, 0
    while a % 3 == 0:
        a, e = a // 3, e + 1
    while b % 3 == 0:
        b, e = b // 3, e - 1
    return e


@cache
def basis(j: int) -> tuple[Fraction, ...]:
    """The part of binom(w, j) with the parity of j; these generate the numerical polynomials of one parity over Z_(3)."""
    c = [Fraction(1)]
    for i in range(j):
        d = [Fraction(0)] * (len(c) + 1)
        for t, x in enumerate(c):
            d[t + 1] += x / (i + 1)
            d[t] -= x * i / (i + 1)
        c = d
    return tuple(
        x if (t - j) % 2 == 0 else Fraction(0) for t, x in enumerate(c)
    )


def relations(n: int, m: int) -> list[Vector]:
    """2^m f(w/2) - f(w) for the generators f of degree j, n <= j <= m, j = m mod 2, in the generators of degree < m - 1."""
    out = []
    for j in range(n, m + 1, 2):
        f = [x * (2 ** (m - t) - 1) for t, x in enumerate(basis(j))]
        row = {}
        for d in range(j, n - 1, -2):
            b = basis(d)
            row[d] = f[d] / b[d]
            for t, x in enumerate(b):
                f[t] -= row[d] * x
        assert all(nu(x) >= 0 for x in row.values())
        out.append([row.get(d, Fraction(0)) for d in range(n, m - 1, 2)])
    return out


def cokernel(rows: list[Vector]) -> list[int]:
    """The exponents e of the summands Z/3^e, by elementary divisors."""
    out = []
    while rows and rows[0]:
        e, a, b = min(
            (nu(x), i, j) for i, r in enumerate(rows) for j, x in enumerate(r)
        )
        assert e < INFINITE
        out.append(e)
        pivot = rows[a]
        rows = [
            [
                x - r[b] / pivot[b] * y
                for k, (x, y) in enumerate(zip(r, pivot, strict=True))
                if k != b
            ]
            for i, r in enumerate(rows)
            if i != a
        ]
    return sorted((e for e in out if e), reverse=True)


def image_of_j(n: int, m: int) -> list[int]:
    """The part of degree 2m in the image of J, from the cells of dimension 2j + 1 with j >= n, j = m mod 2.

    If 3 | m + 1, the class alpha_1 on the cell j = m - 2 is not a cycle: it goes to beta_1 on the cell j = m - 6,
    by <alpha_1, alpha_1, alpha_1> = beta_1. Then it is the subgroup that the cells up to j = m - 4 generate.
    """
    n += (m - n) % 2
    rows = relations(n, m)
    if m % 3 == 2 and n <= m - 6:
        i = min(range(len(rows)), key=lambda a: nu(rows[a][-1]))
        pivot = rows.pop(i)
        rows = [
            [
                x - r[-1] / pivot[-1] * y
                for x, y in zip(r[:-1], pivot, strict=False)
            ]
            for r in rows
        ]
    return cokernel(rows)


def beta_part(n: int, m: int) -> tuple[list[int], list[int]]:
    """Z/3 from alpha_1 beta_1 (cell j = m - 7) and from alpha_1 beta_1^2 (cell j = m - 12), for m <= 18."""
    other = n + (m - n + 1) % 2
    same = n + (m - n) % 2
    return (
        [1] if m % 3 == 1 and m - 11 < other <= m - 7 else [],
        [1] if m % 3 == 0 and same <= m - 12 else [],
    )


def at_3(atlas: str, n: int, m: int) -> list[int]:
    """The exponents of pi_{2m-1} of SU(n) or Sp(n) at 3."""
    if atlas == "classical_su":
        a, b = beta_part(n, m)
        return sorted(image_of_j(n, m) + a + b, reverse=True)
    a, b = beta_part(2 * n + 1, m)
    return sorted(image_of_j(2 * n + 1, m) + b, reverse=True) if m % 2 else a


def test_the_groups_the_atlas_has() -> None:
    checked = 0
    for (atlas, n, i), g in groups().items():
        if (
            atlas not in {"classical_su", "classical_sp"}
            or i % 2 == 0
            or i > 36
        ):
            continue
        first = n if atlas == "classical_su" else 2 * n + 1
        if first < 3 or not 2 * first <= i < 6 * first + 2:
            continue
        got = sorted((k for p, k in g.elements() if p == 3), reverse=True)
        assert got == at_3(atlas, n, (i + 1) // 2), (atlas, n, i)
        checked += 1
    assert checked >= 125, checked


def test_the_theorems_of_imanishi_beyond_the_atlas() -> None:
    """The rules for the beta classes as a prediction: Imanishi 1967, Theorems 1 and 2 at 3, for all n <= 40."""
    checked = with_beta = 0
    for atlas, theorem in (("classical_su", su), ("classical_sp", sp)):
        for n in range(1, 41):
            first = n if atlas == "classical_su" else 2 * n + 1
            for i in range(2 * first + 1, 6 * first + 2, 2):
                es = theorem(3, n, i)
                if first < 3 or es is None or (atlas, n, i) in groups():
                    continue
                m = (i + 1) // 2
                got = at_3(atlas, n, m)
                assert got == sorted((e for e in es if e), reverse=True)
                checked += 1
                low = first + (m - first) % 2
                whole = cokernel(relations(low, m))
                if atlas == "classical_sp" and m % 2 == 0:
                    whole = []
                with_beta += got != whole
    assert checked >= 400, checked
    assert with_beta >= 40, with_beta


def test_the_cells_that_were_open() -> None:
    """SU(5), SU(6) in 31, 35 and Sp(3), Sp(4) in 33, 34; the primes from 5 on are Imanishi's."""
    new: dict[tuple[str, int, int], list[int]] = {
        ("classical_su", 5, 31): [3],
        ("classical_su", 6, 31): [3, 1],
        ("classical_su", 5, 35): [2, 1],
        ("classical_su", 6, 35): [2, 1],
        ("classical_sp", 3, 33): [1, 1],
        ("classical_sp", 4, 33): [1, 1],
        ("classical_sp", 3, 34): [3, 1],
        ("classical_sp", 4, 34): [4],
    }
    for (atlas, n, i), e in new.items():
        if i % 2 and (atlas, n, i) != (
            "classical_su",
            5,
            35,
        ):  # pi_36(SU/SU(5)) is not stable
            assert at_3(atlas, n, (i + 1) // 2) == e
        want: Group = Counter((3, k) for k in e)
        for p in PRIMES[1:]:
            if 2 * p > i:
                break
            es = (su if atlas == "classical_su" else sp)(p, n, i)
            assert es is not None
            want.update((p, k) for k in es if k)
        assert groups()[atlas, n, i] == want, (atlas, n, i, want)
