"""The 2-primary group pi_{4n+13}(Sp(n)), items sp_4n_plus_13_integral and lundell_1992_sp_k12_group_at_2.

It is pi_{4n+14} of the quasi-projective space with the cells 4j+3, n <= j <= n+3, and one Z/2 more for even n (Morisugi
1987, Proposition 3.1). That group embeds in J-homology; for even n only even multiples of nu survive on the third cell."""

from __future__ import annotations

from fractions import Fraction
from math import gcd

import pytest
from test_lundell_tables import sp
from test_sp3_degree_29 import nu, psi3


def divisors(rows: list[list[Fraction]]) -> list[int]:
    """The 2-primary cyclic summands of the cokernel, without the free part."""
    out = []
    while found := [
        (nu(x), i, j) for i, r in enumerate(rows) for j, x in enumerate(r) if x
    ]:
        v, i, j = min(found)
        out.append(2**v)
        p = rows[i]
        rows = [
            [x - r[j] / p[j] * p[c] for c, x in enumerate(r) if c != j]
            for k, r in enumerate(rows)
            if k != i
        ]
    return out


def two_part(n: int) -> list[int]:
    d = n + 3
    cells = range(n, d + 1)
    scale = {j: 2 if (d - j) % 2 else 1 for j in cells}
    rows = []
    for a in cells:
        row = []
        for b in cells:
            p = psi3(b)
            x = p[a] if a < len(p) else 0
            row.append(
                Fraction(scale[a] * (x - 3 ** (2 * d + 1) * (a == b)), scale[b])
            )
        rows.append(row)
    if n % 2 == 0:  # nu^2 != 0, and the third cell is attached by an odd nu
        assert all(not r[2] or nu(r[2]) >= 1 for r in rows)
        rows = [[x / 2 if j == 2 else x for j, x in enumerate(r)] for r in rows]
    rest = divisors(rows) + [2] * (n % 2 == 0)
    return sorted(x for x in rest if x > 1)


@pytest.mark.parametrize("n", range(3, 80))
def test_line_12(n: int) -> None:
    lundell = sorted(gcd(int(x), 2**60) for x in sp(n, 12) if x % 2 == 0)
    if n % 8 == 4:
        assert two_part(n) == sorted([gcd(n + 4, 128) // 2, 8, 2]) != lundell
    elif n % 8 == 6:
        assert two_part(n) == [2, 16] != lundell
    else:
        assert two_part(n) == lundell
