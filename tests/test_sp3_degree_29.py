"""The order of Delta(rho_15) in pi_29(Sp(3)) at 2 (item sp3_degree_29_two_part_order): J-homology of Sp/Sp(n) in the range
of its cells 4j+3, from KO-theory and psi^3.

K^1 of these cells has the basis e_j = (L - 1/L) z^j with z = L + 1/L - 2, and e_j is real or symplectic with the parity of j.
So KO_{4d+3} is the dual lattice with every second generator doubled."""

from __future__ import annotations

from fractions import Fraction

import pytest


def times(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def psi3(j: int) -> list[int]:
    """psi^3 e_j = (L - 1/L) (z^2 + 4z + 3) (z (z + 3)^2)^j, the coefficients of the e_i."""
    out = [3, 4, 1]
    for _ in range(j):
        out = times(out, [0, 9, 6, 1])
    return out


def nu(x: Fraction) -> int:
    a, b = x.numerator, x.denominator
    return (a & -a).bit_length() - (b & -b).bit_length()


def torsion(rows: list[list[Fraction]]) -> tuple[int, int]:
    """The 2-adic length of the torsion of a cokernel, and the rank of the relations."""
    length = rank = 0
    while found := [
        (nu(x), i, j) for i, r in enumerate(rows) for j, x in enumerate(r) if x
    ]:
        v, i, j = min(found)
        length, rank, p = length + v, rank + 1, rows[i]
        rows = [
            [x - r[j] / p[j] * p[c] for c, x in enumerate(r) if c != j]
            for k, r in enumerate(rows)
            if k != i
        ]
    return length, rank


def order_of_boundary(n: int, stem: int) -> int:
    """log_2 of the order of Delta on the generator of the image of J in this stem of S^(4n+3), for Sp(n) -> Sp(n+1)."""
    d = n + (stem + 1) // 4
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
    whole, rank = torsion(rows)
    rest, more = torsion([r[1:] for r in rows])
    assert (
        rank == more + 1 == len(cells) - 1
    )  # one copy of Z, from the top cell
    return whole - rest


@pytest.mark.parametrize(
    ("n", "stem", "log"),
    [
        (2, 3, 2),  # [4 nu_11] lifts: Mimura-Toda 1964
        (3, 3, 0),  # [nu_15] lifts, pi_17(Sp(3)) = 0
        (3, 7, 2),  # [4 sigma_15] lifts
        (4, 7, 4),  # pi_25(Sp(4)) = Z/16 and pi_25(Sp(5)) = 0
        (
            4,
            11,
            1,
        ),  # the orders 64 and 32 of pi_29(Sp(4)), pi_29(Sp(5)), and pi_29(S^19) = Z/2
    ],
)
def test_known_boundaries(n: int, stem: int, log: int) -> None:
    assert order_of_boundary(n, stem) == log


def test_rho_15() -> None:
    assert order_of_boundary(3, 15) == 2
