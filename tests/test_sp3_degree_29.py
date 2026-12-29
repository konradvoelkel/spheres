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


def classes(
    k: int, a: int, b: int, *vectors: list[int]
) -> list[tuple[tuple[int, int], ...]]:
    """The torsion classes of J_30 of the cells 4j+3, a <= j <= b, for psi^k: for each vector in the f_j its
    coordinates as pairs (residue, order)."""
    d, cells = 7, range(a, b + 1)
    scale = {j: 2 if (d - j) % 2 else 1 for j in cells}
    # the rows of `rel` are the coordinates f_j, its columns the relations
    rel = [
        [
            Fraction(
                scale[x] * (coefficient(k, y, x) - k ** (2 * d + 1) * (x == y)),
                scale[y],
            )
            for x in cells
        ]
        for y in cells
    ]
    vecs = [[Fraction(c) for c in v] for v in vectors]
    free, pivots = set(range(len(cells))), []
    # Smith form; the row operations (on the coordinates) are applied to the vectors too
    m = [row[:] for row in rel]
    used: set[int] = set()
    while found := [
        (nu(x), i, j)
        for i in free
        for j, x in enumerate(m[i])
        if j not in used and x
    ]:
        e, i, j = min(found)
        free.remove(i)
        used.add(j)
        pivots.append((i, e))
        for r in range(len(m)):
            if r != i and m[r][j]:
                f = m[r][j] / m[i][j]
                m[r] = [x - f * y for x, y in zip(m[r], m[i], strict=True)]
                for v in vecs:
                    v[r] -= f * v[i]
        for col in range(len(cells)):
            if col != j and m[i][col]:
                f = m[i][col] / m[i][j]
                for r in range(len(m)):
                    m[r][col] -= f * m[r][j]
    assert all(v[i] == 0 for v in vecs for i in free)
    return [
        tuple(
            (v[i].numerator * pow(v[i].denominator, -1, 2**e) % 2**e, 2**e)
            for i, e in pivots
            if e
        )
        for v in vecs
    ]


def coefficient(k: int, j: int, i: int) -> int:
    """The coefficient of e_i in psi^k e_j, k odd."""
    power = [[2], [2, 1]]  # L^n + L^-n in z
    for _ in range(2, k + 1):
        nxt = times([2, 1], power[-1])
        for t, x in enumerate(power[-2]):
            nxt[t] -= x
        power.append(nxt)
    out = [1] + [0] * k
    for n in range(k - 1, 0, -2):
        for t, x in enumerate(power[n]):
            out[t] += x
    base = power[k][:]
    base[0] -= 2
    for _ in range(j):
        out = times(out, base)
    return out[i] if i < len(out) else 0


def order(c: tuple[tuple[int, int], ...]) -> int:
    n = 1
    while any(n * x % m for x, m in c):
        n *= 2
    return n


def combination(
    *terms: tuple[int, tuple[tuple[int, int], ...]],
) -> tuple[tuple[int, int], ...]:
    return tuple(
        (sum(n * c[t][0] for n, c in terms) % m, m)
        for t, (_, m) in enumerate(terms[0][1])
    )


def test_coefficient_agrees_with_psi3() -> None:
    for j in range(3, 8):
        assert [coefficient(3, j, i) for i in range(len(psi3(j)))] == psi3(j)


@pytest.mark.parametrize("k", [3, 5])
def test_group_of_sp3_degree_29(k: int) -> None:
    """The numbers (a) to (d) of proofs/sp3-degree-29.md, section 2."""
    (rho,) = classes(k, 3, 7, [1, 0, 0, 0, 0])
    assert order(rho) == 4
    (a, _) = classes(k, 4, 5, [1, 0], [0, 1])
    assert sorted(m for _, m in a) == [2, 64]
    f5, w = classes(k, 5, 6, [1, 0], [0, 2])
    assert [m for _, m in f5] in ([4, 32], [32, 4])
    assert order(f5) == 16
    assert combination((4, w)) == combination((4, f5))
    (z,) = classes(k, 4, 7, [0, -2, 4, 0])
    assert order(z) == 4
    # every xi over z: xi = [4 f_6 - 2 f_5] + r [f_3]
    rho, lift = classes(k, 3, 7, [1, 0, 0, 0, 0], [0, 0, -2, 4, 0])
    for r in range(32):
        assert combination((4, lift), (4 * r, rho)) == combination((2, rho))
    assert order(combination((2, rho))) == 2
