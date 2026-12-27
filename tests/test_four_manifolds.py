"""Checks for the essay on four-manifolds: the bounds for p and q, the K3 sums, and a correction to Bauer's condition."""

from __future__ import annotations

from math import gcd

from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "four-manifolds.md").read_text(encoding="utf-8")
EXCESS = {1: 2, 2: 2, 3: 3, 4: 3, 5: 2, 6: 2, 7: 3, 0: 4}

Quaternion = tuple[int, int, int, int]


def least_q(p: int) -> int:
    """The least q with an equivariant map (Hopkins, Lin, Shi, Xu, Theorem 1.21; p = 1: Furuta and K3)."""
    return 3 if p == 1 else 2 * p + EXCESS[p % 8]


def test_tables() -> None:
    assert [int(x) for x in row("$q-2p$ is at least", TEXT)] == [
        EXCESS[p % 8] for p in range(1, 9)
    ]
    ps = range(1, 9)
    assert [int(x) for x in row("Furuta", TEXT)] == [2 * p + 1 for p in ps]
    assert [int(x) for x in row("an equivariant map exists", TEXT)] == [
        least_q(p) for p in ps
    ]
    assert [int(x) for x in row("conjecture", TEXT)] == [3 * p for p in ps]
    assert [p for p in range(1, 200) if least_q(p) == 3 * p] == [1, 2, 3]
    assert all(least_q(p) <= 3 * p for p in range(1, 200))


def test_ten_eighths_plus_four() -> None:
    for p in range(1, 200):
        b2 = 16 * p + 2 * least_q(p)
        assert (8 * b2 >= 10 * 16 * p + 32) == (p > 1)  # K3 is the exception
        assert 8 * (16 * p + 6 * p) == 11 * 16 * p


def mul(x: Quaternion, y: Quaternion) -> Quaternion:
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def test_the_hopf_map_is_equivariant() -> None:
    i, j = (0, 1, 0, 0), (0, 0, 1, 0)

    def hopf(x: Quaternion) -> Quaternion:
        return mul(mul((x[0], -x[1], -x[2], -x[3]), i), x)

    for x in ((1, 2, 3, 4), (0, 1, -5, 2), (7, 0, 0, 1)):
        h = hopf(x)
        assert h[0] == 0
        assert hopf(mul(i, x)) == h
        assert hopf(mul(j, x)) == (0, -h[1], -h[2], -h[3])


def test_four_summands() -> None:
    """12 nu survives on CP^(d-1) iff 8 divides gcd(24, d), with 2d = b + 4 for four almost complex summands."""
    for b in range(12, 400, 4):  # each summand has b_2^+ = 3 mod 4
        d = (b + 4) // 2
        assert d % 2 == 0
        assert (gcd(24, d) % 8 == 0) == (b % 16 == 12)
    assert 3 + 3 + 3 + 11 == 20
    assert (20 % 8, 20 % 16) == (4, 4)
