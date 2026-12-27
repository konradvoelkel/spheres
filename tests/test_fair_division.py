"""Checks for the section on fair division in the essay on braids."""

from __future__ import annotations

from math import comb, gcd

from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "braids.md").read_text(encoding="utf-8")


def common_divisor(n: int) -> int:
    return gcd(*(comb(n, k) for k in range(1, n)))


def prime_of_power(n: int) -> int:
    """p if n is a power of the prime p, otherwise 1."""
    p = next(d for d in range(2, n + 1) if n % d == 0)
    while n % p == 0:
        n //= p
    return p if n == 1 else 1


def test_the_printed_line() -> None:
    assert [int(c) for c in row("common divisor", TEXT)] == [
        common_divisor(n) for n in range(2, 11)
    ]


def test_the_divisor_is_the_prime() -> None:
    for n in range(2, 200):
        assert common_divisor(n) == prime_of_power(n)


def test_the_simplex_of_the_counterexample() -> None:
    r, k = 6, 3
    assert ((r - 1) * (r * k + 2), r * k + 1) == (100, 19)
    assert (r - 1) * (19 + 1) == 100
