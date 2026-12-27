"""Statements after Graeme Segal that the essays and the corrections page use."""

from itertools import product
from math import gcd


def units(n: int) -> list[int]:
    return [a for a in range(n) if gcd(a, n) == 1]


def test_units_modulo_sign_are_not_cyclic() -> None:
    """(Z/24)^*/(+-1) is a quotient of the units of the profinite integers, and it needs two generators."""
    quotient = {frozenset({a, -a % 24}) for a in units(24)}
    assert len(quotient) == 4
    assert all(a * a % 24 == 1 for a in units(24))


def test_sign_is_no_factor_of_the_5_adic_units() -> None:
    """In (Z/5)^* the element -1 is a square, so {+-1} is no direct factor."""
    assert any(a * a % 5 == 4 for a in units(5))


def test_no_degree_between_trivial_and_sign() -> None:
    """A map f with f(x) = f(gx) up to the reflection: d = -d. The printed formula would give rank 1."""
    source_sign, target_sign = 1, -1
    assert [d for d in range(-9, 10) if d * source_sign == target_sign * d] == [
        0
    ]


def test_character_that_dies_in_the_completion() -> None:
    """(1 - L^2)(1 - L^3) for the cyclic group with 6 elements lives on the elements of order 6 only."""
    for k in range(6):
        second, third = 2 * k % 6 == 0, 3 * k % 6 == 0
        assert (not (second or third)) == (6 // gcd(k, 6) == 6)


def test_copies_multiply() -> None:
    """Replacing each of n things by p copies sends a transposition to p transpositions."""
    for p, n in product((2, 3, 5), (2, 3)):
        t = [1, 0, *range(2, n)]
        big = [t[i // p] * p + i % p for i in range(n * p)]
        assert sum(big[i] > i for i in range(n * p)) == p
