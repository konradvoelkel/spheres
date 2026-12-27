"""Checks for the count of lines on a cubic surface with quadratic forms, over Q."""

from __future__ import annotations

from itertools import combinations
from math import prod

Form = list[int]  # diagonal entries, nonzero integers


def squarefree(n: int) -> int:
    sign, n = (1 if n > 0 else -1), abs(n)
    d = 2
    while d * d <= n:
        while n % (d * d) == 0:
            n //= d * d
        d += 1
    return sign * n


def hilbert(a: int, b: int, p: int) -> int:
    """The Hilbert symbol at p, for p = 2 or an odd prime."""

    def split(n: int) -> tuple[int, int]:
        v = 0
        while n % p == 0:
            n, v = n // p, v + 1
        return v, n

    (i, u), (j, w) = split(a), split(b)
    if p == 2:
        e = (
            (u - 1) // 2 * ((w - 1) // 2)
            + i * ((w * w - 1) // 8)
            + j * ((u * u - 1) // 8)
        )
        return -1 if e % 2 else 1

    def legendre(n: int) -> int:
        return 1 if pow(n % p, (p - 1) // 2, p) == 1 else -1

    sign = -1 if i * j * ((p - 1) // 2) % 2 else 1
    return sign * (legendre(u) if j % 2 else 1) * (legendre(w) if i % 2 else 1)


def invariants(f: Form) -> tuple[int, int, int, dict[int, int]]:
    """Rank, signature, discriminant and the Hasse invariants at 2, 3, 5: they determine a form with such entries."""
    hasse = {
        p: prod(hilbert(a, b, p) for a, b in combinations(f, 2))
        for p in (2, 3, 5)
    }
    return (
        len(f),
        sum(1 if a > 0 else -1 for a in f),
        squarefree(prod(f)),
        hasse,
    )


COUNT: Form = [1] * 15 + [-1] * 12


def test_rank_and_signature() -> None:
    assert invariants(COUNT)[:2] == (27, 3)


def test_the_fermat_cubic() -> None:
    # the trace form of Q(sqrt(-3)) is <2> + <2 * (-3)>
    assert invariants([1] * 3 + [2, -6] * 12) == invariants(COUNT)
    assert invariants([2] * 4) == invariants([1] * 4)
    assert invariants([-6] * 4) == invariants([-1] * 4)


def test_a_surface_that_does_not_exist() -> None:
    wrong = invariants([3] * 2 + [1] * 13 + [-1] * 12)
    right = invariants(COUNT)
    assert wrong[:3] == right[:3]
    assert wrong[3][3] != right[3][3]


def test_the_printed_form_has_rank_26() -> None:
    assert invariants([3] * 2 + [1] * 13 + [-1] * 11)[0] == 26
