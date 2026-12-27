"""The odd parts of the groups of SU(n) and Sp(n) against Imanishi 1967, Theorems 1 and 2 (p. 222), and the orders of
Lundell's groups of Sp(n) at 2 against the exact sequences, which the printed groups of Morisugi 1987 do not fit."""

from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable
from functools import cache
from math import factorial

import pytest
from conftest import real_table
from test_harris_splittings import Group, groups

PRIMES = [p for p in range(3, 40) if all(p % q for q in range(2, p))]


def nu(p: int, x: int) -> int:
    """The exponent of p in x; 0 for x = 0, as Imanishi has it."""
    e = 0
    while x and x % p == 0:
        x, e = x // p, e + 1
    return e


def exponents(p: int, n: int, k: int) -> tuple[int, int]:
    """N(n, k) and N'(n, k) (pp. 221-222): n + k = q - i, p | q, 1 <= i <= p."""
    t = k // (p - 1)
    q = ((n + k) // p + 1) * p
    i = q - (n + k)
    if i > t:
        N = 0
    elif t < p:
        N = min(nu(p, q), t - i + 1)
    elif i == 1:
        N = min(nu(p, q) - 1, p)
    elif i < p:
        N = min(nu(p, q), p - i + 2)
    else:
        N = min(nu(p, q - p * p), 2)
    f = nu(p, factorial(n + k))
    return N, f - (t if t < p or i == 1 else p + 1) + N


def su(p: int, n: int, i: int) -> list[int] | None:
    """The exponents of pi_i(SU(n); p) by Theorem 1, None outside its range."""
    k, odd = divmod(i - 2 * n + 1, 2)
    if i < 2 * n or not k < min(p * p - 1, (n + 1) * (p - 1) - odd):
        return None
    if odd:
        more = p * (p - 1) - 1 <= k < p * p - 2 and (n + k + 2) % p != 0
    else:
        more = k == p * p - 2 and n % p == 0
    return [exponents(p, n, k)[odd]] + [1] * more


def sp(p: int, n: int, i: int) -> list[int] | None:
    """The exponents of pi_i(Sp(n); p) by Theorem 2, None outside its range."""
    k, r = divmod(i - 4 * n + 1, 4)
    if i < 4 * n or not 2 * k < min(p * p - 1, 2 * (n + 1) * (p - 1)):
        return None
    if r < 2:
        return [1] * (r == 1 and 2 * k >= p * (p - 1) and (n + k + 1) % p != 0)
    return [exponents(p, 2 * n + 1, 2 * k)[r - 2]]


@pytest.mark.parametrize(
    ("atlas", "theorem", "at_least"),
    [("classical_su", su, 205), ("classical_sp", sp, 90)],
)
def test_the_theorems_of_imanishi(
    atlas: str,
    theorem: Callable[[int, int, int], list[int] | None],
    at_least: int,
) -> None:
    checked = 0
    for (a, n, i), g in groups().items():
        if a != atlas:
            continue
        want: Group = Counter()
        for p in PRIMES:
            if 2 * p > i:  # no p-torsion below degree 2p
                break
            if (es := theorem(p, n, i)) is None:
                break
            want.update((p, e) for e in es if e)
        else:
            continue
        if 2 * p <= i:
            continue
        got = Counter({k: v for k, v in g.items() if k != (0, 0)})
        assert got == want, (atlas, n, i)
        checked += 1
    assert checked >= at_least, checked


@cache
def orders_at_2() -> dict[tuple[str, int, int], int]:
    """The exponent of 2 in the order of the torsion of the integral groups shown."""
    out = {}
    for (atlas, key, _), slot in real_table().items():
        if atlas not in {"classical_sp", "classical_unstable"}:
            continue
        if "integral" not in slot["pick"]:
            continue
        c = slot["cands"][slot["pick"]["integral"]]
        if c.localization or not re.fullmatch(r"[Z\d/()^+ ]+", c.plain):
            continue
        (_, n), _, (_, i) = key
        out[atlas, n, i] = sum(
            nu(2, int(m)) * int(times or 1)
            for m, times in re.findall(r"Z/(\d+)\)?(?:\^(\d+))?", c.plain)
        )
    return out


@pytest.mark.parametrize(
    ("n", "printed"), [(3, {24: 2, 25: 4}), (4, {28: 3, 29: 8}), (5, {33: 4})]
)
def test_morisugi_needs_the_corrections(
    n: int, printed: dict[int, int]
) -> None:
    """Between two degrees where a map vanishes the orders have alternating sum 0: erratum morisugi_1987_main_theorem."""

    o = orders_at_2()

    def total(other: dict[int, int]) -> int:
        return sum(
            (-1) ** i
            * (
                other.get(i, o["classical_sp", n, i])
                - o["classical_sp", n + 1, i]
                + o["classical_unstable", 4 * n + 3, i]
            )
            for i in range(4 * n + 8, 4 * n + 15)
        )

    assert total({}) == 0
    assert total(printed) != 0
