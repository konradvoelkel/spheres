"""The groups pi_{4k-2}(Sp(n)) at 2 against the v1-periodic groups of Bendersky, Davis and Mahowald (Pacific J. Math. 170,
1995), Theorem 1.5 with (1.3) and (1.4): a cyclic group of order 2^e(k,n), and for even k further summands Z/2."""

from __future__ import annotations

from fractions import Fraction
from math import comb, factorial

from conftest import real_table


def nu(x: Fraction | int) -> int:
    x = Fraction(x)
    a, b, r = x.numerator, x.denominator, 0
    while a % 2 == 0:
        a, r = a // 2, r + 1
    while b % 2 == 0:
        b, r = b // 2, r - 1
    return r


def e(k: int, n: int) -> int:
    def coefficient(j: int) -> Fraction:
        return Fraction(
            sum(
                (-1) ** i * comb(2 * j, i) * (j - i) ** (2 * k)
                for i in range(j)
            ),
            j,
        )

    return (k - 1) % 2 + min(
        nu(coefficient(j)) - (k - j) % 2 for j in range(n + 1, k + 1)
    )


def two_parts(plain: str) -> list[int]:
    """The orders of the cyclic 2-primary summands of a sum of finite cyclic groups."""
    out: list[int] = []
    for t in [] if plain == "0" else plain.split(" + "):
        base, _, m = t.partition("^")
        a = nu(int(base.strip("()").removeprefix("Z/")))
        out += [2**a] * int(m or 1) if a else []
    return sorted(out, reverse=True)


def known() -> dict[tuple[int, int], list[int]]:
    """pi_{4k-2}(Sp(n)) at 2 by (n, k), for k > n, where the atlas has the integral group."""
    out = {}
    for (a, key, _), slot in real_table().items():
        if a == "classical_sp" and "integral" in slot["pick"]:
            c = slot["cands"][slot["pick"]["integral"]]
            (_, n), _, (_, i) = key
            if (
                c.status == "proved"
                and c.localization is None
                and isinstance(n, int)
                and i % 4 == 2
                and i >= 4 * n + 2
            ):
                out[n, (i + 2) // 4] = two_parts(c.plain)
    return out


def test_first_group_is_the_classical_one() -> None:
    for n in range(1, 30):
        assert e(n + 1, n) == nu(factorial(2 * n + 1)) + n % 2


def test_the_cyclic_summand() -> None:
    """Not a theorem for each group, since the periodic group is a summand of some later one; but it holds in all we have."""
    have = {(n, k): g for (n, k), g in known().items() if n > 1}
    assert len(have) >= 20
    assert {
        (n, k): g for (n, k), g in have.items() if 2 ** e(k, n) not in g
    } == {}
