"""The groups of SU(n) and Sp(n) against the formulas of Lundell 1992 (pp. 252-257), with the two lines corrected as in the
errata `lundell_1992_su_k10_odd_part`, `lundell_1992_sp_k12_primes_5_7` and `lundell_1992_sp_k12_group_at_2`."""

from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable
from fractions import Fraction
from math import factorial, gcd

from conftest import real_table

type Orders = list[int | Fraction]
type Group = Counter[int]  # prime powers; 0 stands for a summand Z


def group(orders: Orders) -> Group:
    """The sum of the cyclic groups of these orders; the formulas give 1/2 or 1/8 for some trivial ones."""
    out: Group = Counter()
    for m in orders:
        if m < 1:
            continue
        assert Fraction(m).denominator == 1
        n, p = int(m), 2
        while n > 1:
            q = 1
            while n % p == 0:
                n, q = n // p, q * p
            if q > 1:
                out[q] += 1
            p += 1
    return out


def parsed(plain: str) -> Group:
    out: Group = Counter()
    for term in [] if plain == "0" else plain.split(" + "):
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", term)
        assert m, plain
        for _ in range(int(m[2] or 1)):
            out += group([int(m[1])]) if m[1] else Counter({0: 1})
    return out


def quot(a: int, *b: int) -> Fraction:
    out = Fraction(a)
    for x in b:
        out /= x
    return out


def w(n: int, k: int) -> Fraction:
    """Complex James numbers W{n,k}, p. 252."""
    g = gcd
    if k == 2:
        return quot(2, g(n, 2))
    if k in (3, 4):
        return quot(48, g(n, 8), g(n, 2), g(n + 5, 8), g(n, 3))
    assert k == 5
    two = quot(128, g(n, 64), g(n + 2, 16), g(n + 1, 16), g(n + 3, 8))
    return two * quot(45, g(n, 9), g(n + 1, 3), g(n, 5))


def x(n: int, k: int) -> Fraction:
    """Quaternionic James numbers X{n,k}, p. 253."""
    g = gcd
    if k == 2:
        return quot(24, g(n, 8), g(n, 3))
    if k == 3:
        two = quot(32, g(n, 32), g(n + 1, 4))
        return two * quot(45, g(n, 9), g(n + 2, 3), g(n, 5))
    assert k == 4
    two = quot(256, g(n, 128), g(n + 2, 8), g(n + 25, 32))
    three = quot(81, g(n, 81), g(n + 14, 27), g(n + 1, 9))
    return two * three * quot(35, g(n, 5), g(n, 7))


def su(n: int, k: int) -> Orders:
    """pi_{2n-1+k}(SU(n)) for n > 4, pp. 254-255."""
    g = gcd
    even, odd = g(n, 2), g(n + 1, 2)
    lines: dict[int, Callable[[], Orders]] = {
        1: lambda: [factorial(n)],
        2: lambda: [even],
        3: lambda: [factorial(n + 1) / w(n + 2, 2), even],
        4: lambda: [quot(g(n, 8) * even * g(n + 3, 8), 2), g(n, 3)],
        5: lambda: [factorial(n + 2) / w(n + 3, 3)],
        6: lambda: [quot(g(n + 4, 8) * g(n + 1, 8) * odd, 2), g(n + 1, 3)],
        7: lambda: [
            factorial(n + 3) / w(n + 4, 4),
            quot(g(n, 4) * g(n + 3, 4), 2),
        ],
        8: lambda: [
            quot(g(n + 6, 16) * g(n, 8) * g(n, 4) * even**3, 32)
            * (g(n + 5, 64) * g(n + 7, 16) * g(n + 3, 4) ** 2),
            quot(g(n + 1, 4) * even**2, 2),
            g(n, 3) * g(n + 5, 9),
            g(n, 5),
        ],
        9: lambda: [
            factorial(n + 4) / w(n + 5, 5),
            even,
            even,
            quot(g(n, 4), 2),
            quot(g(n + 5, 8), 2),
        ],
        10: lambda: [
            quot(g(n + 6, 64) * g(n + 8, 16) * g(n + 4, 8) * g(n, 4), 32)
            * (g(n + 7, 32) * g(n + 5, 8) * g(n + 1, 8) * odd**2),
            quot(g(n, 8) * g(n + 2, 4), 8),
            g(n + 2, 4),
            even,
            g(n + 1, 3) * g(n + 6, 9),  # printed without (n+1,3)
            g(n + 1, 5),  # then printed (n+6,7)
        ],
    }
    return lines[k]()


def sp(n: int, k: int) -> Orders:
    """pi_{4n+1+k}(Sp(n)) for n > 2, pp. 256-257; for k = 14, 15 without the 3-component."""
    g = gcd
    even, odd = g(n, 2), g(n + 1, 2)
    lines: dict[int, Callable[[], Orders]] = {
        1: lambda: [factorial(2 * n + 1) * odd],
        2: lambda: [2],
        3: lambda: [2, even],
        4: lambda: [g(n + 2, 8), even, g(n + 2, 3)],
        5: lambda: [factorial(2 * n + 3) * even / x(n + 2, 2)],
        6: lambda: [2],
        7: lambda: [2, 2],
        8: lambda: [
            quot(g(n, 4) * even**8 * g(n + 3, 32) * g(n + 7, 8), 64)
            * g(n + 1, 4) ** 3,
            quot(g(n + 3, 8), 2),
            odd,
            g(n + 3, 9) * g(n + 2, 3),
            g(n + 3, 5),
        ],
        9: lambda: [
            factorial(2 * n + 5) * odd / x(n + 3, 3),
            quot(g(n + 3, 4) * even, 2),
            2,
        ],
        10: lambda: [quot(g(n + 3, 4) * even, 2), 2, 2],
        11: lambda: [2, 2, g(n, 3) * g(n + 2, 3)],
        12: lambda: [
            quot(g(n + 4, 128) * g(n, 8) ** 2 * g(n, 4), 4096)
            * (g(n + 6, 8) ** 3 * g(n + 2, 4) ** 2 * g(n - 3, 32) * odd**14),
            quot(g(n + 4, 8) ** 2 * g(n + 2, 8) ** 3 * g(n, 4) * odd**9, 512),
            quot(g(n, 4) * odd, 2),
            even,
            quot(g(n + 4, 81) * g(n + 18, 27) * g(n + 5, 9), 3)
            * (g(n, 3) * g(n + 2, 3)),
            g(n + 4, 5) * g(n + 4, 7),  # not printed
        ],
        13: lambda: [
            factorial(2 * n + 7) * even / x(n + 4, 4),
            quot(g(n, 4) * odd, 2),
            2,
        ],
        14: lambda: [quot(g(n, 4) * odd, 2), 2, 2],
        15: lambda: [
            quot(g(n, 4) * g(n + 3, 4), 2),
            quot(even**2 * g(n + 3, 4), 2),
            2,
            2,
        ],
    }
    return lines[k]()


def shown(atlas: str) -> dict[tuple[int, int], Group]:
    out = {}
    for (a, key, _), slot in real_table().items():
        if a == atlas and "integral" in slot["pick"]:
            c = slot["cands"][slot["pick"]["integral"]]
            if c.status == "proved":
                (_, n), _, (_, i) = key
                out[n, i] = parsed(c.plain)
    return out


def test_su() -> None:
    have = shown("classical_su")
    for n in range(5, 13):
        for k in range(1, 11):
            i = 2 * n - 1 + k
            if i <= 36:
                assert have[n, i] == group(su(n, k)), (n, i)


def test_sp() -> None:
    have = shown("classical_sp")
    for n in range(3, 7):
        for k in range(1, 16):
            i = 4 * n + 1 + k
            if i > 36:
                continue
            want = group(sp(n, k))
            if (n, i) == (4, 29):  # erratum lundell_1992_sp_k12_group_at_2
                want = group([72, 4, 2])
            got = have[n, i]
            if k >= 14:  # the table leaves the 3-component open
                got = Counter({q: m for q, m in got.items() if q % 3})
            assert got == want, (n, i)


STEMS = {1: 2, 2: 2, 3: 24, 6: 2, 7: 240, 8: 4, 9: 8, 10: 6, 11: 504, 12: 1}
STEMS |= {4: 1, 5: 1, 13: 3, 14: 4}


def val(m: int, p: int) -> int:
    e = 0
    while m % p == 0:
        m, e = m // p, e + 1
    return e


def test_orders_fit_the_exact_sequences_of_su() -> None:
    """SU(n) -> SU(n+1) -> S^{2n+1} for many n: the orders in degrees 2n+9 down to 2n+7 leave room for exactness.
    With the odd part of the line k = 10 as printed this fails at n = 8, for p = 3 and p = 7."""

    def order(n: int, i: int, p: int) -> int:
        g = group(su(n, i - 2 * n + 1))
        return sum(val(q, p) * m for q, m in g.items())

    for n in range(7, 130):
        for p in (2, 3, 5, 7):
            room: set[int] | None = (
                None  # orders of the image in the next group
            )
            for i in (2 * n + 9, 2 * n + 8, 2 * n + 7):
                for size in (
                    order(n, i, p),
                    order(n + 1, i, p),
                    val(STEMS[i - 2 * n - 1], p),
                ):
                    before = set(range(size + 1)) if room is None else room
                    room = {size - r for r in before if r <= size}
                    assert room, (n, i, p)
