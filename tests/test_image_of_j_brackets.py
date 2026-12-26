"""Toda brackets in the image of J after Adams, J(X) IV (Topology 5, 1966), Theorems 11.1 and 11.5 with Corollaries 11.6 and
11.7: the table in the essay image-of-j is what the formulas give."""

from __future__ import annotations

import re
from fractions import Fraction as Q
from math import gcd
from pathlib import Path

ESSAY = Path(__file__).parents[1] / "web/content/essays/image-of-j.md"
E = {3: Q(1, 24), 7: Q(-1, 240), 11: Q(1, 504), 15: Q(-1, 480)}  # e'_R(j_r)
PRIMES = (2, 3, 5, 7)


def v(p: int, x: Q | int) -> int:
    x = Q(x)
    a, b, n = x.numerator, x.denominator, 0
    if a == 0:
        return 99
    while a % p == 0:
        a, n = a // p, n + 1
    while b % p == 0:
        b, n = b // p, n - 1
    return n


def second(r: int, s: int) -> Q:
    """The real invariant of j_s on the spheres that carry it behind an element of stem r (Proposition 7.14)."""
    return E[s] * (4 if r % 8 == 3 and s % 8 == 3 else 1)


def delta(p: int, r: int, s: int) -> Q:
    """For alpha in stem r, beta in stem s: b-c = (r+1)/2, a-b = (s+1)/2."""
    u, w = (r + 1) // 2, (s + 1) // 2
    if p == 2:
        return Q(u * (1 + (2 << v(2, w))), u + w)
    if u % (p - 1) == 0 and w % (p - 1) == 0:
        return Q(u, u + w)
    # Lemma 11.2: k^w = 1 modulo the p-part of m(w), or the left side is 0 modulo that of m(u)
    return Q(1) if w % (p - 1) == 0 else Q(0)


def middle(r: int, q: int, m: int, s: int) -> Q:
    return -q * E[r] * m * second(r, s)


def agrees(difference: Q, q: int | None, stem: int) -> bool:
    """Zero modulo 1 and, with q at the end, modulo q/m, m the order of the image."""
    for p in PRIMES:
        bound = 0 if q is None else min(0, v(p, q * abs(E[stem])))
        if v(p, difference) < bound:
            return False
    return True


def rows() -> list[tuple[list[tuple[int, int]], int, int, str]]:
    """The table: entries (coefficient, stem) with stem 0 for a number, then coefficient and stem of the value, the rest."""
    out = []
    for m in re.finditer(
        r"^\| \$\\langle (.*?)\\rangle\$ \| \$(-?\d*)j_\{?(\d+)\}?\$ \|(.*)\|$",
        ESSAY.read_text(),
        re.M,
    ):
        parts = []
        for t in m[1].split(","):
            j = re.fullmatch(r"(\d*)j_\{?(\d+)\}?", t)
            parts.append((int(j[1] or 1), int(j[2])) if j else (int(t), 0))
        c = {"": 1, "-": -1}.get(m[2]) or int(m[2])
        out.append((parts, c, int(m[3]), m[4]))
    return out


def test_the_ten_brackets() -> None:
    table = rows()
    assert len(table) == 10
    for ((a, r), (b, s), (c, t)), value, stem, modulo in table:
        if s == 0:  # the number in the middle
            assert a == 1 and stem == r + t + 1
            got = middle(r, b, c, t)
            assert agrees(got - value * E[stem], None, stem), (r, b, c, t)
        else:
            assert a == 1 and t == 0 and stem == r + s + 1
            # c kills b j_s; the values are known modulo c times the stem
            assert (c * b * E[s]).denominator == 1
            step = re.match(r" \$(\d+)j", modulo)
            assert step and int(step[1]) == gcd(c, E[stem].denominator)
            for p in PRIMES:
                got = -c * delta(p, r, s) * E[r] * b * second(r, s)
                bound = min(0, v(p, c * abs(E[stem])))
                assert v(p, got - value * E[stem]) >= bound, (r, b, s, c, p)


def test_the_printed_zero_is_wrong() -> None:
    got = -12 * delta(3, 3, 3) * E[3] * 2 * second(3, 3)
    assert v(3, got) == -1 and v(3, Q(12, 240)) == 0
    assert v(3, got - 8 * E[7]) >= 0


def test_nu_8_nu_is_8_sigma() -> None:
    got = middle(3, 8, 1, 3)
    assert v(2, got - 8 * E[7]) >= 0 and v(2, got) == -1
