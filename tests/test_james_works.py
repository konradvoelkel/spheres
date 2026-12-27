"""What the essays take from the works of Ioan James, computed again (research/james-ideas.md)."""

from __future__ import annotations

import itertools
from fractions import Fraction
from math import comb, factorial, gcd
from pathlib import Path

ESSAYS = Path(__file__).parents[1] / "web/content/essays"

# James 1976, Problem 12, p. 153: U(m, 3) for m = 3, ..., 26; it depends on m modulo 24.
U3 = [
    2,
    6,
    24,
    4,
    12,
    3,
    8,
    12,
    6,
    2,
    24,
    12,
    4,
    3,
    24,
    4,
    6,
    6,
    8,
    12,
    12,
    1,
    24,
    12,
]


def rows(essay: str, first: str) -> list[list[str]]:
    """The body of the table in an essay whose head begins with `first`."""
    lines = (ESSAYS / essay).read_text(encoding="utf-8").split("\n")
    start = next(i for i, x in enumerate(lines) if x.startswith(first))
    body = itertools.takewhile(lambda x: x.startswith("|"), lines[start + 2 :])
    return [[c.strip() for c in x.strip("|").split("|")] for x in body]


def val(p: int, n: int) -> int:
    k = 0
    while n % p == 0:
        n, k = n // p, k + 1
    return k


def primes(n: int) -> list[int]:
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, p))]


def b(k: int) -> int:
    """James 1976, (10.12), p. 65."""
    out = 1
    for p in primes(k):
        out *= p ** max(r + val(p, r) for r in range(1, (k - 1) // (p - 1) + 1))
    return out


def c(k: int) -> int:
    """James 1976, (10.20), p. 70."""
    big = b(2 * k)
    two = max([2 * k - 1] + [2 * r + val(2, r) for r in range(1, k)])
    return int(big // 2 ** val(2, big) * 2**two)


def log_power(n: int, k: int) -> list[Fraction]:
    """The first k coefficients of (log(1+y)/y)^n."""

    def mul(x: list[Fraction], y: list[Fraction]) -> list[Fraction]:
        return [
            sum((x[i] * y[j - i] for i in range(j + 1)), Fraction(0))
            for j in range(k)
        ]

    base = [Fraction((-1) ** i, i + 1) for i in range(k)]
    out = [Fraction(1)] + [Fraction(0)] * (k - 1)
    while n:
        if n & 1:
            out = mul(out, base)
        base, n = mul(base, base), n >> 1
    return out


def test_fields_over_c_and_h() -> None:
    table = {
        r[0]: [int(x) for x in r[1:]]
        for r in rows("from-unstable-to-stable.md", "| Fields")
    }
    assert table[r"$b_k$, over $\mathbb{C}$"] == [b(k) for k in range(2, 7)]
    assert table[r"$c_k$, over $\mathbb{H}$"] == [c(k) for k in range(2, 7)]
    # Theorem 10.11: b_k is the smallest n with whole coefficients.
    for k in range(2, 5):
        whole = [
            n
            for n in range(1, b(k) + 1)
            if all(x.denominator == 1 for x in log_power(n, k))
        ]
        assert whole == [b(k)]
    for n in range(1, 60):
        assert log_power(n, 3)[1:] == [
            Fraction(-n, 2),
            Fraction(n * (3 * n + 5), 24),
        ]


def test_su_from_the_james_numbers() -> None:
    def rule(n: int) -> int:
        """The two formulas of the atlas, su_2n_plus_4_even and su_2n_plus_4_odd."""
        d = gcd(24, n) if n % 2 == 0 else gcd(24, n + 3)
        return factorial(n + 2) * d // (48 if n % 2 == 0 else 24)

    known = {3: 30, 4: 60, 5: 1680, 6: 5040, 7: 30240, 8: 604800}
    for n in range(3, 51):
        order, rest = divmod(factorial(n + 2), U3[n % 24])
        assert rest == 0
        if n in known:
            assert order == known[n]
        assert order == rule(n), n
    head = "| $n$ | 3 | 4 | 5 | 6 | 7 | 8 |"
    printed = {r[0]: r[1:] for r in rows("bott-periodicity.md", head)}
    assert [int(x) for x in printed["$U$"]] == [U3[n] for n in range(3, 9)]


def test_twelve_multiplications_on_s3() -> None:
    table = {r[0]: r[1:] for r in rows("hopf-fibrations.md", "| $m$ |")}
    associative = ["yes" if m % 3 in (0, 1) else "no" for m in range(12)]
    orders = [12 // gcd(12, 2 * m - 1) for m in range(12)]
    assert table["associative up to homotopy"] == associative
    assert [
        int(x) for x in table["order of the difference between $xy$ and $yx$"]
    ] == orders
    # The mirror image 1 - m keeps both properties, and never equals m.
    for m in range(12):
        n = (1 - m) % 12
        assert (
            n != m
            and associative[n] == associative[m]
            and orders[n] == orders[m]
        )


def test_pairs_are_ordered_as_in_james() -> None:
    pairs = sorted(
        itertools.combinations(range(1, 5), 2), key=lambda p: p[::-1]
    )
    assert pairs == [(1, 2), (1, 3), (2, 3), (1, 4), (2, 4), (3, 4)]


def test_samelson_products() -> None:
    for m, n in itertools.product(range(1, 9), repeat=2):
        top = factorial(m + n - 1)
        order = top // gcd(top, factorial(m - 1) * factorial(n - 1))
        assert order == top // (factorial(m - 1) * factorial(n - 1))
        assert order == m * comb(m + n - 1, m)
        assert (order == 1) == (m == n == 1)
