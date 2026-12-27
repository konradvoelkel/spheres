"""What the essays and corrections take from the works of Andrei Suslin, computed again (research/suslin-ideas.md)."""

from __future__ import annotations

import itertools
import random
import re
from math import factorial, gcd, prod
from pathlib import Path

ESSAYS = Path(__file__).parents[1] / "web/content/essays"
Matrix = list[list[int]]


def rows(essay: str, first: str) -> list[list[str]]:
    """The body of the table in an essay whose head begins with `first`."""
    lines = (ESSAYS / essay).read_text(encoding="utf-8").split("\n")
    start = next(i for i, x in enumerate(lines) if x.startswith(first))
    body = itertools.takewhile(lambda x: x.startswith("|"), lines[start:])
    return [[c.strip() for c in x.strip("|").split("|")] for x in body]


def det3(m: Matrix) -> int:
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def mul(x: Matrix, y: Matrix) -> Matrix:
    return [
        [
            sum(a * b for a, b in zip(r, c, strict=True))
            for c in zip(*y, strict=True)
        ]
        for r in x
    ]


def transpose(x: Matrix) -> Matrix:
    return [list(r) for r in zip(*x, strict=True)]


def scale(k: int, x: Matrix) -> Matrix:
    return [[k * a for a in r] for r in x]


def blocks(a: Matrix, b: Matrix, c: Matrix, d: Matrix) -> Matrix:
    return [r + s for r, s in zip(a, b, strict=True)] + [
        r + s for r, s in zip(c, d, strict=True)
    ]


def one(n: int) -> Matrix:
    return [[int(i == j) for j in range(n)] for i in range(n)]


def suslin_matrix(v: list[int], w: list[int]) -> Matrix:
    """Suslin 1977, pp. 547-548."""
    if len(v) == 1:
        return [[v[0]]]
    half = one(2 ** (len(v) - 2))
    upper = suslin_matrix(v[1:], w[1:])
    lower = scale(-1, transpose(suslin_matrix(w[1:], v[1:])))
    return blocks(scale(v[0], half), upper, lower, scale(w[0], half))


def form(r: int, sign: int) -> Matrix:
    """I_r; `sign` is the sign of the second block for even r (+1 as printed, -1 corrected)."""
    if r == 0:
        return [[1]]
    x = form(r - 1, sign)
    zero = scale(0, x)
    return (
        blocks(x, zero, zero, scale(sign, x))
        if r % 2 == 0
        else blocks(zero, x, scale(-1, x), zero)
    )


def lemma_5_3(r: int, sign: int) -> bool:
    rng = random.Random(r)
    v = [rng.randint(-9, 9) for _ in range(r + 1)]
    w = [rng.randint(-9, 9) for _ in range(r + 1)]
    a, i = suslin_matrix(v, w), form(r, sign)
    if r % 2:
        length = sum(x * y for x, y in zip(v, w, strict=True))
        return mul(mul(a, i), transpose(a)) == scale(length, i)
    ai = mul(a, i)
    return transpose(ai) == scale(1 if r % 4 == 0 else -1, ai)


def test_forms_of_the_suslin_matrices() -> None:
    assert all(lemma_5_3(r, -1) for r in range(1, 7))
    assert [lemma_5_3(r, 1) for r in (2, 4)] == [False, False]


def test_three_by_three() -> None:
    rng = random.Random(1)
    for _ in range(200):
        a0, a1, a2, b0, b1, b2 = (rng.randint(-20, 20) for _ in range(6))
        m = [
            [a0, a1, a2**2],
            [b1**2, -b2 - b0 * b1, -a0 + 2 * a2 * b1],
            [b2 - b0 * b1, b0**2, -a1 - 2 * a2 * b0],
        ]
        assert det3(m) == (a0 * b0 + a1 * b1 + a2 * b2) ** 2


def test_characteristic_number_of_a_quadric() -> None:
    """Not divisible by 4 for d = 2^(n-1) - 1.

    s_d = 2(d + 2 - 2^d) for the tangent bundle, minus this for the normal one.
    """
    for n in range(2, 8):
        d = 2 ** (n - 1) - 1
        assert 2 * (d + 2 - 2**d) == 2 * (
            2 ** (n - 1) + 1 - 2 ** (2 ** (n - 1) - 1)
        )
        assert 2 * (d + 2 - 2**d) % 4 == 2


def kronecker(a: int, n: int) -> int:
    """The Kronecker symbol for n > 0."""
    result = 1
    for p in itertools.chain([2], itertools.count(3, 2)):
        if n == 1:
            return result
        while n % p == 0:
            n //= p
            if p == 2:
                result *= 0 if a % 2 == 0 else (1 if a % 8 in (1, 7) else -1)
            else:
                s = pow(a % p, (p - 1) // 2, p)
                result *= -1 if s == p - 1 else s
    raise AssertionError


def w2(d: int) -> int:
    """The largest n with Gal(F(zeta_n)/F) of exponent 2, for F = Q(sqrt d), or F = Q for d = 1."""
    disc = d if d % 4 == 1 else 4 * d
    best = 0
    for n in range(1, 500):
        m = n * abs(disc)
        fixes = (
            a for a in range(1, m) if gcd(a, m) == 1 and kronecker(disc, a) == 1
        )
        if all((a * a - 1) % n == 0 for a in fixes):
            best = n
    return best


def test_k3_of_quadratic_fields() -> None:
    head, printed, groups = (
        rows("image-of-j.md", r"| $F$ | $\mathbb{Q}$")[0::1][0],
        *(rows("image-of-j.md", r"| $F$ | $\mathbb{Q}$")[2:4]),
    )
    for name, w, group in list(zip(head, printed, groups, strict=True))[1:]:
        m = re.search(r"sqrt\{?(-?\d+)", name)
        d = int(m[1]) if m else 1
        assert w2(d) == int(w), name
        real = 0 if d < 0 else (1 if d == 1 else 2)
        want = [r"\mathbb{Z}"] if real == 0 else [r"\mathbb{Z}/2"] * (real - 1)
        want.append(rf"\mathbb{{Z}}/{int(w) * (2 if real else 1)}")
        assert group.strip("$") == r"\oplus".join(want), name


def test_steinberg_curves() -> None:
    for a, b, t in itertools.product(range(-6, 7), range(-6, 7), range(-3, 4)):

        def quadratic(x: int, a: int = a, b: int = b, t: int = t) -> int:
            return x * x - (t * (a + b) + (1 - t) * (1 + a * b)) * x + a * b

        assert quadratic(0) == a * b
        if t == 1:
            assert quadratic(a) == quadratic(b) == 0
        if t == 0:
            assert quadratic(1) == quadratic(a * b) == 0

        def cubic(x: int, a: int = a, t: int = t) -> int:
            return x**3 - t * (a**3 + 1) * x**2 + t * (a**3 + 1) * x - a**3

        assert (cubic(0), cubic(1)) == (-(a**3), 1 - a**3)
        for x in range(-4, 5):
            if t == 1:
                assert cubic(x) == (x - a**3) * (x * x - x + 1)


def test_factorials() -> None:
    """The degree of (a_0, a_1, a_2^2, ..., a_r^r) is r!, the order of pi_2r(SU(r))."""
    for r in range(1, 9):
        assert prod([1, *range(1, r + 1)]) == factorial(r)
