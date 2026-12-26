"""What the essays took from Dennis Sullivan's works, recomputed: the groups pi_i(G/O) and the orders of the groups of
exotic spheres (exotic-spheres), the primes that divide the orders of bP (same essay), the numbers w_n (why-24), the primes
at which an odd sphere is a loop space (odd-primes) and maps of degree d on S^4 (from-unstable-to-stable)."""

from __future__ import annotations

import re
from collections import Counter
from fractions import Fraction
from math import comb, gcd, prod
from pathlib import Path

from test_mahowald_so_table import parsed
from test_segal_weight_zero import plain, value

ESSAYS = Path(__file__).parents[1] / "web/content/essays"
KERVAIRE_ONE = {2, 6, 14, 30, 62, 126}


def bernoulli(m: int) -> list[Fraction]:
    b = [Fraction(1)]
    for n in range(1, m + 1):
        b.append(
            -sum((comb(n + 1, k) * b[k] for k in range(n)), Fraction(0))
            / (n + 1)
        )
    return b


B = bernoulli(110)
ODD_PRIMES = [p for p in range(3, 110) if all(p % q for q in range(2, p))]


def prime_powers(m: int) -> Counter[int]:
    out: Counter[int] = Counter()
    p = 2
    while m > 1:
        q = 1
        while m % p == 0:
            m, q = m // p, q * p
        if q > 1:
            out[q] += 1
        p += 1
    return out


def image_of_j(i: int) -> Counter[int]:
    if i % 4 == 3:
        return prime_powers((B[(i + 1) // 2] / (i + 1)).denominator)
    return Counter([2]) if i % 8 in (0, 1) else Counter()


def bp(i: int) -> int:
    """The order of bP_{i+1}."""
    if i % 4 == 3:
        k = (i + 1) // 4
        return int(2 ** (2 * k - 2) * (2 ** (2 * k - 1) - 1)) * abs(
            (4 * B[2 * k] / k).numerator
        )
    return 2 if i % 4 == 1 and i + 1 not in KERVAIRE_ONE else 1


def test_smooth_structures() -> None:
    rows = re.findall(
        r"^\| (\d+) \| (\S+) \| (\S+) \| (\d+) \| (\d+) \|$",
        (ESSAYS / "exotic-spheres.md").read_text(),
        re.M,
    )
    assert [int(r[0]) for r in rows] == list(range(5, 20))
    for no, pl, smooth, bound, all_of_them in rows:
        i = int(no)
        assert plain(pl) == ("Z", "0", "Z/2", "0")[i % 4]
        stem, j = (
            parsed(value("classical_stable", "integral", k=i)),
            image_of_j(i),
        )
        assert stem is not None and stem >= j, i
        coker = stem - j
        free: Counter[int] = Counter([0]) if i % 4 == 0 else Counter()
        assert parsed(plain(smooth)) == coker + free, i
        assert int(bound) == bp(i), i
        kernel = prod(q**m for q, m in coker.items()) // (
            2 if i in KERVAIRE_ONE else 1
        )
        assert int(all_of_them) == bp(i) * kernel, i


def test_primes_of_the_spheres_that_bound() -> None:
    def order_of_two(p: int) -> int:
        return next(k for k in range(1, p) if pow(2, k, p) == 1)

    found = [
        p
        for p in ODD_PRIMES
        if any(bp(4 * k - 1) % p == 0 for k in range(2, (p - 1) // 2 + 1))
    ]
    irregular = [
        p
        for p in ODD_PRIMES
        if any(B[m].numerator % p == 0 for m in range(2, p - 2, 2))
    ]
    assert irregular[:4] == [37, 59, 67, 101]
    assert found == [
        p for p in ODD_PRIMES if p in irregular or order_of_two(p) % 2
    ]
    printed = re.search(
        r"Together these are ([\d, ]+), …",
        (ESSAYS / "exotic-spheres.md").read_text(),
    )
    assert printed and [int(x) for x in printed[1].split(",")] == found


def test_w_n_is_a_highest_common_factor() -> None:
    for n in range(2, 21, 2):
        assert (
            gcd(*(k**40 * (k**n - 1) for k in range(2, 60)))
            == (B[n] / (2 * n)).denominator
        )


def test_loop_space_primes() -> None:
    rows = re.findall(
        r"^\| \$S\^\{?(\d+)\}?\$ \| [^|]+ \| ([\d, ]+) \|$",
        (ESSAYS / "odd-primes.md").read_text(),
        re.M,
    )
    primes = [p for p in range(3, 200) if all(p % q for q in range(2, p))]
    assert len(rows) == 6
    for m, first in rows:
        n = (int(m) + 1) // 2
        assert [int(x) for x in first.split(",")] == [
            p for p in primes if (p - 1) % n == 0
        ][:4]


def test_degrees_on_the_four_sphere_multiply() -> None:
    """nu_4 -> d^2 nu_4 - C(d,2) E nu', E nu' -> d E nu'; E nu' has order 4 at 2."""

    def act(d: int) -> tuple[int, int, int]:
        return d * d, -(d * (d - 1) // 2), d

    for d in range(-9, 10):
        for e in range(-9, 10):
            (a, b, c), (a2, b2, c2) = act(d), act(e)
            assert (a * a2, b * a2 + c * b2, c * c2) == act(d * e)
        x, y, _ = act(d)
        assert (x + 2 * y - d) % 8 == 0  # E^2 nu' = 2 nu_5
