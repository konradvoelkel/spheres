"""What the essays took from Frederick R. Cohen's works, recomputed: degree 2 on odd spheres (from-unstable-to-stable), the
group pi_7 of a Moore space and the orders of bundles over configuration spaces (exponents), the 5-torsion of the
cohomology of SL_2(Z) (odd-primes)."""

from __future__ import annotations

import re
from math import comb, gcd, prod
from pathlib import Path
from typing import Any

import pytest
from atlas.checks_elements import combination
from test_unstable_elements import data as data
from test_unstable_elements import group, kernel_and_cokernel, size, smith
from test_unstable_elements import rows as rows

ESSAYS = Path(__file__).parents[1] / "web/content/essays"

# Why [iota_n, iota_n] composed with an element that begins like this is zero. An even multiple is zero because the Whitehead
# square has order 2 and half of the element is a suspension.
KILLED = {
    # nu_5 eta_8: eta nu = 0 (5.9); eta_8 sigma_9 sigma_16 by (7.17) and Lemma 10.7; eta_8 bar sigma_9 by stem 23
    5: (r"\nu_9", r"\sigma_9^", r"\bar\sigma_9\sigma_"),
    # sigma_9 eta_16 + bar nu_9 + eps_9 (7.1), on sigma_17^3 by Lemma 10.7
    9: (r"\sigma_{17}^3",),
    # sigma_11 nu_18 (7.21): nu eta = 0 and nu eps = 0
    11: (r"\eta_{21}", r"\varepsilon_{21}"),
    # on these spheres by an earlier stem, where E is injective
    13: (r"\nu_{25}^3",),
    19: (r"\eta_{37}^3",),
    21: (r"\nu_{41}^3",),
}
EARLIER = {
    13: (18, r"\nu_{25}^2"),
    19: (20, r"\eta_{37}^2"),
    21: (26, r"\nu_{41}^2"),
}


def test_degree_two_doubles_on_odd_spheres(
    rows: dict[str, dict[str, Any]],
) -> None:
    met = set()
    for n in (5, *range(9, 34, 2)):
        for k in range(1, 33):
            here = group(rows, n, k)
            if n >= k + 2 or not here:
                continue
            names = [x for x, _ in here]
            hopf = [x for x in names if rows[x].get("hopf_invariant")]
            lines = [[int(a == x) for a in names] for x in hopf]
            for x, _ in group(rows, n - 1, k):
                line = [0] * len(names)
                for c, y in combination(rows[x]["suspends_to"], rows):
                    line[names.index(y)] += c
                lines.append(line)
            relations = [
                [o if i == j else 0 for j in range(len(here))]
                for i, (_, o) in enumerate(here)
            ]
            # suspensions and the generators with a Hopf invariant give the whole group
            assert size(smith(lines + relations, len(here)), len(here)) == (
                0,
                1,
            ), (n, k)
            if kernel_and_cokernel(rows, n, k)[0] == (0, 1):
                continue
            for x in hopf:
                h = rows[x]["hopf_invariant"]
                even = re.match(r"(\d+)\\", h)
                assert (even and int(even[1]) % 2 == 0) or h.startswith(
                    KILLED.get(n, ("none",))
                ), (n, k, x, h)
                met.add((n, k))
    assert {k for n, k in met if n == 5} == {
        11, 13, 18, 21, 24, 25, 27, 29, 30, 31, 32,
    }  # fmt: skip
    for n, (k, h) in EARLIER.items():
        assert kernel_and_cokernel(rows, n, k)[0] == (0, 1)
        assert any(
            rows[x].get("hopf_invariant") == h for x, _ in group(rows, n, k)
        )
    assert kernel_and_cokernel(rows, 5, 23)[0] == (0, 1)


def test_moore_spaces() -> None:
    text = (ESSAYS / "exponents.md").read_text()
    for d in (2, 4, 8):
        # on nu_4 and E nu', of infinite order and of order 4
        rels = [[d * d, -comb(d, 2)], [0, d], [2 * d, -d], [0, 4]]
        minors = [
            abs(a[0] * b[1] - a[1] * b[0])
            for i, a in enumerate(rels)
            for b in rels[:i]
        ]
        first = gcd(*(x for r in rels for x in r))
        second = gcd(*minors) // first
        # the order of nu_4: the least m with (m, 0) in the lattice
        order = next(
            m
            for m in range(1, 200)
            if gcd(*minors, *(m * r[1] for r in rels)) == gcd(*minors)
        )
        assert order == 2 * d
        value = rf"\mathbb{{Z}}/{second}"
        if first > 1:
            value += rf"\oplus\mathbb{{Z}}/{first}"
        assert f"| {d} | ${value}$ | {order} |" in text


def test_bundles_over_configuration_spaces() -> None:
    text = (ESSAYS / "exponents.md").read_text()
    for n in (2, 3, 5, 6, 7):
        two = 2 ** sum(m % 8 in (0, 1, 2, 4) for m in range(1, n))
        cells = [
            two * prod(p ** ((n - 1) // 2) for p in (3, 5) if p <= k)
            for k in (2, 3, 5)
        ]
        assert f"| $n={n}$ | {' | '.join(map(str, cells))} |" in text


def action(m: int, a: int, b: int, c: int, d: int) -> list[list[int]]:
    """x -> ax+cy, y -> bx+dy on the monomials x^i y^(m-i); the rows are the images."""
    out = []
    for i in range(m + 1):
        poly = [1]
        for u, v in [(a, c)] * i + [(b, d)] * (m - i):
            new = [0] * (len(poly) + 1)
            for e, x in enumerate(poly):
                new[e + 1] += u * x
                new[e] += v * x
            poly = new
        out.append(poly)
    return out


def norms(m: int, g: tuple[int, int, int, int], order: int) -> list[list[int]]:
    """Sums over the orbit of <g>: they span the invariants once the order of g is inverted."""
    total = [[0] * (m + 1) for _ in range(m + 1)]
    h = (1, 0, 0, 1)
    for _ in range(order):
        for i, row in enumerate(action(m, *h)):
            for j, x in enumerate(row):
                total[i][j] += x
        a, b, c, d = h
        e, f, s, t = g
        h = (a * e + b * s, a * f + b * t, c * e + d * s, c * f + d * t)
    assert h == (1, 0, 0, 1)
    return total


@pytest.mark.parametrize("p", [5, 7])
def test_torsion_of_sl2(p: int) -> None:
    """SL_2(Z) is Z/4 and Z/6 amalgamated along Z/2, so away from 2 and 3 its H^1 is M modulo the two groups of invariants."""

    def order(i: int) -> int:
        e = p
        while i and i % p == 0:
            i, e = i // p, e * p
        return e

    row = {}
    for m in range(2, 42, 2):
        expected = 1
        for j in range(m // (p * p - p) + 1):
            i, rest = divmod(m - (p * p - p) * j, p + 1)
            if rest == 0:
                expected *= min(order(x) for x in (i, j) if x)
        lines = norms(m, (0, -1, 1, 0), 4) + norms(m, (0, -1, 1, 1), 6)
        torsion = size(smith(lines, m + 1), m + 1)[1]
        found = 1
        while torsion % p == 0:
            torsion, found = torsion // p, found * p
        assert found == expected, m
        if found > 1:
            row[m] = found
    if p == 5:
        text = (ESSAYS / "odd-primes.md").read_text()
        assert f"| Degree $m$ | {' | '.join(map(str, row))} |" in text
        assert f"M_m)$ | {' | '.join(map(str, row.values()))} |" in text
