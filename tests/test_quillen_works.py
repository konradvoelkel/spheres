"""What the essays take from the works of Daniel Quillen, computed again (research/quillen-ideas.md)."""

from __future__ import annotations

import itertools
import re
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import comb, gcd
from pathlib import Path

ESSAYS = Path(__file__).parents[1] / "web/content/essays"
Quat = tuple[Fraction, Fraction, Fraction, Fraction]


def rows(essay: str, first: str) -> list[list[str]]:
    """The body of the table in an essay whose head begins with `first`."""
    lines = (ESSAYS / essay).read_text(encoding="utf-8").split("\n")
    start = next(i for i, x in enumerate(lines) if x.startswith(first))
    body = itertools.takewhile(lambda x: x.startswith("|"), lines[start + 2 :])
    return [[c.strip() for c in x.strip("|").split("|")] for x in body]


def image_of_j(n: int) -> int:
    """The order in the stem 4n - 1: twice the denominator of B_2n / 2n."""
    b = [Fraction(1)]
    for m in range(1, 2 * n + 1):
        b.append(
            -sum((comb(m + 1, k) * b[k] for k in range(m)), Fraction(0))
            / (m + 1)
        )
    return 2 * (b[2 * n] / (2 * n)).denominator


def test_finite_fields_see_the_complex_e_invariant() -> None:
    primes = [p for p in range(2, 100) if all(p % d for d in range(2, p))]
    table = rows("image-of-j.md", "| Stem | image of J | $\\mathbb{F}_2$")
    assert len(table) == 5
    for row in table:
        stem, order, *seen = map(int, row)
        n = (stem + 1) // 4
        assert order == image_of_j(n)
        for p, value in zip((2, 3, 5, 7, 11), seen, strict=True):
            rest = order // (
                2 if n % 2 else 1
            )  # the complex invariant loses a factor 2 for odd n
            while rest % p == 0:
                rest //= p
            assert value == rest
            assert (
                p ** (2 * n) - 1
            ) % value == 0  # it fits into K_{4n-1} of the field
        assert (
            reduce(gcd, [p ** (2 * n) - 1 for p in primes if order % p])
            == order
        )


def test_k_groups_of_the_integers() -> None:
    text = (ESSAYS / "image-of-j.md").read_text(encoding="utf-8")
    assert [2 * image_of_j(n) for n in (1, 3, 5)] == [48, 1008, 528]
    assert [image_of_j(n) for n in (2, 4, 6)] == [240, 480, 65520]
    for order in (48, 1008, 528, 240, 480, 65520):
        assert f"$\\mathbb{{Z}}/{order}$" in text


def mul(a: Quat, b: Quat) -> Quat:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def span(gens: tuple[Quat, ...], one: Quat) -> frozenset[Quat]:
    group, new = {one}, [one]
    while new:
        x = new.pop()
        for g in gens:
            if (y := mul(x, g)) not in group:
                group.add(y)
                new.append(y)
    return frozenset(group)


def test_the_binary_tetrahedral_group() -> None:
    o, h = Fraction(1), Fraction(1, 2)
    z = Fraction(0)
    one: Quat = (o, z, z, z)
    units: list[Quat] = []
    for s in (o, -o):
        units += [(s, z, z, z), (z, s, z, z), (z, z, s, z), (z, z, z, s)]
    units += [
        (a, b, c, d) for a, b, c, d in itertools.product((h, -h), repeat=4)
    ]
    group = frozenset(units)
    assert len(group) == 24
    assert {mul(a, b) for a in group for b in group} == group
    # it acts on the lines through its four subgroups of order 3 by the even permutations, with kernel ±1
    inverse = {a: b for a in group for b in group if mul(a, b) == one}
    threes = sorted(
        {span((g,), one) for g in group if len(span((g,), one)) == 3},
        key=sorted,
    )
    assert len(threes) == 4
    perm = {
        g: tuple(
            threes.index(frozenset(mul(mul(g, x), inverse[g]) for x in t))
            for t in threes
        )
        for g in group
    }
    even = {
        p
        for p in itertools.permutations(range(4))
        if sum(p[i] > p[j] for i, j in itertools.combinations(range(4), 2)) % 2
        == 0
    }
    assert set(perm.values()) == even
    assert set(Counter(perm.values()).values()) == {2}
    i, j = (z, o, z, z), (z, z, o, z)
    assert {perm[i], perm[j]} <= {(1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)}
    assert mul(i, j) != mul(j, i)
    orders = {
        len(span(pair, one)) for pair in itertools.product(group, repeat=2)
    }
    table = rows("permutations.md", "| Subgroup |")
    assert orders == {int(r[1]) for r in table}
    for r in table:
        multiple = re.match(r"\$(\d*)\\nu", r[2])
        assert multiple and int(multiple[1] or 1) * int(r[1]) == 24
    assert 5 * 5 % 24 == 1  # Poincaré's sphere: 5 x = ν gives x = 5 ν


def test_first_coefficients_of_the_formal_group_law() -> None:
    """ψ(F) = ψ(x) + ψ(y) to degree 4, at enough whole values of P_1, P_2, P_3 for the identity of polynomials."""
    Poly = dict[tuple[int, int], Fraction]

    def times(f: Poly, g: Poly) -> Poly:
        out: Poly = {}
        for (a, b), c in f.items():
            for (d, e), k in g.items():
                if a + b + d + e <= 4:
                    out[a + d, b + e] = (
                        out.get((a + d, b + e), Fraction(0)) + c * k
                    )
        return out

    for p1, p2, p3 in itertools.product(range(4), range(3), range(2)):
        a, b, c = -p1, p1**2 - p2, -(p1**3 - 2 * p1 * p2 + p3)
        d = Fraction(-5 * p1**3 + 8 * p1 * p2 - 3 * p3, 2)
        law: Poly = {(1, 0): Fraction(1), (0, 1): Fraction(1), (2, 2): d}
        law |= {
            (1, 1): Fraction(a),
            (2, 1): Fraction(b),
            (1, 2): Fraction(b),
            (3, 1): Fraction(c),
            (1, 3): Fraction(c),
        }
        total: Poly = {}
        power: Poly = {(0, 0): Fraction(1)}
        for n, p in enumerate((1, p1, p2, p3), 1):
            power = times(power, law)
            for k, v in power.items():
                total[k] = total.get(k, Fraction(0)) + Fraction(p, n) * v
        want = {
            (n, 0): Fraction(p, n) for n, p in enumerate((1, p1, p2, p3), 1)
        }
        want |= {(0, n): v for (n, _), v in want.items()}
        assert {k: v for k, v in total.items() if v} == {
            k: v for k, v in want.items() if v
        }


def test_spin_representations_and_vector_fields() -> None:
    heads = [
        x
        for x in (ESSAYS / "from-unstable-to-stable.md")
        .read_text(encoding="utf-8")
        .split("\n")
        if x.startswith("| $2^{h(r)}$")
    ]
    dims = [int(c) for c in heads[0].strip("|").split("|")[1:]]
    assert dims == [1, 2, 4, 4, 8, 8, 8, 8, 16]

    def dim(r: int) -> int:
        return int(dims[(r - 1) % 8] * 16 ** ((r - 1) // 8))

    for n in range(1, 3000):
        v = (n & -n).bit_length() - 1
        assert 8 * (v // 4) + 2 ** (v % 4) == max(
            r for r in range(1, 40) if n % dim(r) == 0
        )


def cells(n: int, top: int) -> list[int]:
    """The cells of ΩSU(n) in the dimensions 0, 2, ..., 2 top, by the formula of the essay."""
    count = [0] * (top + 1)
    # an entry of size m makes the sum of the differences at least n m, and at most n(n-1)/2 is taken off
    size = (top + n * (n - 1) // 2) // n
    for head in itertools.product(range(-size, size + 1), repeat=n - 1):
        lam = (*head, -sum(head))
        pairs = list(itertools.combinations(lam, 2))
        half = sum(abs(a - b) for a, b in pairs) - sum(a > b for a, b in pairs)
        if half <= top:
            count[half] += 1
    return count


def series(degrees: range, top: int) -> list[int]:
    out = [1] + [0] * top
    for d in degrees:
        for k in range(d, top + 1):
            out[k] += out[k - d]
    return out


def test_cells_of_the_loops_on_su_n() -> None:
    table = [
        [int(c) for c in r[1:]]
        for r in rows("bott-periodicity.md", "| Dimension | 0 | 2")
    ]
    for n, row in zip((2, 3, 4, 5), table, strict=False):
        assert row == cells(n, 6) == series(range(1, n), 6)
    assert table[4] == series(range(1, 7), 6)


def test_wittens_table_is_botts() -> None:
    stable = {
        r[0]: r[1:] for r in rows("bott-periodicity.md", "| $i$ modulo 8 |")
    }
    so, sp = (
        stable["$\\pi_i(\\operatorname{SO})$"],
        stable["$\\pi_i(\\operatorname{Sp})$"],
    )
    witten = rows("bott-periodicity.md", "| Colour group |")
    assert witten[1][2:] == [
        "$\\mathbb{Z}/2$",
        *so[1:4],
    ]  # π_0(O) = Z/2, though SO is connected
    assert witten[2][2:] == sp[0:4]
