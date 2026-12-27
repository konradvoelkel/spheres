"""Words in free groups for pi_4(S^2) and pi_6(S^2), after Wu, Bartholdi and Mikhailov, and a few checks beside them."""

import re
from itertools import combinations, permutations
from math import gcd
from pathlib import Path

from atlas.kinds import cell_key
from conftest import real_atlas, real_table
from test_classical_spectra import group, part

ESSAYS = Path(__file__).parents[1] / "web/content/essays"
Poly = dict[tuple[int, ...], int]
Word = tuple[int, ...]


def add(a: Poly, b: Poly, c: int = 1) -> Poly:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for k, v in a.items():
        for m, w in b.items():
            out[k + m] = out.get(k + m, 0) + v * w
    return {k: v for k, v in out.items() if v}


def bracket(*xs: Poly) -> Poly:
    out = xs[0]
    for y in xs[1:]:
        out = add(mul(out, y), mul(y, out), -1)
    return out


class Lattice:
    """The integral span of some vectors, in echelon form."""

    def __init__(self) -> None:
        self.rows: dict[tuple[int, ...], Poly] = {}

    def insert(self, v: Poly) -> None:
        while v:
            k = min(v)
            if k not in self.rows:
                self.rows[k] = v
                return
            u = self.rows[k]
            v = add(v, u, -(v[k] // u[k]))
            if k in v:
                self.rows[k], v = v, u

    def __contains__(self, v: Poly) -> bool:
        while v:
            k = min(v)
            if k not in self.rows or v[k] % self.rows[k][k]:
                return False
            v = add(v, self.rows[k], -(v[k] // self.rows[k][k]))
        return True


def letters(n: int, dead: int = 0) -> list[Poly]:
    """X_1, ..., X_n with sum 0; the letter `dead` is set to 0."""
    if dead == n:
        xs: list[Poly] = [{(i,): 1} for i in range(1, n - 1)]
        xs.append({(i,): -1 for i in range(1, n - 1)})
        return [*xs, {}]
    xs = [{(i,): 1} if i != dead else {} for i in range(1, n)]
    return [*xs, {(i,): -1 for i in range(1, n) if i != dead}]


def order_two(x: list[Poly]) -> Poly:
    return bracket(bracket(x[0], x[2]), bracket(x[1], x[2]))


def order_three(x: list[Poly]) -> Poly:
    out: Poly = {}
    y = [bracket(x[i], x[4]) for i in range(4)]
    for a, b in combinations(range(4), 2):
        c, d = (i for i in range(4) if i not in (a, b))
        sign = (-1) ** (a + b + 1)
        out = add(out, bracket(y[a], y[b], bracket(x[c], x[d])), sign)
    return out


def test_leading_terms() -> None:
    for n, element, order in ((4, order_two, 2), (6, order_three, 3)):
        assert all(not element(letters(n, i)) for i in range(1, n + 1))
        x, cheap = letters(n), Lattice()
        for p in permutations(range(n)):
            if p[0] < p[1]:
                cheap.insert(bracket(*(x[i] for i in p)))
        multiples = [
            add({}, element(x), m) in cheap for m in range(1, order + 1)
        ]
        assert multiples == [False] * (order - 1) + [True]


def reduce(w: Word) -> Word:
    out: list[int] = []
    for a in w:
        if out and out[-1] == -a:
            out.pop()
        else:
            out.append(a)
    return tuple(out)


def inverse(w: Word) -> Word:
    return tuple(-a for a in reversed(w))


def com(a: Word, b: Word) -> Word:
    return reduce(inverse(a) + inverse(b) + a + b)


def vanishing(w: Word, n: int) -> list[int]:
    """The letters x_i, i <= n, with x_1 ... x_n = 1, whose removal makes w trivial; w is in x_1, ..., x_{n-1}."""
    out = [
        i for i in range(1, n) if not reduce(tuple(a for a in w if abs(a) != i))
    ]
    last = tuple(-i for i in range(n - 2, 0, -1))
    images = {n - 1: last, 1 - n: inverse(last)}
    if not reduce(tuple(b for a in w for b in images.get(a, (a,)))):
        out.append(n)
    return out


def test_words() -> None:
    word = com(com((1,), (3,)), com((1, 2), (3,)))
    assert vanishing(word, 4) == [1, 2, 3, 4]
    c: Word = (1, 2, 3)
    assert vanishing(com(com(c, (2,)), com(c, (1,))), 4) != [1, 2, 3, 4]
    assert vanishing(com(com(c, (1, 2)), com(c, (1,))), 4) == [1, 2, 3, 4]
    c = (1, 2, 3, 4)
    printed = com(
        com(com(c, (3,)), com(c, (2,))), com(com(c, (2, 3)), com(c, (1,)))
    )
    right = com(
        com(com(c, (1, 2, 3)), com(c, (1, 2))),
        com(com(c, (1, 2, 3)), com(c, (1,))),
    )
    assert vanishing(printed, 5) != [1, 2, 3, 4, 5]
    assert vanishing(right, 5) == [1, 2, 3, 4, 5]


def test_two_primary_part_of_the_three_sphere() -> None:
    atlas, table = real_atlas(), real_table()
    zero = []
    for i in range(4, 35):
        v = atlas.group_value(
            table,
            "classical_unstable",
            cell_key({"n": 3}, {"i": i}),
            "integral",
        )
        assert v is not None
        if not part(group(v["plain"])[1], 2):
            zero.append(i)
    assert zero == [9, 10]


def test_quaternionic_cohomotopy() -> None:
    assert {gcd(n - 1, 24) for n in range(7, 200, 6)} == {6, 12, 24}
    assert gcd(7 - 1, 24) == 6


def two(m: int) -> int:
    return (m & -m).bit_length() - 1


def test_quaternionic_james_numbers() -> None:
    """Čadek and Crabb's 2-adic formula against the table of the essay; at r = 1 it would give 2."""
    text = (ESSAYS / "from-unstable-to-stable.md").read_text(encoding="utf-8")
    row = re.search(r"^\| \$c_k\$, over .*? \| (.*) \|$", text, re.M)
    assert row
    for r, c in enumerate(map(int, row[1].split(" | ")), start=2):
        assert two(c) == max(
            [2 * r - 1, *(2 * i + two(i) for i in range(1, r))]
        )
