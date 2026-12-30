"""Unstable C_2-groups from the group structure of S^3 (`scripts/tables/c2_unstable_groups.py`,
`proofs/c2-unstable-splitting.md`, §§16 to 26): the tables, every value from elsewhere, and five independent tests."""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from functools import cache
from math import prod

import c2_unstable as c2
import c2_unstable_above as above
import c2_unstable_groups as groups
from conftest import real_plain
from test_c2_unstable import (
    BEYOND,
    OCTONIONS,
    SPHERE,
    known,
    pi,
    rank,
    rational_rank,
    written_out,
)


def window() -> list[tuple[int, int, int, int, c2.Group]]:
    return list(groups.cells(pi))


def earlier(p: int, q: int, a: int, b: int) -> c2.Group | None:
    """The value from §§1 to 15 or from elsewhere."""
    if (p, q, a, b) == (3, 2, 3, 2):
        # `c2_degree_fixed_circle`, an item that `known` leaves out
        return [0, 0]
    g = c2.cell(p, q, a, b, pi)
    if g is None:
        g = above.cell(p, q, a, b, pi)
    old = known().get(("c2_unstable", (p, q, a, b)))
    if g is None and old is not None:
        g = written_out(old)
    return None if g is None else above.primary(g)


def test_the_earlier_values_agree() -> None:
    seen = 0
    for p, q, a, b, g in window():
        old = earlier(p, q, a, b)
        if old is not None:
            assert old == g, (p, q, a, b)
            seen += 1
    assert seen == 59


def test_the_tables_are_what_the_program_gives() -> None:
    tables = ((SPHERE, 95, 0), (BEYOND, 125, 1), (OCTONIONS, 11, 2))
    for name, count, kind in tables:
        table = next(t for t in real_plain()["tables"] if t["id"] == name)
        entered = {
            (
                x["target"]["p"],
                x["target"]["q"],
                x["source"]["a"],
                x["source"]["b"],
            ): (x["value"]["latex"], x["value"]["plain"])
            for x in table["cells"]
        }
        assert len(entered) == count
        assert entered == {
            (p, q, a, b): c2.write(g)
            for p, q, a, b, g in window()
            if earlier(p, q, a, b) is None
            and ((p, q) in groups.FAR) + (p >= 7) == kind
        }


def test_the_exact_sequence_of_one_sign_coordinate() -> None:
    """§13.1: the order divides |pi_a(S^p)| |G(a-1, b-1)|, and the groups on both sides bound it from below."""

    def value(p: int, q: int, a: int, b: int) -> c2.Group | None:
        g = groups.cell(p, q, a, b, pi)
        return earlier(p, q, a, b) if g is None else g

    def order(g: c2.Group | None) -> int | None:
        return None if g is None or 0 in g else prod(g)

    seen = 0
    for p, q, a, b, g in window():
        if a - b < 1 or b < 2:
            continue
        here, top = order(g), order(pi(p, a))
        rest = order(value(p, q, a - 1, b - 1))
        if here is None or top is None or rest is None:
            continue
        assert top * rest % here == 0, (p, q, a, b)
        seen += 1
        bottom, left = order(pi(p, a - 1)), order(value(p, q, a, b - 1))
        if bottom is not None and left is not None:
            least = max(Fraction(top, left), Fraction(1))
            least *= max(Fraction(rest, bottom), Fraction(1))
            assert least <= here, (p, q, a, b)
            seen += 1
    assert seen > 150


def test_one_sign_coordinate_moves() -> None:
    """§16.4 between groups that §§9 to 14 give separately: S^{3,1} and S^{3,2}."""
    seen = 0
    for n in range(1, 7):
        for b in range(2, 5):
            left = above.cell(3, 1, n + b, b, pi)
            right = above.cell(3, 2, n + b, b + 1, pi)
            if left is not None and right is not None:
                assert above.primary(left) == above.primary(right), (n, b)
                seen += 1
    assert seen >= 5


def test_the_octonions() -> None:
    """§25.1 and §25.2: S^{7,3} and S^{7,4}, and the splitting of S^{8,4}."""

    def value(p: int, q: int, a: int, b: int) -> c2.Group | None:
        g = groups.cell(p, q, a, b, pi)
        return earlier(p, q, a, b) if g is None else g

    moved = split = 0
    for a in range(6, 17):
        for b in range(9):
            if a - b < 2:
                continue
            one, two = value(7, 3, a, b), value(7, 4, a, b + 1)
            if one is not None and two is not None and a - b >= 3:
                assert above.primary(one) == above.primary(two), (a, b)
                moved += 1
            top = value(15, 8, a, b)
            whole = value(8, 4, a, b)
            fibre = value(7, 4, a - 1, b)
            if top is None or whole is None or fibre is None:
                continue
            assert above.primary(whole) == above.primary(top + fibre), (a, b)
            split += 1
    assert moved >= 15 and split >= 1, (moved, split)


def test_the_ranks() -> None:
    for p, q, a, b, g in window():
        if (p, q) != (2, 1):
            assert rank(g) == rational_rank(p, q, a, b), (p, q, a, b)


def test_the_three_primary_orders() -> None:
    """§16.6: at 3, pi_{a-b}(S^{p-q}) and the invariants in pi_{a-b+1}(S^p) + pi_a(S^p)."""

    def at_three(n: int, i: int) -> int:
        g = pi(n, i) if n and i >= n else []
        assert g is not None
        return prod(3 for x in g if x and x % 3 == 0)

    def fixed(p: int, i: int) -> int:
        """Under a reflection of S^p, p even: pi_i(S^p) = pi_{i-1}(S^{p-1}) + pi_i(S^{2p-1}), with signs -1 and 1."""
        return at_three(2 * p - 1, i) if p % 2 == 0 else 1

    beyond = 0
    for p, q, a, b, g in window():
        if (p, q) == (2, 1):
            continue
        n = a - b
        expected = at_three(p - q, n)
        expected *= at_three(p, n + 1) if q % 2 == 0 else fixed(p, n + 1)
        if q % 2 == 0:
            expected *= at_three(p, a) if b % 2 == 0 else 1
        else:
            plus = fixed(p, a)
            expected *= plus if b % 2 == 0 else at_three(p, a) // plus
        found = prod(3 for x in g if x and x % 3 == 0)
        assert found == expected, (p, q, a, b)
        beyond += (p, q) in groups.FAR
    assert beyond == 136


# The unstable Adams spectral sequence for [Sigma^n RP^b, S^3]: words of Lambda(3) on the classes x^1, ..., x^b.
type Word = tuple[int, ...]


def odd(n: int, k: int) -> bool:
    return 0 <= k <= n and n & k == k


@cache
def admissible(w: Word) -> frozenset[Word]:
    for t in range(len(w) - 1):
        i, n = w[t], w[t + 1] - 2 * w[t] - 1
        if n >= 0:
            out: frozenset[Word] = frozenset()
            for j in range(n):
                if odd(n - j - 1, j):
                    out ^= admissible(
                        (*w[:t], i + n - j, 2 * i + 1 + j, *w[t + 2 :])
                    )
            return out
    return frozenset([w])


def boundary(w: Word, i: int, b: int) -> frozenset[tuple[Word, int]]:
    out: frozenset[tuple[Word, int]] = frozenset()
    for t, n in enumerate(w):
        for j in range(1, n + 1):
            if odd(n - j, j):
                v = admissible((*w[:t], n - j, j - 1, *w[t + 1 :]))
                out ^= frozenset((x, i) for x in v)
    for j in range(1, b - i + 1):
        if odd(i, j):
            out ^= frozenset((x, i + j) for x in admissible((*w, j - 1)))
    return out


def words(length: int, stem: int, top: int) -> Iterator[Word]:
    if length == 0:
        if stem == 0:
            yield ()
        return
    for i in range(min(top, stem) + 1):
        for w in words(length - 1, stem - i, 2 * i):
            yield (i, *w)


def unstable_ext(b: int, n: int, last: int = 7) -> list[tuple[int, int]]:
    """By filtration: the dimension and the rank of the multiplication by lambda_0."""

    def basis(s: int, total: int) -> dict[tuple[Word, int], int]:
        pairs = [
            (w, i)
            for i in range(1, b + 1)
            if s >= 0 and total + i >= 0
            for w in words(s, total + i, 2)
        ]
        return {x: k for k, x in enumerate(pairs)}

    def reduce(v: int, pivots: dict[int, tuple[int, int]], t: int = 0):  # type: ignore[no-untyped-def]
        while v and v.bit_length() in pivots:
            x, y = pivots[v.bit_length()]
            v, t = v ^ x, t ^ y
        return v, t

    def vector(xs: frozenset[tuple[Word, int]], ix) -> int:  # type: ignore[no-untyped-def]
        return sum(1 << ix[x] for x in xs)

    levels = []
    for s in range(last + 2):
        here, above_, below = (
            basis(s, n - 3),
            basis(s + 1, n - 4),
            basis(s - 1, n - 2),
        )
        pivots: dict[int, tuple[int, int]] = {}
        cycles = []
        for x, k in here.items():
            v, t = reduce(vector(boundary(*x, b), above_), pivots, 1 << k)
            if v:
                pivots[v.bit_length()] = v, t
            else:
                cycles.append(t)
        bounds: dict[int, tuple[int, int]] = {}
        for x in below:
            v, _ = reduce(vector(boundary(*x, b), here), bounds)
            if v:
                bounds[v.bit_length()] = v, 0
        levels.append((here, cycles, bounds))
    out = []
    for s in range(last + 1):
        here, cycles, bounds = levels[s]
        up, _, hit = levels[s + 1]
        spanned, doubled = dict(bounds), dict(hit)
        dim = rank_ = 0
        for z in cycles:
            v, _ = reduce(z, spanned)
            if not v:
                continue
            spanned[v.bit_length()] = v, 0
            dim += 1
            twice: frozenset[tuple[Word, int]] = frozenset()
            for (w, i), k in here.items():
                if z >> k & 1:
                    twice ^= frozenset((u, i) for u in admissible((0, *w)))
            v, _ = reduce(vector(twice, up), doubled)
            if v:
                doubled[v.bit_length()] = v, 0
                rank_ += 1
        out.append((dim, rank_))
    return out


def test_the_maps_out_of_projective_spaces() -> None:
    """§17: the 2-primary order and the number of cyclic summands of the 16 groups."""
    for b, row in groups.PROJECTIVE.items():
        for n, g in enumerate(row, start=1):
            table = unstable_ext(b, n)
            even = [x & -x for x in g if x % 2 == 0]
            assert sum(dim for dim, _ in table) == sum(
                x.bit_length() - 1 for x in even
            ), (b, n)
            assert sum(dim - r for dim, r in table) == len(even), (b, n)
