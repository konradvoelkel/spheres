"""The essay `braids`, recomputed: the braid of the Hopf map (Artin's action on a free group, exact), that it is Brunnian, the
homotopy groups of S^2 from the atlas, and the mod 2 homology of the braid groups."""

from __future__ import annotations

import re
from functools import cache
from math import prod
from pathlib import Path

from conftest import real_table
from test_atlas import pick
from test_segal_weight_zero import plain

ROOT = Path(__file__).parents[1]
TEXT = (ROOT / "web/content/essays/braids.md").read_text()
Word = tuple[int, ...]
ETA = (-2, 1) * 3


def reduced(w: Word) -> Word:
    out: list[int] = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def inverse(w: Word) -> Word:
    return tuple(-x for x in reversed(w))


def artin(braid: Word, n: int = 3) -> tuple[Word, ...]:
    """The automorphism of the free group on n letters; Artin's theorem: it determines the braid."""
    images: list[Word] = [(i,) for i in range(1, n + 1)]

    def put(w: Word) -> Word:
        return reduced(
            tuple(
                y
                for x in w
                for y in (images[x - 1] if x > 0 else inverse(images[-x - 1]))
            )
        )

    for s in braid:
        i = abs(s)
        step: dict[int, Word] = {j: (j,) for j in range(1, n + 1)}
        if s > 0:
            step[i], step[i + 1] = (i, i + 1, -i), (i,)
        else:
            step[i], step[i + 1] = (i + 1,), (-(i + 1), i, i + 1)
        images = [put(step[j]) for j in range(1, n + 1)]
    return tuple(images)


def without(braid: Word, strand: int, n: int = 3) -> Word:
    """The braid with the strand that starts at this place removed."""
    at = list(range(1, n + 1))
    out = []
    for s in braid:
        i = abs(s)
        gone = at.index(strand) + 1
        if gone not in (i, i + 1):
            j = i - (gone < i)
            out.append(j if s > 0 else -j)
        at[i - 1], at[i] = at[i], at[i - 1]
    return tuple(out)


def test_the_hopf_map_is_the_borromean_braid() -> None:
    assert artin((1, 2, 1)) == artin((2, 1, 2))
    a12, a23, a13 = (1, 1), (2, 2), (2, 1, 1, -2)
    x1, x2 = a13 + a23, a12 + a13
    assert artin(x2 + x1 + inverse(x2) + inverse(x1)) == artin(ETA)
    assert artin(ETA) != artin(())
    for strand in (1, 2, 3):
        assert artin(without(ETA, strand), 2) == artin((), 2)
    js = (ROOT / "web/site/pages/essays.mjs").read_text()
    assert f"ETA_BRAID = [{', '.join(map(str, ETA))}]" in js


def test_groups_of_the_sphere() -> None:
    row = re.search(
        r"^\| Braids of the sphere modulo .*? \| (.*) \|$", TEXT, re.M
    )
    assert row
    assert [plain(x) for x in row[1].split(" | ")] == [
        pick(
            real_table(),
            "classical_unstable",
            {"n": 2},
            {"i": k},
            "sections",
            "integral",
        ).plain
        for k in range(4, 11)
    ]


@cache
def binary_partitions(r: int, parts: int, top: int = 64) -> int:
    if r == 0 or parts == 0:
        return int(r == parts == 0)
    return sum(
        binary_partitions(r - 2**e, parts - 1, 2**e)
        for e in range(top.bit_length())
        if 2**e <= r
    )


def monomials(q: int, r: int | None, j: int = 1) -> int:
    """Monomials in xi_j, xi_(j+1), ... of degree q; xi_j has degree 2^j - 1 and needs 2^j strands."""
    if q == 0:
        return 1
    if 2**j - 1 > q or (r is not None and 2**j > r):
        return 0
    return monomials(q, r, j + 1) + monomials(
        q - 2**j + 1, None if r is None else r - 2**j, j
    )


def test_homology_of_braid_groups() -> None:
    for r in (2, 4, 6, 8):
        cells = [monomials(q, r) for q in range(8)]
        assert f"| $B_{r}$ | {' | '.join(map(str, cells))} |" in TEXT
    loops = [monomials(q, None) for q in range(8)]
    assert f"| $\\Omega^2S^3$ | {' | '.join(map(str, loops))} |" in TEXT
    for r in range(1, 25):
        for q in range(r):
            assert monomials(q, r) == binary_partitions(r, r - q)


def test_level_four() -> None:
    # |SL_2(Z/4)| = 4^3 (1 - 1/4); the subgroup is free, of Euler characteristic index * (-1/6)
    order = sum(
        (a * d - b * c) % 4 == 1
        for a in range(4)
        for b in range(4)
        for c in range(4)
        for d in range(4)
    )
    assert order == prod((2, 24))
    assert 1 + (order // 2) // 6 == 5


def test_the_braid_of_eta_squared_needs_all_strands() -> None:
    """[[z0, z1 z2], [z0, z1]] with z0 z1 z2 z3 = 1: each strand taken away leaves the trivial walk; the word itself is not trivial."""

    def times(*ws: Word) -> Word:
        return reduced(tuple(x for w in ws for x in w))

    def bracket(a: Word, b: Word) -> Word:
        return times(inverse(a), inverse(b), a, b)

    def eta2(z0: Word, z1: Word, z2: Word) -> Word:
        return bracket(bracket(z0, times(z1, z2)), bracket(z0, z1))

    a, b, c = (1,), (2,), (3,)
    assert eta2(a, b, c) != ()
    assert eta2((), b, c) == eta2(a, (), c) == eta2(a, b, ()) == ()
    assert eta2(a, b, times(inverse(b), inverse(a))) == ()  # z3 = 1
