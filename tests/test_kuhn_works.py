"""The spectra L(k) = S^-k Sp^{2^k}/Sp^{2^(k-1)} between the sphere and the integers, by Ext over the Steenrod algebra.

H^*L(k) has the admissible Sq^I of length k with last entry at least 2, in degree |I| - k. By Whitehead's conjecture
(Kuhn) the homotopy groups of the L(k), k >= 1, resolve the stable stems. The table of the essay
`from-the-sphere-to-the-integers` and a necessary condition on the ranks of Ext are computed here.
"""

import csv
import gzip
import re
from functools import cache
from pathlib import Path

STEMS, FILTRATIONS = 16, 10
TOP = STEMS + FILTRATIONS
Seq = tuple[int, ...]


@cache
def admissible_form(seq: Seq) -> frozenset[Seq]:
    """The Adem relations: Sq^seq as a sum of admissible monomials."""
    seq = tuple(x for x in seq if x)
    for i in range(len(seq) - 1):
        a, b = seq[i], seq[i + 1]
        if a < 2 * b:
            out: set[Seq] = set()
            for j in range(a // 2 + 1):
                n, k = b - 1 - j, a - 2 * j
                if 0 <= k <= n and not k & (n - k):
                    out ^= admissible_form(
                        (*seq[:i], a + b - j, j, *seq[i + 2 :])
                    )
            return frozenset(out)
    return frozenset([seq])


@cache
def admissibles(degree: int, last: int = 1) -> tuple[Seq, ...]:
    if degree == 0:
        return ((),)
    return tuple(
        (*rest, a)
        for a in range(last, degree + 1)
        for rest in admissibles(degree - a, 2 * a)
        if rest or a == degree
    )


def ext(k: int) -> dict[tuple[int, int], int]:  # noqa: C901
    """The ranks of Ext^{s,t}(H^*L(k), F_2) for t <= TOP, as {(s, t - s): rank}, by a minimal resolution."""

    def module(degree: int) -> list[Seq]:
        return [i for i in admissibles(degree + k, 2) if len(i) == k]

    gens: list[list[tuple[int, frozenset[tuple[int, Seq]]]]] = [
        [] for _ in range(FILTRATIONS + 1)
    ]
    ranks: dict[tuple[int, int], int] = {}

    def free(s: int, t: int) -> list[tuple[int, Seq]]:
        if s < 0:
            return [(0, i) for i in module(t)]
        return [
            (g, i)
            for g, (d, _) in enumerate(gens[s])
            if d <= t
            for i in admissibles(t - d)
        ]

    def image(s: int, g: int, op: Seq) -> set[tuple[int, Seq]]:
        out: set[tuple[int, Seq]] = set()
        for h, j in gens[s][g][1]:
            for m in admissible_form(op + j):
                if s or (len(m) == k and (not m or m[-1] >= 2)):
                    out ^= {(h, m)}
        return out

    def add(basis: dict[int, tuple[int, int]], v: int, tag: int) -> int | None:
        while v:
            top = v.bit_length() - 1
            if top not in basis:
                basis[top] = (v, tag)
                return None
            v ^= basis[top][0]
            tag ^= basis[top][1]
        return tag

    for t in range(TOP + 1):
        cycles: list[int] = []
        for s in range(FILTRATIONS + 1):
            target = free(s - 1, t)
            index = {x: i for i, x in enumerate(target)}
            basis: dict[int, tuple[int, int]] = {}
            kernel = []
            for n, (g, op) in enumerate(free(s, t)):
                tag = add(
                    basis, sum(1 << index[x] for x in image(s, g, op)), 1 << n
                )
                if tag is not None:
                    kernel.append(tag)
            for z in cycles if s else [1 << i for i in range(len(target))]:
                if add(basis, z, 0) is None:
                    gens[s].append(
                        (
                            t,
                            frozenset(
                                x for i, x in enumerate(target) if z >> i & 1
                            ),
                        )
                    )
                    ranks[s, t - s] = ranks.get((s, t - s), 0) + 1
            cycles = kernel
    return ranks


@cache
def tables() -> list[dict[tuple[int, int], int]]:
    return [ext(k) for k in range(4)]


def test_ranks_have_the_alternating_sum() -> None:
    """If d_k raises the filtration by one: rk L(0) at s = rk L(1) at s-1 - rk L(2) at s-2 + rk L(3) at s-3."""
    e = tables()
    for n in range(1, STEMS + 1):
        for s in range(FILTRATIONS + 1):
            assert e[0].get((s, n), 0) == sum(
                (-1) ** (k - 1) * e[k].get((s - k, n), 0) for k in (1, 2, 3)
            ), (n, s)


def test_lowest_cells() -> None:
    for k, e in enumerate(tables()):
        assert min(n for (s, n) in e if s == 0) == 2 ** (k + 1) - 2 - k


def test_the_table_of_the_essay() -> None:
    text = (
        Path(__file__).parents[1]
        / "web/content/essays/from-the-sphere-to-the-integers.md"
    ).read_text(encoding="utf-8")
    rows = [
        tuple(map(int, r))
        for r in re.findall(
            r"^\| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", text, re.M
        )
    ]
    assert [r[0] for r in rows] == list(range(1, 11))
    e = tables()
    for n, *orders in rows:
        assert orders == [
            2 ** sum(r for (_, m), r in e[k].items() if m == n)
            for k in (2, 1, 0)
        ], n
        assert orders[1] == orders[0] * orders[2]


def test_binary_digits() -> None:
    """Kuhn's Problem 3.1 (Hanoi 2004): Ext^{s,t} = 0 if t has more than s binary digits 1, in the large table."""
    seen = 0
    with gzip.open(
        Path(__file__).parents[1] / "data/ext/motivic-c-large.csv.gz", "rt"
    ) as lines:
        for r in csv.DictReader(lines):
            if r["tau_torsion"] == "":
                s, stem = int(r["filtration"]), int(r["stem"])
                assert (s + stem).bit_count() <= s
                seen += 1
    assert seen == 27262


def test_mahowald_invariants_change_the_parity() -> None:
    """alpha_{i/j} lies in the stem iq - 1, beta_{i/j} in i(p + 1)q - jq - 2, q = 2p - 2."""
    for p, i, j in ((3, 3, 2), (3, 6, 2), (5, 5, 2), (7, 7, 2)):
        q = 2 * p - 2
        assert (i * (p + 1) * q - j * q - 2 - (i * q - 1)) % 2 == 1
    assert (3 * 4 - 1, 3 * 4 * 4 - 2 * 4 - 2) == (11, 38)
