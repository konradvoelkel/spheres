"""Equivariant symmetric products after Stefan Schwede: pi_0^G(Sp^n) for small groups G.

By Theorem 3.12 and Proposition 4.1 of arXiv 1403.1355v2 the group is the free abelian group on the classes of
subgroups of G, modulo [H : K] [G/H] - [G/K] for all pairs K <= H of index at most n.
"""

import re
from functools import cache
from itertools import permutations
from math import prod
from pathlib import Path

import pytest
from atlas.kinds import cell_key
from conftest import real_atlas, real_table
from test_classical_spectra import group, part
from test_tomdieck_works import A5, S3, Burnside, Group

S4: Group = frozenset(permutations(range(4)))
S5: Group = frozenset(permutations(range(5)))
A4: Group = frozenset(
    g
    for g in S4
    if sum(g[i] > g[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0
)


def smith(rows: list[list[int]], width: int) -> tuple[int, list[int]]:
    """(rank of the cokernel, elementary divisors > 1) of the lattice spanned by the rows in Z^width."""
    rows = [r for r in map(list, {tuple(r) for r in rows}) if any(r)]
    divisors = []
    while rows:
        i, j = min(
            ((i, j) for i, r in enumerate(rows) for j, x in enumerate(r) if x),
            key=lambda ij: abs(rows[ij[0]][ij[1]]),
        )
        p = rows[i][j]
        clean = True
        for k, r in enumerate(rows):
            if k != i and r[j]:
                f = r[j] // p
                rows[k] = [x - f * y for x, y in zip(r, rows[i], strict=True)]
                clean &= rows[k][j] == 0
        if not clean:
            continue
        for m in range(width):
            if m != j and rows[i][m]:
                f = rows[i][m] // p
                for r in rows:
                    r[m] -= f * r[j]
                clean &= rows[i][m] == 0
        if not clean:
            continue
        bad = next(
            (r for k, r in enumerate(rows) if k != i and any(x % p for x in r)),
            None,
        )
        if bad is not None:
            rows[i] = [x + y for x, y in zip(rows[i], bad, strict=True)]
            continue
        divisors.append(abs(p))
        rows = [r for k, r in enumerate(rows) if k != i and any(r)]
    return width - len(divisors), [d for d in divisors if d > 1]


@cache
def symmetric_products(g: Group) -> list[tuple[int, list[int]]]:
    """pi_0^G(Sp^n) for n = 1, 2, ... until it is Z."""
    b = Burnside(g)
    size = len(b.classes)
    pairs = [
        (len(h[0]) // len(k[0]), i, j)
        for i, h in enumerate(b.classes)
        for j, k in enumerate(b.classes)
        if len(h[0]) > len(k[0])
        and len(h[0]) % len(k[0]) == 0
        and any(x <= h[0] for x in k)
    ]
    out = []
    for n in range(1, len(g) + 1):
        rows = []
        for index, i, j in pairs:
            if index <= n:
                row = [0] * size
                row[i], row[j] = index, -1
                rows.append(row)
        out.append(smith(rows, size))
        if out[-1] == (1, []):
            break
    return out


@pytest.mark.parametrize(
    ("g", "expected"),
    [
        (S3, [(4, []), (2, []), (1, [])]),
        (S4, [(11, []), (3, []), (1, [3]), (1, [])]),
        (A5, [(9, []), (5, []), (3, [3]), (3, []), (1, [5]), (1, [])]),
    ],
)
def test_printed_examples(
    g: Group, expected: list[tuple[int, list[int]]]
) -> None:
    """Examples 4.5, 4.6 and 4.10, pp. 28-30."""
    assert symmetric_products(g) == expected


def test_symmetric_group_on_five_letters() -> None:
    """Not in the paper, which shows only that the sequence ends at n = 6 (Example 4.14)."""
    assert symmetric_products(S5) == [
        (19, []),
        (5, []),
        (3, [3]),
        (3, []),
        (1, [5]),
        (1, []),
    ]


def test_smith() -> None:
    assert smith([[2, 4], [6, 8]], 2) == (0, [2, 4])
    assert smith([[2, 0], [0, 3]], 2) == (0, [6])
    assert prod(smith([[4, 6], [2, 8]], 2)[1]) == 20


def test_alternating_group_on_four_letters() -> None:
    assert symmetric_products(A4) == [(5, []), (3, []), (1, [3]), (1, [])]


@pytest.mark.parametrize("p", [3, 5])
def test_stems_without_odd_torsion(p: int) -> None:
    """Schwede, arXiv 1201.0899v1, p. 18: the p-parts of the stems jpq - 3 and jpq - 2 vanish for j = 2, ..., p."""
    atlas, table = real_atlas(), real_table()
    pq = p * (2 * p - 2)
    seen = 0
    for k in sorted(j * pq - e for j in range(2, p + 1) for e in (2, 3)):
        v = (
            atlas.group_value(
                table, "classical_stable", cell_key({}, {"k": k}), "integral"
            )
            if k <= 90
            else None
        )
        if v is None or (v["cand"].localization or {"at": p}).get("at") != p:
            continue
        assert not part(group(v["plain"])[1], p), k
        seen += 1
    assert seen == {3: 4, 5: 2}[p]


def test_the_table_of_the_essay() -> None:
    text = (
        Path(__file__).parents[1]
        / "web/content/essays/from-the-sphere-to-the-integers.md"
    ).read_text(encoding="utf-8")
    groups = {
        r"\Sigma_3": S3,
        r"\Sigma_4": S4,
        r"\Sigma_5": S5,
        "A_4": A4,
        "A_5": A5,
    }
    rows = re.findall(r"^\| \$(\S+)\$ \| (\$\\mathbb\{Z\}\^.*) \|$", text, re.M)
    assert {name for name, _ in rows} == set(groups)
    for name, row in rows:
        shown = [x.strip().strip("$") for x in row.split("|")]
        computed = symmetric_products(groups[name])
        computed += [(1, [])] * (6 - len(computed))
        for cell, (rank, torsion) in zip(shown, computed, strict=True):
            free = r"\mathbb{Z}" + (
                f"^{{{rank}}}" if rank > 9 else f"^{rank}" if rank > 1 else ""
            )
            assert cell == free + "".join(
                rf"\oplus\mathbb{{Z}}/{d}" for d in torsion
            ), name
