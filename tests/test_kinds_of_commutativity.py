"""Transfer systems: the kinds of commutativity with a symmetry, counted by brute force from the four rules."""

from itertools import combinations
from math import comb

import pytest
from test_infinite_ranks import Elt, group, inv, mul
from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "kinds-of-commutativity.md").read_text(encoding="utf-8")
Sub = frozenset[Elt]
Rel = frozenset[tuple[Sub, Sub]]


def all_subgroups(g: list[Elt]) -> list[Sub]:
    found = {frozenset(group(x)) for x in g}
    found |= {frozenset(group(x, y)) for x, y in combinations(g, 2)}
    return sorted(found, key=len)


def closure(rel: set[tuple[Sub, Sub]], g: list[Elt], subs: list[Sub]) -> Rel:
    """The smallest transfer system that contains rel (without the pairs K -> K)."""
    out, todo = set(rel), list(rel)
    while todo:
        k, h = todo.pop()
        new = {(k & j, j) for j in subs if j <= h}
        new |= {
            (
                frozenset(mul(mul(x, a), inv(x)) for a in k),
                frozenset(mul(mul(x, a), inv(x)) for a in h),
            )
            for x in g
        }
        new |= {(a, h) for a, b in out if b == k} | {
            (k, b) for a, b in out if a == h
        }
        fresh = {(a, b) for a, b in new if a != b} - out
        out |= fresh
        todo += fresh
    return frozenset(out)


def transfer_systems(g: list[Elt]) -> set[Rel]:
    subs = all_subgroups(g)
    pairs = [(k, h) for k in subs for h in subs if k < h]
    seen: set[Rel] = {frozenset()}
    todo: list[Rel] = [frozenset()]
    while todo:
        r = todo.pop()
        for p in pairs:
            if p not in r:
                bigger = closure({*r, p}, g, subs)
                if bigger not in seen:
                    seen.add(bigger)
                    todo.append(bigger)
    return seen


def cyclic(n: int) -> list[Elt]:
    return group(tuple((i + 1) % n for i in range(n)))


@pytest.mark.parametrize("n", range(5))
def test_catalan(n: int) -> None:
    count = len(transfer_systems(cyclic(1 << n)))
    assert count == comb(2 * n + 2, n + 1) // (n + 2)
    assert count == int(row("kinds of multiplication", TEXT)[n])
    pairs = comb(3 * n + 4, n + 1) // (3 * n + 4)
    assert pairs == int(row("pairs of addition and multiplication", TEXT)[n])


def test_other_groups() -> None:
    s3 = group((1, 0, 2), (0, 2, 1))
    v4 = group((1, 0, 2, 3), (0, 1, 3, 2))
    counts = [len(transfer_systems(x)) for x in (s3, cyclic(6), v4)]
    assert counts == [9, 10, 19]
    assert "9 kinds for the symmetries $S_3$" in TEXT
    assert "10 for $C_6$, and 19 for" in TEXT
