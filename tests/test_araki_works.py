"""Statements after Shoro Araki (partly with Hirosi Toda) that the essays use."""

from itertools import product
from math import gcd

import pytest
from test_tomdieck_works import Burnside, Group, closure, conj, even

# {S^{n+i}M_q, S^nM_q} for i = -1, 0, 1, 2: Araki-Toda 1965, Theorem 4.1, p. 97


def printed(q: int) -> list[list[int]]:
    g = gcd(q, 24)
    if q % 2:
        return [[q], [q], [], [g]]
    if q % 4:
        return [[q], [2 * q], [2, 2], [2, 2, g]]
    return [[q], [q, 2], [2, 2, 2], [2, 2, 2, g]]


def order(group: list[int]) -> int:
    n = 1
    for c in group:
        n *= c
    return n


@pytest.mark.parametrize("q", range(2, 49))
def test_orders_of_self_maps(q: int) -> None:
    """|{S^i M, M}| = |pi_{i+1}(M)/q| * |pi_i(M)[q]|, with pi_i(M) for i <= 3 from the stems 0 to 3."""
    even_q = q % 2 == 0
    pi = {
        -1: [],
        0: [q],
        1: [2] if even_q else [],
        2: [] if not even_q else [4] if q % 4 else [2, 2],
        3: [gcd(q, 24)]
        + ([2] if even_q else []),  # q kills it, so only the order matters
    }
    for i, group in zip(range(-1, 3), printed(q), strict=True):
        modulo = (
            order([gcd(q, c) for c in pi[i + 1]]) if i < 2 else order(pi[3])
        )
        torsion = order([gcd(q, c) for c in pi[i]])
        assert order(group) == modulo * torsion


def test_functional_square() -> None:
    """Sq^2 on the smash product of two Moore spectra: q * id = i eta pi exactly for q = 2 mod 4."""
    for q in range(2, 40):
        bockstein = q % 4 == 2  # Sq^1 is not zero on H^*(M_q; F_2)
        assert (2 * q in [order([c]) for c in printed(q)[1]]) == bockstein


def symmetric(n: int) -> Group:
    return closure([(1, 0, *range(2, n)), (*range(1, n), 0)], n)


def test_perfect_subgroups_of_s5() -> None:
    """Two classes of perfect subgroups, and the block of A_5 in A(S_5) is A(C_2)."""
    g = symmetric(5)
    b = Burnside(g)
    assert len(g) == 120
    a5 = frozenset(p for p in g if even(p))
    perfect = []
    for c in b.classes:
        h = c[0]
        inverse = {
            x: next(y for y in h if all(x[y[i]] == i for i in range(5)))
            for x in h
        }
        commutators = {
            tuple(x[y[inverse[x][inverse[y][i]]]] for i in range(5))
            for x, y in product(h, repeat=2)
        }
        if closure(commutators, 5) == h:
            perfect.append(h)
    assert sorted(map(len, perfect)) == [1, 60]
    assert all(conj(a5, x) == a5 for x in g)
    # the marks (S_5, A_5) = (x, y) and 0 on all smaller subgroups occur exactly for x = y mod 2
    where = {
        len(c[0]): i for i, c in enumerate(b.classes) if len(c[0]) in (120, 60)
    }
    for x, y in product(range(-3, 4), repeat=2):
        marks = [0] * len(b.classes)
        marks[where[120]], marks[where[60]] = x, y
        assert b.contains(marks) == ((x - y) % 2 == 0)
