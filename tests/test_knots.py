"""Checks for the essay on knots: Jones polynomials by state sums, and the squares on the pieces."""

from __future__ import annotations

from collections import Counter
from itertools import product
from math import comb

from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "knots.md").read_text(encoding="utf-8")
Diagram = list[tuple[int, int, int, int]]
TREFOIL: Diagram = [(1, 4, 2, 5), (3, 6, 4, 1), (5, 2, 6, 3)]  # left-handed
T34: Diagram = [
    (4, 2, 5, 1),
    (8, 4, 9, 3),
    (9, 15, 10, 14),
    (5, 13, 6, 12),
    (13, 7, 14, 6),
    (11, 1, 12, 16),
    (15, 11, 16, 10),
    (2, 8, 3, 7),
]


def loops(pairs: list[tuple[int, int]]) -> int:
    parent = {x: x for p in pairs for x in p}

    def find(x: int) -> int:
        while parent[x] != x:
            x = parent[x]
        return x

    for a, b in pairs:
        parent[find(a)] = find(b)
    return sum(1 for x in parent if parent[x] == x)


def jones(diagram: Diagram, negative: int) -> dict[int, int]:
    """The unnormalized Jones polynomial, exponent of q to coefficient; all crossings have the same sign or `negative` count."""
    positive = len(diagram) - negative
    out: Counter[int] = Counter()
    for state in product((0, 1), repeat=len(diagram)):
        pairs = []
        for (i, j, k, m), s in zip(diagram, state, strict=True):
            pairs += [(i, m), (j, k)] if s else [(i, j), (k, m)]
        r, n = sum(state), loops(pairs)
        for up in range(n + 1):
            out[r + positive - 2 * negative + 2 * up - n] += (-1) ** (
                r + negative
            ) * comb(n, up)
    return {e: c for e, c in out.items() if c}


def test_the_trefoil() -> None:
    poly = jones(TREFOIL, 3)
    assert poly == {-9: -1, -5: 1, -3: 1, -1: 1}
    degrees = [int(x.strip("$")) for x in row("$j$", TEXT)]
    want = [
        f"${'+' if poly[j] > 0 else '-'}q^{{{j}}}$" if j in poly else "$0$"
        for j in degrees
    ]
    assert row("contribution to the polynomial", TEXT) == want


def test_the_torus_knot() -> None:
    poly = jones(T34, 0)
    assert poly == {5: 1, 7: 1, 9: 1, 11: 1, 15: -1, 17: -1}


def test_squares_on_the_pieces() -> None:
    """Sq^k x^n = C(n, k) x^(n + k) on real projective spaces."""
    assert (
        comb(3, 2) % 2 == 1 and comb(3, 1) % 2 == 1 and comb(4, 1) % 2 == 0
    )  # RP^5/RP^2
    assert (
        comb(2, 2) % 2 == 1 and comb(2, 1) % 2 == 0 and comb(3, 1) % 2 == 1
    )  # RP^4/RP^1
