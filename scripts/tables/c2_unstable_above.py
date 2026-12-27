"""Unstable $C_2$-equivariant groups pi_{a,b}(S^{p,q}) with more sign coordinates in the source than in the target.

b = q + d with d >= 1. Proofs: `research/c2-unstable-splitting.md`, §§9 to 14; the numbers stand at each case.
In the range of §9 the group is E + (A x_B G): A = pi_n(S^{p-q}), B the stable stem m = (a - b) - (p - q), G the
homotopy of a finite spectrum (table `STABLE`), and E the cokernel of A' + G' -> B' one degree higher.

    uv run python scripts/tables/c2_unstable_above.py    # the cells of the table, one per line
"""

from __future__ import annotations

import sys
from collections.abc import Iterator
from fractions import Fraction
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import c2_unstable as c2

type Group = list[int]  # orders of cyclic summands, 0 for Z
type Mapped = list[
    tuple[int, int]
]  # cyclic summands (order, image in the stem m)

STEMS = {
    0: 0,
    1: 2,
    2: 2,
    3: 24,
    4: 1,
    5: 1,
    6: 2,
}  # pi^s_m is cyclic for m <= 6; 1 is the group 0

# E^infinity: pi_i(S^p) -> pi^s_{i-p} is bijective for i - p <= K_MAX[p] (§9.1).
K_MAX = {3: 2, 4: 2, 5: 3, 6: 4, 7: 6, 8: 6}

# §§10, 11: STABLE[d][q][m], the groups pi_m(C_d^q) with the fixed point map to pi^s_m.
# On pi^s_3 = Z/24 the values for q = 4 on the last summand are odd; only the parity matters (§10.4).
STABLE: dict[int, dict[int, list[Mapped]]] = {
    1: {
        1: [[(0, 2)], [(2, 0)], [(2, 0)], [(24, 2)], []],
        2: [[(0, 2)], [(2, 0), (0, 1)], [(2, 0), (2, 1)], [(24, 2), (2, 12)], [(24, 0)]],
        3: [[(0, 2)], [(2, 0), (2, 1)], [(2, 0), (2, 1)], [(24, 2), (4, 6)], [(2, 0), (2, 0)]],
        4: [[(0, 2)], [(2, 0), (2, 1)], [(2, 0), (2, 1)], [(24, 2), (4, 6), (0, 1)], [(2, 0)] * 3],
    },
    2: {
        1: [[(0, 4)], [(12, 0)], [], [(24, 2)], [(2, 0)]],
        2: [[(0, 4)], [(12, 0), (0, 1)], [(2, 1)], [(24, 2), (2, 12)], [(24, 0), (2, 0)]],
        3: [[(0, 4)], [(24, 1)], [(2, 1)], [(24, 2), (4, 6)], [(4, 0), (2, 0)]],
        4: [[(0, 4)], [(24, 1)], [(2, 1)], [(24, 2), (4, 6), (0, 1)], [(4, 0), (2, 0), (2, 0)]],
    },
    3: {
        1: [[(0, 8), (2, 0)], [], [], [(24, 2), (2, 0)]],
        2: [[(0, 8)], [(0, 0)], [(2, 1)], [(24, 2), (2, 12)]],
        3: [[(0, 8)], [], [(2, 1)], [(24, 2), (4, 6)]],
        4: [[(0, 8)], [], [(2, 1)], [(24, 2), (4, 6), (0, 1)]],
    },
    4: {
        1: [[(0, 16), (2, 0)], [], []],
        2: [[(0, 16)], [(0, 0)], [(2, 1)]],
        3: [[(0, 16)], [], [(2, 1)]],
        4: [[(0, 16)], [], [(2, 1)]],
    },
}  # fmt: skip

# pi_{r+m}(S^r) -> pi^s_m where it is not bijective (Toda, Chapter V; §9.2)
SPHERES: dict[tuple[int, int], Mapped] = {
    (2, 1): [(0, 1)],
    (2, 3): [(2, 12)],
    (2, 4): [(12, 0)],
    (3, 3): [(12, 2)],
    (3, 4): [(2, 0)],
    (4, 3): [(0, 1), (12, 2)],
    (4, 4): [(2, 0), (2, 0)],
    (5, 4): [(2, 0)],
    (6, 5): [(0, 0)],
}


def fixed(r: int, m: int) -> Mapped | None:
    """pi_{r+m}(S^r), r + m >= 1, with its map to the stable stem."""
    if m > 6:
        return None
    if r == 0 or (r == 1 and m >= 1):
        return []
    if (r, m) in SPHERES:
        return SPHERES[r, m]
    if m == 0 or m <= r - 2 or (r, m) in {(2, 2), (3, 2)}:
        return [] if STEMS[m] == 1 else [(STEMS[m], 1)]
    return None


def smith(rows: list[list[int]], width: int) -> Group:
    """The group Z^width modulo the rows, as orders of cyclic summands."""
    a = [r[:] for r in rows if any(r)]
    out: Group = []
    for _ in range(width):
        while a:
            i, j = min(
                ((i, j) for i, r in enumerate(a) for j, x in enumerate(r) if x),
                key=lambda t: abs(a[t[0]][t[1]]),
            )
            a[0], a[i] = a[i], a[0]
            for r in a:
                r[0], r[j] = r[j], r[0]
            clean = True
            for r in a[1:]:
                f = r[0] // a[0][0]
                for c in range(len(r)):
                    r[c] -= f * a[0][c]
                clean &= r[0] == 0
            for c in range(1, len(a[0])):
                f = a[0][c] // a[0][0]
                for r in a:
                    r[c] -= f * r[0]
                clean &= a[0][c] == 0
            if clean:
                break
        if a:
            out.append(abs(a[0][0]))
            a = [r[1:] for r in a[1:] if any(r[1:])]
        else:
            out.append(0)
    return primary(out)


def primary(orders: Group) -> Group:
    """The same group written with its invariant factors."""
    free = [0] * orders.count(0)
    parts: dict[int, list[int]] = {}
    for n in orders:
        for p in (2, 3, 5, 7):
            if n and n % p == 0:
                e = 1
                while n % (e * p) == 0:
                    e *= p
                parts.setdefault(p, []).append(e)
    torsion: Group = []
    for p in sorted(parts):
        for i, e in enumerate(sorted(parts[p], reverse=True)):
            if i < len(torsion):
                torsion[i] *= e
            else:
                torsion.append(e)
    return free + sorted(torsion, reverse=True)


def kernel(summands: Mapped, stem: int) -> Group:
    """The kernel of the map from the sum of the summands to the cyclic group of order `stem` (0 for Z)."""
    n = len(summands)
    basis = [[int(i == j) for j in range(n)] for i in range(n)]
    values = [v for _, v in summands]
    # Euclid on the values: one vector carries the gcd, the others lie in the kernel
    while sum(1 for v in values if v) > 1:
        i = min(
            (k for k in range(n) if values[k]), key=lambda k: abs(values[k])
        )
        for k in range(n):
            if k != i and values[k]:
                f = values[k] // values[i]
                values[k] -= f * values[i]
                basis[k] = [
                    x - f * y for x, y in zip(basis[k], basis[i], strict=True)
                ]
    lattice = []
    for v, b in zip(values, basis, strict=True):
        if v == 0:
            lattice.append(b)
        elif stem:
            f = stem // gcd(stem, v)
            lattice.append([f * x for x in b])
    relations = [
        coordinates([order * int(i == j) for j in range(n)], lattice)
        for i, (order, _) in enumerate(summands)
        if order
    ]
    return smith(relations, len(lattice))


def coordinates(vector: list[int], lattice: list[list[int]]) -> list[int]:
    """The integral coordinates of a vector of the lattice, by elimination."""
    rows = [
        [Fraction(b[j]) for b in lattice] + [Fraction(vector[j])]
        for j in range(len(vector))
    ]
    pivot = 0
    for c in range(len(lattice)):
        i = next(i for i in range(pivot, len(rows)) if rows[i][c])
        rows[pivot], rows[i] = rows[i], rows[pivot]
        rows[pivot] = [x / rows[pivot][c] for x in rows[pivot]]
        for k in range(len(rows)):
            if k != pivot and rows[k][c]:
                f = rows[k][c]
                rows[k] = [
                    x - f * y for x, y in zip(rows[k], rows[pivot], strict=True)
                ]
        pivot += 1
    out = [rows[i][-1] for i in range(len(lattice))]
    assert all(x.denominator == 1 for x in out)
    assert not any(r[-1] for r in rows[pivot:])
    return [int(x) for x in out]


def cokernel(summands: Mapped, stem: int) -> int:
    """The order of the cokernel of the map to the cyclic group of order `stem`; 0 if it is infinite."""
    g = stem
    for _, v in summands:
        g = gcd(g, v)
    return g


def parts(p: int, q: int, a: int, b: int) -> tuple[int, Group] | None:
    """§9: the order of E and the group A x_B G, where the underlying groups of the target are stable up to degree a."""
    n, r, d = a - b, p - q, b - q
    m, k = n - r, a - p
    if (
        n < 1
        or not 1 <= q <= 4
        or r < 0
        or d not in STABLE
        or k > K_MAX.get(p, -1)
    ):
        return None
    if not 0 <= m < len(STABLE[d][q]):
        return None
    low = fixed(r, m)
    if low is None:
        return None
    above = list(fixed(r, m + 1) or [])
    if m + 1 < len(STABLE[d][q]):
        above += STABLE[d][q][m + 1]
        complete = fixed(r, m + 1) is not None
    else:
        above += [(0, 1)] if (d, q) == (4, 4) else []
        complete = False
    e = cokernel(above, STEMS[m + 1])
    if e != 1 and not complete:
        return None
    return e, kernel(low + [(o, -v) for o, v in STABLE[d][q][m]], STEMS[m])


def in_range(p: int, q: int, a: int, b: int) -> Group | None:
    """E + (A x_B G). The extension splits in the five cells with E != 0 (§12.3)."""
    x = parts(p, q, a, b)
    return None if x is None else primary(([] if x[0] == 1 else [x[0]]) + x[1])


# §§13, 14: pi_{a,b}(S^{p,q}) outside that range: (p, q, n, b). The last has b = q (§9.5).
BY_HAND: dict[tuple[int, int, int, int], Group] = {
    (3, 1, 4, 2): [2, 2],
    (3, 1, 5, 2): [4, 2],
    (4, 1, 5, 2): [0, 2],
    (4, 1, 7, 2): [2, 2, 2],
    (5, 1, 7, 2): [0, 24],
    (5, 1, 8, 2): [2, 2],
    (6, 1, 9, 2): [0],
    (5, 2, 6, 3): [24, 2, 2],
    (3, 2, 3, 3): [2, 2],
    (3, 2, 4, 3): [4, 2],
    (3, 2, 2, 4): [0, 6],
    # §13.9
    (3, 1, 6, 2): [24, 2],
    (3, 2, 5, 3): [24, 2],
    (4, 1, 6, 2): [0, 12, 2],
    (5, 2, 7, 3): [24, 4, 2],
    (6, 2, 8, 3): [24, 4, 2],
    (3, 1, 1, 4): [],  # §12.4
    (3, 3, 2, 3): [2, 2],
}


def cell(p: int, q: int, a: int, b: int, pi: c2.Classical) -> Group | None:
    """pi_{a,b}(S^{p,q}) for a - b >= 1 and b > q >= 1 (and one cell with b = q), or None where the note proves nothing."""
    n = a - b
    if (p, q, n, b) in BY_HAND:
        return BY_HAND[p, q, n, b]
    if n < 1 or not b > q >= 1 or p < 2:
        return None
    if (g := in_range(p, q, a, b)) is not None:
        return g
    if (p, q) == (2, 2) or (
        (p, q) == (2, 1) and n >= 2
    ):  # §14.1: Hopf maps from S^{3,2}
        source = c2.cell if b <= 2 else cell
        return source(3, 2, a, b, pi)
    if (p, q) == (4, 2) and n >= 2:  # §14.2: S^{3,2} -> S^{7,4} -> S^{4,2}
        top = (c2.cell if b <= 4 else cell)(7, 4, a, b, pi)
        fibre = cell(3, 2, a - 1, b, pi)
        if top is None or fibre is None:
            return None
        return sorted(top + fibre, key=lambda x: (x != 0, -x))
    return None


def classical() -> c2.Classical:
    """The groups pi_i(S^n) of the atlas."""
    root = Path(__file__).resolve().parents[2]
    sys.path[:0] = [str(root / "tests"), str(root / "scripts")]
    from conftest import real_table

    known = {
        tuple(x[1] for x in key if x != "|"): slot["cands"][
            slot["pick"]["integral"]
        ].plain
        for (atlas, key, _), slot in real_table().items()
        if atlas == "classical_unstable" and "integral" in slot["pick"]
    }

    def pi(n: int, i: int) -> Group | None:
        if i < n:
            return []
        s = known.get((n, i))
        return None if s is None else c2.parse(s)

    return pi


def cells(pi: c2.Classical) -> Iterator[tuple[int, int, int, int, Group]]:
    """Every cell of the display window that the note covers."""
    for p, q, a, b in c2.window():
        g = cell(p, q, a, b, pi)
        if g is not None:
            yield p, q, a, b, g


if __name__ == "__main__":
    for p, q, a, b, g in cells(classical()):
        tex, plain = c2.write(g)
        print(
            f"{{target: {{p: {p}, q: {q}}}, source: {{a: {a}, b: {b}}}, value: {{latex: '{tex}', plain: '{plain}'}}}}"
        )
