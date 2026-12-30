"""Unstable $C_2$-equivariant groups pi_{a,b}(S^{p,q}) with a >= 2p - 1.

Proofs: `proofs/c2-unstable-splitting.md`, §§16 to 26; the numbers stand at each case. S^{3,q} is the group S^3 with
an automorphism (q even) or an antiautomorphism (q odd); this moves one sign coordinate between source and target and
gives the targets up to S^3, S^{4,2} and S^{4,4}. `FAR` holds single cells for the other targets with 4 <= p <= 8.

    uv run python scripts/tables/c2_unstable_groups.py    # the cells of the table, one per line
"""

from __future__ import annotations

import sys
from collections.abc import Iterator
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import c2_unstable as c2
import c2_unstable_above as above

type Group = c2.Group

# §17: [Sigma^n RP^b, S^3] for b = 4 to 7 and n = 1 to 4
PROJECTIVE: dict[int, tuple[Group, ...]] = {
    4: ([2], [2], [4], [2, 2]),
    5: ([6], [], [2], [6]),
    6: ([2], [], [], [2]),
    7: ([2, 2], [3], [15], [2, 2]),
}

# §18: pi_{n + b sigma}(S^{3,2}) for b = 4 to 6 and n = 0 to 5
CONJUGATION: dict[int, tuple[Group, ...]] = {
    4: ([], [0], [0, 6], [2, 2], [8, 2], [24, 6]),
    5: ([], [0], [0], [2], [8], [24, 2]),
    6: ([6], [0], [0], [3], [120], [24, 2, 2]),
}

# §19.3: pi_{1 + b sigma}(S^{7,4}) for b = 5 to 8
FIRST: dict[int, Group] = {5: [], 6: [0], 7: [2], 8: [2, 2]}

# (p, q) -> (a, b) -> the group: first a = 2p - 1 (§§21 and 24), then the others (§§22, 24 and 26);
# p = 7, 8: §25
FAR: dict[tuple[int, int], dict[tuple[int, int], Group]] = {
    (4, 1): {(7, 3): [12], (7, 4): [0, 0], (7, 5): [12]}
    | {(8, 3): [2], (8, 4): [2], (8, 5): [0, 2], (9, 3): [0, 12, 2]}
    | {(10, 3): [6, 2, 2], (9, 4): [2], (10, 4): [0, 24, 12]}
    | {(11, 4): [2, 2, 2], (9, 5): [2], (10, 5): [3]}
    | {(11, 5): [0, 120, 3], (12, 5): [2, 2, 2, 2]},
    (4, 3): {(7, 3): [24, 4], (7, 4): [0, 2], (7, 5): [12], (7, 6): [0, 0]}
    | {(8, 3): [2, 2], (8, 4): [8, 2], (8, 5): [2], (8, 6): [2]}
    | {(8, 7): [0, 2], (9, 5): [8, 2], (9, 6): [2], (9, 7): [2]}
    | {(9, 4): [2, 2], (10, 5): [6, 2], (10, 6): [24, 8]}
    | {(11, 6): [2, 2], (10, 7): [3], (11, 7): [120]}
    | {(12, 7): [2, 2, 2]},
    (5, 1): {(9, 3): [], (9, 4): [2], (9, 5): [0, 2, 2]}
    | {(10, 3): [0, 24], (10, 4): [], (10, 5): [2, 2]}
    | {(11, 3): [2, 2], (11, 5): []}
    | {(11, 4): [0, 24, 2], (12, 4): [2, 2], (12, 5): [0, 120, 6]}
    | {(13, 5): [2, 2, 2]},
    (5, 2): {(9, 4): [2, 2, 2], (9, 5): [0], (9, 6): [0]}
    | {(10, 5): [2, 2], (10, 6): [0], (11, 6): [2]}
    | {(10, 4): [24, 2, 2, 2], (11, 4): [24, 4, 2, 2], (11, 5): [24, 2, 2]}
    | {(12, 5): [24, 4, 2, 2], (12, 6): [120, 6, 2], (13, 6): [24, 4, 2, 2, 2]},
    (5, 3): {(9, 3): [12, 4, 2], (9, 4): [8, 2, 2], (9, 5): [2, 2, 2]}
    | {(9, 6): [0], (9, 7): [0], (10, 6): [2, 2], (10, 7): [0]}
    | {(10, 4): [24, 4, 2], (10, 5): [8, 2, 2, 2], (11, 5): [24, 4, 2, 2]}
    | {(11, 6): [8, 2, 2], (12, 6): [24, 4, 2, 2], (11, 7): [2]}
    | {(12, 7): [120, 2, 2], (13, 7): [24, 4, 2, 2, 2]},
    (5, 4): {(9, 5): [0, 8], (9, 6): [], (9, 7): [2], (9, 8): [0, 2, 2]}
    | {(10, 5): [2, 2, 2], (10, 6): [0, 8], (10, 7): [], (10, 8): [2, 2]}
    | {(11, 6): [4, 2], (11, 7): [0, 8], (12, 7): [2, 2]}
    | {(11, 8): [], (12, 8): [0, 120], (13, 8): [2, 2, 2]},
    (6, 1): {(11, 3): [24], (11, 4): [0], (11, 5): [2]}
    | {(12, 3): [2], (12, 4): [24, 2], (12, 5): []}
    | {(13, 4): [2], (13, 5): [120, 6, 2], (14, 5): [2, 2, 2]},
    (6, 2): {(11, 4): [0, 0, 24, 2], (11, 5): [2], (11, 6): [0, 0]}
    | {(12, 5): [0, 24, 2], (12, 6): [2]}
    | {(12, 4): [24, 4, 2, 2], (13, 5): [24, 4, 2, 2], (13, 6): [0, 120, 6, 2]}
    | {(14, 6): [24, 24, 4, 2, 2, 2]},
    (6, 3): {
        (11, 4): [0, 2, 2, 2],
        (11, 5): [24, 4, 2],
        (11, 6): [0, 2],
        (11, 7): [],
    }
    | {(12, 5): [4, 2, 2], (12, 7): [2]}
    | {(12, 6): [24, 4, 2], (13, 6): [2, 2, 2, 2], (13, 7): [120, 12, 4]}
    | {(14, 7): [2, 2, 2, 2, 2, 2]},
    (6, 4): {(11, 5): [12, 4, 2, 2], (11, 6): [0, 0, 8, 2]}
    | {(11, 7): [2], (11, 8): [0, 0], (12, 7): [0, 8, 2]}
    | {(12, 6): [12, 4, 4, 2], (13, 7): [24, 4, 2, 2], (12, 8): [2]}
    | {(13, 8): [0, 120, 2, 2], (14, 8): [24, 24, 4, 2, 2, 2]},
    (7, 1): {(14, 4): [2], (14, 5): [120, 12, 2]},
    (7, 2): {(14, 6): [120, 12, 2]},
    (7, 3): {(14, 7): [0, 120, 12, 4]},
    (7, 4): {(14, 8): [0, 120, 12, 4]},
    (8, 1): {(15, 4): [0, 2], (15, 5): [240, 12, 2]},
    (8, 2): {(15, 5): [12, 2, 2], (15, 6): [0, 120, 12, 2]},
    (8, 3): {(15, 7): [240, 12, 4]},
    (8, 4): {(15, 8): [0, 0, 0, 120, 12, 4]},
}


def projective(b: int, n: int, pi: c2.Classical) -> Group | None:
    """[Sigma^n RP^b, S^3], n >= 1 (§§3 and 17)."""
    if b in PROJECTIVE:
        return PROJECTIVE[b][n - 1] if 1 <= n <= 4 else None
    return c2.cell(3, 0, n + b, b + 1, pi) if b in (2, 3) else None


def conjugation(b: int, n: int, pi: c2.Classical) -> Group | None:
    """pi_{n + b sigma}(S^{3,2}), b >= 2 (§§3, 9, 13 and 18)."""
    if b in CONJUGATION:
        return CONJUGATION[b][n] if 0 <= n <= 5 else None
    if n < 1:
        return None
    if b == 2:
        # n = 1: the identity with its free part (§2.4)
        return [0, 0] if n == 1 else c2.cell(3, 2, n + 2, 2, pi)
    return above.cell(3, 2, n + b, b, pi)


def hopf(b: int, n: int, pi: c2.Classical) -> Group | None:
    """pi_{n + b sigma}(S^{7,4})."""
    if n == 1:
        return FIRST.get(b, [] if b == 4 else None)
    if n == 2:
        return [12] if b == 8 else []
    if b <= 4:
        return [0, 0] if (b, n) == (4, 3) else c2.cell(7, 4, n + b, b, pi)
    return above.cell(7, 4, n + b, b, pi)


def total(*parts: Group | None) -> Group | None:
    out: Group = []
    for g in parts:
        if g is None:
            return None
        out += g
    return above.primary(out)


def cell(p: int, q: int, a: int, b: int, pi: c2.Classical) -> Group | None:
    """pi_{a,b}(S^{p,q}) for a - b >= 1, b >= max(q, 2), or None where §§16 to 26 give nothing."""
    n = a - b
    if n < 1 or b < max(q, 2):
        return None
    match p, q:
        case (3, 2) | (2, 2) | (2, 1):  # §16.5
            return total(conjugation(b, n, pi))
        case 3, 1:  # §16.3
            return total(conjugation(b + 1, n - 1, pi))
        case 3, 3:  # §16.4
            return total(projective(b, n, pi))
        case 4, 2:  # §19.1
            return total(hopf(b, n, pi), conjugation(b, n - 1, pi))
        case 4, 4:  # §19.2
            return total(hopf(b, n, pi), projective(b - 1, n, pi))
    g = FAR.get((p, q), {}).get((a, b))
    return None if g is None else above.primary(g)


def cells(pi: c2.Classical) -> Iterator[tuple[int, int, int, int, Group]]:
    """Every cell of the display window that §§16 to 26 cover."""
    for p, q, a, b in c2.window():
        g = cell(p, q, a, b, pi)
        if g is not None:
            yield p, q, a, b, g


if __name__ == "__main__":
    for p, q, a, b, g in cells(above.classical()):
        tex, plain = c2.write(g)
        print(
            f"{{target: {{p: {p}, q: {q}}}, source: {{a: {a}, b: {b}}}, value: {{latex: '{tex}', plain: '{plain}'}}}}"
        )
