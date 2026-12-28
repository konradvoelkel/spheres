"""The E2 page of the unstable Adams spectral sequence at 2, all spheres at once.

The homology of the subcomplexes Λ(n) of the lambda algebra, by the algorithm
of Curtis, in the conventions of Baer 2026, (2.1). Λ(n) is spanned by the
admissible monomials with first index < n. A class has a leading monomial I; it
is born on the sphere S^{i_1 + 1} and dies on a later sphere or never.

A check in low degrees (2 seconds to stem + filtration 27, 86 seconds to 32),
not a way to a large table: that is `programs/unstable-ext`.

    uv run python scripts/tables/unstable_ext.py 20
"""

import sys
from functools import cache
from typing import NamedTuple

type Mono = tuple[int, ...]
type Vec = frozenset[Mono]


class Bar(NamedTuple):
    stem: int
    filtration: int
    born: int
    dies: int | None  # the first sphere on which the class is 0
    leading: Mono


def _odd(n: int, k: int) -> bool:
    """Whether the binomial coefficient n over k is odd."""
    return 0 <= k <= n and n & k == k


@cache
def _times(a: int, mono: Mono) -> Vec:
    """λ_a times an admissible monomial, as a sum of admissible ones."""
    if not mono or mono[0] <= 2 * a:
        return frozenset([(a, *mono)])
    out: set[Mono] = set()
    m = mono[0] - 2 * a - 1
    for j in range(m):
        if _odd(m - 1 - j, j):
            for rest in _times(2 * a + 1 + j, mono[1:]):
                out ^= _times(a + m - j, rest)
    return frozenset(out)


@cache
def _d(mono: Mono) -> Vec:
    if not mono:
        return frozenset()
    n = mono[0]
    out: set[Mono] = set()
    for j in range(n):
        if _odd(n - 1 - j, j + 1):
            for rest in _times(j, mono[1:]):
                out ^= _times(n - 1 - j, rest)
    for rest in _d(mono[1:]):
        out ^= _times(n, rest)
    return frozenset(out)


@cache
def _admissible(stem: int, length: int, top: int) -> tuple[Mono, ...]:
    if length == 0:
        return ((),) if stem == 0 else ()
    return tuple(
        (i, *rest)
        for i in range(min(stem, top) + 1)
        for rest in _admissible(stem - i, length - 1, 2 * i)
    )


def bars(tmax: int) -> list[Bar]:
    """All classes with 0 < stem + filtration <= tmax."""
    out: list[Bar] = []
    for t in range(1, tmax + 1):
        killer: dict[Mono, Mono] = {}
        cycles: list[Mono] = []
        for f in range(1, t + 1):
            low: dict[Mono, tuple[Vec, Mono]] = {}
            for mono in sorted(_admissible(t - f, f, t)):
                if mono in killer:
                    continue
                rest = set(_d(mono))
                while rest and max(rest) in low:
                    rest ^= low[max(rest)][0]
                if rest:
                    low[max(rest)] = (frozenset(rest), mono)
                else:
                    cycles.append(mono)
            killer |= {lead: mono for lead, (_, mono) in low.items()}
        out.extend(
            Bar(t - len(lead), len(lead), lead[0] + 1, None, lead)
            for lead in cycles
        )
        for lead, mono in killer.items():
            if mono[0] > lead[0]:
                out.append(
                    Bar(
                        sum(lead),
                        len(lead),
                        lead[0] + 1,
                        mono[0] + 1,
                        lead,
                    )
                )
    return out


def dimension(found: list[Bar], n: int, stem: int, filtration: int) -> int:
    """The dimension of E2 of S^n in a bidegree."""
    return sum(
        (b.stem, b.filtration) == (stem, filtration)
        and b.born <= n
        and (b.dies is None or n < b.dies)
        for b in found
    )


if __name__ == "__main__":
    for bar in sorted(bars(int(sys.argv[1]))):
        print(*bar[:4], " ".join(map(str, bar.leading)))
