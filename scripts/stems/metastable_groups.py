"""Groups near the stable range: the stable group plus a small periodic kernel.

research/unstable-groups-plan.md §9. For s <= 3n - 4 the sequence

    pi^s_{s+1} -> pi^s_{s+1}(P_n) -> pi_{n+s}(S^n) -> pi^s_s -> pi^s_s(P_n)

is exact at 2, with P_n the real projective space with the cells below n taken
away. Outside the stems 61 to 66 the outer maps vanish and the sequence splits
in the cells of `metastable_groups_stems_51_89`; so the group is the stable one
plus KERNEL[s + 1 - n][n % 16].

    uv run python scripts/stems/metastable_groups.py [J ...]

computes Ext(P_n) in the stems n + J from the lambda algebra, for n mod 16, as
towers under h_0, and prints them beside KERNEL.
"""

import sys
from collections.abc import Iterable
from functools import lru_cache
from itertools import count

type Word = tuple[int, ...]
type Vec = frozenset[Word]

# j = s + 1 - n: pi_{n+j}(P_n) at 2 for n = 0, ..., 15 mod 16. If n + j is 15
# or 0 mod 16 a class of the image of J can need n mod 32 or more; here that
# matters only for n + j = 63 and 64 (stems 62 and 63), which are not used.
KERNEL: dict[int, str] = {
    5: "0 2 16 2 0 0 8 2 0 2 16 2 0 0 8 2",
    6: "2.2 16.2 2.2 2 0 8 4 0 2.2 16.2 2.2 2 0 8 4 0",
    7: "16.16.2 2.2.2 16.2 2 16.4 2.2 16 2.2 32.8.2 2.2.2 16.2 2 16.4 2.2 16 2",
    8: "2.2.2.2.2 2.2.2.2 4 8 2.2.2.2 2.2.2 4.2 32.2"
    " 2.2.2.2.2 2.2.2.2 4 8 2.2.2.2 2.2.2 4 16.2",
    9: "2.2.2.2.2.2.2 8.2 8 2.2 2.2.2.2.2 4.2.2 32.2 2.2.2"
    " 2.2.2.2.2.2.2 8.2 8 2.2 2.2.2.2.2 4.2 16.2 2.2.2",
    10: "8.2.2 8 0 2.2 2.2.2.2 32 2 2.2.2.2 8.2.2 8 0 2.2 2.2.2 16 2 2.2.2.2",
    11: "8.8 0 8 2.2.2 64.4 2 8.2.2 8.2 8.8 0 8 2.2 32.4 2 8.2.2 8.2",
    12: "0 0 2.2 32 2 2.2 8 8 0 0 2 16 2 2.2 8 8",
    13: "0 2.2 32 2 2.2 8 8 0 0 2 16 2 2.2 8 8 0",
}


def kernel(n: int, s: int) -> tuple[int, ...]:
    """The orders of the summands of pi_{s+1}(P_n) at 2, descending."""
    text = KERNEL[s + 1 - n].split()[n % 16]
    return tuple(int(x) for x in text.split(".")) if text != "0" else ()


def odd_binomial(n: int, k: int) -> bool:
    return 0 <= k <= n and n & k == k


@lru_cache(None)
def times(a: int, w: Word) -> Vec:
    """lambda_a times an admissible word."""
    if not w or w[0] <= 2 * a:
        return frozenset([(a, *w)])
    n = w[0] - 2 * a - 1
    out: Vec = frozenset()
    for j in range(n):
        if odd_binomial(n - 1 - j, j):
            for x in times(2 * a + 1 + j, w[1:]):
                out ^= times(a + n - j, x)
    return out


@lru_cache(None)
def d(w: Word) -> Vec:
    if not w:
        return frozenset()
    a = w[0]
    out: Vec = frozenset()
    for j in range(1, a + 1):
        if odd_binomial(a - j, j):
            for x in times(j - 1, w[1:]):
                out ^= times(a - j, x)
    for x in d(w[1:]):
        out ^= times(a, x)
    return out


@lru_cache(None)
def words(stem: int, length: int, top: int) -> tuple[Word, ...]:
    if length == 0:
        return ((),) if stem == 0 else ()
    return tuple(
        (i, *r)
        for i in range(min(stem, top) + 1)
        for r in words(stem - i, length - 1, 2 * i)
    )


def basis(n: int, stem: int, length: int) -> list[Word]:
    """Words of Λ/Λ(n): the first index is at least n."""
    return [
        (i, *r)
        for i in range(n, stem + 1)
        for r in words(stem - i, length - 1, 2 * i)
    ]


def reduce(v: Vec, pivots: dict[Word, Vec]) -> Vec:
    while v and (top := max(v)) in pivots:
        v ^= pivots[top]
    return v


def span(vectors: Iterable[Vec], pivots: dict[Word, Vec]) -> list[Vec]:
    """Adds the vectors to the echelon basis; returns the new ones, reduced."""
    new = []
    for v in vectors:
        r = reduce(v, pivots)
        if r:
            pivots[max(r)] = r
            new.append(r)
    return new


def quotient(v: Vec, n: int) -> Vec:
    return frozenset(w for w in v if w[0] >= n)


@lru_cache(None)
def homology(n: int, stem: int, length: int) -> tuple[Vec, ...]:
    pivots: dict[Word, tuple[Vec, Vec]] = {}
    cycles = []
    for w in basis(n, stem, length):
        v, c = quotient(d(w), n), frozenset([w])
        while v and (top := max(v)) in pivots:
            v, c = v ^ pivots[top][0], c ^ pivots[top][1]
        if v:
            pivots[max(v)] = (v, c)
        else:
            cycles.append(c)
    return tuple(span(cycles, boundaries(n, stem, length)))


def boundaries(n: int, stem: int, length: int) -> dict[Word, Vec]:
    pivots: dict[Word, Vec] = {}
    if length > 1:
        shorter = basis(n, stem + 1, length - 1)
        span((quotient(d(w), n) for w in shorter), pivots)
    return pivots


def h0(v: Vec, n: int) -> Vec:
    out: Vec = frozenset()
    for w in v:
        acc: Vec = frozenset([(0,)])
        for a in reversed(w):
            step: Vec = frozenset()
            for x in acc:
                step ^= times(a, x)
            acc = step
        out ^= acc
    return quotient(out, n)


def towers(n: int, j: int) -> list[int]:
    """The lengths of the h_0-towers of Ext(P_n) in the stem n + j."""
    stem, top = n + j, j // 2 + 5
    rank: dict[tuple[int, int], int] = {}  # of h_0^k from the length a
    for a in range(1, top + 1):
        image = list(homology(n, stem, a))
        for k in count():
            if not image or a + k > top:
                break
            rank[a, k] = len(image)
            seen = boundaries(n, stem, a + k + 1)
            image = span((h0(v, n) for v in image), seen)
    out = []
    for (a, k), r in rank.items():
        exact = r - rank.get((a, k + 1), 0)
        longer = rank.get((a - 1, k + 1), 0) - rank.get((a - 1, k + 2), 0)
        out += [k + 1] * (exact - longer)
    return sorted(out, reverse=True)


def main() -> None:
    for j in [int(a) for a in sys.argv[1:]] or [5, 6, 7, 8]:
        for r in range(16):
            n = 48 + r
            have = [o.bit_length() - 1 for o in kernel(n, n + j - 1)]
            got = towers(n, j)
            mark = "" if got == have else "  (differs: the image of J)"
            print(f"j={j} n={r:2} mod 16: Ext {got}, group {have}{mark}")


if __name__ == "__main__":
    main()
