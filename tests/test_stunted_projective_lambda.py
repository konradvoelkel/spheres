"""Ext of the stunted projective spectra P_n for 27 <= n <= 42 from the Lambda algebra, against `data/ext/stunted-projective-2.txt.gz`
(step 26 of `research/stunted-projective-groups.md`). No resolution is used.

The complex is H_*(P_n) (x) Lambda with d e_m = sum over j > 0 of C(m-j, j) e_(m-j) l_(j-1); l_i l_j is admissible if j <= 2i."""

from __future__ import annotations

from functools import cache

import stunted_projective as P

Word = tuple[int, ...]


def odd(n: int, k: int) -> bool:
    return n >= 0 and n & k == k


@cache
def admissible(stem: int, length: int, top: int) -> list[Word]:
    """The first index is at most `top`."""
    if length == 0:
        return [()] if stem == 0 else []
    return [
        (i, *rest)
        for i in range(min(stem, top) + 1)
        for rest in admissible(stem - i, length - 1, 2 * i)
    ]


@cache
def times(i: int, word: Word) -> frozenset[Word]:
    """l_i times an admissible word."""
    if not word or word[0] <= 2 * i:
        return frozenset([(i, *word)])
    n, out = word[0] - 2 * i - 1, frozenset[Word]()
    for j in range(n):
        if odd(n - j - 1, j):
            for w in times(2 * i + 1 + j, word[1:]):
                out ^= times(i + n - j, w)
    return out


@cache
def boundary(word: Word) -> frozenset[Word]:
    out = frozenset[Word]()
    if not word:
        return out
    n = word[0]
    for j in range(1, n + 1):
        if odd(n - j, j):
            for w in times(j - 1, word[1:]):
                out ^= times(n - j, w)
    for w in boundary(word[1:]):
        out ^= times(n, w)
    return out


def ranks(n: int, stems: int, length: int) -> dict[P.Place, int]:
    """The dimension of Ext of P_n by stem above the bottom cell and filtration."""

    def basis(k: int, s: int) -> list[tuple[int, Word]]:
        return [(c, w) for c in range(k + 1) for w in admissible(k - c, s, k)]

    size, rank = {}, {}
    for k in range(stems + 2):
        for s in range(length + 1):
            here = basis(k, s)
            size[k, s], rank[k, s] = len(here), 0
            to = {b: i for i, b in enumerate(basis(k - 1, s + 1))}
            pivots: dict[int, int] = {}
            for c, word in here if k else []:
                v = 0
                for j in range(1, c + 1):
                    if odd(n + c - j, j):
                        for w in times(j - 1, word):
                            v ^= 1 << to[c - j, w]
                for w in boundary(word):
                    v ^= 1 << to[c, w]
                while v and v.bit_length() in pivots:
                    v ^= pivots[v.bit_length()]
                if v:
                    pivots[v.bit_length()] = v
            rank[k, s] = len(pivots)
    return {
        (k, s): size[k, s] - rank[k, s] - rank.get((k + 1, s - 1), 0)
        for k in range(stems + 1)
        for s in range(length + 1)
    }


def test_ext_beyond_n_26() -> None:
    dims = P.Ext().dims
    for n in range(27, P.LAST + 1):
        for at, d in ranks(n, 15, 8).items():
            assert dims[str(n)].get(at, 0) == d, (n, at)
