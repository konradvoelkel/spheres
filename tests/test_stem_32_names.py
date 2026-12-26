"""The names of Miyauchi and Mukai in the stable stem 32 (SPEC §13.53): what the lambda algebra says about the elements that come
from S^10 and from S^14. The argument is ours and stands in the notes of the two elements of `stable_elements_30_to_60`."""

from __future__ import annotations

from functools import cache
from math import comb

Word = tuple[int, ...]
Chain = frozenset[Word]
STABLE = 99  # in stem 32 every admissible word begins below this


@cache
def admissible(m: Word) -> Chain:
    """The word in the basis with 2i >= j for neighbours i, j (Ravenel, (3.3.1))."""
    for p in range(len(m) - 1):
        i, n = m[p], m[p + 1] - 2 * m[p] - 1
        if n >= 0:
            out: Chain = frozenset()
            for j in range(n):
                if comb(n - j - 1, j) % 2:
                    out ^= admissible(
                        (*m[:p], i + n - j, 2 * i + 1 + j, *m[p + 2 :])
                    )
            return out
    return frozenset([m])


@cache
def d(m: Word) -> Chain:
    if not m:
        return frozenset()
    n, out = m[0], frozenset[Word]()
    for j in range(1, n + 1):
        if comb(n - j, j) % 2:
            out ^= admissible((n - j, j - 1, *m[1:]))
    for x in d(m[1:]):
        out ^= admissible((n, *x))
    return out


def words(n: int, s: int, k: int) -> list[Word]:
    """The admissible words of length s in stem k that begin below n: the basis of Lambda(n)."""

    def after(last: int, s: int, k: int) -> list[Word]:
        if s == 0:
            return [()] if k == 0 else []
        return [
            (i, *w)
            for i in range(min(k, 2 * last) + 1)
            if k - i <= i * (2**s - 2)
            for w in after(i, s - 1, k - i)
        ]

    return [w for w in after(k, s, k) if not w or w[0] < n]


def reduce(v: Chain, rows: dict[Word, Chain]) -> Chain:
    while v and max(v) in rows:
        v ^= rows[max(v)]
    return v


def boundaries(n: int, s: int, k: int) -> dict[Word, Chain]:
    rows: dict[Word, Chain] = {}
    for m in words(n, s - 1, k + 1):
        if v := reduce(d(m), rows):
            rows[max(v)] = v
    return rows


def cycles(n: int, s: int, k: int) -> list[Chain]:
    rows: dict[Word, tuple[Chain, Chain]] = {}
    out = []
    for m in words(n, s, k):
        v, w = d(m), frozenset([m])
        while v and max(v) in rows:
            a, b = rows[max(v)]
            v, w = v ^ a, w ^ b
        if v:
            rows[max(v)] = (v, w)
        else:
            out.append(w)
    return out


def ranks(n: int, s: int, k: int) -> tuple[int, int]:
    """The dimension of H^s(Lambda(n)) in stem k, and that of its image in the stable group."""
    out = []
    for m in (n, STABLE):
        rows = boundaries(m, s, k)
        before = len(rows)
        for c in cycles(n, s, k):
            if v := reduce(c, rows):
                rows[max(v)] = v
        out.append(len(rows) - before)
    return out[0], out[1]


def test_the_stable_groups_are_ext() -> None:
    """Stems 1 to 15 up to filtration 5, against the known classes h_j, h_0^i h_3, c0, Ph1, Ph2, h3^2, d0, h4 and so on."""
    dims = {
        k: [ranks(STABLE, s, k)[0] for s in range(1, 6)] for k in range(1, 16)
    }
    assert dims[3] == [1, 1, 1, 0, 0]
    assert dims[7] == [1, 1, 1, 1, 0]
    assert dims[8] == [0, 1, 1, 0, 0]
    assert dims[9] == [0, 0, 1, 1, 1]
    assert dims[11] == [0, 0, 0, 0, 1]
    assert dims[14] == [0, 1, 1, 1, 1]
    assert dims[15] == [1, 1, 1, 1, 2]
    assert not any(sum(dims[k]) for k in (4, 5, 10, 12, 13))


def leading(n: int, s: int, k: int) -> list[Word]:
    """The largest word of the smallest representative, for each class of a basis of H^s(Lambda(n)) in stem k."""
    rows, out = boundaries(n, s, k), []
    for c in cycles(n, s, k):
        if v := reduce(c, rows):
            rows[max(v)] = v
            out.append(max(v))
    return out


def test_the_hopf_invariants_agree() -> None:
    """A second way to the same names. The word of d1 begins with 13, that of q with 9, so d1 is born on S^14 and q on S^10, and
    what follows is c1 on S^27 and h2 g on S^19. Miyauchi and Mukai give the Hopf invariants sigma-bar_27 and
    nu_19 kappa-bar_22, which these classes detect."""
    assert leading(27, 3, 19) == [(5, 7, 7)]
    assert leading(19, 5, 23) == [(3, 6, 6, 5, 3)]
    assert leading(STABLE, 4, 32) == [(13, 5, 7, 7)]
    assert leading(STABLE, 6, 32) == [(9, 3, 6, 6, 5, 3)]
    assert ranks(13, 4, 32)[1] == 0


def test_stem_32() -> None:
    """From S^14 nothing of filtration 1 to 3, so its elements have stable filtration at least 4. From S^10 nothing of filtration
    1 to 3 either, and filtration 4 goes to 0, so its elements have stable filtration at least 5."""
    assert [ranks(STABLE, s, 32)[0] for s in range(1, 6)] == [0, 1, 0, 1, 0]
    assert [ranks(14, s, 32) for s in range(1, 5)] == [
        (0, 0),
        (0, 0),
        (0, 0),
        (2, 1),
    ]
    assert [ranks(10, s, 32) for s in range(1, 5)] == [
        (0, 0),
        (0, 0),
        (0, 0),
        (1, 0),
    ]
