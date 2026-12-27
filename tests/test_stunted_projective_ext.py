"""Ext over the Steenrod algebra for the stunted projective spectra P_n, by a minimal resolution, and what it says about two entries of Mahowald's
table of 1967 (`research/ext-r-groups.md`, section 8). It uses neither R nor C2."""

from __future__ import annotations

from functools import cache

import pytest

Basis = tuple[int, ...]  # Sq(r1, r2, ...) of Milnor's basis
PERIOD = 1 << 20  # x^k and x^(k + PERIOD) have the same operations in the range


@cache
def basis(d: int) -> list[Basis]:
    out = []

    def add(rest: int, i: int, tail: Basis) -> None:
        if i == 0:
            if rest == 0:
                while tail and tail[-1] == 0:
                    tail = tail[:-1]
                out.append(tail)
            return
        for r in range(rest // (2**i - 1), -1, -1):
            add(rest - r * (2**i - 1), i - 1, (r, *tail))

    add(d, (d + 1).bit_length(), ())
    return out


@cache
def place(d: int) -> dict[Basis, int]:
    return {b: i for i, b in enumerate(basis(d))}


def disjoint(numbers: list[int]) -> int | None:
    """The sum, if the multinomial coefficient is odd."""
    total = 0
    for x in numbers:
        if total & x:
            return None
        total |= x
    return total


@cache
def product(left: Basis, right: Basis) -> tuple[Basis, ...]:
    """Milnor's formula."""
    odd: set[Basis] = set()

    def row(i: int, rest: Basis, matrix: list[Basis]) -> None:
        if i == len(left):
            full = [(0, *rest), *matrix]
            sums = []
            for d in range(1, len(left) + len(right) + 1):
                x = disjoint(
                    [
                        full[a][d - a]
                        for a in range(len(full))
                        if 0 <= d - a <= len(right)
                    ]
                )
                if x is None:
                    return
                sums.append(x)
            while sums and sums[-1] == 0:
                sums.pop()
            odd.symmetric_difference_update({tuple(sums)})
            return

        def entry(j: int, r: int, line: Basis, rest: Basis) -> None:
            if j > len(right):
                row(i + 1, rest, [*matrix, (r, *line)])
                return
            for x in range(min(r >> j, rest[j - 1]) + 1):
                entry(
                    j + 1,
                    r - (x << j),
                    (*line, x),
                    (*rest[: j - 1], rest[j - 1] - x, *rest[j:]),
                )

        entry(1, left[i], (), rest)

    row(0, right, [])
    return tuple(odd)


Value = dict[int, list[Basis]]  # by the generator below: the coefficient


def differential(
    s: int,
    t: int,
    a: Basis,
    value: Value,
    gens: list[list[tuple[int, Value]]],
    n: int | None,
) -> int:
    """a times the value of a generator, as a vector in degree t; for s = 0 in the cohomology of P_n, or of the sphere."""
    if s == 0:
        k = t - sum(r * (2**i - 1) for i, r in enumerate(a, 1))
        if n is None:
            return int(not a)
        return int(disjoint([n + k + PERIOD - sum(a), *a]) is not None)
    below, v = offsets(gens[s - 1], t), 0
    for h, terms in value.items():
        where = place(t - gens[s - 1][h][0])
        for b in terms:
            for c in product(a, b):
                v ^= 1 << (below[h] + where[c])
    return v


def offsets(gens: list[tuple[int, Value]], t: int) -> list[int]:
    out, total = [], 0
    for u, _ in gens:
        out.append(total)
        total += len(basis(t - u)) if u <= t else 0
    return out


def coefficients(z: int, t: int, gens: list[tuple[int, Value]]) -> Value:
    below = offsets(gens, t)
    value = {
        h: [b for i, b in enumerate(basis(t - u)) if z >> (below[h] + i) & 1]
        for h, (u, _) in enumerate(gens)
        if u <= t
    }
    return {h: terms for h, terms in value.items() if terms}


def reduced(
    v: int, track: int, pivots: dict[int, tuple[int, int]]
) -> tuple[int, int]:
    while v and v.bit_length() in pivots:
        w, other = pivots[v.bit_length()]
        v, track = v ^ w, track ^ other
    return v, track


def resolution(
    n: int | None, last_stem: int, last: int
) -> list[list[tuple[int, Value]]]:
    """The generators by filtration, each with its degree and value. Complete to the stem `last_stem`."""
    gens: list[list[tuple[int, Value]]] = [[] for _ in range(last + 1)]
    kernel: dict[tuple[int, int], list[int]] = {}
    for t in range(last_stem + last + 1):
        for s in range(max(0, t - last_stem - 1), last + 1):
            pivots: dict[int, tuple[int, int]] = {}
            kernel[s, t] = []
            count = 0
            for u, value in gens[s]:
                for a in basis(t - u):
                    image = differential(s, t, a, value, gens, n)
                    v, track = reduced(image, 1 << count, pivots)
                    count += 1
                    if v:
                        pivots[v.bit_length()] = v, track
                    else:
                        kernel[s, t].append(track)
            cells = [1] if n is not None or t == 0 else []
            for z in kernel.get((s - 1, t), []) if s else cells:
                v, _ = reduced(z, 0, pivots)
                if v:
                    pivots[v.bit_length()] = v, 0
                    gens[s].append(
                        (t, coefficients(z, t, gens[s - 1]) if s else {})
                    )
    return gens


def rank(rows: list[int]) -> int:
    pivots: dict[int, tuple[int, int]] = {}
    for row in rows:
        v, _ = reduced(row, 0, pivots)
        if v:
            pivots[v.bit_length()] = v, 0
    return len(pivots)


@cache
def ext(
    n: int | None, last_stem: int, last: int = 13
) -> dict[tuple[int, int], tuple[int, int]]:
    """By stem above the bottom cell and filtration: the dimension of Ext, and the rank of h0 from the filtration below. n = None: the sphere."""
    out = {}
    for s, column in enumerate(resolution(n, last_stem, last)):
        for k in range(last_stem + 1):
            here = [value for u, value in column if u - s == k]
            if here:
                h0 = [
                    sum(1 << h for h, x in value.items() if (1,) in x)
                    for value in here
                ]
                out[k, s] = len(here), rank(h0)
    return out


def stem(
    table: dict[tuple[int, int], tuple[int, int]], k: int
) -> dict[int, tuple[int, int]]:
    return {s: x for (j, s), x in table.items() if j == k}


def test_the_sphere() -> None:
    """The classical ranks in the stems 14 to 22."""
    table = ext(None, 22)
    ranks = {
        k: {s: x[0] for s, x in stem(table, k).items()} for k in range(13, 23)
    }
    assert ranks[13] == {}
    assert ranks[14] == {2: 1, 3: 1, 4: 1, 5: 1, 6: 1}
    assert ranks[18] == {2: 1, 3: 1, 4: 2, 5: 1, 10: 1}
    assert ranks[20] == {4: 1, 5: 1, 6: 1}
    assert ranks[21] == {3: 1, 5: 1}
    assert ranks[22] == {4: 1, 8: 1, 9: 1, 10: 1}


def test_an_extension_at_k_14() -> None:
    """pi_8(P_-6), k = 14: two h0-towers of length 3. A group of the printed order 2^3 has two survivors in one tower."""
    assert stem(ext(-6, 16), 14) == {
        1: (1, 0),
        2: (1, 1),
        3: (1, 1),
        4: (1, 0),
        5: (1, 1),
        6: (1, 1),
    }


@pytest.mark.parametrize(
    ("n", "k", "expected"),
    [
        (
            -10,
            21,
            {
                2: (1, 0),
                3: (2, 1),
                4: (1, 0),
                9: (1, 0),
                10: (1, 1),
                11: (1, 1),
            },
        ),
        (
            -9,
            20,
            {
                2: (1, 0),
                3: (1, 0),
                4: (1, 0),
                9: (1, 0),
                10: (1, 1),
                11: (1, 1),
            },
        ),
    ],
)
def test_an_extension_at_k_21(
    n: int, k: int, expected: dict[int, tuple[int, int]]
) -> None:
    """pi_11(P_-10) and pi_11(P_-9). The second has the printed order 2^6, that of Ext, so nothing there supports or receives a differential."""
    table = ext(n, 23)
    assert stem(table, k) == expected
    if n == -10:
        assert min(stem(table, 22)) == 3  # nothing hits the filtrations to 4
        assert max(stem(table, 20)) == 6  # the tower supports nothing


def test_the_stems_3_to_5_of_p_1() -> None:
    """What `research/ext-c2-groups.md`, section 8, takes from Ext of P_1: pi_5 = 0; h_1 is 0 on the class i of stem 3, filtration 0, and stem 4 has nothing
    above filtration 1; h_0^2 i is h_1^2 times the bottom cell, and there is nothing above."""
    gens = resolution(1, 8, 10)
    at = {
        (u - s + 1, s): [i for i, (v, _) in enumerate(column) if v == u]
        for s, column in enumerate(gens)
        for u, _ in column
    }
    assert [s for k, s in at if k == 5] == []
    assert [s for k, s in at if k == 4] == [1]
    assert sorted(s for k, s in at if k == 3) == [0, 1, 2]
    assert all(
        len(at[x]) == 1 for x in ((1, 0), (2, 1), *((3, s) for s in range(3)))
    )

    def times(operation: Basis, x: tuple[int, int], y: tuple[int, int]) -> bool:
        """y contains h_j x, for the operation Sq^(2^j)."""
        value = gens[y[1]][at[y][0]][1]
        return operation in value.get(at[x][0], [])

    assert not times((2,), (3, 0), (4, 1))
    assert times((1,), (3, 0), (3, 1)) and times((1,), (3, 1), (3, 2))
    assert times((2,), (1, 0), (2, 1)) and times((2,), (2, 1), (3, 2))


def test_the_transfer_is_onto_pi_18() -> None:
    """pi_10(P_-8) -> pi_18, from the printed orders of the columns 7 and 8 (n mod 16), rows 13 to 18, and the orders of the stems."""
    stems = {13: 0, 14: 2, 15: 6, 16: 2, 17: 4, 18: 4}
    seven = {14: 1, 15: 2, 16: 5, 17: 3, 18: 5}
    eight = {13: 0, 14: 3, 15: 11, 16: 5, 17: 9}
    image = 0  # pi_13 = 0
    for k in range(14, 19):
        image = stems[k] - seven[k] + eight[k - 1] - image
        assert 0 <= image <= stems[k]
    assert image == stems[18]
