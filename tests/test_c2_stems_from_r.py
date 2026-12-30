"""The C2-equivariant stems of `c2_stems_adams_8_11`: carried over from the table over R, and compared with Mahowald's table of the
stable homotopy of stunted projective spaces, which uses neither R nor C2."""

from __future__ import annotations

from test_ext_motivic_r_adams import (
    ROWS,
    atlas_groups,
    is_extension,
    rank_of_rho,
)

# the 2-primary stable stems, exponents of the cyclic summands
STEMS = {
    8: (1, 1),
    9: (1, 1, 1),
    10: (1,),
    11: (3,),
    13: (),
    14: (1, 1),
    15: (5, 1),
    16: (1, 1),
    17: (1, 1, 1, 1),
    18: (3, 1),
    19: (3, 1),
    20: (3,),
    21: (1, 1),
    22: (1, 1),
    23: (4, 3, 1),
    24: (1, 1),
}

# Mahowald 1967, Table 4.1 (pp. 6-7): the 2-primary part of pi_{n+k}(P_n) for n = -w mod 16, at (k, n mod 16)
PRINTED = {
    (14, 10): (1, 1, 1),
    (14, 11): (2, 1),
    (14, 12): (3, 1, 1),
    (14, 13): (3, 1, 1),
    (15, 9): (1, 1, 1),
    (15, 10): (5, 2, 1),
    (15, 11): (2, 1, 1),
    (15, 12): (6, 2, 1, 1, 1),
    (16, 8): (1,) * 5,
    (16, 9): (1,) * 5,
    (16, 10): (2, 2),
    (16, 11): (3, 1, 1),
    (17, 7): (1, 1, 1),
    (17, 8): (1,) * 9,
    (17, 9): (3, 2, 1),
    (17, 10): (3, 2, 1),
    (18, 6): (2,),
    (18, 7): (1,) * 5,
    (18, 8): (3, 3, 2, 1, 1),
    (18, 9): (3, 1, 1, 1),
    (19, 5): (),
    (19, 6): (3, 1, 1),
    (19, 7): (3, 2, 1),
    (19, 8): (3, 3, 1, 1, 1, 1),
    (20, 4): (2,),
    (20, 5): (1, 1),
    (20, 6): (3, 2, 1),
    (20, 7): (3, 1, 1, 1),
    (21, 4): (1, 1),
    (21, 5): (3, 1, 1),
    (21, 6): (3, 1, 1, 1),
    (22, 3): (1,),
    (22, 4): (2, 1, 1, 1),
    (22, 5): (3, 1, 1),
    (23, 3): (2, 1, 1),
    (23, 4): (5, 2, 2, 1, 1, 1),
    (24, 2): (1, 1),
    (24, 3): (3, 1),
}


def in_range(c: int, s: int) -> bool:
    """Belmont, Guillou and Isaksen, Theorem 1.1(1): 2w - s < 5."""
    return 2 * (s - c) - s < 5


def ours() -> dict[tuple[int, int], tuple[int, ...]]:
    """The groups over R in the range, by coweight and stem."""
    over_r = atlas_groups(("r_stems_adams_8_11",))
    return {x: tuple(g) for x, g in over_r.items() if in_range(*x)}


def test_the_table_is_the_one_over_r() -> None:
    """All cells of the range that the narrower comparison (`dugger_isaksen_iso`, s >= 3w - 5) does not carry already; no group is undecided over R."""
    entered = atlas_groups(("c2_stems_adams_8_11",))
    assert len(entered) == 24
    assert {x: tuple(g) for x, g in entered.items()} == {
        (c, s): g for (c, s), g in ours().items() if s < 3 * (s - c) - 5
    }
    for x, g in entered.items():
        assert ROWS[x][2] == [g]


def test_the_orders_fit_the_underlying_stems() -> None:
    """pi_{s+1,w+1} -> pi_{s,w} -> pi_s -> pi_{s,w+1} -> pi_{s-1,w}, the first and the last map multiplication by the Euler class."""
    seen = 0
    for c, s in ours():
        if in_range(c - 1, s) and {(c, s + 1), (c - 1, s)} <= set(ROWS):
            if not in_range(c, s + 1):
                continue
            coker = ROWS[c, s][0] - rank_of_rho(c, s + 1)
            ker = ROWS[c - 1, s][0] - rank_of_rho(c - 1, s)
            assert coker + ker == sum(STEMS[s]), (c, s)
            seen += 1
    assert seen == 31


def test_the_kernels_of_the_fixed_point_map() -> None:
    """The kernel is pi_{s-w} of the stunted projective space P_{-w}. For s >= 2w it is a direct summand with the complement pi_{s-w}: 22 of 24 cells
    agree with the printed table, in two an extension by 2 differs. For s < 2w the group is an extension of a part of pi_{s-w}."""
    other = {}
    for (c, s), group in ours().items():
        kernel = PRINTED[s, (c - s) % 16]
        if s >= 2 * (s - c):
            if tuple(sorted(kernel + STEMS[c], reverse=True)) != group:
                assert sum(kernel) + sum(STEMS[c]) == sum(group)
                other[c, s] = kernel
        elif (c, s) != (11, 23):
            assert sum(group) <= sum(kernel) + sum(STEMS[c])
            if sum(group) == sum(kernel) + sum(STEMS[c]):
                assert is_extension(group, kernel, STEMS[c])
    assert other == {(8, 14): (1, 1, 1), (11, 21): (3, 1, 1, 1)}


def test_a_printed_order_that_does_not_fit_its_neighbours() -> None:
    """pi_{n+k}(S^n) -> pi_{n+k}(P_n) -> pi_{n+k}(P_{n+1}) -> pi_{n+k-1}(S^n), n = 3 mod 16. As pi_13 = 0 at 2, the orders in the rows 14 to 24 give the
    rank of pi_{n+1+k}(P_{n+1}) -> pi_k. In the row 24 it is larger than pi_24, unless the entry (23, 4) is smaller by a factor 2, as ours is."""
    three = {k: sum(PRINTED[k, 3]) for k in (22, 23, 24)} | {
        14: 4,
        15: 5,
        16: 5,
        17: 5,
        18: 6,
        19: 6,
        20: 7,
        21: 1,
    }
    four = {k: sum(PRINTED[k, 4]) for k in (20, 21, 22, 23)} | {
        13: 2,
        14: 5,
        15: 11,
        16: 6,
        17: 8,
        18: 8,
        19: 9,
    }

    def ranks(four: dict[int, int]) -> dict[int, int]:
        out = {13: 0}
        for k in range(14, 25):
            out[k] = sum(STEMS[k]) - three[k] + four[k - 1] - out[k - 1]
        return out

    def fits(r: dict[int, int]) -> bool:
        return all(0 <= r[k] <= sum(STEMS[k]) for k in range(14, 25))

    assert ranks(four)[24] == 3
    assert not fits(ranks(four))
    group = ours()[11, 23]
    assert sum(group) - sum(STEMS[11]) == 11
    assert fits(ranks(four | {23: 11}))


def test_the_groups_that_the_table_of_1967_already_has() -> None:
    """In coweight 4 the group is pi_s(P_{-w}), as pi_4 = pi_5 = 0; in coweight 5 it is a quotient of it, as pi_5 = 0.
    Table 4.1 (p. 7): k = 19, n = 1 mod 16; k = 20, n = 16; k = 20, n = 1."""
    printed = {(19, 15): (3, 1), (20, 16): (3, 3, 1), (20, 15): (1,) * 5}
    entered = atlas_groups(("c2_stems_adams",))  # by coweight and stem
    for (s, w), group in printed.items():
        ours = tuple(entered[s - w, s])
        if s - w == 4:
            assert ours == group
        else:
            assert sum(ours) == sum(group) - 1 and len(ours) == len(group) - 1
