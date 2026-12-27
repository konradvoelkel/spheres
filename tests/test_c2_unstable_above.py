"""The unstable C_2-groups with more sign coordinates in the source than in the target (`scripts/tables/c2_unstable_above.py`,
`research/c2-unstable-splitting.md`, §§9 to 15): the table, every value from elsewhere, and five independent tests."""

from __future__ import annotations

from math import prod

import c2_unstable as c2
import c2_unstable_above as above
import test_stunted_projective_ext as steenrod
from conftest import real_plain, real_table
from test_c2_unstable import ABOVE, known, pi, rank, rational_rank, written_out


def window() -> list[tuple[int, int, int, int, c2.Group]]:
    return [(p, q, a, b, above.primary(g)) for p, q, a, b, g in above.cells(pi)]


def test_the_values_from_elsewhere_agree() -> None:
    seen = 0
    for p, q, a, b, g in window():
        old = known().get(("c2_unstable", (p, q, a, b)))
        if old is not None:
            assert above.primary(written_out(old)) == g, (p, q, a, b)
            seen += 1
    assert (
        seen == 67
    )  # and four cells of S^{2,1}, b = 2, of `c2_unstable_split_groups`


def test_the_table_is_what_the_program_gives() -> None:
    table = next(t for t in real_plain()["tables"] if t["id"] == ABOVE)
    entered = {
        (
            x["target"]["p"],
            x["target"]["q"],
            x["source"]["a"],
            x["source"]["b"],
        ): x["value"]
        for x in table["cells"]
    }
    computed = {
        (p, q, a, b): c2.write(above.cell(p, q, a, b, pi) or [])
        for p, q, a, b, _ in window()
        if ("c2_unstable", (p, q, a, b)) not in known()
        and (p, q, b) != (2, 1, 2)  # in `c2_unstable_split_groups`
    }
    assert len(entered) == 183
    assert {k: (v["latex"], v["plain"]) for k, v in entered.items()} == computed


def test_the_spectra_agree_with_the_stable_groups() -> None:
    """C_d^q -> C_d^infinity is bijective on pi_m for m <= q - 2."""
    stable = {
        tuple(x[1] for x in key if x != "|"): slot["cands"][
            slot["pick"]["C2"]
        ].plain
        for (atlas, key, _), slot in real_table().items()
        if atlas == "c2_stable" and "C2" in slot["pick"]
    }
    seen = 0
    for d, rows in above.STABLE.items():
        for q, row in rows.items():
            for m in range(min(q - 1, len(row))):
                old = stable[m + d, d]
                assert above.primary(written_out(old)) == above.primary(
                    [order for order, _ in row[m]]
                )
                seen += 1
    assert seen == 24


def ext(
    cells: set[int], last_stem: int, last: int = 9
) -> dict[tuple[int, int], tuple[int, int]]:
    """Ext over the Steenrod algebra of the span of the x^i, i in `cells`: by stem and filtration, the dimension and the rank of h0."""
    n = min(cells)
    gens: list[list[tuple[int, steenrod.Value]]] = [[] for _ in range(last + 1)]
    kernel: dict[tuple[int, int], list[int]] = {}

    def image(s: int, t: int, a: steenrod.Basis, value: steenrod.Value) -> int:
        if s:
            return steenrod.differential(s, t, a, value, gens, None)
        return (
            steenrod.differential(0, t, a, value, gens, n)
            if n + t in cells
            else 0
        )

    for t in range(last_stem + last + 2):
        for s in range(max(0, t - last_stem - 1), last + 1):
            pivots: dict[int, tuple[int, int]] = {}
            kernel[s, t] = []
            count = 0
            for u, value in gens[s]:
                for a in steenrod.basis(t - u):
                    v, track = steenrod.reduced(
                        image(s, t, a, value), 1 << count, pivots
                    )
                    count += 1
                    if v:
                        pivots[v.bit_length()] = v, track
                    else:
                        kernel[s, t].append(track)
            bottom = [1] if n + t in cells else []
            for z in kernel.get((s - 1, t), []) if s else bottom:
                v, _ = steenrod.reduced(z, 0, pivots)
                if v:
                    pivots[v.bit_length()] = v, 0
                    below = (
                        steenrod.coefficients(z, t, gens[s - 1]) if s else {}
                    )
                    gens[s].append((t, below))
    out = {}
    for s, column in enumerate(gens):
        for k in range(last_stem + 1):
            here = [value for u, value in column if u - s == k]
            if here:
                h0 = [
                    sum(1 << h for h, x in v.items() if (1,) in x) for v in here
                ]
                out[k + n, s] = len(here), steenrod.rank(h0)
    return out


def test_the_spectra_agree_with_ext() -> None:
    """The number of h0-towers, their total length and the number of free summands, for all 68 groups."""
    seen = 0
    for d, rows in above.STABLE.items():
        for q, row in rows.items():
            table = ext(set(range(-d, q)) - {-1}, len(row) + d)
            for m, summands in enumerate(row):
                column = {s: x for (k, s), x in table.items() if k == m}
                orders = [order for order, _ in summands]
                free = orders.count(0)
                assert column.get(9, (0, 0)) == (free, free)
                starts = sum(x - h0 for x, h0 in column.values())
                assert starts == free + sum(
                    1 for n in orders if n and n % 2 == 0
                )
                torsion = prod(n & -n for n in orders if n).bit_length() - 1
                first = min(column, default=0)
                length = sum(x for x, _ in column.values())
                if free:
                    # the free summand starts where the torsion does not account for the classes
                    towers = length - torsion
                    assert first <= 10 - towers <= 3, (d, q, m)
                else:
                    assert length == torsion, (d, q, m)
                seen += 1
    assert seen == 68


# Paechter 1956, pp. 249-250: the group pi_{j+s}(V_{j+b,b}) for large j, by j mod 8 and s; then for b = 2, 3, ...
# The last entry holds for all larger b.
PAECHTER: dict[tuple[int, int], list[c2.Group]] = {
    (7, 1): [[2], []],
    (7, 2): [[4], [0, 2], [2]],
    (7, 3): [[2, 2], [2, 2], [2, 2], [2]],
    (7, 4): [[2], [4], [8], [0, 8], [8]],
    (7, 5): [[], [24], [2, 2], [2, 2, 2], [2, 2], [2]],
    (6, 2): [[2, 2], [2], []],
    (6, 3): [[24, 2], [12, 2], [0, 12], [12]],
    (6, 4): [[24], [2], [2], [2], []],
    (6, 5): [[], [2], [4], [8], [0, 8], [8]],
    (5, 3): [[2, 2], [2, 2, 2], [2, 2], [2]],
    (5, 4): [[2], [2, 2], [2], [0], []],
    (5, 5): [[], [24], [2], [2], [2], []],
    (4, 4): [[24], [2, 2], [2, 2, 2], [2, 2], [2]],
    (4, 5): [[], [2], [2, 2], [2], [0], []],
}


def order(group: c2.Group) -> tuple[int, int]:
    return rank(group), prod(n for n in group if n)


def test_the_free_part_agrees_with_paechter() -> None:
    """pi_m(P_{-d}^{q-1}) is an extension of the kernel of the fixed point map by the cokernel one degree higher."""
    seen = 0
    for (j, s), row in PAECHTER.items():
        d = 8 - j
        for q in range(1, 5):
            m, groups = s - d, above.STABLE[d][q]
            assert m + 1 < len(groups) or above.STEMS[m + 1] == 1
            higher = groups[m + 1] if m + 1 < len(groups) else []
            e = above.cokernel(higher, above.STEMS[m + 1])
            free, torsion = order(above.kernel(groups[m], above.STEMS[m]))
            printed = row[min(q + d - 2, len(row) - 1)]
            assert (free, e * torsion) == order(printed), (d, q, m)
            seen += 1
    assert seen == 56


def test_the_ranks() -> None:
    for p, q, a, b, g in window():
        if (p, q) != (2, 1):
            assert rank(g) == rational_rank(p, q, a, b), (p, q, a, b)


def test_the_three_primary_orders() -> None:
    """For odd p the group is, at 3, pi_{a-b}(S^{p-q}) and the invariants in pi_{a-b+1}(S^p) + pi_a(S^p)."""

    def at_three(n: int, i: int) -> int:
        g = pi(n, i) if n else []
        assert g is not None
        return prod(3 for x in g if x and x % 3 == 0)

    for p, q, a, b, g in window():
        if p % 2:
            n = a - b
            expected = at_three(p - q, n)
            expected *= at_three(p, n + 1) if q % 2 == 0 else 1
            expected *= at_three(p, a) if (b + q) % 2 == 0 else 1
            assert prod(3 for x in g if x and x % 3 == 0) == expected, (
                p,
                q,
                a,
                b,
            )


def test_two_routes() -> None:
    assert above.in_range(3, 1, 5, 2) == [0, 2]
    assert above.in_range(3, 2, 5, 3) == [0, 2]
    seen = 0
    for a, b in ((5, 3), (6, 3), (6, 4)):  # §14.2 against §9
        top, fibre = c2.cell(7, 4, a, b, pi), above.cell(3, 2, a - 1, b, pi)
        assert top is not None
        assert fibre is not None
        assert above.primary(top + fibre) == above.in_range(4, 2, a, b)
        seen += 1
    for b in (1, 2):  # §14.1 against §3
        for n in range(2, 5):
            left, right = (
                c2.cell(2, 2, n + b, b, pi),
                c2.cell(3, 2, n + b, b, pi),
            )
            assert left is not None
            assert left == right
            seen += 1
    assert seen == 9
