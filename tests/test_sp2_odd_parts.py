"""The odd parts of pi_i(Sp(2)) from the groups of spheres: the argument of `sp2_degrees_30_to_36_integral`, run on every degree
from 8 to 36 without looking at the groups of Sp(2)."""

from __future__ import annotations

from functools import cache

from conftest import real_table
from test_harris_splittings import groups, length, odd

TOP = 36


@cache
def completions() -> dict[tuple[int, int, int], set[int]]:
    """The exponents of p in the orders of the p-primary components of pi_i(S^n) in the atlas, keyed (n, i, p)."""
    out: dict[tuple[int, int, int], set[int]] = {}
    for (atlas, key, _), slot in real_table().items():
        if atlas != "classical_unstable":
            continue
        (_, n), _, (_, i) = key
        for c in slot["cands"]:
            loc = c.localization
            if c.status != "proved" or not loc or loc["kind"] != "completion":
                continue
            g = odd(c.plain)
            if g is not None:
                size = sum(k * times for (_, k), times in g.items())
                out.setdefault((n, i, loc["at"]), set()).add(size)
    return out


def sphere(n: int, i: int, p: int) -> int:
    """The exponent of p in the order of pi_i(S^n), from the integral group or from the component at p."""
    whole = length(groups().get(("classical_unstable", n, i)), p)
    found = completions().get((n, i, p), set()) | (
        set() if whole is None else {whole}
    )
    assert len(found) == 1, (n, i, p, found)
    return next(iter(found))


def cyclic_at_3(k: int) -> int:
    """1 if the 3-primary component of the stem k > 0 is a nonzero cyclic group; it is cyclic or 0 for k <= 21."""
    return int(sphere(29, 29 + k, 3) > 0) if k > 0 else 0


def q(j: int) -> int:
    """The exponent of the order of pi_j(Q_2^5) at 3 (Toda 2003, Proposition 2.1): the stem j - 15 tensored with Z/3 and the
    3-torsion of the stem j - 16."""
    return int(j == 15) + cyclic_at_3(j - 15) + cyclic_at_3(j - 16)


def ranks_of_g() -> dict[int, int]:
    """The exponents of the images of G: pi_i(S^5) -> pi_{i+1}(S^3), from Toda's exact sequence, from below."""
    g, h = {}, 0
    for i in range(8, TOP + 2):
        g[i - 2] = sphere(3, i - 1, 3) - h
        delta = sphere(5, i - 2, 3) - g[i - 2]
        h = sphere(7, i, 3) - delta
        assert min(g[i - 2], delta, h) >= 0
    return g


# phi on the part of pi_j(Q) that comes from S^17 is composition with beta_1(7): beta_1, alpha_1 beta_1, beta_1^2 and
# alpha_1 beta_1^2 on S^7 are not 0, beta_1 alpha_5 is.
NOT_ZERO, ZERO = {15, 18, 25, 28}, {34}


def orders_at_3() -> dict[int, set[int]]:
    """The possible exponents of the orders of pi_i(Sp(2)), from its two exact sequences."""
    g = ranks_of_g()
    # the ranks of the boundary map on pi_8(S^7), ... and of phi on pi_5(Q), ...; the orders so far
    states: list[tuple[int, int, tuple[int, ...]]] = [(0, 0, ())]
    for i in range(8, TOP + 1):
        s3, s7 = sphere(3, i, 3), sphere(7, i, 3)
        after = []
        for boundary, phi, orders in states:
            for boundary_up in range(
                g[i - 1], min(s3, sphere(7, i + 1, 3)) + 1
            ):
                n = s3 - boundary_up + s7 - boundary
                phi_up = s7 + q(i - 3) - phi - n
                if (
                    0 <= phi_up <= min(q(i - 2), s7)
                    and not (i - 2 in NOT_ZERO and phi_up == 0)
                    and not (i - 2 in ZERO and phi_up)
                ):
                    after.append((boundary_up, phi_up, (*orders, n)))
        states = after
    return {i: {s[2][i - 8] for s in states} for i in range(8, TOP + 1)}


def test_the_3_primary_orders_of_sp2() -> None:
    found = orders_at_3()
    for i, orders in found.items():
        assert orders == {length(groups()["classical_sp", 2, i], 3)}, i
    assert [found[i] for i in range(30, 37)] == [
        {2},
        {0},
        {0},
        {1},
        {1},
        {0},
        {1},
    ]


def test_degrees_32_to_35_need_only_the_bundle() -> None:
    """The image of the boundary map contains that of G; from pi_32(S^7) to pi_36(S^7) this leaves one rank. In degree 31 it leaves
    two."""
    g, rank = ranks_of_g(), {}
    for i in range(31, 37):
        most = min(sphere(7, i, 3), sphere(3, i - 1, 3))
        rank[i] = set(range(g[i - 2], most + 1))
    assert rank == {31: {0, 1}, 32: {0}, 33: {0}, 34: {1}, 35: {0}, 36: {1}}
    for i in range(32, 36):
        (down,), (up,) = rank[i], rank[i + 1]
        n = sphere(3, i, 3) - up + sphere(7, i, 3) - down
        assert n == length(groups()["classical_sp", 2, i], 3), i


def test_sp2_is_two_spheres_at_p_geq_5() -> None:
    """Mimura and Toda 1964, p. 239. The atlas has no integral group for S^3 in degrees 35 and 36: there Toda's sequence, exact at
    every odd p, bounds it by the groups of S^(2p-1) and S^(2p+1)."""
    g = groups()
    for p in (5, 7, 11, 13, 17):
        for i in range(8, TOP + 1):
            s3 = length(g.get(("classical_unstable", 3, i)), p)
            if s3 is None:
                assert i in (35, 36)
                around = [(2 * p - 1, i - 1), (2 * p + 1, i)]
                # at p = 17 and i = 35 the second is pi_35(S^35) = Z, on which the next map is multiplication by 17
                s3 = sum(
                    length(g["classical_unstable", n, j], p) or 0
                    for n, j in around
                )
                assert s3 == 0
            assert length(g["classical_sp", 2, i], p) == s3 + sphere(7, i, p), (
                i,
                p,
            )


def test_pi_30_embeds_in_the_cyclic_group_of_sp4() -> None:
    """|pi_30(Sp(2))| |pi_30(S^11)| = |pi_30(Sp(4))| / |pi_30(S^15)| away from 2, so both inclusions into Sp(3) and Sp(4) are
    one-to-one, and pi_30(Sp(4)) is cyclic there."""
    g = groups()
    assert g["classical_unstable", 15, 31] == {}
    for p in (3, 5, 7, 11, 13, 17):
        sp2, sp3, sp4, s11, s15 = (
            length(g[key], p)
            for key in (
                ("classical_sp", 2, 30),
                ("classical_sp", 3, 30),
                ("classical_sp", 4, 30),
                ("classical_unstable", 11, 30),
                ("classical_unstable", 15, 30),
            )
        )
        assert None not in (sp2, sp3, sp4, s11, s15)
        assert (sp2 or 0) + (s11 or 0) == sp3 == (sp4 or 0) - (s15 or 0)
    for n in (2, 3, 4):
        parts = g["classical_sp", n, 30]
        assert len({p for p, _ in parts}) == sum(parts.values())
