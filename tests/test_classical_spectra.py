"""The homotopy groups of ko, ku, tmf and the K(1)-local sphere (SPEC §13.40), against the theorems they are written out from.

tmf: the free parts at 2, at 3 and integrally against the dimensions of the spaces of modular forms; the torsion at 2 against
the self-duality of its B-power torsion (Behrens-Mahowald-Quigley, Remark 1.3: centred in dimension 85); the integral
groups against the sum of the two primary parts.
"""

from __future__ import annotations

import re
from collections import Counter

import pytest
from atlas.kinds import cell_key
from conftest import real_atlas, real_plain, real_table

Group = tuple[int, Counter[int]]  # rank, orders of the cyclic summands


def group(plain: str) -> Group:
    rank, tors = 0, Counter[int]()
    for a in plain.replace(" ", "").split("+"):
        m = re.fullmatch(r"\((.*)\)\^(\d+)", a)
        a, e = (m[1], int(m[2])) if m else (a, 1)
        if a in ("Z", "Z_2", "Z_3"):
            rank += e
        elif a != "0":
            q = re.fullmatch(r"Z/(\d+)", a)
            assert q, plain
            tors[int(q[1])] += e
    return rank, tors


def cells(table: str) -> dict[int, Group]:
    t = next(t for t in real_plain()["tables"] if t["id"] == table)
    return {c["source"]["k"]: group(c["value"]["plain"]) for c in t["cells"]}


def modular_forms(weight: int) -> int:
    """The number of monomials c4^a c6^b Delta^c, b at most 1, of the weight: the rank of the modular forms of level 1."""
    return sum(
        4 * a + 6 * b + 12 * c == weight
        for a in range(weight // 4 + 1)
        for b in (0, 1)
        for c in range(weight // 12 + 1)
    )


@pytest.mark.parametrize(
    "table", ["tmf_two_primary", "tmf_three_primary", "tmf_integral"]
)
def test_rank_is_the_number_of_modular_forms(table: str) -> None:
    found = cells(table)
    assert sorted(found) == list(range(192))
    for k, (rank, _) in found.items():
        assert rank == (modular_forms(k // 2) if k % 2 == 0 else 0), k


def part(tors: Counter[int], p: int) -> Counter[int]:
    out = Counter[int]()
    for q, e in tors.items():
        x = 1
        while q % p == 0:
            q, x = q // p, x * p
        if x > 1:
            out[x] += e
    return out


def test_integral_groups_are_the_sum_of_their_parts() -> None:
    two, three = cells("tmf_two_primary"), cells("tmf_three_primary")
    for k, (rank, tors) in cells("tmf_integral").items():
        assert all(24 % q == 0 for q in tors), k
        assert (rank, part(tors, 2)) == two[k], k
        assert (rank, part(tors, 3)) == three[k], k


def order(tors: Counter[int]) -> int:
    n = 1
    for q, e in tors.items():
        n *= q**e
    return n


def towers(k: int) -> int:
    """The number of summands Z/2 of ko[0], …, ko[7] in degree k (Theorem 9.26): towers under B that start where the
    first class of each ko[j] in a degree 1 or 2 modulo 8 lies."""
    starts = {
        1: (1, 25, 57, 81, 97, 129, 153, 177),
        2: (2, 26, 50, 82, 98, 122, 154, 178),
    }
    return sum(k >= s for s in starts.get(k % 8, ()))


def test_two_torsion_is_self_dual() -> None:
    """What is left without the towers is the B-power torsion. It lies in degrees 3 to 164, and outside the degrees
    3 mod 24 and their mirror images it has the same order in the degrees k and 170 - k."""
    tors = {k: order(t) for k, (_, t) in cells("tmf_two_primary").items()}
    bound = {}
    for k, n in tors.items():
        bound[k], rest = divmod(n, 2 ** towers(k))
        assert rest == 0, k
    assert min(k for k, n in bound.items() if n > 1) == 3
    assert max(k for k, n in bound.items() if n > 1) == 164
    for k in range(171):
        if 3 not in (k % 24, (170 - k) % 24):
            assert bound[k] == bound[170 - k], k


def test_three_torsion_repeats_with_period_72() -> None:
    tors = {k: t for k, (_, t) in cells("tmf_three_primary").items()}
    assert [k for k in range(72) if tors[k]] == [3, 10, 13, 20, 27, 30, 37, 40]
    assert all(tors[k] == tors[k - 72] for k in range(72, 192))


def test_stable_stems_are_large_enough() -> None:
    """Where the unit map to tmf is onto at a prime, that part of the stem is at least as large."""
    atlas, table = real_atlas(), real_table()
    rules = {
        r["id"]: r for r in real_plain()["map_rules"] if r["map"] == "unit_tmf"
    }
    seen = 0
    for p, name in ((2, "two"), (3, "three")):
        there = cells(f"tmf_{name}_primary")
        where = rules[f"unit_tmf_onto_{p}"]["where"]
        for k in map(int, re.findall(r"\d+", where)):
            assert there[k][0] == 0
            v = atlas.group_value(
                table,
                "classical_stable",
                cell_key({}, {"k": k}),
                "integral",
            )
            if v is None or not re.fullmatch(r"[Z/0-9 +()^]+", v["plain"]):
                continue
            if (v["cand"].localization or {"at": p}).get("at") != p:
                continue
            _, tors = group(v["plain"])
            assert order(part(tors, p)) % order(there[k][1]) == 0, k
            seen += 1
    assert seen > 20


def valuation(p: int, n: int) -> int:
    v = 0
    while n % p == 0:
        n, v = n // p, v + 1
    return v


def k1_local(p: int, k: int) -> tuple[int, int]:
    """Rank over ℤ_p and order of the torsion of π_k(L_{K(1)}S), from the fibre sequence L_{K(1)}S → KO_p → KO_p with
    the second map ψ^r - 1: r^(2j) - 1 on π_{4j}, and 0 on the groups of order 2."""
    r = (
        3 if p != 3 else 2
    )  # generates the units of ℤ/p² for p = 3, 5, 7, and ℤ_2^× up to sign

    def kernel_cokernel(n: int) -> tuple[tuple[int, int], tuple[int, int]]:
        if p == 2 and n % 8 in (1, 2):
            return (0, 2), (0, 2)
        if n % 4:
            return (0, 1), (0, 1)
        if n == 0:
            return (1, 1), (1, 1)
        # r^(-m) - 1 is a unit times r^m - 1
        return (0, 1), (0, p ** valuation(p, r ** (abs(n) // 2) - 1))

    (rank, tors), (rank1, tors1) = (
        kernel_cokernel(k)[0],
        kernel_cokernel(k + 1)[1],
    )
    return rank + rank1, tors * tors1


@pytest.mark.parametrize("p", [2, 3, 5, 7])
def test_k1_local_sphere_has_the_orders_of_the_fibre_sequence(p: int) -> None:
    atlas, table = real_atlas(), real_table()
    for k in range(-18, 192):
        v = atlas.group_value(
            table,
            "classical_spectra",
            cell_key({"e": 100 + p}, {"k": k}),
            "integral",
        )
        assert v is not None, k
        rank, tors = group(v["plain"].replace(f"Z_{p}", "Z"))
        assert (rank, order(tors)) == k1_local(p, k), k


@pytest.mark.parametrize("p", [2, 3, 5, 7])
def test_stems_are_at_least_the_k1_local_groups(p: int) -> None:
    """The unit map is split onto in degrees k ≥ 2: every cyclic summand of the target fits into the stem."""
    atlas, table = real_atlas(), real_table()
    seen = 0
    for k in range(2, 91):
        v = atlas.group_value(
            table, "classical_stable", cell_key({}, {"k": k}), "integral"
        )
        if v is None or not re.fullmatch(r"[Z/0-9 +()^]+", v["plain"]):
            continue
        if (v["cand"].localization or {"at": p}).get("at") != p:
            continue
        have = part(group(v["plain"])[1], p)
        want = atlas.group_value(
            table,
            "classical_spectra",
            cell_key({"e": 100 + p}, {"k": k}),
            "integral",
        )
        assert want is not None
        # the image of J is a direct summand, so its cyclic summands are among those of the stem
        assert group(want["plain"])[1] <= have, k
        seen += 1
    assert seen > 50
