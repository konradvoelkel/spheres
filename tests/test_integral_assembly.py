"""The integral unstable groups of the stems 23 to 31, and those of the stems 33 to 50 whose 2-primary part is known, are put together from their primary parts: this is the
sum, done again from the parts alone. The same sum gives the stems 20 to 22, which Mimura and Toda
printed integrally.

2-primary parts: the tables of Mimura-Mori-Oda and Oda; from stem 33 on those found from Baer's last page. Odd parts: Toda's tables for odd spheres, and for
even n Serre's isomorphism pi_i(S^n)_(p) = pi_{i-1}(S^{n-1})_(p) + pi_i(S^{2n-1})_(p).
"""

from __future__ import annotations

import functools
import re
from collections import Counter
from typing import Any

import pytest
from conftest import real_plain, real_table

ODD = (
    3,
    5,
    7,
    11,
    13,
    17,
    19,
    23,
)  # p-torsion starts in stem 2p - 3, 55 for p = 29
LATER = "integral_unstable_stems_33_42"
LAST = "integral_unstable_stems_43_50"
HOPF_RULE = "classical_hopf_iso"
ASSEMBLED = (
    "integral_unstable_stems_23_24",
    "integral_unstable_stems_25_31",
    LATER,
    LAST,
)

Group = tuple[int, Counter[int]]  # rank, orders of the cyclic p-power summands


def group(plain: str) -> Group:
    rank, tors = 0, Counter[int]()
    for a in plain.replace(" ", "").split("+"):
        m = re.fullmatch(r"\((.*)\)\^(\d+)", a)
        a, e = (m[1], int(m[2])) if m else (a, 1)
        if a in ("Z", "Z_2"):
            rank += e
        elif a != "0":
            q = re.fullmatch(r"Z/(\d+)", a)
            assert q, plain
            x = int(q[1])
            for p in (2, *ODD, 29, 31, 37, 41, 43, 47):
                k = 1
                while x % p == 0:
                    x, k = x // p, k * p
                if k > 1:
                    tors[k] += e
            assert x == 1, plain
    return rank, tors


def part(g: Counter[int], p: int) -> Counter[int]:
    return Counter({q: e for q, e in g.items() if q % p == 0})


@functools.cache
def values() -> dict[tuple[int, int, Any], set[str]]:
    """(n, stem, None or the prime) -> the values catalogued, the assembled ones left out."""
    out: dict[tuple[int, int, Any], set[str]] = {}
    for slot in real_table().values():
        for c in slot["cands"]:
            loc = c.localization
            if c.atlas != "classical_unstable" or c.origin_id in ASSEMBLED:
                continue
            if "?" in c.plain or (loc and loc["kind"] != "completion"):
                continue
            n, k = c.target["n"], c.source["i"] - c.target["n"]
            if c.root in ASSEMBLED or (k > 22 and not loc):
                continue
            key = (n, k, loc["at"] if loc else None)
            out.setdefault(key, set()).add(c.plain)
    return out


def odd_part(n: int, k: int, p: int) -> Counter[int]:
    """The p-part of pi_{n+k}(S^n), p and n odd."""
    if k <= 0 or n == 1:
        return Counter()
    # stable at odd p from S^(k+1) on (Serre, double suspension): stay in Toda's n <= k + 2
    if n > k + 2:
        n = k + 1 + k % 2
    # and already for k < (p-1)(n+1) - 2: S^35, where the tables end, is enough up to stem 69
    n = min(n, 35)
    if k < 20:
        return part(group(min(values()[n, k, None]))[1], p)
    assert 3 <= n <= k + 2 and k <= 50
    # Toda's tables list the nonzero components only
    got = values().get((n, k, p), {"0"})
    assert len(got) == 1
    return part(group(min(got))[1], p)


def assembled(n: int, k: int) -> Group:
    two = [
        group(v) for v in values()[n, k, 2]
    ]  # one group, maybe in two spellings
    rank, two_part = two[0]
    assert all(g == two[0] for g in two)
    tors = Counter(two_part)
    for p in ODD:
        if n % 2:
            tors += odd_part(n, k, p)
        else:
            tors += odd_part(n - 1, k, p) + odd_part(2 * n - 1, k - n + 1, p)
    return rank, tors


@pytest.mark.parametrize("k", [20, 21, 22])
def test_the_sum_gives_the_printed_groups(k: int) -> None:
    for n in range(2, k + 2):
        printed = values()[n, k, None]
        assert all(group(v) == assembled(n, k) for v in printed), n


def test_the_assembled_tables() -> None:
    seen = set()
    for t in real_plain()["tables"]:
        if t["id"] in ASSEMBLED[:2]:
            for c in t["cells"]:
                n, k = c["target"]["n"], c["source"]["i"] - c["target"]["n"]
                assert group(c["value"]["plain"]) == assembled(n, k), (n, k)
                seen.add((n, k))
    assert seen == {(n, k) for k in range(23, 32) for n in range(3, k + 2)}


def test_the_stems_33_to_42() -> None:
    table = next(t for t in real_plain()["tables"] if t["id"] == LATER)
    for c in table["cells"]:
        n, k = c["target"]["n"], c["source"]["i"] - c["target"]["n"]
        assert group(c["value"]["plain"]) == assembled(n, k), (n, k)
        if n % 2:  # 3-primary: in Toda's table or in a row for all large n
            assert (n, k, 3) in values() or n > 35, (n, k)
    assert len(table["cells"]) == 283


def test_the_stems_43_to_50() -> None:
    """Every cell with a 2-primary group and no integral one is in the table
    (if not: scripts/tables/integral_unstable.py), with the right sum."""
    table = next(t for t in real_plain()["tables"] if t["id"] == LAST)
    seen = set()
    for c in table["cells"]:
        n, k = c["target"]["n"], c["source"]["i"] - c["target"]["n"]
        assert group(c["value"]["plain"]) == assembled(n, k), (n, k)
        seen.add((n, k))
    # pi_i(S^2) = pi_i(S^3): of the cells the rule carries, those not from here
    hopf = {(5 - n, k + 2 * n - 5) for n, k in seen if n in (2, 3)}
    known = {(n, k) for n, k, _ in integral_from_elsewhere()} | {
        x for x in integral_by_the_hopf_map() if x not in hopf
    }
    assert seen == {
        (n, k)
        for (n, k, p), found in values().items()
        if p == 2 and 43 <= k <= 50 and found and (n, k) not in known
    }
    assert f"for {len(seen)} pairs" in table["statement"]


@functools.cache
def integral_values() -> list[tuple[int, int, str, str]]:
    """(n, stem, group, item) of the integral groups, the assembled tables
    left out."""
    return [
        (c.target["n"], c.source["i"] - c.target["n"], c.plain, c.origin_id)
        for slot in real_table().values()
        for c in slot["cands"]
        if c.atlas == "classical_unstable"
        and not c.localization
        and "?" not in c.plain
        and not {c.origin_id, c.root} & set(ASSEMBLED)
        and c.source["i"] > c.target["n"]
    ]


def integral_from_elsewhere() -> list[tuple[int, int, str]]:
    return [(n, k, v) for n, k, v, by in integral_values() if by != HOPF_RULE]


def integral_by_the_hopf_map() -> set[tuple[int, int]]:
    return {(n, k) for n, k, _, by in integral_values() if by == HOPF_RULE}


def test_control_cells() -> None:
    """The odd parts of the integral groups that come from elsewhere (near the
    stable range from the stable stems), and the whole group where the
    2-primary part is known too."""
    odd_parts, whole = set(), set()
    for n, k, plain in integral_from_elsewhere():
        if not (23 <= k <= 50 and n >= 3):
            continue
        rank, tors = group(plain)
        assert rank == (n % 2 == 0 and k == n - 1), (n, k)
        want = Counter[int]()
        for p in ODD:
            if n % 2:
                want += odd_part(n, k, p)
            else:
                want += odd_part(n - 1, k, p) + odd_part(
                    2 * n - 1, k - n + 1, p
                )
        assert Counter({q: e for q, e in tors.items() if q % 2}) == want, (n, k)
        odd_parts.add((n, k))
        if (n, k, 2) in values():
            assert group(plain) == assembled(n, k), (n, k)
            whole.add((n, k))
    assert len({x for x in odd_parts if x[1] >= 43}) > 300
    assert len(whole) >= 21


def test_the_7_part_of_pi_28_s5() -> None:
    """alpha_2 at p = 7, easily forgotten (Konrad, 2026-12-16)."""
    assert assembled(5, 23)[1] == Counter(
        {8: 1, 2: 2, 9: 1, 3: 1, 5: 1, 7: 1, 13: 1}
    )
