"""Generators of the unstable groups at the prime 3 in stems 1 to 19 (`unstable_elements_3_primary_stems_1_to_19`), against the
atlas's values, Toda's splitting on even spheres and the 3-primary stable stems (SPEC §13.53)."""

from __future__ import annotations

import re
from collections import defaultdict
from pathlib import Path
from typing import Any

import pytest
from atlas.checks_elements import combination
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
LAST = 19
# summands Z/3 to which Toda gives no name: on odd spheres in Theorem 13.10, and what comes from them on even spheres
NAMELESS = {
    4: [17],
    5: [14, 18],
    6: [14, 18],
    7: [14, 18],
    8: [14, 18],
    9: [18],
    10: [18],
}
Groups = dict[tuple[int, int], dict[str, dict[str, Any]]]


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def groups(data: dict[str, Any]) -> Groups:
    out: Groups = defaultdict(dict)
    table = next(
        t
        for t in data["element_tables"]
        if t["id"] == "unstable_elements_3_primary_stems_1_to_19"
    )
    for e in table["elements"]:
        n = e["target"]["n"]
        out[n, e["source"]["i"] - n][e["name"]] = e
    return out


def orders(g: dict[str, dict[str, Any]]) -> list[int]:
    return sorted(
        0 if e["order"] == "infinite" else e["order"] for e in g.values()
    )


def at_three(plain: str) -> list[int]:
    out: list[int] = []
    for part in plain.replace("⊕", "+").split("+"):
        if part.strip() == "0":
            continue
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", part.strip())
        assert m, plain
        o = int(m[1] or 0)
        three = 0 if not o else 9 if o % 9 == 0 else 3 if o % 3 == 0 else 1
        assert o == 0 or o % 27
        out += [three] * int(m[2] or 1) if three != 1 else []
    return sorted(out)


def test_orders_are_the_three_primary_values(
    data: dict[str, Any], groups: Groups
) -> None:
    seen = set()
    for t in data["tables"]:
        if t["id"] not in ("toda_unstable_table", "toda_1962_unstable_tables"):
            continue
        for c in t["cells"]:
            n = c["target"]["n"]
            k = c["source"]["i"] - n
            if not (1 <= k <= LAST and 2 <= n <= k + 2):
                continue
            left_out = [3] if k in NAMELESS.get(n, []) else []
            want = at_three(c["value"]["plain"])
            assert sorted(orders(groups[n, k]) + left_out) == want, (n, k)
            seen.add((n, k))
    assert len(seen) > 180


def test_suspensions(groups: Groups) -> None:
    """On an even sphere the suspensions from the odd sphere below split off, and the Whitehead products die; a multiple
    respects the orders; the double suspension is onto the stable group from the first sphere on where the orders allow it."""
    names = {x: e for g in groups.values() for x, e in g.items()}
    for (n, k), g in groups.items():
        for x, e in g.items():
            if "suspends_to" not in e:
                assert n == k + 2, x
                continue
            for c, up in combination(e["suspends_to"], names):
                assert up in groups[n + 1, k], x
                assert e["order"] * c % names[up]["order"] == 0, x
                if n % 2:
                    assert (c, names[up]["order"]) == (1, e["order"]), x
            if n % 2:
                assert e["suspends_to"] != "0", x  # E is injective there
            if "[" in x:
                assert e["suspends_to"] == "0", x


def test_stable_groups(data: dict[str, Any], groups: Groups) -> None:
    stable = defaultdict(list)
    for t in data["element_tables"]:
        if t["atlas"] == "classical_stable":
            for e in t["elements"]:
                if e.get("basis") and e["order"] in (3, 9):
                    stable[e["source"]["k"]].append((e["name"], e["order"]))
    for k in range(1, LAST + 1):
        got = [
            (re.sub(r"\(\d+\)", "", x), e["order"])
            for x, e in groups[k + 2, k].items()
        ]
        assert got == stable[k], k
