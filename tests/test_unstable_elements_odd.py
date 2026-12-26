"""Generators of the unstable groups at the odd primes 3 to 19 (`unstable_elements_*_primary_*`), against the atlas's values,
Toda's splitting on even spheres and the stable stems (SPEC §13.53)."""

from __future__ import annotations

import re
from collections import defaultdict
from pathlib import Path
from typing import Any

import pytest
from atlas.checks_elements import combination
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
LAST = {3: 45, 5: 42, 7: 42, 11: 42, 13: 42, 17: 42, 19: 42}
Groups = dict[tuple[int, int, int], dict[str, dict[str, Any]]]
# the stems of the stable classes in Toda's names P(Q^m(x)) and P(\\bar Q^m(x))
STEMS = {
    "\\alpha_1": 3,
    "\\beta_1": 10,
    "\\alpha_1\\beta_1": 13,
    "\\beta_1^2": 20,
    "\\beta_2": 26,
    "\\alpha_1\\beta_1^2": 23,
    "\\alpha_1\\beta_2": 29,
    "\\beta_1^3": 30,
    "\\beta_1\\beta_2": 36,
    "\\varepsilon'": 37,
}


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def groups(data: dict[str, Any]) -> Groups:
    out: Groups = defaultdict(dict)
    for t in data["element_tables"]:
        if t["atlas"] != "classical_unstable" or not t.get("localization"):
            continue
        for e in t["elements"]:
            n = e["target"]["n"]
            g = out[t["localization"]["at"], n, e["source"]["i"] - n]
            assert e["name"] not in g, e
            g[e["name"]] = e
    assert {p for p, _, _ in out} == set(LAST)
    return out


def orders(g: dict[str, dict[str, Any]]) -> list[int]:
    return sorted(
        0 if e["order"] == "infinite" else e["order"] for e in g.values()
    )


def at(p: int, plain: str) -> list[int]:
    """The p-primary part of a value; 0 stands for the integers."""
    out: list[int] = []
    for part in plain.replace("⊕", "+").split("+"):
        if part.strip() == "0":
            continue
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", part.strip())
        assert m, plain
        o, q = int(m[1] or 0), 1
        while o and o % (q * p) == 0:
            q *= p
        if o == 0 or q > 1:
            out += [q if o else 0] * int(m[2] or 1)
    return sorted(out)


@pytest.mark.parametrize(
    ("p", "cells"),
    [(3, 600), (5, 300), (7, 300), (11, 300), (13, 300), (17, 300), (19, 300)],
)
def test_orders_are_the_values(
    data: dict[str, Any], groups: Groups, p: int, cells: int
) -> None:
    """Every concrete value of the atlas, integral or completed at p; an infinite summand alone is not listed from 5 on."""
    seen = set()
    for t in data["tables"]:
        loc = t.get("localization")
        if t["atlas"] != "classical_unstable" or (
            loc != {"kind": "completion", "at": p}
            if loc
            else (t.get("base") or {}).get("id") != "integral"
        ):
            continue
        for c in t.get("cells") or []:
            if (
                not c.get("value")
                or "n" not in c["target"]
                or "i" not in c["source"]
            ):
                continue
            n = c["target"]["n"]
            k = c["source"]["i"] - n
            if not (1 <= k <= LAST[p] and 2 <= n <= k + 2):
                continue
            want = at(p, c["value"]["plain"])
            got = orders(groups.get((p, n, k), {}))
            if p > 3 and want == [0]:
                want = []
            assert got == want, (p, n, k)
            seen.add((n, k))
    assert len(seen) >= cells, len(seen)


def test_suspensions(groups: Groups) -> None:
    """On an even sphere the suspensions from the odd sphere below split off, and the Whitehead products die; a multiple
    respects the orders; the double suspension is onto the stable group from the first sphere on where the orders allow it."""
    for p in LAST:
        names = {
            x: e for q, g in groups.items() if q[0] == p for x, e in g.items()
        }
        for (q, n, k), g in groups.items():
            if q != p:
                continue
            for x, e in g.items():
                if "suspends_to" not in e:
                    assert n == k + 2, x
                    continue
                for c, up in combination(e["suspends_to"], names):
                    assert up in groups[p, n + 1, k], x
                    assert e["order"] * c % names[up]["order"] == 0, x
                    if n % 2:
                        assert (c, names[up]["order"]) == (1, e["order"]), x
                if n % 2:
                    assert e["suspends_to"] != "0", x  # E is injective there
                if "[" in x:
                    assert e["suspends_to"] == "0", x


def test_even_spheres(groups: Groups) -> None:
    """pi_i(S^2m) is pi_{i-1}(S^{2m-1}) plus pi_i(S^{4m-1}), the second by the Whitehead product."""
    for p, last in LAST.items():
        for k in range(1, last + 1):
            for m in range(1, k // 2 + 2):
                here = groups.get((p, 2 * m, k), {})
                below = groups.get((p, 2 * m - 1, k), {}) if m > 1 else {}
                k1 = k - 2 * m + 1
                n1 = min(4 * m - 1, k1 + 2 if k1 % 2 else k1 + 1)
                other = orders(groups.get((p, n1, k1), {})) if k1 > 0 else []
                if k1 == 0 and here:
                    other = [0]
                assert orders(here) == sorted(orders(below) + other), (p, m, k)


def test_names_with_p_have_their_degree(groups: Groups) -> None:
    """P is defined on Q_2^{2m-1}, where Q^m(x) has degree 6m-3+|x| and its partner one more, and E^2 P = 0."""
    seen = 0
    for (_, n, k), g in groups.items():
        for x, e in g.items():
            if m := re.fullmatch(r"P\((\\bar )?Q\^\{(\d+)\}\((.+)\)\)", x):
                bar, i, xi = m[1], int(m[2]), m[3]
                assert n == 2 * i - 1, x
                assert n + k == 6 * i - (2 if bar else 3) + STEMS[xi], x
                assert (
                    groups[3, n + 1, k][e["suspends_to"]]["suspends_to"] == "0"
                )
                seen += 1
    assert seen >= 30


def test_stable_groups(data: dict[str, Any], groups: Groups) -> None:
    """What is left on the first stable sphere, against the stable stems, at the primes that have tables of unstable elements."""
    stable = defaultdict(list)
    for t in data["element_tables"]:
        if t["atlas"] == "classical_stable":
            for e in t["elements"]:
                if (
                    e.get("basis")
                    and e["order"] != "infinite"
                    and (p := next((q for q in LAST if e["order"] % q == 0), 0))
                ):
                    stable[p, e["source"]["k"]].append((e["name"], e["order"]))
    top = max(k for _, k in stable)
    for p in LAST:
        for k in range(1, min(LAST[p], top) + 1):
            got = [
                (re.sub(r"\(\d+\)", "", x), e["order"])
                for x, e in groups.get((p, k + 2, k), {}).items()
                if "[" not in x
            ]
            assert sorted(got) == sorted(stable[p, k]), (p, k)
