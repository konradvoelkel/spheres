"""The stable stems to 29 from the atlas's own tables (`data/ext/low-stems-2.json`, scripts/tables/low_stems.py) against what
the sources say: the groups, the orders of the named generators, and Toda's products (SPEC §13.52)."""

from __future__ import annotations

import json
import re
from collections import defaultdict
from math import prod
from pathlib import Path
from typing import Any

import low_stems
import pytest
from atlas.loader import load_plain

# The one extension by 2 that the classes hide: 4 nu kappa-bar = eta^3 kappa-bar, so the class (its order on E_infinity) and the order
HIDDEN = {(23, "h2 g"): (4, 8)}
# and the generator of the page that is a multiple by it
ABSORBED = (23, "P h1 d0")
ROOT = Path(__file__).resolve().parent.parent
EXT = ROOT / "data" / "ext"


@pytest.fixture(scope="module")
def low() -> dict[str, Any]:
    return low_stems.build()


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def elements(data: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        e
        for t in data["element_tables"]
        if t.get("ext") == "low-stems-2"
        for e in t["elements"]
    ]


def rows(low: dict[str, Any]) -> list[dict[str, Any]]:
    return [dict(zip(low["columns"], r, strict=True)) for r in low["rows"]]


def stem_orders(data: dict[str, Any]) -> dict[int, list[int]]:
    """The finite cyclic summands of the stems 1 to 29, from the tables transcribed from Toda and Isaksen-Wang-Xu."""
    out = {}
    for t in data["tables"]:
        if t["id"] in (
            "toda_stable_stems",
            "iwx_stable_stems_20_21",
            "iwx_stable_stems_20_90",
        ):
            for c in t["cells"]:
                if 0 < (k := c["source"]["k"]) <= 29 and k != 21:
                    plain = c["value"]["plain"]
                    out[k] = [
                        int(n)
                        for n, e in re.findall(r"Z/(\d+)\)?(?:\^(\d+))?", plain)
                        for _ in range(int(e or 1))
                    ]
    # printed with its v1-torsion only; the image of J is zero there
    out[21] = [2, 2]
    assert sorted(out) == list(range(1, 30))
    return out


def part(n: int, p: int) -> int:
    q = 1
    while n % (q * p) == 0:
        q *= p
    return q


def test_the_file_is_what_the_program_writes(low: dict[str, Any]) -> None:
    text = (EXT / "low-stems-2.json").read_text(encoding="utf-8")
    assert text == low_stems.text(low)


def test_our_towers_are_the_two_primary_groups(
    low: dict[str, Any], data: dict[str, Any]
) -> None:
    towers = defaultdict(list)
    for r in rows(low):
        key = (r["stem"], r["name"])
        if r["generator"] and key != ABSORBED:
            seen, order = HIDDEN.get(key, (r["order"], r["order"]))
            assert r["order"] == seen
            towers[r["stem"]].append(order)
    for k, orders in stem_orders(data).items():
        want = sorted(q for n in orders if (q := part(n, 2)) > 1)
        assert sorted(towers[k]) == want, k


def test_the_odd_part_is_the_image_of_j_and_our_novikov_tables(
    data: dict[str, Any],
) -> None:
    """At p the line s = 1 is cyclic of order p^(1 + v_p(t)) in stem 2(p-1)t - 1; the rest is in adams-novikov-p.json."""
    for k, orders in stem_orders(data).items():
        for p in (3, 5, 7, 11, 13, 17, 19):
            q = 2 * (p - 1)
            j = p * part((k + 1) // q, p) if (k + 1) % q == 0 else 1
            t = json.loads((EXT / f"adams-novikov-{p}.json").read_text())
            rest = sum(left for stem, _, left in t["stems"] if stem == k)
            assert part(prod(orders), p) == j * p**rest, (k, p)


def test_names_sit_on_our_classes(
    low: dict[str, Any], elements: list[dict[str, Any]]
) -> None:
    ours = {(r["stem"], r["name"]): r for r in rows(low)}
    named = set()
    for e in elements:
        if d := e.get("detected_by"):
            r = ours[(e["source"]["k"], d["class"])]
            assert e["filtration"] == r["filtration"], e["name"]
            _, order = HIDDEN.get((r["stem"], r["name"]), (0, r["order"]))
            assert e["order"] == order, e["name"]
            if e.get("basis"):
                assert r["generator"]
                named.add((r["stem"], r["name"]))
        elif e["order"] != "infinite":
            assert e["order"] % 2, e["name"]
    assert named == {k for k, r in ours.items() if r["generator"]} - {ABSORBED}


def test_todas_products_agree_with_ours(
    low: dict[str, Any], data: dict[str, Any]
) -> None:
    """Where one factor is a product of eta and nu, our table multiplies the classes: a nonzero product there is the
    stated one, and a product stated to be zero is zero there."""
    ours = {(r["stem"], r["name"]): r for r in rows(low)}
    at = {}
    for t in data["element_tables"]:
        if t["atlas"] != "classical_stable":
            continue
        for e in t["elements"]:
            for n in (e["name"], *(e.get("aliases") or [])):
                c = (e.get("detected_by") or {}).get("class")
                at[n] = (e["source"]["k"], c)
    steps = {
        r"\eta": ["h1"],
        r"\eta^2": ["h1", "h1"],
        r"\nu": ["h2"],
        r"\nu^2": ["h2", "h2"],
    }
    seen = 0
    for r in data["relations"]:
        if r["atlas"] != "classical_stable":
            continue
        if r["kind"] != "product" or r["of"][0] not in steps:
            continue
        stem, cls = at[r["of"][1]]
        for h in steps[r["of"][0]]:
            cls = cls and ours[(stem, cls)][h]
            stem += {"h1": 1, "h2": 3}[h]
        if cls:
            seen += 1
            assert r["equals"] != "0", r["id"]
            assert at[r["equals"]] == (stem, cls), r["id"]
    assert seen == 8
