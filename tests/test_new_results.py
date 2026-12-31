"""The page /new-results/ (SPEC §9.18): web/content/new-results.json places every conclusion of the atlas exactly once."""

from __future__ import annotations

import json
from collections import Counter
from typing import Any

import yaml
from conftest import ROOT, real_plain

KINDS = {"own", "order", "worked", "elsewhere"}
GROUPS: list[dict[str, Any]] = json.loads(
    (ROOT / "web/content/new-results.json").read_text(encoding="utf-8")
)["groups"]
PAGE = (ROOT / "web/content/new-results.md").read_text(encoding="utf-8")


def ours() -> dict[str, str]:
    """id -> atlas of every entry, family and table with ``conclusion: atlas``."""
    data = real_plain()
    return {
        x["id"]: x["atlas"]
        for part in ("entries", "families", "tables")
        for x in data[part]
        if x.get("conclusion") == "atlas"
    }


def test_every_conclusion_has_one_place() -> None:
    items = ours()
    named = Counter(i for g in GROUPS for i in g.get("items", []))
    assert [i for i, n in named.items() if n > 1] == []
    assert sorted(set(named) - set(items)) == []
    defaults = Counter(a for g in GROUPS for a in g.get("atlases", []))
    assert [a for a, n in defaults.items() if n > 1] == []
    homeless = sorted(
        i for i, a in items.items() if i not in named and a not in defaults
    )
    assert homeless == [], "give these a group in web/content/new-results.json"


def test_the_groups_are_on_the_page() -> None:
    assert {g["kind"] for g in GROUPS} <= KINDS
    for g in GROUPS:
        if g["kind"] in ("own", "order"):
            assert f"{{{{list_{g['key']}}}}}" in PAGE, g["key"]
    assert "list_elsewhere" not in PAGE


def test_the_baer_groups_that_are_worked_out() -> None:
    """Class 2 here: S^2 and S^3, which Table 4.2 of 1967 does not have, and pi_38, pi_39 of S^4, which are sums
    of a group of S^3 and a published one of S^7."""
    group = next(g for g in GROUPS if g["key"] == "baer")
    atlas = yaml.load(
        (ROOT / "data" / "atlas.yaml").read_text(), Loader=yaml.CSafeLoader
    )
    tables = {t["id"]: t for t in atlas["tables"]}
    cells = {
        (c["target"]["n"], c["source"]["i"])
        for i in group["items"]
        if i in tables
        for c in tables[i]["cells"]
        if c["target"]["n"] in (2, 3)
        or (c["target"]["n"], c["source"]["i"]) in ((4, 38), (4, 39))
    }
    assert len(cells) == group["worked"]


def test_the_near_stable_groups_by_the_memoir() -> None:
    """The counts of this group are those of the comparison with Mahowald's tables, cell by cell."""
    import sys

    sys.path.insert(0, str(ROOT / "scripts" / "tables"))
    import mahowald_metastable_comparison as memoir

    atlas = yaml.load(
        (ROOT / "data" / "atlas.yaml").read_text(), Loader=yaml.CSafeLoader
    )
    group = next(g for g in GROUPS if g["key"] == "near")
    found = memoir.classify(atlas)
    printed = memoir.PRINTED_IN_TABLE_4_2
    assert len(found) == 467
    assert all(found[n, s] == "outside" for n, s in printed)
    assert len(memoir.worked_out(atlas)) == group["worked"]
    assert len(printed) == sum(group["printed"].values())
    assert found[62, 79] == "outside"  # so it is counted as new
