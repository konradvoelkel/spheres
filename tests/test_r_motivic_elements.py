"""The generators over R in the Milnor-Witt stems 0 to 3: the groups they span, against the values of the atlas."""

from collections import Counter
from pathlib import Path
from typing import Any

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[1]
Element = dict[str, int]


@pytest.fixture(scope="module")
def atlas() -> dict[str, list[dict[str, Any]]]:
    loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
    data: dict[str, list[dict[str, Any]]] = yaml.load(
        (ROOT / "data/atlas.yaml").read_text(encoding="utf-8"), loader
    )
    return data


def test_the_orders_give_the_groups(
    atlas: dict[str, list[dict[str, Any]]],
) -> None:
    """Every group of the source's table and of the table of negative stems, cell by cell, is the sum over the rows."""
    rows = next(
        t
        for t in atlas["element_tables"]
        if t["id"] == "r_motivic_elements_mw_0_to_3"
    )["elements"]
    spans: dict[tuple[int, int], Counter[str]] = {}
    for e in rows:
        s, w = e["source"]["s"], e["source"]["w"]
        assert 0 <= s - w <= 3 and w >= -5 and s <= 10
        order = "Z_2" if e["order"] == "infinite" else f"Z/{e['order']}"
        spans.setdefault((s, w), Counter())[order] += 1
    compared = 0
    for t in atlas["tables"]:
        if not t["id"].startswith("dugger_isaksen_r_motivic_"):
            continue
        for c in t["cells"]:
            want: Counter[str] = Counter()
            for part in c["value"]["plain"].split(" + "):
                group, _, times = part.strip("(").partition(")^")
                want[group] += int(times or 1)
            assert spans[c["source"]["s"], c["source"]["w"]] == want, c[
                "source"
            ]
            compared += 1
    assert compared == 27
