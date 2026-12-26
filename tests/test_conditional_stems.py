"""The table of orders in the conditional theorems on the stems 109 and 110 (lean/AtlasOfSpheres/Theory/Conditional/) is
the atlas's table of the Adams-Novikov E_2 term at 3, with the image of J on line 1."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/ThreePrimary.lean"
STEMS = range(107, 112)


def image_of_j(stem: int) -> int:
    """The order of the 3-primary image of J: 3 times the 3-part of k in the stem 4k - 1, else 1."""
    if stem % 4 != 3:
        return 1
    k, order = (stem + 1) // 4, 3
    while k % 3 == 0:
        k, order = k // 3, 3 * order
    return order


def test_the_lean_table_is_the_table_of_the_atlas() -> None:
    text = LEAN.read_text(encoding="utf-8")
    block = text[text.index("def tableE2") : text.index("def orderE2")]
    lean = {
        (int(n), int(s)): int(order)
        for n, s, order in re.findall(r"\(\((\d+), (\d+)\), (\d+)\)", block)
    }
    data = json.loads((ROOT / "data/ext/adams-novikov-3.json").read_text())
    q = data["q"]
    assert data["complete_to_stem"] >= max(STEMS)
    table = {
        (q * t - s, s): 3 ** sum(exponents)
        for s, t, exponents in data["groups"]
        if q * t - s in STEMS
    }
    table |= {(n, 1): image_of_j(n) for n in STEMS if image_of_j(n) > 1}
    assert lean == table
    assert len(lean) == 16
