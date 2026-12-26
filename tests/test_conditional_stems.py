"""The tables in the conditional theorems on the stems 109 and 110 (lean/AtlasOfSpheres/Theory/Conditional/): at 3 the
atlas's table of the Adams-Novikov E_2 term, with the image of J on line 1; at 2 the rows of Lin, Wang and Xu."""

import csv
import gzip
import io
import json
import os
import re
from collections import Counter
from pathlib import Path

import pytest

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


TWO = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary110.lean"


def rows110() -> list[tuple[int, str]]:
    """The rows of the stem 110 in the Lean file: filtration and fate."""
    text = TWO.read_text(encoding="utf-8")
    block = text[text.index("def rows110") : text.index("lemma alive_two")]
    return [
        (int(s), fate)
        for s, fate in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    ]


def test_the_rows_of_the_stem_110_count_the_classical_ext() -> None:
    """One row for each class of the atlas's own table of Ext at tau = 1."""
    with gzip.open(ROOT / "data/ext/motivic-c-large.csv.gz", "rt") as f:
        table = Counter(
            int(r["filtration"])
            for r in csv.DictReader(f)
            if r["stem"] == "110" and not r["tau_torsion"]
        )
    assert Counter(s for s, _ in rows110()) == table


def test_twelve_rows_of_the_stem_110_are_permanent() -> None:
    ranges = json.loads((ROOT / "data/ext/stem-ranges-lwx-2.json").read_text())
    n = sum(fate == "permanent" for _, fate in rows110())
    assert [110, n, n] in ranges["rows"]


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_rows_of_the_stem_110_are_those_of_the_data_set() -> None:
    """Row by row against Zenodo 14875701, S0_AdamsE2_ss.csv in LWX_DIR."""
    path = Path(os.environ["LWX_DIR"]) / "S0_AdamsE2_ss.csv"
    raw = path.read_bytes()
    text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")

    def fate(level: int) -> str:
        if level == 9000:
            return "permanent"
        if level < 5000:
            return f"hit {level}"
        return f"supports {10000 - level}"

    published = [
        (int(r["s"]), fate(int(r["level"])))
        for r in csv.DictReader(io.StringIO(text))
        if r["stem"] == "110"
    ]
    assert rows110() == published
