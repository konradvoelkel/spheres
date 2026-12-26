"""The names of the classes of the large Ext table (scripts/tables/ext_names.py, SPEC §13.38). That they respect the published products is
tested in web/test/ext.test.mjs."""

from __future__ import annotations

import csv
import gzip
import json
from pathlib import Path

from ext_names import add_names, inverse, times_h1

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"


def test_every_name_belongs_to_one_class() -> None:
    names = json.loads((EXT / "names-c-2.json").read_text(encoding="utf-8"))
    with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as fh:
        classes = {
            (int(r["stem"]), int(r["filtration"]), int(r["index"]))
            for r in csv.DictReader(fh)
        }
    places = [tuple(r[:3]) for r in names["rows"]]
    assert len(places) == len(set(places)) > 2000
    assert set(places) <= classes
    assert max(p[0] for p in places) <= names["last_stem"]
    assert len({r[3] for r in names["rows"]}) == len(names["rows"])


def test_names_with_one_class_in_the_degree_agree_with_the_table_to_60() -> (
    None
):
    """Every published class alone in its degree has its name in the file, or is a multiple the page writes as a product."""
    names = json.loads((EXT / "names-c-2.json").read_text(encoding="utf-8"))
    ours = {(s, f, n) for s, f, _, n in names["rows"]}
    iwx = json.loads(
        (EXT / "iwx-motivic-c-e2-2.json").read_text(encoding="utf-8")
    )
    at = {c: i for i, c in enumerate(iwx["columns"])}
    rows = [r for r in iwx["rows"] if r[at["stem"]] > 0]
    degree = [(r[at["stem"]], r[at["f"]]) for r in rows]
    alone = [
        r for r, d in zip(rows, degree, strict=True) if degree.count(d) == 1
    ]
    missing = [
        r[at["name"]]
        for r in alone
        if (r[at["stem"]], r[at["f"]], r[at["name"]]) not in ours
    ]
    assert len(alone) > 250
    assert missing == []


def test_sums_and_multiples_of_names() -> None:
    assert add_names(["A'", "A+A'"]) == "A"
    assert add_names(["C0", "D e1"]) == "C0 + D e1"
    assert times_h1("P h1 d0", 2) == "P h1^3 d0"
    assert times_h1("c0", 1) == "c0 h1"
    assert times_h1("a + b", 2) == "h1^2 (a + b)"


def test_inverse_over_f2() -> None:
    assert inverse([0b01, 0b11], 2) == [0b01, 0b11]
    assert inverse([0b11, 0b11], 2) is None
