"""The tables in the conditional theorems on the stems 109 and 110 (lean/AtlasOfSpheres/Theory/Conditional/): at 3 the
atlas's table of the Adams-Novikov E_2 term, with the image of J on line 1; at 2 the rows of Lin, Wang and Xu."""

import csv
import gzip
import io
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

import pytest
import yaml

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


COMPLETE = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/CompleteStems.lean"


def two_part(plain: str) -> Counter[int]:
    """The exponents of the cyclic 2-groups in a value such as (Z/2)^3 + Z/24."""
    out: Counter[int] = Counter()
    for order, power in re.findall(r"\(?Z/(\d+)\)?(?:\^(\d+))?", plain):
        n = int(order)
        exponent = (n & -n).bit_length() - 1
        if exponent:
            out[exponent] += int(power or 1)
    return out


def atlas_two_parts() -> dict[int, list[Counter[int]]]:
    """The 2-parts of the integral stable stems 1 to 90 that the atlas has as whole groups."""
    atlas = yaml.load(
        (ROOT / "data/atlas.yaml").read_text(), Loader=yaml.CSafeLoader
    )
    out: dict[int, list[Counter[int]]] = {}
    for item in atlas["tables"] + atlas["entries"]:
        if (
            item.get("atlas") != "classical_stable"
            or "three_primary" in item["id"]
        ):
            continue
        for cell in item.get("cells") or [item]:
            n = (cell.get("source") or {}).get("k")
            plain = (cell.get("value") or {}).get("plain")
            if (
                isinstance(n, int)
                and 0 < n <= 90
                and plain
                and "?" not in plain
            ):
                out.setdefault(n, []).append(two_part(plain))
    return out


def test_the_reader_gives_the_known_groups() -> None:
    """The conclusions of the conditional theorems are the groups of the atlas, whose sources are others."""
    text = COMPLETE.read_text(encoding="utf-8")
    known = atlas_two_parts()
    groups = re.findall(
        r"Nonempty \(TwoPrimaryStem (\d+) ≃\+ \(Fin (\d+) → ZMod 2\)(?: × ZMod (\d+))?\)",
        text,
    )
    assert len(groups) == 65
    for n, r, top in groups:
        found = Counter({1: int(r)}) + Counter(
            {int(top).bit_length() - 1: 1} if top else {}
        )
        assert found in known[int(n)], n
    orders = re.findall(r"Nat.card \(TwoPrimaryStem (\d+)\) = 2 \^ (\d+)", text)
    assert [n for n, _ in orders] == ["45", "47", "51", "74", "81"]
    for n, order in orders:
        assert int(order) in [
            sum(e * m for e, m in g.items()) for g in known[int(n)]
        ], n


def test_the_rows_of_the_complete_stems_count_the_classical_ext() -> None:
    with gzip.open(ROOT / "data/ext/motivic-c-large.csv.gz", "rt") as f:
        table: dict[int, Counter[int]] = defaultdict(Counter)
        for r in csv.DictReader(f):
            if not r["tau_torsion"]:
                table[int(r["stem"])][int(r["filtration"])] += 1
    found = re.findall(
        r"stem := (\d+)\n  rows := (.*?)\n  image", COMPLETE.read_text(), re.S
    )
    assert len(found) == 70
    for n, rows in found:
        assert (
            Counter(int(s) for s in re.findall(r"\((\d+), \.", rows))
            == table[int(n)]
        ), n


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_complete_stems_are_generated() -> None:
    script = ROOT / "scripts/conditional_stems.py"
    subprocess.run([sys.executable, script, os.environ["LWX_DIR"]], check=True)


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_rows_of_jump_0_are_the_map_on_ext() -> None:
    script = ROOT / "scripts/conditional_map.py"
    subprocess.run([sys.executable, script, os.environ["LWX_DIR"]], check=True)


def test_the_cards_of_the_hypotheses_are_up_to_date() -> None:
    subprocess.run(
        [sys.executable, ROOT / "scripts/conditional_cards.py"], check=True
    )


def test_every_hypothesis_of_the_theorems_has_a_card() -> None:
    """The fields of the structures that are hypotheses, and the two statements on extensions."""
    folder = ROOT / "lean/AtlasOfSpheres/Theory/Conditional"
    text = (ROOT / "research/conditional-inputs.yaml").read_text(
        encoding="utf-8"
    )
    cards = {r["lean"].split("#")[1] for r in yaml.safe_load(text)["inputs"]}
    for file, structure in [
        ("ThreePrimary.lean", "PageInputs"),
        ("Stem110.lean", "OnlyTwoAndThree"),
    ]:
        body = (folder / file).read_text(encoding="utf-8")
        body = body[body.index(f"structure {structure} ") :].split("\n\n")[0]
        fields = set(re.findall(r"^  (\w+) :", body, re.M))
        assert fields and {f"{structure}.{f}" for f in fields} <= cards
    assert {
        "Lift110",
        "Lifts109",
        "Doubles",
        "TmfDetection",
        "HasRows",
    } <= cards
    assert {
        "ConvergesTo",
        "Tower",
        "CofibreRows.exact",
        "Reading.not_hit",
    } <= cards
    assert {"CofibreMap", "MapRows", "MapRows.jump"} <= cards
