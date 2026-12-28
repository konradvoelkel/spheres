"""The tables in the conditional theorems on stable stems (lean/AtlasOfSpheres/Theory/Conditional/): at 3 the
atlas's table of the Adams-Novikov E_2 term, with the image of J on line 1; at 2 the rows of Lin, Wang and Xu."""

import csv
import functools
import gzip
import importlib
import io
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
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


NINE = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary109.lean"


def rows109() -> list[tuple[int, str]]:
    text = NINE.read_text(encoding="utf-8")
    block = text[text.index("def rows109") : text.index("structure OverC")]
    return [
        (int(s), fate)
        for s, fate in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    ]


@functools.cache
def motivic_table() -> dict[tuple[int, int], list[tuple[int, int]]]:
    out: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
    with gzip.open(ROOT / "data/ext/motivic-c-large.csv.gz", "rt") as f:
        for r in csv.DictReader(f):
            if r["stem"] in ("105", "108", "109"):
                out[int(r["stem"]), int(r["filtration"])].append(
                    (int(r["weight"]), int(r["tau_torsion"] or 0))
                )
    return out


def motivic(stem: int, filtration: int) -> list[tuple[int, int]]:
    """The classes over C at one position: weight, and the power of tau that kills it (0: none)."""
    return motivic_table().get((stem, filtration), [])


def test_the_rows_of_the_stem_109_count_the_classical_ext() -> None:
    table = Counter(
        {
            s: n
            for s in range(60)
            if (n := sum(not torsion for _, torsion in motivic(109, s)))
        }
    )
    assert Counter(s for s, _ in rows109()) == table


def test_the_facts_over_c_for_the_stem_109() -> None:
    """The fields of OverC on page 2 in weight 57, but for the differential: tau lowers the weight by 1, and a class of weight w is there in weight 57 as its
    multiple by tau^(w - 57)."""

    def order(stem: int, filtration: int, weight: int) -> int:
        return sum(
            w >= weight and (not t or w - weight < t)
            for w, t in motivic(stem, filtration)
        )

    assert order(109, 5, 57) == 1  # card_M
    assert order(108, 8, 57) == 0  # card_M_108_8
    for place in [(109, 5), (108, 7), (108, 9), (108, 10)]:  # rho_injective
        assert all(not t for _, t in motivic(*place))
    assert order(109, 5, 58) == 0  # q_injective: no multiple of tau
    # card_T: the cokernel of tau here, and its kernel on (108, 6) in weight 58
    assert all(w - t != 57 for w, t in motivic(108, 6) if t)


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_rows_of_the_stem_109_are_those_of_the_data_set() -> None:
    """The one open line is that of filtration 5, with d_2 = d_3 = d_4 = 0, and nothing open comes from the stem 110."""
    raw = (Path(os.environ["LWX_DIR"]) / "S0_AdamsE2_ss.csv").read_bytes()
    text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
    lines = list(csv.DictReader(io.StringIO(text)))
    published, open_lines = [], []
    for r in lines:
        level = int(r["level"])
        if r["stem"] == "109":
            fate = (
                "permanent"
                if level == 9000
                else f"hit {level}"
                if level < 5000
                else f"supports {10000 - level}"
            )
            published.append((int(r["s"]), fate))
        if (
            r["stem"] in ("109", "110")
            and r["diff"] == "[NULL]"
            and level > 5000
            and level != 9000
        ):
            open_lines.append((r["stem"], r["s"], level))
    assert rows109() == published
    assert open_lines == [("109", "5", 9995)]
    at_9 = [r for r in lines if (r["stem"], r["s"]) == ("108", "9")]
    assert [r["level"] for r in at_9] == ["9998"]  # diff_108
    assert at_9[0]["diff"] != "[NULL]"


COMPLETE = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/CompleteStems.lean"


EIGHT = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary108.lean"


def rows108() -> list[tuple[int, str]]:
    """The lines of rest108 and the open one in filtration 7."""
    text = EIGHT.read_text(encoding="utf-8")
    block = text[text.index("def rest108") : text.index("def rows108")]
    rows = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    return sorted([(int(s), fate) for s, fate in rows] + [(7, "open")])


def test_the_rows_of_the_stem_108_count_the_classical_ext() -> None:
    table = Counter(
        {
            s: n
            for s in range(60)
            if (n := sum(not torsion for _, torsion in motivic(108, s)))
        }
    )
    assert Counter(s for s, _ in rows108()) == table


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_rows_of_the_stem_108_are_those_of_the_data_set() -> None:
    """All but two: the d_5 onto one of the two classes of filtration 10, which the data set does not have, and the open line of filtration 7. Then the facts
    for the lemma."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    sphere = lines("S0_AdamsE2_ss.csv")
    published = []
    for r in sphere:
        if r["stem"] != "108":
            continue
        level = int(r["level"])
        if level < 5000:
            fate = f"hit {level}"
        elif r["diff"] != "[NULL]":
            fate = f"supports {10000 - level}"
        else:
            fate = "permanent" if level == 9000 else "open"
        published.append((int(r["s"]), fate))
        if fate == "open":
            assert level == 9996  # d_2 and d_3 are zero
    changed = [(s, "permanent" if s == 10 else f) for s, f in rows108()]
    assert Counter(changed) == Counter(published)
    # d_2 of the class 0 of (108,6), and the class of S/2 in (108,8)
    at = [r for r in sphere if (r["stem"], r["s"]) == ("108", "6")]
    assert ("0", "0", "9998") in [
        (r["base"], r["diff"], r["level"]) for r in at
    ]
    moore = [
        (r["diff"], r["level"])
        for r in lines("C2_AdamsE2_ss.csv")
        if (r["stem"], r["s"]) == ("108", "8")
    ]
    assert moore == [("0", "9995")]


FIVE = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary105.lean"


def rows105() -> list[tuple[int, str]]:
    text = FIVE.read_text(encoding="utf-8")
    block = text[text.index("def rows105") : text.index("structure Stem98")]
    return [
        (int(s), fate)
        for s, fate in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    ]


def test_the_rows_of_the_stem_105_count_the_classical_ext() -> None:
    table = Counter(
        {
            s: n
            for s in range(60)
            if (n := sum(not torsion for _, torsion in motivic(105, s)))
        }
    )
    assert Counter(s for s, _ in rows105()) == table


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_105_are_in_the_data_set() -> None:
    """The rows of the stem, then the facts of TwoPrimary105.lean marked as table, by field."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def fate(r: dict[str, str]) -> str:
        level = int(r["level"])
        if level < 5000:
            return f"hit {level}"
        if r["diff"] != "[NULL]":
            return f"supports {10000 - level}"
        return "permanent" if level == 9000 else f"open {10000 - level}"

    def table(name: str) -> dict[int, list[tuple[int, str, str]]]:
        out: dict[int, list[tuple[int, str, str]]] = defaultdict(list)
        for r in lines(f"{name}_AdamsE2_ss.csv"):
            out[int(r["stem"])].append((int(r["s"]), r["base"], fate(r)))
        return out

    sphere, moore, sigma = table("S0"), table("C2"), table("Csigma")
    assert Counter(rows105()) == Counter((s, f) for s, _, f in sphere[105])
    # card_in: one open line comes from the stem 106; card_106_low, card_106_6
    assert [x for x in sphere[106] if "open" in x[2]] == [(6, "0", "open 12")]
    assert [x for x in sphere[106] if x[0] < 7] == [(6, "0", "open 12")]
    # gap, card_eleven
    left = [s for s, _, f in sphere[98] if f == "permanent"]
    assert not [x for x in sphere[98] if "open" in x[2]]
    assert not [x for x in sphere[99] if "open" in x[2] and x[0] > 8]
    assert left == [6, 8, 11, 14, 14, 15, 50]
    # g_not_hit: the stem 107 of C sigma begins in filtration 5
    assert min(s for s, _, _ in sigma[107]) == 5
    # card_M_low, card_M_6, card_M_8, card_M_9
    low = [x for x in moore[106] if x[0] < 10]
    assert [x[0] for x in low] == [6, 8, 8, 9]
    assert [x[2] for x in low] == ["open 13", "hit 2", "supports 2", "open 7"]
    # not_hit: the class is left, and only (106, 6) and (106, 9) are open
    assert (21, "2", "permanent") in moore[105]
    assert [x[0] for x in moore[106] if "open" in x[2]] == [6, 9]

    def rows(name: str, stem: int, s: int, base: str) -> list[tuple[str, int]]:
        return [
            (r["diff"], int(r["level"]))
            for r in lines(f"cofseq_S0__{name}__S0.csv")
            if (r["stem"], r["s"], r["base"]) == (str(stem), str(s), base)
        ]

    # j_eight, nu_eleven, detects_c, fifty; the rows of S -> S/2 for not_hit
    assert ("0,2", 9999) in rows("Cnu", 98, 8, "1")
    assert ("0", 9997) in rows("Cnu", 98, 11, "0")
    assert ("0,1", 9998) in rows("Csigma", 98, 8, "1")
    assert ("0", 9998) in rows("Csigma", 98, 50, "0")
    assert ("2", 10000) in rows("C2", 105, 21, "0")


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_106_are_in_the_data_set() -> None:
    """The fields of Stem106Two marked as table (TwoPrimary106.lean)."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def stem(name: str, n: int) -> list[tuple[int, str, int, str]]:
        return [
            (int(r["s"]), r["base"], int(r["level"]), r["diff"])
            for r in lines(f"{name}_AdamsE2_ss.csv")
            if r["stem"] == str(n)
        ]

    sphere, above = stem("S0", 106), stem("S0", 107)
    moore, moore_above = stem("C2", 107), stem("C2", 108)
    # card_low, card_6, card_8, gone, ten: what is left, or may be left
    left = [(s, b) for s, b, level, to in sphere if to == "[NULL]"]
    assert left == [
        (6, "0"),
        (8, "0"),
        (10, "0"),
        (12, "1"),
        (15, "1"),
        (54, "0"),
    ]
    assert min(s for s, *_ in sphere) == 6
    assert [b for s, b, *_ in sphere if s in (6, 8)] == ["0", "0"]
    # not_hit_6, and no open line of the stem 107 reaches the filtrations 8, 10 and 54
    assert min(s for s, *_ in above) == 5
    open_above = [
        (s, s + 10000 - level)
        for s, _, level, to in above
        if to == "[NULL]" and level != 9000
    ]
    assert open_above == [(6, 12), (7, 12), (9, 15)]
    # card_M_low, card_M_5, card_M_6, h_mem, h_not_mem
    assert [x for x in moore if x[0] < 7] == [
        (5, "0", 9000, "[NULL]"),
        (6, "0", 9998, "1"),
    ]
    assert min(s for s, *_ in moore_above) > 3
    # q_h_mem, lines: the lines of S/2 -> S^1
    top = {
        (int(r["s"]), r["base"]): (r["diff"], int(r["level"]))
        for r in lines("cofseq_S0__C2__S0.csv")
        if r["iC"] == "1" and r["stem"] == "107"
    }
    assert top[5, "0"] == ("0", 9997)
    for s, base, target in [
        (10, "0", "0"),
        (12, "0", "1"),
        (15, "1", "1"),
        (54, "0", "0"),
    ]:
        assert top[s, base] == (target, 10000)
        assert (s, base, 9000, "[NULL]") in moore


NINETY_FOUR = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary94.lean"


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_94_are_in_the_data_set() -> None:
    """The rows and the fields of Stem94Two marked as table (TwoPrimary94.lean)."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def stem(name: str, n: int) -> list[tuple[int, str, int, str]]:
        return [
            (int(r["s"]), r["base"], int(r["level"]), r["diff"])
            for r in lines(f"{name}_AdamsE2_ss.csv")
            if r["stem"] == str(n)
        ]

    def left(rows: list[tuple[int, str, int, str]]) -> list[tuple[int, str]]:
        return sorted((s, b) for s, b, _, to in rows if to == "[NULL]")

    def fate(level: int, to: str) -> str:
        if to == "[NULL]":
            assert level == 9000
            return "permanent"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    text = NINETY_FOUR.read_text(encoding="utf-8")
    block = text[text.index("def rows94") : text.index("/-! ## Two lemmas")]
    ours = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    sphere, above = stem("S0", 94), stem("S0", 95)
    assert Counter((int(s), f) for s, f in ours) == Counter(
        (s, fate(level, to)) for s, _, level, to in sphere
    )
    # card_in: the open lines of the stem 95; five, card_95_9
    open_above = [
        (s, b, 10000 - level)
        for s, b, level, to in above
        if to == "[NULL]" and level != 9000
    ]
    assert open_above == [(5, "1", 11), (9, "0", 7)]
    assert next(x for x in above if x[0] == 5) == (5, "0", 9000, "[NULL]")
    assert [x[2] for x in above if x[0] == 9] == [9993, 9998]
    # gone_T, gone_93, gone_92, u_mem, thirteen
    assert max(s for s, _ in left(stem("Ceta", 94))) < 16
    below = stem("S0", 93)
    assert left(below) == [
        (5, "0"),
        (10, "1"),
        (11, "1"),
        (13, "0"),
        (13, "2"),
        (13, "3"),
        (14, "0"),
        (15, "0"),
    ]
    assert all(level == 9000 for _, _, level, to in below if to == "[NULL]")
    assert max(left(stem("S0", 92))) == (12, "0")

    def rows(name: str) -> dict[tuple[str, int, int, str], tuple[str, int]]:
        return {
            (r["iC"], int(r["stem"]), int(r["s"]), r["base"]): (
                r["diff"],
                int(r["level"]),
            )
            for r in lines(f"cofseq_S0__{name}__S0.csv")
        }

    eta, two = rows("Ceta"), rows("C2")
    # double
    assert two["1", 95, 4, "0"] == ("0", 10000)
    assert two["1", 95, 6, "1"] == ("1", 10000)
    assert two["1", 95, 9, "0"] == ("1", 10000)
    for s, level in [(6, 9990), (10, 9994), (11, 9995)]:
        assert two["2", 94, s, "0"] == ("[NULL]", level)
        assert s + 10000 - level == 16
    # eta_five, lines, detects_f, h0_lines
    assert eta["2", 93, 5, "0"] == ("1", 9999)
    assert eta["1", 95, 10, "0"] == ("1", 10000)
    assert eta["1", 95, 11, "0"] == ("1", 10000)
    assert eta["1", 95, 13, "2"] == ("3", 10000)
    cofibre = left(stem("Ceta", 95))
    assert {(10, "0,2"), (11, "0"), (13, "2")} <= set(cofibre)
    assert two["2", 93, 13, "0"] == ("0", 9999)
    assert two["2", 93, 14, "0"] == ("0", 9999)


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
def test_the_rows_of_jump_0_are_the_maps_on_ext() -> None:
    script = ROOT / "scripts/conditional_map.py"
    subprocess.run([sys.executable, script, os.environ["LWX_DIR"]], check=True)


sys.path.insert(0, str(ROOT / "scripts"))
import conditional_three as three  # noqa: E402


def test_the_table_for_the_stems_109_to_158_is_generated() -> None:
    script = ROOT / "scripts/conditional_three.py"
    subprocess.run([sys.executable, script], check=True)


def test_the_table_for_the_range_agrees_with_the_first_one() -> None:
    """The stems 108 to 111 are also in ThreePrimary.lean, typed by hand, with four differentials."""
    table = three.Table()
    text = LEAN.read_text(encoding="utf-8")
    block = text[text.index("def tableE2") : text.index("def orderE2")]
    first = {
        (int(n), int(s)): int(order)
        for n, s, order in re.findall(r"\(\((\d+), (\d+)\), (\d+)\)", block)
        if int(n) >= 108
    }
    assert first == {
        x: 3 ** sum(e) for x, e in table.groups.items() if x[0] <= 111
    }
    named = re.findall(r"^  d(\d)_(\d+)_(\d+) : .*?(≠|=) 0", text, re.M | re.S)
    assert len(named) == 6
    for r, n, s, sign in named:
        d = (int(r), int(n), int(s))
        assert d in (table.ranks if sign == "≠" else table.zeros)


def test_the_range_leaves_no_more_than_the_printed_differentials_do() -> None:
    """The atlas's table counts what the printed differentials and their multiples by alpha_1 and beta_1 leave from filtration 2 on."""
    data = json.loads((ROOT / "data/ext/adams-novikov-3.json").read_text())
    bound = {n: left for n, _, left in data["stems"]}
    table = three.Table()
    for n in range(three.FIRST, three.LAST + 1):
        left = sum(
            table.left(x) for x in table.groups if x[0] == n and x[1] > 1
        )
        assert left <= bound[n], n


def open_places(table: three.Table) -> int:
    """How many differentials the table does not decide: the condition Complete of RankTable.lean, written again."""

    def left(r: int, x: three.Place) -> int:
        gone = sum(
            k
            for (t, n, s), k in table.ranks.items()
            if t < r and x in ((n, s), (n - 1, s + t))
        )
        return max(0, sum(table.groups[x]) - gone)

    def known(x: three.Place, y: three.Place) -> bool:
        r = y[1] - x[1]
        return (
            (r, *x) in table.ranks
            or (r, *x) in table.zeros
            or left(r, x) == 0
            or left(r, y) <= table.ranks.get((r, *y), 0)
        )

    return sum(
        not known(x, y)
        for x in table.groups
        for y in table.groups
        if x[0] >= three.FIRST and y[0] == x[0] - 1 and y[1] - x[1] >= 2
    )


def test_no_differential_of_the_range_can_be_left_out() -> None:
    table = three.Table()
    assert open_places(table) == 0
    assert (len(table.ranks), len(table.zeros)) == (89, 22)
    for zero in list(table.zeros):
        table.zeros.remove(zero)
        assert open_places(table), zero
        table.zeros.append(zero)
    for d, rank in list(table.ranks.items()):
        del table.ranks[d]
        assert open_places(table), d
        table.ranks[d] = rank


NINETY_THREE = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary93.lean"


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_93_are_in_the_data_set() -> None:
    """The rows and the fields of Stem93Two marked as table (TwoPrimary93.lean)."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def fate(level: int, to: str) -> str:
        if to == "[NULL]":
            assert level == 9000  # no open line
            return "permanent"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    text = NINETY_THREE.read_text(encoding="utf-8")
    block = text[text.index("def rows93") : text.index("/-! ## The element")]
    ours = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    sphere = lines("S0_AdamsE2_ss.csv")
    table = [
        (int(r["s"]), r["base"], fate(int(r["level"]), r["diff"]))
        for r in sphere
        if r["stem"] == "93"
    ]
    assert Counter((int(s), f) for s, f in ours) == Counter(
        (s, f) for s, _, f in table
    )
    assert all(
        fate(int(r["level"]), r["diff"]) for r in sphere if r["stem"] == "94"
    )
    assert sorted((s, b) for s, b, f in table if f == "permanent") == [
        (5, "0"),
        (10, "1"),
        (11, "1"),
        (13, "0"),
        (13, "2"),
        (13, "3"),
        (14, "0"),
        (15, "0"),
    ]
    # ten, detects_c, detects_f: from permanent classes of S/2, by their jump
    maps = {
        (r["iC"], int(r["stem"]), int(r["s"]), r["base"]): (
            r["diff"],
            int(r["level"]),
        )
        for r in lines("cofseq_S0__C2__S0.csv")
    }
    moore = {
        (int(r["s"]), r["base"]): (r["diff"], int(r["level"]))
        for r in lines("C2_AdamsE2_ss.csv")
        if r["stem"] == "94"
    }
    for s, base, target, level in [
        (10, "1", "1", 10000),
        (13, "1", "2", 10000),
        (12, "1", "3", 9999),
    ]:
        assert maps["1", 94, s, base] == (target, level)
        assert moore[s, base] == ("[NULL]", 9000)
    # h0_tower
    assert maps["2", 93, 13, "0"] == maps["2", 93, 14, "0"] == ("0", 9999)
    # what the table leaves open, and the other hypotheses settle
    assert maps["2", 93, 5, "0"] == ("[NULL]", 9995)
    assert maps["2", 93, 11, "1"] == ("[NULL]", 9998)


HUNDRED_TWO = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary102.lean"


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_102_are_in_the_data_set() -> None:
    """The rows and the fields of Stem102Two marked as table (TwoPrimary102.lean)."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def stem(name: str, n: int) -> list[tuple[int, str, int, str]]:
        return [
            (int(r["s"]), r["base"], int(r["level"]), r["diff"])
            for r in lines(f"{name}_AdamsE2_ss.csv")
            if r["stem"] == str(n)
        ]

    def maps(name: str) -> dict[tuple[str, int, int, str], tuple[str, int]]:
        return {
            (r["iC"], int(r["stem"]), int(r["s"]), r["base"]): (
                r["diff"],
                int(r["level"]),
            )
            for r in lines(f"cofseq_S0__{name}__S0.csv")
        }

    sphere, above, below = stem("S0", 102), stem("S0", 103), stem("S0", 101)
    # the one line whose target the source does not name
    unnamed = [x for x in sphere if x[3] == "[NULL]" and x[2] != 9000]
    assert unnamed == [(30, "0", 9996, "[NULL]")]
    assert sum(x[0] == 30 and x[2] == 9996 for x in sphere) == 2
    assert [x[2] for x in below if x[0] == 34] == [4, 4]

    def fate(level: int) -> str:
        if level == 9000:
            return "permanent"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    text = HUNDRED_TWO.read_text(encoding="utf-8")
    block = text[
        text.index("def rows102") : text.index("/-! ## The hypotheses")
    ]
    ours = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    assert Counter((int(s), f) for s, f in ours) == Counter(
        (s, fate(level)) for s, _, level, _ in sphere
    )
    # card_in: the open lines of the stem 103; seven, nine
    assert [
        (s, b, 10000 - level)
        for s, b, level, to in above
        if to == "[NULL]" and level != 9000
    ] == [(7, "0", 5), (9, "0", 3)]
    assert sorted(x[2] for x in above if x[0] == 7) == [2, 9995]
    assert [x[2] for x in above if x[0] == 9] == [9997]
    # lines, detects_f: permanent classes of S/2 with jump 0; ten
    moore = {(s, b): (level, to) for s, b, level, to in stem("C2", 103)}
    two = maps("C2")
    for s, base, target in [
        (6, "0", "0"),
        (8, "0", "1"),
        (8, "1", "2"),
        (10, "0", "1"),
        (12, "0", "0"),
    ]:
        assert two["1", 103, s, base] == (target, 10000)
        assert moore[s, base] == (9000, "[NULL]")
    left = [(s, b) for s, b, level, _ in sphere if level == 9000]
    assert left == [
        (6, "0"),
        (8, "2"),
        (8, "1"),
        (10, "1"),
        (10, "2"),
        (12, "0"),
        (13, "0"),
        (13, "1"),
        (17, "0"),
    ]
    # detects_B: the lift has a d_3; h3_B
    assert (9, "0", 9997, "0") in stem("C2", 96)
    assert maps("Csigma")["2", 95, 11, "1"] == ("0", 9999)
    # gone_105, nu_17
    last = stem("S0", 105)
    assert not [x for x in last if 14 <= x[0] <= 17 and x[3] == "[NULL]"]
    assert (18, "1", 9000, "[NULL]") in last
    assert maps("Cnu")["2", 102, 17, "0"] == ("1", 9999)


NINETY_SIX = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary96.lean"


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_96_are_in_the_data_set() -> None:
    """The rows and the fields of Stem96Two marked as table (TwoPrimary96.lean)."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def stem(name: str, n: int) -> list[tuple[int, str, int, str]]:
        return [
            (int(r["s"]), r["base"], int(r["level"]), r["diff"])
            for r in lines(f"{name}_AdamsE2_ss.csv")
            if r["stem"] == str(n)
        ]

    def maps(name: str) -> dict[tuple[str, int, int, str], tuple[str, int]]:
        return {
            (r["iC"], int(r["stem"]), int(r["s"]), r["base"]): (
                r["diff"],
                int(r["level"]),
            )
            for r in lines(f"cofseq_S0__{name}__S0.csv")
        }

    sphere, above = stem("S0", 96), stem("S0", 97)
    # card_out: the open lines of the stem; five, eight
    assert [
        (s, b, 10000 - level)
        for s, b, level, to in sphere
        if to == "[NULL]" and level != 9000
    ] == [(5, "0", 11), (8, "0", 3)]
    # card_in: nothing is open in the stem 97
    assert all(x[2] == 9000 for x in above if x[3] == "[NULL]")

    def fate(s: int, base: str, level: int) -> str:
        if level == 9000 or (s, base) in [(5, "0"), (8, "0")]:
            return "permanent"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    text = NINETY_SIX.read_text(encoding="utf-8")
    block = text[text.index("def rows96") : text.index("/-! ## The hypotheses")]
    ours = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    assert Counter((int(s), f) for s, f in ours) == Counter(
        (s, fate(s, b, level)) for s, b, level, _ in sphere
    )
    # lines, detects_f, span: permanent classes of S/2 with jump 0
    moore = {(s, b): (level, to) for s, b, level, to in stem("C2", 97)}
    two, left = (
        maps("C2"),
        [(s, b) for s, b, level, _ in sphere if level == 9000],
    )
    assert left == [
        (6, "0"),
        (8, "1"),
        (12, "0,1"),
        (13, "2"),
        (15, "0"),
        (16, "0"),
        (17, "0"),
        (47, "0"),
    ]
    for s, base, target in [
        (6, "0", "0"),
        (8, "0", "1"),
        (13, "0", "2"),
        (17, "0", "0"),
        (47, "0", "0"),
    ]:
        assert two["1", 97, s, base] == (target, 10000)
        assert moore[s, base] == (9000, "[NULL]")
    # w_mem: the two ends of a jump of length 2, neither with its partner
    assert two["1", 97, 14, "0"] == ("[NULL]", 9998)
    assert two["2", 96, 16, "0"] == ("[NULL]", 2)
    assert moore[14, "0"] == (9000, "[NULL]")
    assert [k for k in moore if k[0] == 14] == [(14, "0")]
    # two_twelve, eta_twelve
    assert two["2", 96, 12, "0,1"] == ("2", 9999)
    assert maps("Ceta")["2", 96, 12, "0,1"] == ("0", 9999)
    assert (13, "0", 9000, "[NULL]") in above
    # two_x: the class of (96,6) is h_0 times that of (96,5)
    basis = {
        r["s"]: r["mon"]
        for r in lines("S0_AdamsE2_basis.csv")
        if r["stem"] == "96" and r["s"] in ("5", "6")
    }
    assert basis["6"] == "0,1," + basis["5"]


EIGHTY_SIX = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary86.lean"


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_86_are_in_the_data_set() -> None:
    """The rows and the fields of Stem86Two marked as table (TwoPrimary86.lean)."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def stem(name: str, n: int) -> list[tuple[int, str, int, str]]:
        return [
            (int(r["s"]), r["base"], int(r["level"]), r["diff"])
            for r in lines(f"{name}_AdamsE2_ss.csv")
            if r["stem"] == str(n)
        ]

    def maps(name: str) -> dict[tuple[str, int, int, str], tuple[str, int]]:
        return {
            (r["iC"], int(r["stem"]), int(r["s"]), r["base"]): (
                r["diff"],
                int(r["level"]),
            )
            for r in lines(f"cofseq_S0__{name}__S0.csv")
        }

    sphere, above, below = stem("S0", 86), stem("S0", 87), stem("S0", 85)
    # card_out: the one line whose target the source does not name
    unnamed = [x for x in sphere if x[3] == "[NULL]" and x[2] != 9000]
    assert unnamed == [(22, "0", 9996, "[NULL]")]
    assert sum(x[0] == 22 and x[2] == 9996 for x in sphere) == 2
    assert [x[2] for x in below if x[0] == 26] == [4, 4]
    # card_in: the open lines of the stem 87; five, seven, ten
    assert [
        (s, b, 10000 - level)
        for s, b, level, to in above
        if to == "[NULL]" and level != 9000
    ] == [(5, "0", 11), (7, "0", 7), (10, "0", 4)]
    for s in (5, 7, 10):
        assert sum(x[0] == s for x in above) == 1

    def fate(s: int, base: str, level: int) -> str:
        if (s, base) == (16, "0"):  # Lemma 5.78 of arXiv 2001.04511v3
            assert level == 9000
            return "hit 6"
        if level == 9000:
            return "permanent"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    text = EIGHTY_SIX.read_text(encoding="utf-8")
    block = text[text.index("def rows86") : text.index("/-! ## The hypotheses")]
    ours = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    assert Counter((int(s), f) for s, f in ours) == Counter(
        (s, fate(s, b, level)) for s, b, level, _ in sphere
    )
    # lines: permanent classes of S/2 with jump 0
    moore = {(s, b): (level, to) for s, b, level, to in stem("C2", 87)}
    two = maps("C2")
    left = {(s, b) for s, b, level, _ in sphere if level == 9000}
    for s, base, target in [
        (5, "0", "0"),
        (6, "0", "1"),
        (10, "0", "0"),
        (13, "0", "0"),
        (14, "0", "1"),
    ]:
        assert two["1", 87, s, base] == (target, 10000)
        assert moore[s, base] == (9000, "[NULL]")
        assert (s, target) in left
    # two_delta, four_delta, two_eps, four_eps
    for s, base, target, jump in [
        (6, "0", "1", 1),
        (7, "1", "0", 3),
        (11, "1", "1", 1),
        (12, "1", "0", 1),
    ]:
        assert two["2", 86, s, base] == (target, 10000 - jump)
        assert {(s, base), (s + jump, target)} <= left
    # two_alpha: the table leaves it open
    assert two["2", 86, 7, "0"] == ("[NULL]", 9997)


def data_set() -> tuple[
    Callable[[str, int], list[tuple[int, str, int, str]]],
    dict[tuple[str, int, int, str], tuple[str, int]],
]:
    """The spectral sequences, and the maps of the cofibre sequence of 2."""
    folder = Path(os.environ["LWX_DIR"])

    def lines(name: str) -> list[dict[str, str]]:
        raw = (folder / name).read_bytes()
        text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8-sig")
        return list(csv.DictReader(io.StringIO(text)))

    def stem(name: str, n: int) -> list[tuple[int, str, int, str]]:
        return [
            (int(r["s"]), r["base"], int(r["level"]), r["diff"])
            for r in lines(f"{name}_AdamsE2_ss.csv")
            if r["stem"] == str(n)
        ]

    return stem, {
        (r["iC"], int(r["stem"]), int(r["s"]), r["base"]): (
            r["diff"],
            int(r["level"]),
        )
        for r in lines("cofseq_S0__C2__S0.csv")
    }


def compare_rows(
    n: int, sphere: list[tuple[int, str, int, str]], own: dict[int, str]
) -> None:
    """The list `rows<n>` against the table; `own` has our values, by filtration."""

    def fate(s: int, to: str, level: int) -> str:
        if s in own and to == "[NULL]" and level != 9000:
            return own[s]
        if level == 9000:
            return "permanent"
        assert to != "[NULL]"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    text = (
        ROOT / f"lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary{n}.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index(f"def rows{n}") : text.index("/-! ## The hypo")]
    ours = re.findall(r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block)
    assert Counter((int(s), f) for s, f in ours) == Counter(
        (s, fate(s, to, level)) for s, _, level, to in sphere
    )


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_98_are_in_the_data_set() -> None:
    """The lists of the two cases (TwoPrimary98.lean)."""
    stem, two = data_set()
    sphere = stem("S0", 98)
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary98.lean"
    ).read_text(encoding="utf-8")
    table = Counter(
        (
            s,
            "permanent"
            if level == 9000
            else f"hit {level}"
            if level < 5000
            else f"supports {10000 - level}",
        )
        for s, _, level, _ in sphere
    )
    left = Counter(s for s, _, level, _ in sphere if level == 9000)
    assert left == Counter([6, 8, 11, 14, 14, 15, 50])
    for name, s, r in [("Seven", 14, 7), ("Eight", 15, 8)]:
        block = text[text.index(f"def table98{name} ") :].split("\n\n")[0]
        ours = Counter(
            (int(a), f)
            for a, f in re.findall(
                r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
            )
        )
        expected = (
            table - Counter([(s, "permanent")]) + Counter([(s, f"hit {r}")])
        )
        assert ours == expected
        lifts = re.findall(r"\d+", re.findall("lifts := (.*)", block)[0])
        assert {int(x) for x in lifts} == set(left - Counter([s])) - {8}
    # the open differential
    assert [
        (s, b, 10000 - level)
        for s, b, level, to in stem("S0", 99)
        if to == "[NULL]" and level != 9000
    ] == [(7, "0", 7)]
    # in S/2 the image of e_0 g A is hit by a d_3, so S/2 does not decide the d_7
    moore = {(s, b): (level, to) for s, b, level, to in stem("C2", 98)}
    assert moore[14, "2"] == (3, "1")
    # lifts: permanent classes of S/2 with jump 0
    above = {(s, b): level for s, b, level, _ in stem("C2", 99)}
    for s in (6, 11, 14, 50):
        assert two["1", 99, s, "0"] == ("0", 10000)
        assert above[s, "0"] == 9000
    # the source and the jump are not named, the jump is at most 7
    assert two["2", 98, 14, "1"] == ("[NULL]", 7)
    # the question that is left open
    assert two["2", 98, 8, "1"] == ("[NULL]", 9997)


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_104_are_in_the_data_set() -> None:
    """The two lists and the other fields (TwoPrimary104.lean)."""
    stem, two = data_set()
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary104.lean"
    ).read_text(encoding="utf-8")
    for name, fate in [("Six", "supports 6"), ("Permanent", "permanent")]:
        block = text[text.index(f"def table104{name} ") :].split("\n\n")[0]
        ours = [
            (int(a), f)
            for a, f in re.findall(
                r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
            )
        ]
        assert ours == [
            (
                s,
                fate
                if (s, b) == (9, "1")
                else "permanent"
                if level == 9000
                else f"hit {level}"
                if level < 5000
                else f"supports {10000 - level}",
            )
            for s, b, level, _ in stem("S0", 104)
        ]
        assert "lifts := [6, 13, 16, 17, 51]" in block
    # the open lines of 104 and 105, and what is left in 103 from filtration 15 on
    assert [
        (n, s, b, 10000 - level)
        for n in (104, 105)
        for s, b, level, to in stem("S0", n)
        if to == "[NULL]" and 5000 < level != 9000
    ] == [(104, 9, "1", 6)]
    assert [
        s
        for s, _, level, to in stem("S0", 103)
        if to == "[NULL]" and level > 5000 and s >= 15
    ] == [15, 49, 50, 51, 52]
    # what comes from the top cell; for (104,17) the source is not named
    above = {(s, b): level for s, b, level, _ in stem("C2", 105)}
    for s, b, jump in [(6, "0", 0), (13, "0", 0), (15, "1", 1), (51, "0", 0)]:
        assert two["1", 105, s, b] == ("0", 10000 - jump)
        assert above[s, b] == 9000
    assert two["2", 104, 17, "0"] == ("[NULL]", 10)
    # the image of (104,10) in S/2 is not hit
    assert two["0", 104, 10, "0"] == ("0", 9999)
    assert (11, "0", 9000, "[NULL]") in stem("C2", 104)
    assert [
        (s, 10000 - level)
        for s, _, level, to in stem("C2", 105)
        if to == "[NULL]" and 5000 < level != 9000
    ] == [(7, 7), (9, 5)]


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_123_are_in_the_data_set() -> None:
    """The two lists and the other fields (TwoPrimary123.lean)."""
    stem, two = data_set()
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary123.lean"
    ).read_text(encoding="utf-8")
    for name, fate in [("Twelve", "supports 12"), ("Permanent", "permanent")]:
        block = text[text.index(f"def jTable123{name} ") :].split("\n\n")[0]
        assert [
            (int(a), f)
            for a, f in re.findall(
                r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
            )
        ] == [
            (
                s,
                fate
                if (s, b) == (9, "0,1")
                else "permanent"
                if level == 9000
                else f"hit {level}"
                if level < 5000
                else f"supports {10000 - level}",
            )
            for s, b, level, _ in stem("S0", 123)
        ]
        assert "lifts := [17, 18, 63]" in block
        assert "start := 61\n  length := 3" in block
    # the open lines of 123 and 124, and what is left in 122 from filtration 21 on
    assert [
        (n, s, b, 10000 - level)
        for n in (123, 124)
        for s, b, level, to in stem("S0", n)
        if to == "[NULL]" and 5000 < level != 9000
    ] == [(123, 9, "0,1", 12)]
    assert [
        s
        for s, _, level, to in stem("S0", 122)
        if to == "[NULL]" and level > 5000 and s >= 21
    ] == [21, 62]
    # what comes from the top cell; for (123,18) the source is not named
    above = {(s, b): level for s, b, level, _ in stem("C2", 124)}
    for s in (17, 63):
        assert two["1", 124, s, "0"] == ("0", 10000)
        assert above[s, "0"] == 9000
    assert two["2", 123, 18, "0,1"] == ("[NULL]", 11)
    # the multiplications by 2 in the image of J
    assert two["2", 123, 61, "0"] == two["2", 123, 62, "0"] == ("0", 9999)


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_124_are_in_the_data_set() -> None:
    """The list, the 13 cases and the other fields (TwoPrimary124.lean)."""
    stem, two = data_set()
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary124.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index("def rows124 ") :].split("\n\n")[0]
    lines = stem("S0", 124)
    assert all(
        level in (0, 9000) or to != "[NULL]" for _, _, level, to in lines
    )
    assert [
        (int(a), f)
        for a, f in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    ] == [
        (
            s,
            "permanent"
            if level == 9000
            else f"hit {level}"
            if level < 5000
            else f"supports {10000 - level}",
        )
        for s, _, level, _ in lines
    ]
    left = [s for s, _, level, _ in lines if level == 9000]
    assert left == [10, 13, 14, 15, 16, 19, 23]
    # the open differentials into the stem, and what they can hit
    into = [
        (s, 10000 - level)
        for s, _, level, to in stem("S0", 125)
        if to == "[NULL]" and 5000 < level != 9000
    ]
    assert into == [(9, 7), (11, 5)]
    first, second = (
        [None, *((t, t - s) for t in left if t - s >= page)] for s, page in into
    )
    cases = {
        tuple(x for x in (a, b) if x)
        for a in first
        for b in second
        if not (a and b and a[0] == b[0])
    }
    block = text[text.index("def hits124 ") :].split("\n\n")[0]
    block = block[block.index(":=") + 2 :].strip()
    listed = [
        tuple((int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", x))
        for x in re.findall(r"\[([^\[\]]*)\]", block)
    ]
    assert len(listed) == len(cases) == 13
    assert set(listed) == cases
    # what comes from the top cell, and the multiplications by 2
    assert "lifts := [10, 13, 16, 19, 23]" in text
    assert two["1", 125, 15, "1"] == ("4", 9999)
    assert two["2", 124, 16, "4"][1] == 1
    for s, b in [(10, "4"), (13, "1"), (19, "0"), (23, "0")]:
        assert two["2", 124, s, b][1] == 0
    assert two["2", 124, 14, "2"] == ("[NULL]", 9995)
    assert two["2", 124, 15, "1,3"] == ("4", 9999)
    # the class in filtration 19 is hit by a multiplication by 2, source not named
    assert two["0", 124, 19, "0"] == ("[NULL]", 5)
    # h_5 x_{94,8} = (125,9)[3]: d_3 of (126,6) has it, up to the permanent [2]
    rows = {(s, b): (level, to) for s, b, level, to in stem("S0", 126)}
    assert rows[6, "0"] == (9997, "[NULL]")
    assert (9, "2", 9000, "[NULL]") in stem("S0", 125)
    assert (7, "0", 9997, "3") in stem("S0", 129)
    assert (10, "2", 2, "1") in stem("S0", 128)


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_facts_for_the_stem_101_are_in_the_data_set() -> None:
    """The rows and the fields of Stem101Two marked as table (TwoPrimary101.lean)."""
    stem, two = data_set()
    sphere, above = stem("S0", 101), stem("S0", 102)
    compare_rows(101, sphere, {7: "permanent", 34: "hit 4"})
    # card_out and seven: the open line; the d_4 onto (101,34)
    assert [x for x in sphere if x[3] == "[NULL]" and x[2] != 9000] == [
        (7, "0", 9991, "[NULL]"),
        (34, "0", 4, "[NULL]"),
    ]
    assert [x for x in above if x[3] == "[NULL]" and x[2] != 9000] == [
        (30, "0", 9996, "[NULL]")
    ]
    assert sum(x[0] == 34 and x[2] == 4 for x in sphere) == 2
    assert sum(x[0] == 30 and x[2] == 9996 for x in above) == 2
    # i_ne_zero
    moore = {(s, b): level for s, b, level, _ in stem("C2", 101)}
    left = [(s, b) for s, b, level, _ in sphere if level == 9000]
    assert sorted(left) == [
        (7, "2"),
        (9, "1"),
        (9, "2"),
        (11, "1"),
        (14, "0"),
        (15, "0"),
    ]
    for s, base, target, jump in [
        (9, "1", "3", 0),
        (9, "2", "0", 1),
        (11, "1", "3", 0),
        (14, "0", "1", 0),
    ]:
        assert two["0", 101, s, base] == (target, 10000 - jump)
        assert moore[s + jump, target] == 9000


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_comparison_for_the_stem_101_is_in_the_data_set() -> None:
    """The fields of ToW and Stem101TwoWhole marked as table (TwoPrimary101Whole.lean), but for the
    values of the maps S/2 -> W, which need the multiplication of Ext."""
    stem, two = data_set()
    # φ_injective
    assert two["0", 101, 15, "0"] == ("0", 10000)
    assert [x[1] for x in stem("C2", 101) if x[0] == 15] == ["0"]

    def arrives(name: str, r: int) -> list[tuple[str, int]]:
        """The lines that may have a d_r onto (101,15)."""
        return [
            (base, level)
            for s, base, level, to in stem(name, 102)
            if s == 15 - r
            and (level == 10000 - r or (10000 - r < level and to == "[NULL]"))
        ]

    # diff_P: the two open lines, each at the first page where it is open
    first = {r: arrives("C2", r) for r in range(2, 14)}
    assert {r: x for r, x in first.items() if x} == {
        7: [("0", 9993)],
        8: [("0", 9992)],
    }
    # diff_W, and the open d_3 (diff_W_three); (102,8) is permanent or hit
    w = "CW_2_eta_nu_sigma"
    first = {r: arrives(w, r) for r in range(2, 8)}
    assert {r: x for r, x in first.items() if x} == {3: [("0", 9997)]}
    assert sorted((b, lv) for s, b, lv, _ in stem(w, 102) if s == 8) == [
        ("0", 9000),
        ("1", 2),
        ("2", 9000),
    ]
    # why (102,8), base 0, is permanent: f_1 times the class in (62,4)
    assert (4, "0", 9000, "[NULL]") in stem("S0", 40)
    assert [x for x in stem(w, 62) if x[0] == 4] == [(4, "0", 9000, "[NULL]")]
    raw = Path(os.environ["LWX_DIR"], f"{w}_AdamsE2_relations.csv")
    assert "37,1,29;3,1,191,1,0" in raw.read_text(encoding="utf-16")
    # seven
    assert sorted((b, lv) for s, b, lv, _ in stem("C2", 102) if s == 7) == [
        ("0", 9992),
        ("1", 9000),
    ]
    assert (5, "0", 9998, "3") in stem(w, 103)
    assert (7, "3", 2, "0") in stem(w, 102)


# stem: (the lines that are ours: (filtration, level in the table, fate), the open lines of the
# stem above, the filtrations with a class that the table does not have as coming from S/2)
TOP_CELL = {
    70: ([(4, 9995, "supports 5"), (14, 9996, "supports 4")], [], []),
    82: ([], [(5, 9)], []),
    90: ([], [], [12]),
    91: ([(9, 9000, "hit 5")], [(4, 5)], []),
    92: ([(4, 9995, "supports 5")], [], []),
    97: ([], [], []),
    # TopCellStemsLow.lean
    68: ([], [], [7]),
    69: ([(9, 9000, "hit 5")], [(4, 5), (14, 4)], []),
    73: ([(7, 9995, "supports 5")], [], []),
    77: ([], [], [3]),
    80: ([(5, 9996, "supports 4")], [], []),
}


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
@pytest.mark.parametrize("n", TOP_CELL)
def test_the_lists_for_the_top_cell_are_in_the_data_set(n: int) -> None:
    """The tables of TopCellStems.lean and TopCellStemsLow.lean."""
    stem, two = data_set()
    own, above, printed = TOP_CELL[n]
    sphere = stem("S0", n)
    low = "Low" if n in (68, 69, 73, 77, 80) else ""
    text = (
        ROOT / f"lean/AtlasOfSpheres/Theory/Conditional/TopCellStems{low}.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index(f"def table{n} ") :].split("\n\n")[0]
    rows = Counter(
        (int(s), f)
        for s, f in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    )
    lifts = [
        int(x)
        for x in re.findall(r"\d+", re.findall("lifts := (.*)", block)[0])
    ]
    doubles = [
        (int(a), int(b))
        for a, b in re.findall(
            r"\((\d+), (\d+)\)", re.findall("doubles := (.*)", block)[0]
        )
    ]

    rest = list(own)

    def fate(s: int, level: int, to: str) -> str:
        for x in rest:
            if to == "[NULL]" and x[:2] == (s, level):
                rest.remove(x)
                return x[2]
        if level == 9000:
            return "permanent"
        assert to != "[NULL]" or level < 5000
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    assert rows == Counter(
        (s, fate(s, level, to)) for s, _, level, to in sphere
    )
    assert not rest
    assert [
        (s, 10000 - level)
        for s, _, level, to in stem("S0", n + 1)
        if to == "[NULL]" and 5000 < level != 9000
    ] == above
    left = Counter({s: k for (s, f), k in rows.items() if f == "permanent"})
    reached = Counter(
        s
        for (cell, m, s, _), (_, level) in two.items()
        if (cell, m) == ("2", n) and level < 5000
    )
    for s in lifts:
        if s in printed:
            base, jump = {68: ("0,1", 6), 77: ("0", 5), 90: ("0", 2)}[n]
            assert two["2", n, s, base] == ("[NULL]", 10000 - jump)
        else:
            gone = [x for x in own if x[0] == s and x[1] == 9000]
            assert reached[s] == left[s] + len(gone)
    steps = {
        (s, 10000 - level)
        for (cell, m, s, _), (to, level) in two.items()
        if (cell, m) == ("2", n)
        and level > 5000
        and (to != "[NULL]" or (n, s) == (77, 6))
    }
    assert set(doubles) == steps
    assert set(lifts) | {s for s, _ in doubles} == set(left)


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_lists_for_the_stems_66_and_72_are_in_the_data_set() -> None:
    """The tables of TopCellStemsLow.lean with rows for S -> S/2."""
    stem, two = data_set()
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TopCellStemsLow.lean"
    ).read_text(encoding="utf-8")
    for n, hit in [(66, []), (72, [(12, "hit 5")])]:
        block = text[text.index(f"def mapTable{n} ") :].split("\n\n")[0]
        rows = Counter(
            (int(s), f)
            for s, f in re.findall(
                r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
            )
        )
        table = Counter(
            (
                s,
                "permanent"
                if level == 9000
                else f"hit {level}"
                if level < 5000
                else f"supports {10000 - level}",
            )
            for s, _, level, _ in stem("S0", n)
        )
        gone = Counter((s, "permanent") for s, _ in hit)
        assert rows == table - gone + Counter(hit)
        for field, cell in [("image", "0"), ("doubles", "2")]:
            ours = Counter(
                (int(a), int(b))
                for a, b in re.findall(
                    r"\((\d+), (\d+)\)",
                    re.findall(f"{field} := (.*)", block)[0],
                )
            )
            assert ours == Counter(
                (s, 10000 - level)
                for (c, m, s, _), (to, level) in two.items()
                if (c, m) == (cell, n)
                and level > 5000
                and to != "[NULL]"
                and not (cell == "2" and (s + 10000 - level, "hit 5") in hit)
            )
    # what print has to settle
    assert [
        (s, 10000 - level)
        for s, _, level, to in stem("S0", 67)
        if to == "[NULL]" and level != 9000
    ] == [(5, 7)]
    assert [
        (s, 10000 - level)
        for s, _, level, to in stem("S0", 73)
        if to == "[NULL]" and level != 9000
    ] == [(7, 5)]
    assert [
        (n, s, 10000 - level)
        for n in (67, 73)
        for s, _, level, to in stem("C2", n)
        if to == "[NULL]" and 5000 < level != 9000
    ] == [(73, 6, 7)]
    assert two["2", 72, 6, "0"] == ("[NULL]", 9993)


# JStems.lean: our fates for lines the table leaves open, the open lines of the stem above, the
# lifts and doubles from print or from products with h_0, the first class of the image of J
J_STEMS = {
    47: ([], [], [], set(), 20),
    51: ([], [], [], set(), 25),
    63: ([], [], [], set(), 26),
    67: ([(5, 9993, "permanent")], [], [], {(5, 1)}, 33),
    71: ([], [], [3], set(), 33),
    79: (
        [(5, 9997, "supports 3"), (9, 9000, "hit 4")],
        [(5, 4)],
        [3, 8],
        set(),
        36,
    ),
    83: ([(5, 9991, "permanent")], [], [], {(5, 1)}, 41),
    87: (
        [
            (5, 9989, "permanent"),
            (7, 9993, "permanent"),
            (10, 9996, "supports 6"),
        ],
        [],
        [5],
        {(7, 2)},
        41,
    ),
    95: (
        [(5, 9989, "permanent"), (9, 9993, "permanent")],
        [(5, 11), (8, 3)],
        [],
        set(),
        43,
    ),
}

# lifts: filtration and base of the lines from the top cell; doubles: base and filtration of both ends
TWO_TOWERS = {
    74: (
        {8, 16, 38},
        {((6, 1), (8, 0)), ((7, 0), (8, 1)), ((14, 0), (16, 0))},
        0,
    ),
    78: ({6, 9, 13}, {((8, 2), (9, 1)), ((10, 1), (13, 0))}, 1),
    81: (
        {5, 7, 8, 11, 13, 40, 41},
        {((3, 0), (4, 0)), ((4, 0), (5, 1)), ((12, 0), (13, 0))},
        0,
    ),
    85: ({7, 9, 11, 14, 17}, {((13, 0), (14, 1))}, 0),
}


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
@pytest.mark.parametrize("n", TWO_TOWERS)
def test_the_stems_with_two_towers_are_in_the_data_set(n: int) -> None:
    """The tables and the doubles of TwoPrimaryTwoTowers.lean."""
    stem, two = data_set()
    lifts, doubles, hit = TWO_TOWERS[n]
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimaryTwoTowers.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index(f"def table{n} ") :].split("\n\n")[0]
    rows = Counter(
        (int(s), f)
        for s, f in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    )

    def fate(level: int, to: str) -> str:
        if level == 9000:
            return "permanent"
        assert to != "[NULL]" or level < 5000
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    table = Counter((s, fate(level, to)) for s, _, level, to in stem("S0", n))
    # stem 78: one line of the table is hit, from print
    table[8, "permanent"] -= hit
    table[8, "hit 3"] += hit
    assert +table == rows
    line = re.findall(r"lifts := (.*)", block)[0]
    assert {int(x) for x in re.findall(r"\d+", line)} == lifts
    here = {
        (s, b): x for (cell, m, s, b), x in two.items() if (cell, m) == ("2", n)
    }
    reached = Counter(s for (s, _), (_, level) in here.items() if level < 5000)
    # stem 85: two classes come from the top cell by statements from print
    printed = {7: 1, 14: 1} if n == 85 else {}
    assert all(
        reached[s] + printed.get(s, 0) == rows[s, "permanent"] for s in lifts
    )
    if n == 78:
        assert here[8, "0"][1] < 5000
    # each double has the filtration and the class that Lean names, and there are no others
    assert {
        ((s, int(b)), (s + 10000 - level, int(to)))
        for (s, b), (to, level) in here.items()
        if level > 5000 and to != "[NULL]"
    } == doubles
    # stem 85: the table leaves three rows open
    assert {
        (s, int(b), 10000 - level)
        for (s, b), (to, level) in here.items()
        if level > 5000 and to == "[NULL]"
    } == ({(5, 1, 2), (7, 0, 4), (14, 0, 3)} if n == 85 else set())


# doubles of the table that are not in the list: lines without a target, which only say that the
# jump is large, a double that is a hypothesis of its own, and a double whose target is hit
J_FILES = {71: "TwoPrimary71"}
NO_DOUBLES = {71: {(3, 6), (4, 2)}, 79: {(3, 7), (8, 1)}}


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
@pytest.mark.parametrize("n", J_STEMS)
def test_the_lists_with_the_image_of_j_are_in_the_data_set(n: int) -> None:
    """The tables of JStems.lean."""
    stem, two = data_set()
    own, above, printed, more, start = J_STEMS[n]
    text = (
        ROOT
        / f"lean/AtlasOfSpheres/Theory/Conditional/{J_FILES.get(n, 'JStems')}.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index(f"def jTable{n} ") :].split("\n\n")[0]
    rows = Counter(
        (int(s), f)
        for s, f in re.findall(
            r"\((\d+), \.(permanent|hit \d+|supports \d+)\)", block
        )
    )

    def numbers(field: str) -> list[int]:
        line = re.findall(rf"{field} := (.*)", block)[0]
        return [int(x) for x in re.findall(r"\d+", line)]

    def fate(s: int, level: int, to: str) -> str:
        for x in own:
            if to == "[NULL]" and x[:2] == (s, level):
                return x[2]
        if level == 9000:
            return "permanent"
        assert to != "[NULL]"
        return f"hit {level}" if level < 5000 else f"supports {10000 - level}"

    assert rows == Counter(
        (s, fate(s, level, to)) for s, _, level, to in stem("S0", n)
    )
    assert [
        (s, 10000 - level)
        for s, _, level, to in stem("S0", n + 1)
        if to == "[NULL]" and 5000 < level != 9000
    ] == above
    left = Counter({s: k for (s, f), k in rows.items() if f == "permanent"})
    reached = Counter(
        s
        for (cell, m, s, _), (_, level) in two.items()
        if (cell, m) == ("2", n) and level < 5000
    )
    for s in numbers("lifts"):
        assert s in printed or reached[s] == left[s]
    length = numbers("length")[0]
    assert numbers("start") == [start]
    assert [s for s in sorted(left) if s >= start] == list(
        range(start, start + length)
    )
    steps = {
        (s, 10000 - level)
        for (cell, m, s, _), (_, level) in two.items()
        if (cell, m) == ("2", n) and level > 5000
    }
    # the image of J is one tower (`JTable.steps`)
    assert {x for x in steps if x[0] >= start} == {
        (s, 1) for s in range(start, start + length - 1)
    }
    if n != 95:
        flat = numbers("doubles")
        doubles = set(zip(flat[::2], flat[1::2], strict=True))
        left_out = NO_DOUBLES.get(n, set())
        assert left_out <= steps
        assert doubles == {x for x in steps if x[0] < start} - left_out | more


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_table_of_the_stem_23_is_in_the_data_set() -> None:
    """The lists of TwoPrimary23.lean; the row that leaves the filtration 6 has no target there."""
    stem, two = data_set()
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary23.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index("def table23 ") :].split("\n\n")[0]
    rows = Counter(re.findall(r"\((\d+), \.(\w+)(?: (\d+))?\)", block))
    assert rows == Counter(
        (str(s), "permanent", "")
        if level == 9000
        else (str(s), "hit", str(level))
        if level < 5000
        else (str(s), "supports", str(10000 - level))
        for s, _, level, _ in stem("S0", 23)
    )
    assert not [x for x in stem("S0", 24) if x[3] == "[NULL]" and x[2] != 9000]

    def steps(cell: str) -> set[tuple[int, int]]:
        return {
            (s, 10000 - level)
            for (c, m, s, _), (_, level) in two.items()
            if (c, m) == (cell, 23) and level > 5000
        }

    # the class P h_1 d_0 in filtration 9 has a line without a target for S -> S/2
    assert steps("0") == {(4, 0), (5, 0), (9, 1)}
    assert "image := [(4, 0), (5, 0), (9, 1)]" in block
    assert steps("2") == {(5, 1), (6, 3), (9, 1), (10, 1), (11, 1)}


def test_the_whole_stems_have_the_statements_of_the_entries() -> None:
    """The conclusions in WholeStems.lean are those of ClassicalStable/Entries.lean."""
    folder = ROOT / "lean/AtlasOfSpheres"
    whole = (folder / "Theory/Conditional/WholeStems.lean").read_text(
        encoding="utf-8"
    )
    entries = (folder / "ClassicalStable/Entries.lean").read_text(
        encoding="utf-8"
    )

    def conclusion(text: str, name: str) -> str:
        body = text[text.index(f"theorem {name}") :]
        found = re.search(
            r"Nonempty \(StableStem \d+ ≃\+ .*?\) := by", body, re.S
        )
        assert found
        return " ".join(found[0].split())

    for n in (86, 93, 94, 96, 102):
        assert conclusion(whole, f"stableStem_{n}") == conclusion(
            entries, f"classical_stable_pi_{n} :"
        )
    second = (folder / "Theory/Conditional/JStems.lean").read_text(
        encoding="utf-8"
    )
    for n, source in [(51, "iwx"), (83, "bix"), (87, "iwx_2023")]:
        name = f"classical_stable_pi_{n}_{source}"
        assert name in second
        assert conclusion(second, f"stableStem_{n} ") == conclusion(
            entries, f"{name} :"
        )
    tables = (folder / "ClassicalStable/Tables.lean").read_text(
        encoding="utf-8"
    )
    for n, file in [(23, "TwoPrimary23"), (45, "TwoPrimary45"), (79, "JStems")]:
        text = (folder / f"Theory/Conditional/{file}.lean").read_text(
            encoding="utf-8"
        )
        assert conclusion(text, f"stableStem_{n}") == conclusion(
            tables, f"iwx_stable_stems_20_90.k{n} :"
        )
    text = (folder / "Theory/Conditional/WholeStemsTo85.lean").read_text(
        encoding="utf-8"
    )
    for n in re.findall(r"^theorem stableStem_(\d+) ", text, re.M):
        assert conclusion(text, f"stableStem_{n} ") == (
            conclusion(entries, "classical_stable_pi_85 :")
            if n == "85"
            else conclusion(tables, f"iwx_stable_stems_20_90.k{n} :")
        )
    # the stems whose 2-primary group is in CompleteStems.lean
    text = (folder / "Theory/Conditional/WholeStemsLow.lean").read_text(
        encoding="utf-8"
    )
    complete = COMPLETE.read_text(encoding="utf-8")
    low = re.findall(r"^theorem stableStem_(\d+) ", text, re.M)
    assert low == re.findall(r"^theorem twoPrimary_stem(\d+) ", complete, re.M)
    assert len(low) == 65
    for n in low:
        name = re.findall(
            rf"whole stem \$`{n}`\*, the statement\s+of\s+`(.*?)`", text
        )[0]
        assert conclusion(text, f"stableStem_{n} ") == conclusion(
            entries if name.startswith("classical") else tables, f"{name} :"
        )
    text = (folder / "Theory/Conditional/TwoPrimary71.lean").read_text(
        encoding="utf-8"
    )
    assert conclusion(text, "stableStem_71") == conclusion(
        entries, "classical_stable_pi_71_lwx :"
    )
    top = (folder / "Theory/Conditional/TopCellStems.lean").read_text(
        encoding="utf-8"
    )
    for n in (70, 82, 90, 91, 92, 97):
        name = f"classical_stable_pi_{n}_{'bix' if n == 82 else 'lwx'}"
        assert name in top
        assert conclusion(top, f"stableStem_{n} ") == conclusion(
            entries, f"{name} :"
        )


def test_the_unstable_groups_are_the_2_parts_of_the_table_of_toda() -> None:
    """The conclusion of unstable_stems_three_four against toda_unstable_table (ClassicalUnstable/Tables.lean)."""
    folder = ROOT / "lean/AtlasOfSpheres"
    text = (folder / "Theory/Conditional/UnstableStems.lean").read_text(
        encoding="utf-8"
    )
    text = text[text.index("theorem unstable_stems_three_four") :]
    ours = {
        (int(n), int(i)): sorted(int(x) for x in re.findall(r"ZMod (\d+)", g))
        for n, i, g in re.findall(
            r"SpherePi (\d+) (\d+)\)\)( ≃\+ [^)]*)?\)", text
        )
    }
    table = (folder / "ClassicalUnstable/Tables.lean").read_text(
        encoding="utf-8"
    )
    assert len(ours) == 6
    for (n, i), group in ours.items():
        entry = re.findall(rf"SpherePi {n} {i}\) ≃\+ (.*?)\) := by", table)
        assert len(entry) == 1
        orders = [int(x) for x in re.findall(r"ZMod (\d+)", entry[0])]
        assert group == sorted(x & -x for x in orders if x % 2 == 0)


def test_the_cards_of_the_hypotheses_are_up_to_date() -> None:
    subprocess.run(
        [sys.executable, ROOT / "scripts/conditional_cards.py"], check=True
    )


# Fields of the structures for the stems 86 to 106 that need no card: spectral sequences, groups,
# maps and elements that the other fields speak about, and the general facts of the cards
# `convergence` (finite filtrations and pages, one spectral sequence for two stems).
DATA_FIELDS = set(
    re.findall(
        r"\S+",
        """A B C D E K M M' N P R S S' T c e g h i i' j q u y σ ν nuTilde lift double equiv
        E_eq EM_eq raises finite_A finite_B finite_C finite_M finite_M' finite_S finite_S'
        finite_T finite_two finite_106 finite_107 finite_M_106 L U W f p r t x η η' raises_L
        groupT Y φ toW ν' H exact_E exact_H exact_P finite_L finite_N finite_T_94 finite_92 finite_93 finite_95
        P Q R θ θ' w x' z bracket β ν finite_105 δ d v a α ε theta b""",
    )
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
        ("TwoPrimary109.lean", "OverC"),
        ("RankTable.lean", "Holds"),
        ("RankTable.lean", "Extensions"),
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
    assert {
        "RangeInputs.killed",
        "RangeInputs.cyclic",
        "RangeInputs.cyclic_141",
    } <= cards
    assert {
        "rest108",
        "lifts108",
        "D9Zero",
        "Stem108Two.ten",
        "Stem108Two.card_moore",
        "Stem108Two.diff_moore",
        "DoublingStep",
        "DoublingStep.reads",
        "DoublingStep.lifts",
        "rows109",
        "HasRowsExcept",
        "LiftMap",
        "lifts109",
        "Stem109Two.diff_108",
        "Stem109Two.tower",
        "HasOddPart.odd",
        "Lifts.lifts",
        "Hypotheses.tower",
        "Lifts.two_q",
        "Stem98Two",
        "table98Seven",
        "Stem104Two.cases",
        "Stem104Two.ten",
        "Stem123Two",
        "Stem124Two.mem",
        "Stem124Two.lifts",
        "Stem124Two.fourteen",
        "Stem124Two.fifteen",
        "Stem124Two.nineteen",
        "Stem124TwoNine.nine",
        *(f"table{n}" for n in TOP_CELL),
        *(f"jTable{n}" for n in J_STEMS),
        "Splitting.e_top",
        "Splitting.jTower",
        "mapTable66",
        "mapTable72",
        "table23",
        "table74",
        "table78",
        "table81",
        "table85",
    } <= cards
    # the stems 86 to 106: a field with a type of its own is data, the others are statements
    for file, structures in [
        (
            "TwoPrimary105.lean",
            ["Stem98", "CSigmaLift", "SigmaMultiple", "Stem105Two"],
        ),
        ("TwoPrimary106.lean", ["Stem106Two"]),
        ("TwoPrimary94.lean", ["Stem94Two"]),
        ("TwoPrimary93.lean", ["ThetaBracket", "Stem93Two"]),
        ("TwoPrimary102.lean", ["Stem102Two"]),
        ("TwoPrimary96.lean", ["Stem96Two"]),
        ("TwoPrimary86.lean", ["Stem86Two"]),
        ("TwoPrimary101.lean", ["Stem101Two"]),
        ("TwoPrimary101Whole.lean", ["ToW", "Stem101TwoWhole"]),
        ("UnstableStems.lean", ["EHPAt", "EdgeSequence", "Inputs"]),
        ("TwoPrimary23.lean", ["Stem23Two"]),
        ("TwoPrimary45.lean", ["Stem45Two"]),
        ("TwoPrimary71.lean", ["Stem71Two"]),
        (
            "TwoPrimaryTwoTowers.lean",
            ["Stem74Two", "Stem78Two", "Stem81Two", "Stem85Two"],
        ),
    ]:
        shown = {
            x.split("#")[1]
            for r in yaml.safe_load(text)["inputs"]
            for x in [r["lean"], *r.get("with", [])]
        }
        source = (folder / file).read_text(encoding="utf-8")
        for structure in structures:
            body = source[source.index(f"structure {structure} ") :]
            body = body[: body.index("\n\n")]
            fields = set(re.findall(r"^  (\w+'?) :", body, re.M))
            missing = {
                f for f in fields if f"{structure}.{f}" not in shown
            } - DATA_FIELDS
            assert not missing, (structure, missing)


def test_the_double_in_the_stem_85_is_left_in_the_cofibre_of_tau() -> None:
    """Stem85Two.f_two_y: in the stem 85 and the weight 44 of the table of the cofibre of tau the class in filtration
    14 is left, and it is h_0 times a class that is left in filtration 13. That the group is killed by 4 is not tested."""
    rows = json.loads(
        (ROOT / "data/ext/mod-tau-2.json").read_text(encoding="utf-8")
    )["rows"]
    hit = {r[8] for r in rows if r[8] is not None}
    left = [
        i
        for i, r in enumerate(rows)
        if (r[0], r[2]) == (85, 44) and r[8] is None and i not in hit
    ]
    assert [rows[i][1] for i in left] == [6, 10, 13, 13, 14]
    assert [
        (rows[i][1], rows[j][1]) for i in left for j in rows[i][4] if j in left
    ] == [(13, 14)]


def test_the_overview_of_all_stems_is_that_of_the_lean_files() -> None:
    """§24 of research/conditional-stems.md: which stems have a theorem on the whole group, which only at 2."""
    whole: dict[int, str] = {}
    two: set[int] = set()
    for file in (ROOT / "lean/AtlasOfSpheres/Theory/Conditional").glob(
        "*.lean"
    ):
        text = file.read_text(encoding="utf-8")
        for n in re.findall(r"^theorem stableStem_(\d+)\s", text, re.M):
            whole[int(n)] = file.name
        two |= {
            int(n)
            for n in re.findall(
                r"^theorem twoPrimary_(?:stem|stableStem_)(\d+)\s", text, re.M
            )
        }
    note = (ROOT / "research/conditional-stems.md").read_text(encoding="utf-8")
    note = note[note.index("## 24.") : note.index("## 25.")]
    shown: dict[int, str] = {}
    only_two: set[int] = set()
    for stems, what, files in re.findall(
        r"^\| (\d[^|]*) \| ([^|]*) \| ([^|]*) \|$", note, re.M
    ):
        if what.startswith("nothing"):
            continue
        numbers = [int(x) for x in re.findall(r"\d+", stems)]
        if stems.startswith("1 to 62"):
            numbers = sorted(set(range(1, 63)) - {23, 45, 47, 51}) + numbers[6:]
        if what == "the whole group":
            for n in numbers:
                shown[n] = files
        else:
            only_two |= set(numbers)
    assert shown.keys() == whole.keys()
    assert all(whole[n] in shown[n] for n in whole)
    assert only_two == two - whole.keys()
    assert set(range(1, 99)) <= whole.keys() | two
    assert f"{len(whole)} stems have a theorem on the whole group" in note
    assert len(only_two) == 9
    # the numbers in the section on /lean/
    page = (ROOT / "web/site/pages/lean.mjs").read_text(encoding="utf-8")
    assert (
        f"CONDITIONAL = {{ whole: {len(whole)}, onlyAtTwo: {len(only_two)}, "
        "all: 98 }" in page
    )


def test_the_four_groups_of_the_stem_95_are_those_of_the_entry() -> None:
    """TwoPrimary95.lean against the note of classical_stable_pi_95_two_primary_order."""
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimary95.lean"
    ).read_text(encoding="utf-8")
    text = text[text.index("theorem twoPrimary_stableStem_95_or") :]
    text = text[: text.index("H.exists_addEquiv")]
    ours = set()
    for group in re.findall(r"Nonempty \(K ≃\+(.*?)\)\)\)", text, re.S):
        found = Counter[int]()
        for n, base, power in re.findall(
            r"Fin (\d+) → ZMod (?:\((\d+) \^ (\d+)|2)", group
        ):
            found[int(power) if base else 1] += int(n)
        ours.add(tuple(sorted(found.elements())))
    assert "≃+ K × ZMod 64)" in text
    entry = next(
        e
        for e in yaml.load(
            (ROOT / "data/atlas.yaml").read_text(encoding="utf-8"),
            Loader=yaml.CSafeLoader,
        )["entries"]
        if e["id"] == "classical_stable_pi_95_two_primary_order"
    )
    note = entry["value"]["bounds"]["note"]
    powers = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")
    listed = set()
    for group in note[note.index("one of") + 6 :].split(","):
        found = Counter[int]()
        for order, n in re.findall(r"ℤ/(\d+)\)?([⁰¹²³⁴⁵⁶⁷⁸⁹]*)", group):
            found[int(order).bit_length() - 1] += int(n.translate(powers) or 1)
        listed.add(tuple(sorted(found.elements())))
    assert "ℤ/64" in note
    assert len(ours) == 4
    assert all(sum(x) == 10 for x in ours)
    assert ours == listed


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_doubles_in_the_stem_95_are_in_the_data_set() -> None:
    """The rows for the elements a, c, D and β of TwoPrimary95.lean."""
    stem, two = data_set()
    # no target, and a jump at least into the filtration 11
    for s, base, jump in [(5, "0", 6), (6, "0", 5), (7, "1", 4)]:
        assert two["2", 95, s, base] == ("[NULL]", 10000 - jump)
        assert s + jump == 11
    # the lines of h_2 g_3 and h_1 x_{94,8} are open, so there is no row for them
    assert ("2", 95, 5, "1") not in two
    assert ("2", 95, 9, "0") not in two
    # the image of J goes to filtrations of the stem 102 in which nothing is left
    assert [(s, x) for s, _, x, _ in stem("S0", 102) if s >= 44] == [
        (48, 4),
        (49, 2),
        (50, 2),
    ]


def order_lists(name: str) -> list[tuple[int, ...]]:
    """A list of TwoPrimaryOrders.lean."""
    text = (
        ROOT / "lean/AtlasOfSpheres/Theory/Conditional/TwoPrimaryOrders.lean"
    ).read_text(encoding="utf-8")
    block = text[text.index(f"def {name} ") :].split("\n\n")[0]
    return [
        tuple(int(x) for x in row.split(","))
        for row in re.findall(r"\((\d+(?:, \d+)+)\)", block)
    ]


def test_the_bounds_for_the_orders_contain_those_of_the_atlas() -> None:
    """The ranges of the atlas use more, so they lie inside those of the conditional theorems."""
    ranges = {
        n: (low, high)
        for n, low, high in json.loads(
            (ROOT / "data/ext/stem-ranges-lwx-2.json").read_text(
                encoding="utf-8"
            )
        )["rows"]
    }
    table = {n: (a, b) for n, a, b in order_lists("orderBounds")}
    settled = {n: (a, b) for n, a, b in order_lists("settledBounds")}
    capped = {n: (a, b) for n, a, b in order_lists("cappedBounds")}
    assert list(table) == list(settled) == list(capped) == list(range(91, 125))
    better = {}
    for n, (low, high) in ranges.items():
        if n in table:
            assert table[n][0] <= settled[n][0] <= capped[n][0] <= low, n
            assert high <= capped[n][1] <= settled[n][1] <= table[n][1], n
            if capped[n] != (low, high):
                better[n] = (capped[n], (low, high))
    # the five differentials of research/stems-push.md §22 are hypotheses of the fourth theorem only
    assert better == {
        113: ((7, 10), (7, 8)),
        114: ((6, 11), (6, 8)),
        115: ((12, 14), (12, 13)),
        124: ((5, 7), (6, 7)),
    }
    narrow = {n: (a, b) for n, a, b in order_lists("narrowBounds")}
    assert narrow == {n: ranges[n] for n in range(91, 128)}
    # §25 has the stems without a theorem on the group
    note = (ROOT / "research/conditional-stems.md").read_text(encoding="utf-8")
    span = r" (\d+) to (\d+) \|"
    text = note[note.index("## 25.") :]
    rows = re.findall(rf"^\| (\d+) \|{span * 4}$", text, re.M)
    assert [tuple(map(int, row)) for row in rows] == [
        (n, *table[n], *settled[n], *capped[n], *narrow[n])
        for n in [99, 100, 103, 104, 107, *range(111, 125)]
    ]
    rows = re.findall(rf"^\| (\d+) \| – \| – \| – \|{span}$", text, re.M)
    assert [tuple(map(int, row)) for row in rows] == [
        (n, *narrow[n]) for n in (125, 126, 127)
    ]


# the open lines that `settledCounts` settles: stem, filtration, basis; True for a differential
SETTLED_LINES = {
    (92, 4, "0"): True,
    (95, 5, "1"): False,
    (95, 9, "0"): False,
    (96, 5, "0"): False,
    (96, 8, "0"): False,
    (99, 7, "0"): True,
    (101, 7, "0"): False,
    (102, 30, "0"): True,
    (103, 7, "0"): False,
    (103, 9, "0"): False,
    (106, 6, "0"): False,
    (108, 7, "0"): True,
    (109, 5, "0"): True,
    (113, 10, "0"): True,
    (120, 16, "0,1"): False,
    (121, 16, "1"): True,
}
# those that `narrowCounts` settles beside them
NARROW_LINES = SETTLED_LINES | {
    (114, 6, "0"): True,
    (114, 12, "0"): True,
    (115, 6, "0"): True,
    (125, 9, "3"): False,
    (126, 2, "0"): False,
    (126, 6, "0"): True,
    (126, 21, "0"): True,
    (127, 3, "0"): False,
    (127, 8, "1"): False,
    (128, 2, "0"): False,
    (128, 11, "0"): False,
    (128, 11, "1"): False,
    (128, 12, "1"): False,
    (128, 12, "2"): False,
}


@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_counts_for_the_orders_are_those_of_the_data_set() -> None:
    """The four numbers for each stem in the two lists of TwoPrimaryOrders.lean."""
    stem, _ = data_set()
    met = set()
    for (n, lines, known, open_), (n2, lines2, known2, open2) in zip(
        order_lists("orderCounts"), order_lists("settledCounts"), strict=True
    ):
        levels = [(level, to) for _, _, level, to in stem("S0", n)]
        assert lines == lines2 == len(levels)
        assert known == sum(x > 5000 and to != "[NULL]" for x, to in levels)
        left = {
            (n, s, base)
            for s, base, level, to in stem("S0", n)
            if to == "[NULL]" and 5000 < level != 9000
        }
        assert open_ == len(left)
        here = left & SETTLED_LINES.keys()
        met |= here
        assert n2 == n
        assert known2 == known + sum(SETTLED_LINES[x] for x in here)
        assert open2 == open_ - len(here)
    assert met == SETTLED_LINES.keys()
    assert [n for n, *_ in order_lists("narrowCounts")] == [*range(91, 129)]
    for n, lines, known, _ in order_lists("narrowCounts"):
        rows = stem("S0", n)
        assert lines == len(rows)
        open_lines = {
            (n, s, base)
            for s, base, x, to in rows
            if to == "[NULL]" and x > 5000
        }
        settled = {x for x in NARROW_LINES if x[0] == n}
        assert settled <= open_lines
        assert known == sum(NARROW_LINES[x] for x in settled) + sum(
            x > 5000 and to != "[NULL]" for _, _, x, to in rows
        )


# classes that tmf sees, so no differential hits them (one in each place)
SEEN_BY_TMF = {
    *((100, 20), (105, 21), (105, 53), (106, 54), (110, 22), (113, 57)),
    *((114, 58), (117, 21), (121, 61), (122, 62), (125, 25)),
}


@pytest.mark.parametrize(
    ("name", "lines"),
    [("cappedCounts", SETTLED_LINES), ("narrowCounts", NARROW_LINES)],
)
@pytest.mark.skipif("LWX_DIR" not in os.environ, reason="needs the data set")
def test_the_caps_for_the_orders_count_the_targets(
    monkeypatch: pytest.MonkeyPatch,
    name: str,
    lines: dict[tuple[int, int, str], bool],
) -> None:
    """The last number of the two lists with caps: how many open lines of a stem can have targets of their own in the stem below."""
    monkeypatch.syspath_prepend(str(ROOT / "scripts/tables"))
    ranges = importlib.import_module("ext_published_ranges")
    stem, _ = data_set()

    def left(n: int) -> tuple[list[int], list[tuple[int, int]]]:
        """The filtrations of the permanent lines, and the open lines with their first page."""
        rows = [
            (s, base, 10000 - level)
            for s, base, level, to in stem("S0", n)
            if to == "[NULL]" and level > 5000
        ]
        return (
            [
                s
                for s, b, r in rows
                if r == 1000 or lines.get((n, s, b)) is False
            ],
            [
                (s, r)
                for s, b, r in rows
                if r != 1000 and (n, s, b) not in lines
            ],
        )

    for n, _, _, cap in order_lists(name):
        permanent, below = left(n - 1)
        _, open_lines = left(n)
        # one class less where the image of J, tmf or an argument on the weights keeps one
        kept = {
            *ranges.image_of_j(n - 1),
            *(s for k, s in ranges.NOT_HIT if k == n - 1),
            *(s for k, s in SEEN_BY_TMF if k == n - 1),
        }
        for s in kept:
            if s in permanent:
                permanent.remove(s)
            else:  # (126,17) and (126,18), open lines that nothing hits
                below = [x for x in below if x[0] != s]
        for (k, s), length in ranges.SETTLED.items():
            settled = any(lines.get((k, s, b)) for b in ("0", "1"))
            if k == n and settled and s + length in permanent:
                permanent.remove(s + length)
        places = sorted(permanent + [s for s, _ in below])
        found = 0
        for least in sorted((s + r for s, r in open_lines), reverse=True):
            target = next((t for t in places if t >= least), None)
            if target is not None:
                places.remove(target)
                found += 1
        assert found == cap, n
