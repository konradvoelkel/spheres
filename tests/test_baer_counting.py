"""The twelve notes that narrow Baer's orders (table `baer_orders_stems_33_50`): each counted again from the orders in the atlas.

Exponents e of the order 2^e of the 2-primary part. A sum adds them; A -> B -> C exact at B gives e(B) <= e(A) + e(C); and for
A -> B -> C exact at B, e(A) >= e(B) - e(C).
"""

import re
from pathlib import Path

from atlas.loader import load_plain

ATLAS = Path(__file__).resolve().parent.parent / "data" / "atlas.yaml"

Range = tuple[int, int]

# groups of the atlas outside Baer's stems, by (n, i): the exponent of the 2-primary part
SMALLER = {
    (15, 45): 8,  # stem 30
    (15, 46): 11,  # stem 31
    (17, 46): 2,  # stem 29
    (41, 71): 1,  # stem 30, stable
    (43, 72): 0,  # stem 29, stable
}


def test_the_twelve_narrowed_orders() -> None:
    tables = load_plain(ATLAS)["tables"]
    (table,) = [t for t in tables if t["id"] == "baer_orders_stems_33_50"]
    e: dict[tuple[int, int], Range] = {k: (v, v) for k, v in SMALLER.items()}
    notes = {}
    for c in table["cells"]:
        b = c["value"]["bounds"]
        key = (c["target"]["n"], c["source"]["i"])
        e[key] = (b["order"]["log_min"], b["order"]["log_max"])
        if "note" in b:
            notes[key] = b["note"]

    def total(*keys: tuple[int, int]) -> Range:
        return sum(e[k][0] for k in keys), sum(e[k][1] for k in keys)

    def cut(key: tuple[int, int], lo: int, hi: int) -> Range:
        assert max(e[key][0], lo) <= min(e[key][1], hi)
        return max(e[key][0], lo), min(e[key][1], hi)

    got = {(2, 52): cut((2, 52), *e[3, 52])}
    for i in (48, 49, 53, 54):
        got[4, i] = cut((4, i), *total((3, i - 1), (7, i)))
    for i in (45, 46):
        got[8, i] = cut((8, i), *total((7, i - 1), (15, i)))
    got[8, 44] = cut((8, 44), 0, total((17, 46), (9, 45))[1])
    got[6, 55] = cut((6, 55), 0, total((5, 54), (11, 55))[1])
    got[13, 61] = cut((13, 61), e[14, 62][0] - e[27, 62][1], 99)
    got[21, 70] = cut((21, 70), 0, total((43, 72), (22, 71))[1])
    got[20, 69] = cut((20, 69), 0, e[41, 71][1] + got[21, 70][1])

    assert set(got) == set(notes)
    for key, (lo, hi) in got.items():
        assert (lo, hi) != e[key]
        said = [int(x) for x in re.findall(r"2\^\{?(\d+)\}?\$", notes[key])]
        assert said == ([lo] if lo == hi else [lo, hi]), key
