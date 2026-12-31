"""The twelve orders that narrow Baer's, each counted again from the orders in the atlas: three are in table `baer_orders_narrowed_stems_36_50`, nine are orders of groups in `unstable_groups_stems_33_50`.

Exponents e of the order 2^e of the 2-primary part. A sum adds them; A -> B -> C exact at B gives e(B) <= e(A) + e(C); and for
A -> B -> C exact at B, e(A) >= e(B) - e(C).
"""

import re
from pathlib import Path

from atlas.candidates import ranked
from atlas.loader import load_plain
from atlas.model import Atlas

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
# Baer's ranges where the atlas now has the group (his Tables 2 and 3)
RANGES = {
    (8, 44): (3, 5),
    (8, 45): (9, 12),
    (8, 46): (17, 19),
    (21, 70): (5, 6),
    (2, 52): (5, 6),
    (4, 49): (12, 13),
    (4, 53): (11, 12),
    (4, 54): (14, 17),
    (20, 69): (6, 7),
}


def test_the_twelve_narrowed_orders() -> None:
    tables = {t["id"]: t for t in load_plain(ATLAS)["tables"]}
    narrowed = tables["baer_orders_narrowed_stems_36_50"]
    assert narrowed["conclusion"] == "atlas"
    e: dict[tuple[int, int], Range] = {k: (v, v) for k, v in SMALLER.items()}

    def orders(table: str) -> dict[tuple[int, int], Range]:
        return {
            (c["target"]["n"], c["source"]["i"]): (o["log_min"], o["log_max"])
            for c in tables[table]["cells"]
            for o in [c["value"]["bounds"]["order"]]
        }

    e |= orders("baer_orders_stems_33_50")
    # the groups found from Baer's data: outside RANGES the orders used here
    # are his
    for c in (
        *tables["unstable_last_page_groups_stems_36_45"]["cells"],
        *tables["unstable_compared_groups_stems_34_49"]["cells"],
        *tables["unstable_groups_stems_33_50"]["cells"],
    ):
        log = sum(
            int(m[2] or 1) * int(m[1]).bit_length() - int(m[2] or 1)
            for m in re.finditer(r"Z/(\d+)\)?(?:\^(\d+))?", c["value"]["plain"])
        )
        e[c["target"]["n"], c["source"]["i"]] = (log, log)
    settled = {k: e[k] for k in RANGES}
    e |= RANGES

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

    # (8, 44) was left between 2^3 and 2^4; its group has order 2^4
    assert got.pop((8, 44)) == (3, 4) and settled.pop((8, 44)) == (4, 4)
    narrowed_orders = orders("baer_orders_narrowed_stems_36_50")
    # pi_55(S^6) is sharper than this counting: our own pages fix it at its
    # lower end (proofs/unstable-groups.md, 29)
    assert got[6, 55] == (10, 12) and narrowed_orders.pop((6, 55)) == (10, 10)
    assert got == settled | narrowed_orders | {(6, 55): (10, 12)}
    for key, (lo, hi) in got.items():
        assert (lo, hi) != e[key]
    # each note names Baer's range
    for c in narrowed["cells"]:
        lo, hi = e[c["target"]["n"], c["source"]["i"]]
        said = c["value"]["bounds"]["note"].rsplit("Baer", 1)[1]
        assert f"between $2^{{{lo}}}$ and $2^{{{hi}}}$" in said


def test_the_narrower_order_is_the_one_shown() -> None:
    """Of two items that state an order on one cell the narrower one comes first (SPEC §3.5), the wider one stays beside it."""
    A = Atlas(load_plain(ATLAS))
    seen = 0
    for (atlas, _, _), slot in A.resolve(A.candidates()).items():
        if atlas != "classical_unstable":
            continue
        for base in slot["pick"]:
            widths = [
                o["log_max"] - o.get("log_min", 0)
                for i in ranked(slot["cands"], base)
                if (o := (slot["cands"][i].bounds or {}).get("order"))
                and "log_max" in o
            ]
            assert widths[:1] == sorted(widths)[:1]
            seen += len(widths) > 1
    assert seen >= 3
