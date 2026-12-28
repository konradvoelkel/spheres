"""What the last page says of the groups of the atlas: our data against Baer's.

    uv run python scripts/tables/unstable_compare_sources.py DIR HIS

DIR holds the tables of our own programs (`unstable_own`), HIS is Baer's
unpacked archive adams-ehp-v1.0.0 (doi 10.5281/zenodo.22820890). The bases
differ; so in each cell (n, s) of the tables in TABLES this compares what does
not depend on them: the dimension in each filtration, the ranks of h0, of E, H
and P from and to the cell, and the bounds for the order that the exact
sequences give (`Late`). Prints the cells where something differs, and the
orders of the atlas that our bounds exclude, or do not reach.
"""

import sys
from collections import Counter, defaultdict
from collections.abc import Hashable
from pathlib import Path

import unstable_propagation as up
from unstable_pages import rref

TABLES = (
    "unstable_groups_stems_33_50",
    "unstable_last_page_groups_stems_36_45",
    "unstable_compared_groups_stems_34_49",
    "baer_order_two_stems_36_48",
    "exact_orders_stems_34_50",
    "baer_orders_stems_33_50",
    "baer_orders_narrowed_stems_36_50",
)

type Shape = dict[up.Cell, Counter[Hashable]]


def shape(pages: up.Archive, maps: up.Maps) -> Shape:
    out: Shape = defaultdict(Counter)
    for t, basis in pages.reps.items():
        if basis:
            out[up.cell(t)]["dimension", t[2], len(basis)] += 1
    for t, matrix in maps.h0.items():
        if rank := len(rref(matrix)):
            out[up.cell(t)]["h0", t[2], rank] += 1
    for m in maps.maps:
        if m.name[0] in "EHP" and (rank := len(rref(m.matrix))):
            for c in {up.cell(m.source), up.cell(m.target)}:
                out[c][m.name[0], m.source, m.target, rank] += 1
    return out


def bounds(x: up.Range) -> tuple[int, int]:
    return x.low, x.high


def main() -> None:
    sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
    from atlas.loader import load_plain

    data = Path(__file__).resolve().parents[2] / "data"
    tables = {t["id"]: t for t in load_plain(data / "atlas.yaml")["tables"]}
    given = up.atlas_groups(tables.values(), derived=False)
    shapes, orders = [], []
    for root in map(Path, sys.argv[1:3]):
        pages = up.read_pages(root)
        maps = up.Maps(pages)
        shapes.append(shape(pages, maps))
        orders.append(up.Late(pages, maps, given).orders)
    ours, his = shapes
    for name in TABLES:
        print(name, len(tables[name]["cells"]))
        count: Counter[str] = Counter()
        for x in tables[name]["cells"]:
            n = x["target"]["n"]
            c = up.stable((n, x["source"]["i"] - n))
            a, b = (bounds(o[c]) for o in orders)
            page = "same page" if ours[c] == his[c] else "page differs"
            order = "same bounds" if a == b else "other bounds"
            limits = x["value"].get("bounds", {}).get("order")
            if limits:
                low, high = limits["log_min"], limits["log_max"]
            else:
                low = high = sum(dict(up.two_primary(tables[name]))[c])
            if a[1] < low or high < a[0]:
                fits = "EXCLUDED"
            elif low <= a[0] and a[1] <= high:
                fits = "reached"
            else:
                fits = "not reached"
            count[f"{page}, {order}, {fits}"] += 1
            if ours[c] != his[c] or a != b or fits != "reached":
                print(
                    f"  {c} 2^{low}..{high}; ours {a}, his {b}; {fits};",
                    *sorted(map(str, (ours[c] - his[c]).elements())),
                    "|",
                    *sorted(map(str, (his[c] - ours[c]).elements())),
                )
        for text, k in count.most_common():
            print(f"  {k} {text}")


if __name__ == "__main__":
    main()
