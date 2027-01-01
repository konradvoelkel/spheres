"""Bounds for the 2-primary orders of pi_{n+s}(S^n) above stem 50.

    uv run python scripts/stems/unstable_further.py DIR STEM OUT

DIR holds the tables and `pages.csv` of `programs/unadams`, computed to stem +
filtration at least 90 for STEM = 56 (the run goes to
STEM + 2). The bounds are those of `Late` in
`unstable_propagation`, which hold against differentials of every length, run
up to STEM instead of 50. Of the atlas only the stable groups are given; every
other 2-primary group and order bound of the atlas in these stems is compared
with the result. proofs/unstable-groups.md §31.
"""

import csv
import sys
from pathlib import Path

import unstable_propagation as up

sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parents[2]


def main() -> None:
    folder, stem, out = Path(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3])
    # the module is written for stems up to 50; LAST is one more. Two stems
    # beyond STEM are taken along, for what maps into them from STEM
    up.TOP_STEM, up.LAST = stem + 2, stem + 3
    tables = load_plain(ROOT / "data" / "atlas.yaml")["tables"]
    known = up.atlas_groups(tables, derived=False)
    known |= up.atlas_groups(tables, derived=True)
    plain = [t for t in tables if t.get("conclusion") != "atlas"]
    given = up.atlas_groups(plain, derived=False)
    given |= up.atlas_groups(plain, derived=True)
    given = {c: g for c, g in given.items() if c[0] >= c[1] + 2}
    _, late = up.run(folder, given, {})
    orders = {
        c: x
        for c, x in late.orders.items()
        if 2 <= c[0] <= c[1] + 2 and not up.infinite(c)
    }

    outside: list[tuple[up.Cell, object]] = [
        (c, sum(g))
        for c, g in known.items()
        if c in orders and not orders[c].low <= sum(g) <= orders[c].high
    ]
    for table in tables:
        for cell in table.get("cells", []):
            value = cell.get("value")
            bound = isinstance(value, dict) and value.get("bounds", {}).get(
                "order"
            )
            if not bound or bound.get("p") != 2:
                continue
            n = cell["target"]["n"]
            s = cell["source"]["i"] - n
            if x := orders.get((min(n, s + 2), s)):
                low, high = bound.get("log_min", 0), bound.get("log_max", 10**6)
                if x.high < low or x.low > high:
                    outside.append(((n, s), (low, high)))
    for s in range(51, stem + 1):
        cells = [x for c, x in orders.items() if c[1] == s]
        exact = sum(x.low == x.high for x in cells)
        print(f"stem {s}: {len(cells)} groups, {exact} exact orders")
    print("outside the atlas:", outside)

    with out.open("w", encoding="utf-8", newline="") as file:
        rows = csv.writer(file, lineterminator="\n")
        rows.writerow(["sphere", "stem", "log2_order_min", "log2_order_max"])
        for (n, s), x in sorted(orders.items(), key=lambda i: i[0][::-1]):
            if 50 < s <= stem:
                rows.writerow([n, s, x.low, x.high])


if __name__ == "__main__":
    main()
