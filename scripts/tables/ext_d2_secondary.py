"""Our d_2 against the output of the secondary Steenrod algebra program (D. Chua, Zenodo 4766457 and 6329875).

    uv run python scripts/tables/ext_d2_secondary.py --ledger OUT/ledger.csv --secondary DIR [--reference DIR2] [--last 112]

DIR holds `num_gens*`, `filtration_one*` and `d2*` of one of the data sets, in its own basis of Ext at 2. `--ledger` is the
one of `scripts/stems/cofibre_transport.py`, as for `ext_d2_compare.py`, whose comparison this reuses: ranks in every
bidegree, then one change of basis that respects the products with h_0 to h_7. `--reference` (Zenodo 8021736) compares
the ranks of the two published sides with each other. A comparison, no table."""

from __future__ import annotations

import argparse
import re
from collections import defaultdict
from pathlib import Path

from ext_d2_compare import (
    STEM,
    TABLE,
    TOP,
    ChangeOfBasis,
    Side,
    compare,
    ours,
    published,
    rank,
)

LINE = re.compile(r"(d_2|h_\d) x_\((\d+), (\d+), (\d+)\) = \[(.*)\]")


def vector(cell: str) -> int:
    """`1, 0, 1`: a list of coefficients."""
    return sum(int(x) << i for i, x in enumerate(re.findall(r"\d", cell)))


def one(folder: Path, stem: str) -> Path:
    found = sorted(folder.glob(stem + "*"))
    if len(found) != 1:
        raise SystemExit(f"{folder}: not one file {stem}*")
    return found[0]


def secondary(folder: Path, last: int) -> Side:
    out = Side()
    computed: set[tuple[int, int]] = set()
    for line in one(folder, "num_gens").read_text().splitlines():
        n, f, size = map(int, line.split(","))
        if n <= last and f <= TOP:
            computed.add((n, f))
            if size:
                out.dim[n, f] = size
    for (n, f), size in list(out.dim.items()):
        for i, s in enumerate(STEM):  # a product that is left out is zero
            if (n + s, f + 1) in computed:
                out.h[i, (n, f)] = dict.fromkeys(range(size), 0)
        if (n - 1, f + 2) in computed:  # elsewhere d_2 is not known
            out.d2[n, f] = dict.fromkeys(range(size), 0)
    # the products and d_2 were computed to a lower filtration than the dimensions
    top = max(
        int(m)
        for m in re.findall(
            r"x_\(\d+, (\d+),", one(folder, "filtration_one").read_text()
        )
    )
    out.h = defaultdict(
        dict, {k: v for k, v in out.h.items() if k[1][1] <= top}
    )
    out.d2 = defaultdict(dict, {x: v for x, v in out.d2.items() if x[1] <= top})
    for stem in ("filtration_one", "d2"):
        for line in one(folder, stem).read_text().splitlines():
            m = LINE.fullmatch(line)
            if not m:
                raise SystemExit(f"{stem}: {line!r}")
            x, e = (int(m[2]), int(m[3])), int(m[4])
            rows = (
                out.d2.get(x)
                if m[1] == "d_2"
                else out.h.get((int(m[1][2:]), x))
            )
            if rows is not None:
                rows[e] = vector(m[5])
    return out


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--ledger", type=Path)
    ap.add_argument("--secondary", type=Path, required=True)
    ap.add_argument("--reference", type=Path)
    ap.add_argument("--last", type=int, default=112)
    args = ap.parse_args()
    b = secondary(args.secondary, args.last)
    if args.reference:
        c = published(args.reference, args.last)
        both = [
            x
            for x, rows in b.d2.items()
            if c.dim.get(x) and c.dim.get((x[0] - 1, x[1] + 2))
        ]
        print(
            f"published sides: {sum(c.dim.get(p) == n for p, n in b.dim.items())} of {len(b.dim)} dimensions equal, "
            f"rank of d_2 differs in {[x for x in both if rank(b.d2[x].values()) != rank(c.d2[x].values())]} of {len(both)} bidegrees"
        )
    if not args.ledger:
        return
    a = ours(TABLE, args.ledger, args.last)
    for p in list(a.dim):  # only what the data set computed
        if p not in b.dim:
            del a.dim[p]
    for p in list(a.d2):
        if p not in b.d2:
            del a.d2[p]
    a.h = defaultdict(dict, {k: v for k, v in a.h.items() if k in b.h})
    found = compare(a, b)
    for key, places in found.items():
        shown = places if len(places) <= 12 or "different" in key else "..."
        print(f"{key}: {len(places)} {shown}")
    for with_d2 in (False, True):
        c2 = ChangeOfBasis(a, b, with_d2)
        print(
            f"change of basis, d_2 {'included' if with_d2 else 'left out'}: consistent {c2.consistent}, no invertible map in {c2.solve()}"
        )


if __name__ == "__main__":
    main()
