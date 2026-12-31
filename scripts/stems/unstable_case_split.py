"""Shorter lists of candidates for the open unstable groups, 33 ≤ s ≤ 50, whose
order is known: each candidate is assumed to be the group, the propagation of
unstable_propagation.py is run with it, and it is rejected if that ends in a
contradiction. The candidates before this are what the bounds of one run leave.

    uv run python scripts/stems/unstable_case_split.py DIR [--jobs 4]
        [--drop N,S ...] [--out FILE]

DIR is Baer's unpacked archive adams-ehp-v1.0.0, or the tables of our own
programs. The groups and the exact orders come from data/atlas.yaml. The groups
of WITHHELD are not given: they rest on one program only. `--drop` leaves a cell
out of the pages altogether; lists that get longer then depend on it. Lists of
more than MOST candidates are left as they are. About half an hour on four
processes.
"""

import argparse
import json
import multiprocessing
import sys
from collections import defaultdict
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

import unstable_propagation as up

DATA = Path(__file__).resolve().parents[2] / "data"
# given to no run here; see proofs/unstable-groups.md, 26
WITHHELD: tuple[up.Cell, ...] = ((25, 42),)
MOST = 60

type Pages = Mapping[up.Cell, up.Rows]
type Run = tuple[
    Pages,
    Mapping[up.Cell, up.Partition],
    Sequence[up.Map],
    Mapping[up.Cell, tuple[int, int]],
]


def candidates(state: up.State) -> list[up.Partition]:
    """The groups of the order of the page that the bounds allow."""
    bounds = [state.rank(j) for j in range(1, state.top + 2)]
    out = []
    for g in up.partitions(state.total, state.total):
        ranks = up.ranks_of(g)
        if all(a <= ranks[j] <= b for j, (a, b) in enumerate(bounds, 1)):
            out.append(tuple(g))
    return out


def possible(run: Run, cell: up.Cell, group: up.Partition) -> bool:
    pages, given, maps, doubles = run
    try:
        up.Propagation(pages, {**given, cell: group}, maps, doubles)
    except up.Contradiction:
        return False
    return True


def survivors(
    run: Run, cell: up.Cell, groups: Sequence[up.Partition]
) -> list[up.Partition]:
    return [g for g in groups if possible(run, cell, g)]


def atlas_orders(tables: Sequence[up.Table]) -> dict[up.Cell, int]:
    """log2 of the orders that the atlas knows exactly, in these stems."""
    bounds: dict[up.Cell, tuple[int, int]] = {}
    for table in tables:
        if "order" not in table["id"]:
            continue
        for row in table.get("cells", ()):
            value = row.get("value")
            order = value.get("bounds", {}).get("order") if value else None
            if order is None:
                continue
            n = row["target"]["n"]
            c = n, row["source"]["i"] - n
            if 33 <= c[1] <= up.TOP_STEM:
                low, high = bounds.get(c, (0, order["log_max"]))
                bounds[c] = (
                    max(low, order["log_min"]),
                    min(high, order["log_max"]),
                )
    return {c: a for c, (a, b) in bounds.items() if a == b}


def load(root: Path, drop: Sequence[up.Cell]) -> tuple[Run, dict[up.Cell, int]]:
    sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
    from atlas.loader import load_plain

    tables = load_plain(DATA / "atlas.yaml")["tables"]
    given = up.atlas_groups(tables, False)
    given.update(up.atlas_groups(tables, True))
    for c in (*WITHHELD, *drop):
        given.pop(c, None)
    orders = atlas_orders(tables)
    chart = json.loads((DATA / up.STABLE_CHART).read_text())
    archive = up.read_pages(root)
    maps = up.Maps(archive)
    # which classes are permanent: an exact order counts as much as a group
    elementary = {c: (1,) * a for c, a in orders.items() if c not in given}
    unsure = up.Late(archive, maps, {**given, **elementary}).unsure()
    pages: dict[up.Cell, dict[int, tuple[int, up.Matrix | None]]] = defaultdict(
        dict
    )
    for t, v in archive.reps.items():
        c = up.cell(t)
        if (
            v
            and 2 <= t[0] <= t[1] + 2
            and 1 <= t[1] <= up.TOP_STEM
            and not up.infinite(c)
            and c not in unsure
            and c not in drop
        ):
            pages[c][t[2]] = len(v), maps.h0_of(t, len(v))
    used = [
        m
        for m in maps.maps
        if archive.usable(m) and max(m.source[1], m.target[1]) <= up.TOP_STEM
    ]
    return (pages, given, used, up.hidden_doubles(chart)), orders


_RUN: Run


def _job(job: tuple[up.Cell, list[up.Partition]]) -> tuple[Any, ...]:
    cell, groups = job
    return cell, groups, survivors(_RUN, cell, groups)


def main() -> None:
    global _RUN
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dir", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--drop", nargs="*", default=[])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    drop = []
    for name in args.drop:
        n, s = name.split(",")
        drop.append((int(n), int(s)))
    _RUN, orders = load(args.dir, drop)
    pages, given, used, doubles = _RUN
    base = up.Propagation(pages, given, used, doubles)
    jobs = []
    for c, order in sorted(orders.items()):
        state = base.states.get(c)
        if c in given or state is None or state.total != order:
            continue
        jobs.append((c, candidates(state)))
    out = {}
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        tried = [j for j in jobs if 2 <= len(j[1]) <= MOST]
        for c, groups, alive in pool.imap_unordered(_job, tried):
            out[c] = len(groups), alive
            print(c, len(groups), "->", len(alive), alive[:4], flush=True)
    for c, groups in jobs:
        out.setdefault(c, (len(groups), groups))
    if args.out:
        rows = [[*c, k, g] for c, (k, g) in sorted(out.items())]
        args.out.write_text(json.dumps(rows) + "\n")


if __name__ == "__main__":
    main()
