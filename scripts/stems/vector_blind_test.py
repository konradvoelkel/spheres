"""Blind test of verdicts on vectors against the published C-motivic charts, by dimension in each degree.

    uv run python scripts/stems/vector_blind_test.py --reference DIR --ledger LEDGER.csv [--sums SUMS.csv] [--cofibre DIR] [--max-stem 90]

DIR is Zenodo 6987157 (Isaksen, Wang, Xu), `Adams-motivic-E*.csv`. It is no input of the ledger. A name in print and a class of our basis are
hard to match, a number of dimensions is not. In a tridegree of Ext of dimension d let p be the dimension of the permanent cycles in
print, that is d less the rank of the printed differentials. Then

    forced permanent cycles <= p <= d - forced deaths,

where the forced deaths are counted as a rank: classes that die, less the sums of them that live longer. Each violation is listed.
Compared are the degrees where the charts have as many classes on E_2 as our Ext; they leave out most towers of h_1.
With --cofibre (`bottom-cell-full.csv` and `published-names.csv`) the program says too which published survivors, of which our
basis element dies, are now known to be permanent as a sum.
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import Counter, defaultdict
from collections.abc import Iterable
from pathlib import Path

import cofibre_blind_test as old

ROOT = Path(__file__).resolve().parents[2]
TABLE = ROOT / "data/ext/motivic-c-large.csv.gz"
PAGES = ("E2", "E3", "E4", "E5", "E6")
FREE = 60  # tau-multiples of a free class that are looked at

type Degree = tuple[int, int, int]  # stem, filtration, weight


def power_of_tau(info: str) -> int:
    """`t`, `t2` or `t^2` in the column `drinfo`, after a `p` for a differential that is only possible; anything else is a remark."""
    info = info.strip().removeprefix("p ")
    text = info.removeprefix("t").removeprefix("^")
    if not info.startswith("t"):
        return 0
    return int(text) if text.isdigit() else 1


class Printed:
    """Per tridegree of the charts: the dimension of E_2, and the least and the largest possible rank of the differentials."""

    def __init__(self, folder: Path, max_stem: int) -> None:
        pages = {}
        for page in PAGES:
            with (folder / f"Adams-motivic-{page}.csv").open() as fh:
                pages[page] = list(csv.DictReader(fh))
        self.dim: Counter[Degree] = Counter()
        least: defaultdict[Degree, set[tuple[str, str, int]]] = defaultdict(set)
        most: defaultdict[Degree, set[tuple[str, str, int]]] = defaultdict(set)
        self.filtration = {
            (int(r["stem"]), r["name"]): int(r["Adams filtration"])
            for rows in pages.values()
            for r in rows
        }
        for page, rows in pages.items():
            torsion = {
                (int(r["stem"]), r["name"]): int(r["tautorsion"] or 0)
                for r in rows
            }
            second = {
                (r["stem"], r["Adams filtration"], first_name(r["name"])): r
                for r in rows
                if "again" in r["name"]
            }
            for r in rows:
                if "again" in r["name"]:
                    continue  # a second row for a class that has one
                n, f = int(r["stem"]), int(r["Adams filtration"])
                if n <= max_stem:
                    deg = n, f, int(r["weight"])
                    self.read(page, r, deg, torsion, least, most)
                    more = second.get(
                        (r["stem"], r["Adams filtration"], r["name"])
                    )
                    if more:
                        self.summand(page, r, more, deg, torsion, least, most)
        # two sources with one target count once: their sum lives longer
        self.least = Counter({d: len(x) for d, x in least.items()})
        self.most = Counter({d: len(x) for d, x in most.items()})

    def read(
        self,
        page: str,
        r: dict[str, str],
        deg: Degree,
        torsion: dict[tuple[int, str], int],
        least: dict[Degree, set[tuple[str, str, int]]],
        most: dict[Degree, set[tuple[str, str, int]]],
    ) -> None:
        n, f, w = deg
        power = power_of_tau(r["drinfo"])
        order = torsion.get((n - 1, r["drtarget"]))
        for j in range(int(r["tautorsion"] or 0) or FREE):
            self.dim[n, f, w - j] += page == "E2"
            if r["drinfo"].strip() == "free" and not j:
                # its target is in a tower of h_1 that the charts leave out; tau kills it
                least[deg].add((page, r["name"], 0))
                most[deg].add((page, r["name"], 0))
            if not r["drtarget"]:
                continue
            # a target that is not a name of its page is a sum, or its tau-torsion is not known
            alive = order is not None and (not order or j + power < order)
            value = self.length(page, r), r["drtarget"], j + power
            if alive and not r["drinfo"].strip().startswith("p"):
                least[n, f, w - j].add(value)
            if alive or order is None:
                most[n, f, w - j].add(value)

    def length(self, page: str, r: dict[str, str]) -> str:
        """The last file has the page E_6 and all differentials from there on: their length is in the filtrations."""
        if page != PAGES[-1]:
            return page
        to = self.filtration.get((int(r["stem"]) - 1, r["drtarget"]))
        return f"E{to - int(r['Adams filtration'])}" if to else page

    def summand(
        self,
        page: str,
        r: dict[str, str],
        more: dict[str, str],
        deg: Degree,
        torsion: dict[tuple[int, str], int],
        least: dict[Degree, set[tuple[str, str, int]]],
        most: dict[Degree, set[tuple[str, str, int]]],
    ) -> None:
        """The second row of a class (`again`) has a second summand of the value of its differential.

        Or, if its filtration says so, it is a longer differential on the tau-multiples: d_6 of h2^2 H1 at (68,7) is B8 d0, which tau kills, and
        d_7 is d0 x'. It counts for the tau-multiples whose first summand is 0: d_3 of t D^2 h1 e0 g at (86,17) is D^2 h1 c0 d0^2, which tau kills, plus
        t^4 e0^5. Where the first summand may be 0 it raises the largest possible rank only.
        """
        n, f, w = deg
        if not more["drtarget"]:
            return
        there = self.filtration.get((n - 1, more["drtarget"]))
        if there is not None:
            page = f"E{there - f}"
        power, first = power_of_tau(more["drinfo"]), power_of_tau(r["drinfo"])
        order = torsion.get((n - 1, more["drtarget"]))
        one = torsion.get((n - 1, r["drtarget"]))
        for j in range(int(r["tautorsion"] or 0) or FREE):
            if r["drinfo"].strip() == "free" and not j:
                continue
            if (
                r["drtarget"]
                and one is not None
                and (not one or j + first < one)
            ):
                continue  # the first summand is not 0, and the class counts already
            alive = order is not None and (not order or j + power < order)
            value = page, more["drtarget"], j + power
            if alive and (not r["drtarget"] or one is not None):
                least[n, f, w - j].add(value)
            if (alive or order is None) and (
                not r["drtarget"] or one is not None
            ):
                most[n, f, w - j].add(value)


def first_name(name: str) -> str:
    return name.replace("(again)", "").replace("again", "").strip()


class Forced:
    """Per tridegree: the dimension, the forced permanent cycles, and the rank of the forced deaths."""

    def __init__(self) -> None:
        self.dim: Counter[Degree] = Counter()
        self.cycles: Counter[Degree] = Counter()
        self.deaths: Counter[Degree] = Counter()

    def violations(
        self, printed: Printed, max_stem: int
    ) -> dict[str, list[tuple[Degree, int, int, int]]]:
        too_many, too_dead = [], []
        for deg, d in sorted(self.dim.items()):
            if deg[0] > max_stem or printed.dim[deg] != d:
                continue
            least, most = printed.least[deg], printed.most[deg]
            if self.cycles[deg] + least > d:
                too_many.append((deg, d, self.cycles[deg], least))
            if self.deaths[deg] > most:
                too_dead.append((deg, d, self.deaths[deg], most))
        return {
            "more permanent cycles than print allows": too_many,
            "more deaths than print allows": too_dead,
        }


def from_ledger(
    ledger: old.Ledger, table: old.Table, sums: Iterable[dict[str, str]]
) -> Forced:
    out = Forced()
    for (n, f, i, j), (status, _, _) in ledger.items():
        deg = n, f, table[n, f, i][0] - j
        out.dim[deg] += 1
        out.cycles[deg] += status == "survives"
        out.deaths[deg] += status == "dies"
    for r in sums:
        deg = int(r["stem"]), int(r["filtration"]), int(r["weight"])
        out.cycles[deg] += r["status"] == "survives"
        out.deaths[deg] -= not (r["status"] == "dies" or r["not_permanent"])
    return out


def named(
    ledger: old.Ledger,
    table: old.Table,
    names: dict[str, old.Gen],
    survivors: set[str],
    sums: Iterable[dict[str, str]],
) -> dict[str, list[str]]:
    """Published survivors whose basis element dies: is a sum with it a permanent cycle?"""
    by_degree = defaultdict(list)
    for r in sums:
        by_degree[
            int(r["stem"]), int(r["filtration"]), int(r["weight"])
        ].append(r)
    out: dict[str, list[str]] = {"permanent": [], "open": []}
    for name in sorted(survivors):
        g = names.get(name)
        if g is None or ledger.get((*g, 0), ("",))[0] != "dies":
            continue
        found = [
            r
            for r in by_degree[g[0], g[1], table[g][0]]
            if ".".join(map(str, g)) in r["sum"].split("+")
        ]
        good = any(r["status"] == "survives" for r in found)
        out["permanent" if good else "open"].append(name)
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--sums", type=Path)
    ap.add_argument("--cofibre", type=Path)
    ap.add_argument("--max-stem", type=int, default=90)
    args = ap.parse_args()
    ledger, table = old.read_ledger(args.ledger), old.read_table(TABLE)
    sums = list(csv.DictReader(args.sums.open())) if args.sums else []
    forced = from_ledger(ledger, table, sums)
    printed = Printed(args.reference, args.max_stem)
    seen = [d for d in forced.dim if d[0] <= args.max_stem]
    report = {
        "dimension": sum(forced.dim[d] for d in seen),
        "degrees that are compared": sum(
            printed.dim[d] == forced.dim[d] for d in seen
        ),
        "deaths in print there": sum(
            printed.least[d] for d in seen if printed.dim[d] == forced.dim[d]
        ),
        "forced permanent cycles": sum(forced.cycles[d] for d in seen),
        "forced deaths, as a rank": sum(forced.deaths[d] for d in seen),
        "degrees in which nothing is open": sum(
            forced.cycles[d] + forced.deaths[d] == forced.dim[d] for d in seen
        ),
        "degrees": len(seen),
    }
    report["still open"] = (
        report["dimension"]
        - report["forced permanent cycles"]
        - report["forced deaths, as a rank"]
    )
    more: dict[str, object] = dict(forced.violations(printed, args.max_stem))
    if args.cofibre:
        names = old.read_dictionary(args.cofibre)
        survivors = old.read_published(args.reference, args.max_stem)[1]
        more["survivors whose basis element dies"] = named(
            ledger, table, names, survivors, sums
        )
    print(json.dumps(report | more, indent=1))


if __name__ == "__main__":
    main()
