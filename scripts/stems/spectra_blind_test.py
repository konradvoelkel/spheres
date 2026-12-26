"""Blind test of the engine (`spectra_tables.py --out DIR`) against the published C-motivic charts, page by page and by dimension.

    uv run python scripts/stems/spectra_blind_test.py --reference DIR --classes OUT/classes.csv [--max-stem 90]

DIR is Zenodo 6987157 (Isaksen, Wang, Xu); it is no input of the engine. In a tridegree of Ext let z be the dimension of the classes that
survive to E_(r+1) in print. The engine speaks about every vector: those it proves to survive to E_(r+1) span a space of dimension <= z, and
those it does not exclude contain one of dimension z. Each violation is listed, for every r. The reading of the charts and its limits
are those of `vector_blind_test.py`: compared are the degrees where the charts have as many classes on E_2 as our Ext.
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import defaultdict
from pathlib import Path

from spectra_engine import INF
from vector_blind_test import PAGES, Degree, Printed


class ByPage(Printed):
    """The charts with the differentials of each degree kept, not only their number."""

    def __init__(self, folder: Path, max_stem: int) -> None:
        self.sets: tuple[
            dict[Degree, set[tuple[str, str, int]]],
            dict[Degree, set[tuple[str, str, int]]],
        ] = (defaultdict(set), defaultdict(set))
        super().__init__(folder, max_stem)

    def read(self, page, r, deg, torsion, least, most) -> None:  # type: ignore[no-untyped-def]
        super().read(page, r, deg, torsion, least, most)
        self.sets = least, most

    def rank(self, deg: Degree, page: int) -> tuple[int, int]:
        """The least and the largest rank of the differentials d_2, ..., d_page out of this degree."""
        few, many = (
            sum(int(x[0][1:]) <= page for x in s.get(deg, ()))
            for s in self.sets
        )
        return few, many


def read_classes(path: Path) -> dict[Degree, list[tuple[int, int]]]:
    """Life and end of every vector but 0."""
    out: dict[Degree, list[tuple[int, int]]] = defaultdict(list)
    with path.open() as fh:
        for r in csv.DictReader(fh):
            deg = int(r["stem"]), int(r["filtration"]), int(r["weight"])
            out[deg].append((int(r["life"] or INF), int(r["end"] or INF)))
    return out


def log(n: int) -> int:
    return n.bit_length() - 1


def compare(
    classes: dict[Degree, list[tuple[int, int]]], printed: ByPage, max_stem: int
) -> dict[str, object]:
    wrong, count = (
        [],
        dict.fromkeys(
            (
                "degrees",
                "compared",
                "rank in print",
                "rank forced",
                "cycles forced",
                "dimension",
                "decided degrees",
            ),
            0,
        ),
    )
    for deg, vectors in sorted(classes.items()):
        if deg[0] > max_stem:
            continue
        d = log(len(vectors) + 1)
        count["degrees"] += 1
        if printed.dim[deg] != d:
            continue
        count["compared"] += 1
        count["dimension"] += d
        for page in (*range(2, len(PAGES) + 2), INF):
            few, many = printed.rank(deg, page)
            live = log(1 + sum(a > page or a == INF for a, _ in vectors))
            may = log(1 + sum(b > page or b == INF for _, b in vectors))
            if live + few > d:
                wrong.append(
                    f"{deg}: {live} of {d} survive d_{page}, print has rank {few}"
                )
            if may + many < d:
                wrong.append(
                    f"{deg}: only {may} of {d} can survive d_{page}, print has rank {many}"
                )
            if page == INF:
                count["rank in print"] += few
                count["rank forced"] += d - may
                count["cycles forced"] += live
                count["decided degrees"] += live == may
    return {**count, "violations": wrong}


def main() -> None:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--classes", type=Path, required=True)
    ap.add_argument("--max-stem", type=int, default=90)
    args = ap.parse_args()
    found = compare(
        read_classes(args.classes),
        ByPage(args.reference, args.max_stem),
        args.max_stem,
    )
    print(json.dumps(found, indent=1))


if __name__ == "__main__":
    main()
