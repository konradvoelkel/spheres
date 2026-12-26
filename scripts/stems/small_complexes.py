"""Ext of the cofibres of 2, eta and nu, over C and classically, from the products with h_0, h_1 and h_2.

    uv run python scripts/stems/small_complexes.py [--max-stem 112] [--machine DIR] [--out DIR]

For the cofibre C of a map of filtration one, detected by h, the long exact sequence of Ext splits into

    0 -> coker(h)(n, f, w) -> Ext(C)(n, f, w) -> ker(h)(n - |h| - 1, f, w - w(h)) -> 0,

the first map from the bottom cell, the second to the top cell. The table of Ext has h x for every generator x, so the
F_2-dimensions follow. They do not say how tau, h_0, ... act across the sequence, and nothing about differentials.

--machine compares the classical dimensions with those of Lin, Wang and Xu (Zenodo 14272279, `C2_AdamsE2_basis.csv`, ...),
which come from separate resolutions. A bidegree in which a product is not in our table is left out and counted.
"""

from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

import cofibre_transport as ct
from cofibre_transport import Ext, Gen, Space, Trideg

# name: the index of h, its stem and weight, and the name of the complex in the machine table
COMPLEXES = {
    "C2": (0, 0, 0, "C2"),
    "Ceta": (1, 1, 1, "Ceta"),
    "Cnu": (2, 3, 2, "Cnu"),
}
type Bideg = tuple[int, int]


class Multiplication:
    """h: Ext -> Ext, one stem and filtration at a time, over F_2[tau] and with tau = 1."""

    def __init__(self, ext: Ext, h: int) -> None:
        self.ext, self.h = ext, h
        self.stem, self.weight = COMPLEXES_BY_H[h]

    def rank(self, deg: Trideg) -> int | None:
        """The rank of h out of a tridegree, None if a product is not in the table."""
        images = Space()
        for g, j in self.ext.elements(deg):
            row = self.row(g, j)
            if row is None:
                return None
            images.add(row)
        return len(images)

    def row(self, g: Gen, j: int) -> int | None:
        terms = self.ext.products.get((self.h, g))
        if terms is None:
            return None
        out = 0
        for target, p in terms:
            order = self.ext.torsion[target]
            if order is None or j + p < order:
                out ^= 1 << target[2]
        return out

    def classical_rank(self, k: Bideg) -> int | None:
        images = Space()
        for g in self.free(k):
            terms = self.ext.products.get((self.h, g))
            if terms is None:
                return None
            images.add(
                sum(1 << t[2] for t, _ in terms if self.ext.torsion[t] is None)
            )
        return len(images)

    def free(self, k: Bideg) -> list[Gen]:
        return [
            g
            for g in self.ext.by_bidegree.get(k, ())
            if self.ext.torsion[g] is None
        ]


COMPLEXES_BY_H = {
    h: (stem, weight) for h, stem, weight, _ in COMPLEXES.values()
}


def dimension(m: Multiplication, deg: Trideg) -> int | None:
    n, f, w = deg
    top = n - m.stem - 1, f, w - m.weight
    before, on_top = m.rank((n - m.stem, f - 1, w - m.weight)), m.rank(top)
    if before is None or on_top is None:
        return None
    return (
        sum(1 for _ in m.ext.elements(deg))
        - before
        + sum(1 for _ in m.ext.elements(top))
        - on_top
    )


def weights(m: Multiplication, k: Bideg) -> range:
    """The weights to list over the bidegree k of the cofibre: above them all is zero, below them the dimension no longer changes.

    Below them every torsion class is gone, on both cells, in the source of h on the bottom cell and in its target from the top cell.
    """
    ext, (n, f) = m.ext, k
    cells = ((k, 0), ((n - m.stem - 1, f), m.weight))
    around = (((n - m.stem, f - 1), m.weight), ((n - 1, f + 1), 0))
    tops = [
        ext.weight[g] + w
        for at, w in cells
        for g in ext.by_bidegree.get(at, ())
    ]
    lows = [
        ext.weight[g] + w - (ext.torsion[g] or 0)
        for at, w in cells + around
        for g in ext.by_bidegree.get(at, ())
    ]
    return range(min(lows), max(tops) + 1) if tops else range(0)


def classical_dimension(m: Multiplication, k: Bideg) -> int | None:
    n, f = k
    top = n - m.stem - 1, f
    before, on_top = (
        m.classical_rank((n - m.stem, f - 1)),
        m.classical_rank(top),
    )
    if before is None or on_top is None:
        return None
    return len(m.free(k)) - before + len(m.free(top)) - on_top


def machine_dimensions(path: Path) -> Counter[Bideg]:
    with path.open(encoding="utf-16") as fh:
        return Counter(
            (int(r["stem"]), int(r["s"])) for r in csv.DictReader(fh)
        )


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--max-stem", type=int, default=112)
    ap.add_argument("--machine", type=Path)
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    ext = ct.read_ext(ct.TABLE, a.max_stem, 10**6)
    differ = False
    for name, (h, stem, _, theirs) in COMPLEXES.items():
        m = Multiplication(ext, h)
        rows: list[tuple[int, int, int, int]] = []
        missing = 0
        degrees: set[Trideg] = set()
        for n, f in ext.by_bidegree:
            for k in ((n, f), (n + stem + 1, f)):
                degrees |= {(*k, w) for w in weights(m, k)}
        for deg in sorted(degrees):
            if deg[0] > a.max_stem:
                continue
            d = dimension(m, deg)
            missing += d is None
            if d:
                rows.append((*deg, d))
        print(
            f"{name}: {len(rows)} tridegrees to stem {a.max_stem}, {missing} not known"
        )
        if a.out:
            a.out.mkdir(parents=True, exist_ok=True)
            with (a.out / f"{name}.csv").open("w", newline="") as fh:
                w_ = csv.writer(fh)
                w_.writerow(["stem", "filtration", "weight", "dimension"])
                w_.writerows(rows)
        if a.machine:
            machine = machine_dimensions(
                a.machine / f"{theirs}_AdamsE2_basis.csv"
            )
            last_t: dict[int, int] = defaultdict(int)
            for n, f in machine:
                last_t[n] = max(last_t[n], f)
            compared, wrong = 0, []
            for k in sorted({(n, f) for n, f, _ in degrees} | set(machine)):
                if k[0] > a.max_stem or k[1] > last_t[k[0]]:
                    continue
                d = classical_dimension(m, k)
                if d is None:
                    continue
                compared += 1
                if d != machine[k]:
                    wrong.append((k, d, machine[k]))
            differ = differ or bool(wrong)
            print(
                f"  classical dimensions: {compared} bidegrees compared, {len(wrong)} differ {wrong[:5]}"
            )
    if differ:
        raise SystemExit(
            "the classical dimensions differ from the machine table"
        )


if __name__ == "__main__":
    main()
