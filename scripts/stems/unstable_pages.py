"""The last page of the unstable Adams spectral sequence of every sphere at 2,
with all its maps, from the published E_2 page and differentials of Baer 2026
(doi 10.5281/zenodo.22820890; archives adams-ehp-v1.0.0 and proof-chains-76).

A tridegree is (n, s, f): sphere, stem, filtration. A vector over the E_2 basis
of a tridegree, or over the basis of its last page, is a set of bits. The last
page is E_9: the published differentials end with d_8.
"""

import csv
import json
from collections import defaultdict
from collections.abc import Iterable, Iterator
from pathlib import Path

type Tri = tuple[int, int, int]
type Basis = tuple[Tri, int]  # tridegree and place in the basis

RANGE = 76  # the data are complete for s + f up to here


def bits(v: int) -> Iterator[int]:
    while v:
        yield (v & -v).bit_length() - 1
        v &= v - 1


def rref(vectors: Iterable[int]) -> list[int]:
    """Reduced echelon form; the pivot is the lowest bit."""
    rows: dict[int, int] = {}
    for v in vectors:
        for p, b in rows.items():
            if v >> p & 1:
                v ^= b
        if v:
            p = (v & -v).bit_length() - 1
            for q in rows:
                if rows[q] >> p & 1:
                    rows[q] ^= v
            rows[p] = v
    return [rows[p] for p in sorted(rows)]


def reduce(v: int, echelon: Iterable[int]) -> int:
    for b in echelon:
        if v & (b & -b):
            v ^= b
    return v


def kernel(rows: list[int]) -> list[int]:
    """The combinations (bits: numbers of rows) that add up to 0."""
    done: dict[int, tuple[int, int]] = {}
    out = []
    for i, w in enumerate(rows):
        t = 1 << i
        while w:
            p = (w & -w).bit_length() - 1
            if p not in done:
                done[p] = (w, t)
                break
            w, t = w ^ done[p][0], t ^ done[p][1]
        else:
            out.append(t)
    return out


def _tri(name: str) -> Basis:
    n, s, f, *rest = map(int, name.split("_"))
    return (n, s, f), rest[0] if rest else 0


class Pages:
    """`last[x]`: the basis of the last page at x, as vectors over E_2."""

    def __init__(self, archive: Path, chains: Path) -> None:
        self.last: dict[Tri, list[int]] = {}
        self.boundaries: dict[Tri, list[int]] = defaultdict(list)
        self.open: set[tuple[int, int]] = set()  # (n, s) not decided
        self.unsure: set[Tri] = set()  # an open differential in or out
        with (archive / "data" / "rank.csv").open() as file:
            for r in csv.DictReader(file):
                if d := int(r["dimension"]):
                    x = int(r["n"]), int(r["s"]), int(r["f"])
                    self.last[x] = [1 << i for i in range(d)]
        self.first = {x: len(basis) for x, basis in self.last.items()}  # E_2
        for r_ in range(2, 9):
            self._turn(r_, chains / "data" / f"E{r_}" / f"d{r_}")
        with (archive / "charts" / "data" / "E8_76.csv").open() as file:
            for r in csv.DictReader(file):
                if r["nulldif"]:  # noted at the source; it may hit stem s - 1
                    n, s = int(r["n"]), int(r["stem"])
                    self.open |= {(n, s), (n, s - 1)}
        self.maps = {k: self._map(archive / "data" / f"{k}.csv") for k in "EHP"}
        self.products: dict[tuple[Basis, Basis], int] = {}
        with (archive / "data" / "compositions.csv").open() as file:
            for r in csv.DictReader(file):
                key = _tri(r["factor1"]), _tri(r["factor2"])
                self.products[key] = _vector(r["result"])
        self.cells: dict[tuple[int, int], list[Tri]] = defaultdict(list)
        for x in sorted(self.last):
            if x[0] > 1:
                self.cells[x[0], x[1]].append(x)

    def _turn(self, r: int, path: Path) -> None:
        d: dict[Tri, list[int]] = {}
        # only a differential that came earlier makes this one's page unsure
        before = set(self.unsure)
        for key, o in json.loads(path.read_text()).items():
            if key[0] != "(" or not o["nrows"] * o["ncols"]:
                continue
            n, s, f = map(int, key[1:-1].split(","))
            ends = {(n, s, f), (n, s - 1, f + r)}
            if o["linear_part"] or (any(o["v"]) and ends & before):
                self.unsure |= ends
            if not any(o["v"]):
                continue
            v, c = o["v"], o["ncols"]
            d[n, s, f] = [
                sum(int(v[i * c + j]) << j for j in range(c))
                for i in range(o["nrows"])
            ]
        new = {}
        for (n, s, f), basis in self.last.items():
            everything = [1 << i for i in range(len(basis))]
            cycles = rref(kernel(d[n, s, f])) if (n, s, f) in d else everything
            hit = rref(d.get((n, s + 1, f - r), []))
            homology = rref(reduce(z, hit) for z in cycles)
            self.boundaries[n, s, f] += [_combine(basis, b) for b in hit]
            if homology:
                new[n, s, f] = [_combine(basis, h) for h in homology]
        self.last = new

    @staticmethod
    def _map(path: Path) -> dict[Basis, int]:
        with path.open() as file:
            return {
                _tri(r["element"]): _vector(r["image"])
                for r in csv.DictReader(file)
            }

    def apply(self, name: str, x: Tri, v: int) -> tuple[Tri, int]:
        """E, H or P on an E_2 vector at x."""
        n, s, f = x
        y = {
            "E": (n + 1, s, f),
            "H": (2 * n - 1, s - n + 1, f - 1),
            "P": ((n - 1) // 2, s + (n - 1) // 2 - 1, f + 2),
        }[name]
        out = 0
        for i in bits(v):
            out ^= self.maps[name].get((x, i), 0)
        return y, out

    def times(self, x: Tri, v: int, y: Tri, w: int) -> tuple[Tri, int]:
        """The composition of v at x with w at y, a class of S^{n+s}."""
        out = 0
        for i in bits(v):
            for j in bits(w):
                out ^= self.products.get(((x, i), (y, j)), 0)
        return (x[0], x[1] + y[1], x[2] + y[2]), out

    def coordinates(self, x: Tri, v: int) -> int | None:
        """An E_2 vector over the last page; None if that is not known: out of
        range, or not a class of the last page (an open differential)."""
        return None if x[1] + x[2] > RANGE else self._coordinates(x, v)

    def _coordinates(self, x: Tri, v: int) -> int | None:
        hit = rref(self.boundaries.get(x, []))
        v = reduce(v, hit)
        rows = [reduce(b, hit) for b in self.last.get(x, [])]
        for t in kernel([*rows, v]):
            if t >> len(rows):
                return t ^ 1 << len(rows)
        return None


def _vector(names: str) -> int:
    out = 0
    for name in names.replace("+", ";").split(";"):
        if name.strip():
            out ^= 1 << _tri(name.strip())[1]
    return out


def _combine(basis: list[int], coefficients: int) -> int:
    out = 0
    for i in bits(coefficients):
        out ^= basis[i]
    return out
