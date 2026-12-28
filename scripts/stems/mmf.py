"""mmf over C for the engine of `spectra_engine.py`: Ext over the motivic A(2), the unit map from the sphere, and tmf as a table.

Two inputs, kept apart:

    computed    mmf.csv, unit.csv and products-mmf.csv of `scripts/tables/ext_mmf.py`
    published   the differentials of tmf in the data set of Lin, Wang and Xu (Zenodo 14272279, `tmf_AdamsE2_*.csv`)

Inverting tau is a map of spectral sequences from mmf to tmf, the same in all weights. For it the ring Ext over A(2) of the data set has to be found in ours:
`Identify` sends its 13 generators to the classes of the same name and accepts this only if all relations of the data set hold for our products and if its
monomials go to a basis in every degree. So d_r in tmf becomes a statement on E_r of mmf; what it says about tau-torsion classes of mmf, or
about the exact length over C, is left to the rules of the engine.
"""

from __future__ import annotations

import csv
import sys
from collections import defaultdict
from collections.abc import Iterator, Sequence
from functools import cache
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tables"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from spectra_engine import INF, Deg, Table
from tmf_map import Tmf, polynomial, read

type Gen = tuple[int, int, int]  # stem, filtration, number
type Terms = tuple[tuple[int, int], ...]  # (p, number): tau^p times a class
type Sphere = tuple[Gen, int]

# the generators of the data set (Bruner and Rognes) and those of Isaksen, arXiv 0903.5217, Table 7
NAMES = {
    "h_0": "h0",
    "h_1": "h1",
    "h_2": "h2",
    "c_0": "c",
    "w_1": "P",
    "\\alpha{}": "α",
    "d_0": "d",
    "\\beta{}": "ν",
    "e_0": "e",
    "g": "g",
    "\\gamma{}": "Δh1",
    "\\delta{}": "Δc",
    "w_2": "Δ^2",
}


def terms(cell: str) -> Terms | None:
    """`tau^2*0+1`; - is zero, ? not known."""
    if cell == "?":
        return None
    out = []
    for part in cell.split("+") if cell != "-" else ():
        power, _, number = part.rpartition("*")
        out.append((int(power.removeprefix("tau^") or 0), int(number)))
    return tuple(out)


class Mmf:
    """Ext over A(2) by stem, filtration and weight, with phi and the products by the named generators."""

    def __init__(self, folder: Path) -> None:
        self.weight: dict[Gen, int] = {}
        self.torsion: dict[Gen, int | None] = {}
        self.at: dict[tuple[int, int], list[Gen]] = defaultdict(list)
        for r in rows(folder / "mmf.csv"):
            g = int(r["stem"]), int(r["filtration"]), int(r["index"])
            kill = r["tau_torsion"]
            self.weight[g] = int(r["weight"])
            self.torsion[g] = None if kill == "free" else int(kill)
            self.at[g[:2]].append(g)
        self.top = max(n + f for n, f, _ in self.weight)
        self.phi: dict[Gen, Terms] = {}
        self.stem = 0  # phi and the products are known to this stem
        for r in rows(folder / "unit.csv"):
            g = int(r["stem"]), int(r["filtration"]), int(r["index"])
            image = terms(r["image"])
            assert image is not None
            self.phi[g] = image
            self.stem = max(self.stem, g[0])
        self.products: dict[str, dict[Gen, Terms | None]] = defaultdict(dict)
        for r in rows(folder / "products-mmf.csv"):
            g = int(r["stem"]), int(r["filtration"]), int(r["index"])
            for name, cell in r.items():
                if name not in ("stem", "filtration", "index"):
                    self.products[name][g] = terms(cell)
        self.basis = cache(self._basis)

    def _basis(self, deg: Deg) -> list[tuple[Gen, int]]:
        """The classes tau^j g that are not zero in this degree, with j."""
        out = []
        for g in self.at.get(deg[:2], ()):
            j, kill = self.weight[g] - deg[2], self.torsion[g]
            if j >= 0 and (kill is None or j < kill):
                out.append((g, j))
        return out

    def dim(self, deg: Deg) -> int | None:
        if deg[0] < 0 or deg[1] < 0:
            return 0
        if deg[0] > self.stem or deg[0] + deg[1] > self.top:
            return None
        return len(self.basis(deg))

    def vector(self, to: Deg, value: Terms, j: int) -> int:
        """tau^j times a sum of classes, over the basis in the degree `to`."""
        place = {e: b for b, e in enumerate(self.basis(to))}
        out = 0
        for p, number in value:
            e = (to[0], to[1], number), p + j
            out ^= 1 << place[e] if e in place else 0
        return out

    def unit(self, deg: Deg, basis: Sequence[Sphere]) -> list[int] | None:
        if any(g not in self.phi for g, _ in basis):
            return None
        return [self.vector(deg, self.phi[g], j) for g, j in basis]

    def times(self, name: str, to: Deg, deg: Deg) -> list[int] | None:
        found = [(self.products[name][g], j) for g, j in self.basis(deg)]
        out = []
        for value, j in found:
            if value is None:
                return None
            out.append(self.vector(to, value, j))
        return out

    def tau(self, deg: Deg) -> list[int]:
        to = deg[0], deg[1], deg[2] - 1
        return [
            self.vector(to, ((0, g[2]),), j + 1) for g, j in self.basis(deg)
        ]

    # The free classes at tau = 1

    def free(self, n: int, f: int) -> list[Gen]:
        return [g for g in self.at.get((n, f), ()) if self.torsion[g] is None]

    def classical(self, n: int, f: int, value: Terms) -> int:
        place = {g[2]: b for b, g in enumerate(self.free(n, f))}
        out = 0
        for _, number in value:
            if number in place:
                out ^= 1 << place[number]
        return out


def rows(path: Path) -> Iterator[dict[str, str]]:
    with path.open() as fh:
        yield from csv.DictReader(fh)


class AllWeights(dict[Any, Any]):
    """A table by stem and filtration, asked with a weight."""

    def get(self, key: Any, default: Any = None) -> Any:
        return super().get(key[:2], default)


class Identify:
    """The ring of the data set inside ours at tau = 1: a basis monomial goes to the product of the classes of its generators."""

    def __init__(self, mmf: Mmf, folder: Path) -> None:
        self.mmf = mmf
        gens = read(folder / "tmf_AdamsE2_generators.csv")
        self.names = [NAMES[g["name"]] for g in gens]
        self.degrees = [(int(g["stem"]), int(g["s"])) for g in gens]
        self.missing = [n for n in self.names if n not in mmf.products]
        self.cache: dict[tuple[int, ...], int | None] = {(): 1}
        self.relations = 0
        for r in read(folder / "tmf_AdamsE2_relations.csv"):
            total: int | None = 0
            for m in polynomial(r["rel"]):
                v = self.of(m)
                total = None if v is None or total is None else total ^ v
            if total:
                raise ArithmeticError(f"the relation {r['rel']} does not hold")
            self.relations += total == 0
        self.tmf = Tmf(folder, mmf.stem)

    def degree(self, m: tuple[int, ...]) -> tuple[int, int]:
        n = sum(self.degrees[g][0] for g in m)
        return n, sum(self.degrees[g][1] for g in m)

    def of(self, m: tuple[int, ...]) -> int | None:
        """The monomial in the free classes of its degree, None beyond our range."""
        if m not in self.cache:
            rest = self.of(m[1:])
            n, f = self.degree(m[1:])
            out: int | None = 0
            for b, g in enumerate(self.mmf.free(n, f)):
                if rest is None or self.names[m[0]] in self.missing:
                    out = None
                    break
                if rest >> b & 1:
                    value = self.mmf.products[self.names[m[0]]][g]
                    if value is None:
                        out = None
                        break
                    assert out is not None
                    out ^= self.mmf.classical(*self.degree(m), value)
            self.cache[m] = out
        return self.cache[m]

    def table(self) -> Table:
        """The differentials of tmf over our classes; a degree without a complete identification is left out."""
        out = Table("tmf")
        dims, found = AllWeights(), AllWeights()
        out.dims, out.rows = dims, found
        out.last = self.mmf.stem
        columns: dict[tuple[int, int], list[int]] = {}
        self.unknown = []
        for n, f in list(self.mmf.at):
            free = self.mmf.free(n, f)
            if not free or n > self.mmf.stem:
                continue
            dims[n, f] = len(free)
            images = [self.of(m) for m in self.tmf.basis.get((n, f), [])]
            values = [v for v in images if v is not None]
            if len(values) < len(images):
                self.unknown.append((n, f))
            elif len(images) != len(free) or rank(values) < len(free):
                raise ArithmeticError(f"no basis of Ext over A(2) at {n}, {f}")
            else:
                columns[n, f] = values

        def moved(k: tuple[int, int], v: int) -> int | None:
            if k not in columns:
                return None
            image = 0
            for b, c in enumerate(columns[k]):
                image ^= c if v >> b & 1 else 0
            return image

        for k in columns:
            new = []
            for v, _, page, d in self.tmf.rows.get(k, ()):
                x = moved(k, v)
                assert x is not None
                if page is None:
                    new.append((x, 0, 0, INF))
                    continue
                y = None if d is None else moved((k[0] - 1, k[1] + page), d)
                new.append(
                    (x, 0, 0, page - 1) if y is None else (x, page, y, INF)
                )
            found[k] = new
        return out

    def loc(self, deg: Deg) -> list[int]:
        """Inverting tau, as columns."""
        place = {g: b for b, g in enumerate(self.mmf.free(*deg[:2]))}
        return [
            1 << place[g] if g in place else 0 for g, _ in self.mmf.basis(deg)
        ]


def rank(vectors: Sequence[int]) -> int:
    basis: list[int] = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)
