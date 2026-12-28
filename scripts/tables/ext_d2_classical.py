"""All classical d_2 as a table in the basis of our Ext over C, as sets: what the published d_2 can be there.

    uv run python scripts/tables/ext_d2_classical.py --reference DIR --products DIR2 [--last 113] --out FILE

DIR holds the unpacked files of Zenodo 8021736 (Beauvais-Feisthauer, Chatham, Chua: `rank.csv`, `products.csv`, `d2.csv`), DIR2 a table of `cmot_tables`.

Their basis is not ours, and no table says which is which. But the true comparison Ext -> Ext at tau = 1 is a ring map. So it is one of the families of
linear maps, one map in each bidegree, that take 1 to 1 and commute with the products by every factor of DIR2 that is alone in its bidegree (such a
factor has one possible image). These families are an affine space over F_2. For a class x of ours the table lists phi^-1 d_2 phi(x) for every phi in
that space, invertible in the two bidegrees concerned. The true value is among them, whatever phi is; where the list has one entry, d_2(x) is known.
Nothing else enters: no differential of ours, no name of a class. So the table is an input that `spectra_tables.py --classical-d2` can read, and
a test of what the engine finds alone."""

from __future__ import annotations

import argparse
import csv
import gzip
import json
from collections import Counter, defaultdict
from collections.abc import Iterator, Sequence
from pathlib import Path

from ext_d2_compare import coefficients, rows_of
from ext_names import bits, inverse

type Place = tuple[int, int]  # stem, filtration
type Rows = list[int]  # the images of the basis elements, vectors as bits
WIDE = 14  # a space of more than 2^14 pairs of maps is not listed


def image(columns: Sequence[int], v: int) -> int:
    out = 0
    for b in bits(v):
        out ^= columns[b]
    return out


class Forms:
    """An affine space over F_2: linear equations in numbered unknowns, `one` being the constant."""

    def __init__(self, unknowns: int) -> None:
        self.one = 1 << unknowns
        self.pivot: dict[int, int] = {}

    def add(self, row: int) -> None:
        while low := row & (self.one - 1):
            p = low.bit_length()
            if p not in self.pivot:
                self.pivot[p] = row
                return
            row ^= self.pivot[p]
        if row:
            raise ArithmeticError("no comparison commutes with the products")

    def reduce(self) -> None:
        """Every unknown as a form in the free ones."""
        for p in sorted(self.pivot):
            row = self.pivot[p]
            for c in list(bits(row & ((1 << (p - 1)) - 1))):
                if c + 1 in self.pivot:
                    row ^= self.pivot[c + 1]
            self.pivot[p] = row

    def value(self, u: int) -> int:
        """The unknown u as a form in the free ones, after `reduce`."""
        row = self.pivot.get(u + 1)
        return 1 << u if row is None else row ^ (1 << u)

    def points(self, unknowns: Sequence[int]) -> Iterator[int] | None:
        """All values that these unknowns can have together, as bits; None if there are too many."""
        forms = [self.value(u) for u in unknowns]
        constant = sum(1 << k for k, a in enumerate(forms) if a & self.one)
        by_free: dict[int, int] = defaultdict(int)
        for k, a in enumerate(forms):
            for c in bits(a & (self.one - 1)):
                by_free[c] |= 1 << k
        span: dict[int, int] = {}
        for v in by_free.values():
            while v and v.bit_length() in span:
                v ^= span[v.bit_length()]
            if v:
                span[v.bit_length()] = v
        if len(span) > WIDE:
            return None
        return self.listed(constant, list(span.values()))

    @staticmethod
    def listed(constant: int, span: list[int]) -> Iterator[int]:
        for k in range(1 << len(span)):
            yield constant ^ image(span, k)


class Comparison:
    """The families of maps from our side to theirs."""

    def __init__(self, dim: dict[Place, int]) -> None:
        self.dim = dim
        self.at: dict[Place, int] = {}
        n = 0
        for p, d in sorted(dim.items()):
            self.at[p] = n
            n += d * d
        self.forms = Forms(n)
        self.forms.add(1 << self.at[0, 0] | self.forms.one)  # 1 goes to 1

    def form(self, p: Place, v: int, j: int) -> int:
        """The j-th coordinate of the image of v."""
        d = self.dim[p]
        return sum(1 << (self.at[p] + d * c + j) for c in bits(v))

    def commute(
        self, x: Place, to: Place, mine: Sequence[int | None], theirs: Rows
    ) -> None:
        """phi(f e) = f phi(e) for each basis element e in x, `mine` and `theirs` being the products by f; None: not known."""
        for e, value in enumerate(mine):
            if value is None:
                continue
            for j in range(self.dim[to]):
                row = self.form(to, value, j)
                for c, w in enumerate(theirs):
                    if w >> j & 1:
                        row ^= self.form(x, 1 << e, c)
                self.forms.add(row)

    def d2(self, x: Place, theirs: Rows) -> list[set[int]] | None:
        """For each basis element of ours in x the possible values of d_2."""
        t = x[0] - 1, x[1] + 2
        a, b = self.dim[x], self.dim[t]
        unknowns = [self.at[x] + k for k in range(a * a)]
        unknowns += [self.at[t] + k for k in range(b * b)]
        points = self.forms.points(unknowns)
        if points is None:
            return None
        out: list[set[int]] = [set() for _ in range(a)]
        for point in points:
            there = [point >> (a * c) & ((1 << a) - 1) for c in range(a)]
            rest = point >> (a * a)
            target = [rest >> (b * c) & ((1 << b) - 1) for c in range(b)]
            back = inverse(target, b)
            if back is None or inverse(there, a) is None:
                continue
            for e in range(a):
                out[e].add(image(back, image(theirs, there[e])))
        return out


def read_ours(
    folder: Path, last: int
) -> tuple[
    dict[Place, int], dict[Place, list[int]], dict[str, tuple[Place, int]]
]:
    """The dimension at tau = 1, the numbers of the free classes, and the factors that are alone in their bidegree."""
    number: dict[Place, list[int]] = defaultdict(list)
    for r in rows_of(folder / "sphere.csv.gz"):
        n, f = int(r["stem"]), int(r["filtration"])
        if n <= last and r["tau_torsion"] == "free":
            number[n, f].append(int(r["index"]))
    dim = {p: len(v) for p, v in number.items()}
    factors = {}
    for r in rows_of(folder / "factors.csv"):
        p, k = (int(r["stem"]), int(r["filtration"])), int(r["class"])
        if r["ring"] == "S" and dim.get(p) == 1 and number[p] == [k]:
            factors[r["factor"]] = p, k
    return dim, number, factors


def compare(
    reference: Path, folder: Path, last: int
) -> tuple[Comparison, dict[Place, Rows], dict[Place, list[int]]]:
    dim, number, factors = read_ours(folder, last)
    theirs = {
        (int(r["stem"]), int(r["Adams_filtration"])): int(r["rank"])
        for r in rows_of(reference / "rank.csv")
        if int(r["stem"]) <= last
    }
    dim = {p: d for p, d in dim.items() if p in theirs}
    if wrong := [p for p, d in dim.items() if theirs[p] != d]:
        raise ArithmeticError(f"another dimension in {wrong[:5]}")
    at = {p: name for name, (p, _) in factors.items()}
    product: dict[tuple[str, Place], Rows] = {
        (name, x): [0] * d
        for name, (p, _) in factors.items()
        for x, d in dim.items()
        if (x[0] + p[0], x[1] + p[1]) in dim
    }
    for name, (p, _) in factors.items():
        product[name, (0, 0)] = [1]  # the file has no products with 1
        assert dim[p] == 1
    for r in rows_of(reference / "products.csv"):
        a, b = (
            (int(r[f"stem_{k}"]), int(r[f"Adams_filtration_{k}"])) for k in "12"
        )
        for h, x, k in ((a, b, r["index_2"]), (b, a, r["index_1"])):
            if h in at and (at[h], x) in product:
                product[at[h], x][int(k)] = coefficients(r["product"])
    out = Comparison(dim)
    mine: dict[tuple[str, Place], list[int | None]] = {}
    for r in rows_of(folder / "products-sphere.csv.gz"):
        x, own = (int(r["stem"]), int(r["filtration"])), int(r["index"])
        if x not in dim or own not in number[x]:
            continue
        for name, (p, _) in factors.items():
            to = x[0] + p[0], x[1] + p[1]
            if to not in dim:
                continue
            row = mine.setdefault((name, x), [None] * dim[x])
            cell = r[name]
            if "?" in cell:
                continue
            v = 0
            for term in cell.split("+") if cell != "-" else ():
                i = int(term.rpartition("*")[2])
                if i in number[to]:  # what tau kills is 0 at tau = 1
                    v ^= 1 << number[to].index(i)
            row[number[x].index(own)] = v
    for (name, x), row in sorted(mine.items()):
        p = factors[name][0]
        out.commute(x, (x[0] + p[0], x[1] + p[1]), row, product[name, x])
    out.forms.reduce()
    d2: dict[Place, Rows] = {
        x: [0] * d for x, d in dim.items() if (x[0] - 1, x[1] + 2) in dim
    }
    for r in rows_of(reference / "d2.csv"):
        x = int(r["stem"]), int(r["Adams_filtration"])
        if x in d2:
            d2[x][int(r["index"])] = coefficients(r["target"])
    return out, d2, number


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--products", type=Path, required=True)
    ap.add_argument("--last", type=int, default=113)
    ap.add_argument("--out", type=Path, required=True)
    a = ap.parse_args()
    phi, d2, number = compare(a.reference, a.products, a.last)
    count: Counter[str] = Counter()
    opener = gzip.open if a.out.suffix == ".gz" else open
    with opener(a.out, "wt", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["stem", "filtration", "index", "d2"])
        for x, theirs in sorted(d2.items()):
            if x[0] < 1:
                continue
            found = phi.d2(x, theirs)
            t = x[0] - 1, x[1] + 2
            count["bidegrees"] += 1
            count["not listed"] += found is None
            for e, values in enumerate(found or ()):
                count["classes"] += 1
                count["one value"] += len(values) == 1
                count["one value, not 0"] += (
                    len(values) == 1 and 0 not in values
                )
                if len(values) == 1 << phi.dim[t]:
                    continue
                cell = "|".join(
                    "+".join(str(number[t][b]) for b in bits(v)) or "-"
                    for v in sorted(values)
                )
                w.writerow([*x, number[x][e], cell])
    print(json.dumps(count))


if __name__ == "__main__":
    main()
