"""The published Adams differentials of S and S/2 at 2, in the bases of our own
program: the input of `unstable-pages` (programs/unstable-ext).

    python scripts/stems/unstable_input.py TOP TABLES KERVAIRE OUT

TABLES is what `unstable-ext TOP --compositions --moore` wrote. KERVAIRE is the
folder kervaire_csv of Lin, Wang and Xu (doi 10.5281/zenodo.14875701).

They name classes by monomials in generators. Which of our classes a generator
is, follows from their relations, from the independence of their basis, and
from their map of S/2 to its top cell, as far as these decide it. Where more
than one choice is left, a fact is written only if it holds for each of them.

A class is a set of bits over the basis of its place (stem, filtration).
"""

import csv
import sys
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator
from itertools import product
from math import prod
from pathlib import Path
from typing import NamedTuple

from unstable_pages import bits, rref

type Place = tuple[int, int]
type Generator = tuple[str, int]  # "S" or "M" (for S/2), and their number
type Monomial = tuple[
    int, ...
]  # generator, exponent, ...; for S/2 then the cell
type Choice = dict[Generator, int]
type Test = Callable[[Choice], bool]
type Products = dict[tuple[Place, int, Place, int], int]

SPECTRA = {"S0": "S", "C2": "M"}
NEVER = 99
MOST = 200_000  # choices tried at once


def _rows(path: Path, encoding: str = "utf-8") -> Iterator[list[str]]:
    with path.open(encoding=encoding, newline="") as file:
        lines = csv.reader(file)
        next(lines)
        yield from lines


def _vector(numbers: str) -> int:
    return sum(1 << int(i) for i in numbers.split())


def _monomial(text: str) -> Monomial:
    return tuple(int(x) for x in text.split(",")) if text.strip() else ()


def _sum(text: str) -> list[Monomial]:
    return [_monomial(m) for m in text.split(";")] if text.strip() else []


def image(columns: list[int], v: int) -> int:
    out = 0
    for i in bits(v):
        out ^= columns[i]
    return out


def span(vectors: Iterable[int]) -> set[int]:
    out = {0}
    for v in vectors:
        if v not in out:
            out |= {v ^ w for w in out}
    return out


def independent(vectors: list[int]) -> bool:
    return len(rref(vectors)) == len(vectors)


class Ours:
    """Ext of S and of S/2 with the products by Ext of S."""

    def __init__(self, folder: Path, top: int) -> None:
        self.dim: dict[tuple[str, Place], int] = defaultdict(int)
        self.products: dict[str, Products] = {"S": {}, "M": {}}
        for n, s, f, d in _rows(folder / "dimensions.csv"):
            if int(n) == top:
                self.dim["S", (int(s), int(f))] = int(d)
        self.cells: dict[Place, list[int]] = defaultdict(
            list
        )  # on the top cell
        for s, f, _, cell, on in _rows(folder / "moore.csv"):
            place = int(s), int(f)
            self.dim["M", place] += 1
            self.cells[place].append(_vector(on) if cell == "top" else 0)
        with (folder / "compositions.csv").open(encoding="utf-8") as file:
            stable = (x for x in file if x.startswith(f"{top},"))
            self._read("S", (x[1:] for x in csv.reader(stable)))
        self._read("M", _rows(folder / "moore_products.csv"))

    def _read(self, spectrum: str, rows: Iterable[list[str]]) -> None:
        for s, f, i, s2, f2, j, xy in rows:
            key = (int(s), int(f)), int(i), (int(s2), int(f2)), int(j)
            self.products[spectrum][key] = _vector(xy)

    def times(self, spectrum: str, p: Place, x: int, q: Place, y: int) -> int:
        if spectrum == "S" and p == (0, 0):
            return y if x else 0
        table, out = self.products[spectrum], 0
        for i in bits(x):
            for j in bits(y):
                out ^= table.get((p, i, q, j), 0)
        return out


class Row(NamedTuple):
    """`level` 9000: a permanent cycle; 10000 - r: d_r is `target` (None: not
    known); less than 5000: hit by d_level."""

    base: int
    target: int | None
    level: int

    @property
    def page(self) -> int:
        return 10000 - self.level if 5000 < self.level != 9000 else NEVER


class Theirs:
    def __init__(self, folder: Path, top: int) -> None:
        self.at: dict[Generator, Place] = {}
        self.basis: dict[tuple[str, Place], dict[int, Monomial]] = defaultdict(
            dict
        )
        self.relations: list[tuple[str, list[Monomial]]] = []
        self.rows: dict[tuple[str, Place], list[Row]] = defaultdict(list)

        def read(name: str) -> Iterator[list[str]]:
            return _rows(folder / f"{name}.csv", "utf-16")

        for name, x in SPECTRA.items():
            for i, _, s, f in read(f"{name}_AdamsE2_generators"):
                if int(s) + int(f) <= top:
                    self.at[x, int(i)] = int(s), int(f)
            for i, m, s, f, _ in read(f"{name}_AdamsE2_basis"):
                if int(s) + int(f) <= top:
                    place = int(s), int(f)
                    self.basis[x, place][int(i)] = _monomial(m)
            self.relations += [
                (x, _sum(r))
                for r, s, f in read(f"{name}_AdamsE2_relations")
                if int(s) + int(f) <= top
            ]
            for s, f, base, target, level in read(f"{name}_AdamsE2_ss"):
                if int(s) + int(f) <= top:
                    to = None if target == "[NULL]" else self._bits(target)
                    row = Row(self._bits(base), to, int(level))
                    self.rows[x, (int(s), int(f))].append(row)
        self.top_cell = {
            ("M", int(i)): _sum(m)
            for i, m in read("map_C2_to_S0")
            if ("M", int(i)) in self.at
        }

    @staticmethod
    def _bits(numbers: str) -> int:
        return sum(1 << i for i in _monomial(numbers))

    def monomials(self, x: str, place: Place) -> list[Monomial]:
        basis = self.basis.get((x, place), {})
        return [basis[i] for i in sorted(basis)]


class Match:
    """`images[g]`: the classes of ours that the generator g of theirs can be."""

    def __init__(self, ours: Ours, theirs: Theirs) -> None:
        self.ours, self.theirs = ours, theirs
        self.images = {
            g: list(range(1, 1 << ours.dim[g[0], place]))
            for g, place in theirs.at.items()
        }
        self.left_out = 0
        self._shorten()

    @staticmethod
    def _factors(x: str, m: Monomial) -> tuple[Monomial, Generator | None]:
        return (m, None) if x == "S" else (m[:-1], ("M", m[-1]))

    def generators(self, x: str, sums: Iterable[Monomial]) -> set[Generator]:
        out: set[Generator] = set()
        for m in sums:
            powers, cell = self._factors(x, m)
            out |= {("S", g) for g in powers[::2]}
            if cell:
                out.add(cell)
        return out

    def value(self, x: str, m: Monomial, choice: Choice) -> int:
        powers, cell = self._factors(x, m)
        p, v = (self.theirs.at[cell], choice[cell]) if cell else ((0, 0), 1)
        for g, exponent in zip(powers[::2], powers[1::2], strict=True):
            q = self.theirs.at["S", g]
            for _ in range(exponent):
                v = self.ours.times(x, p, v, q, choice["S", g])
                p = p[0] + q[0], p[1] + q[1]
        return v

    def add(self, x: str, sums: Iterable[Monomial], choice: Choice) -> int:
        out = 0
        for m in sums:
            out ^= self.value(x, m, choice)
        return out

    def choices(self, generators: set[Generator]) -> Iterator[Choice]:
        names = sorted(generators)
        for c in product(*(self.images[g] for g in names)):
            yield dict(zip(names, c, strict=True))

    def _zero(self, x: str, sums: list[Monomial]) -> Test:
        return lambda c: self.add(x, sums, c) == 0

    def _basis(self, x: str, monomials: list[Monomial]) -> Test:
        return lambda c: independent([self.value(x, m, c) for m in monomials])

    def _on_top(self, g: Generator, sums: list[Monomial]) -> Test:
        cells = self.ours.cells[self.theirs.at[g]]
        return lambda c: image(cells, c[g]) == self.add("S", sums, c)

    def _conditions(self) -> Iterator[tuple[set[Generator], Test]]:
        for x, sums in self.theirs.relations:
            yield self.generators(x, sums), self._zero(x, sums)
        for x, place in self.theirs.basis:
            if place != (0, 0):
                monomials = self.theirs.monomials(x, place)
                yield self.generators(x, monomials), self._basis(x, monomials)
        for g, sums in self.theirs.top_cell.items():
            yield self.generators("S", sums) | {g}, self._on_top(g, sums)

    def _shorten(self) -> None:
        conditions = list(self._conditions())
        changed = set(self.images)
        while changed:
            now, changed, self.left_out = changed, set(), 0
            for generators, test in conditions:
                if generators and not generators & now:
                    continue
                if prod(len(self.images[g]) for g in generators) > MOST:
                    self.left_out += 1
                    continue
                good = [c for c in self.choices(generators) if test(c)]
                if not good:
                    raise ValueError(f"no image is possible: {generators}")
                for g in generators:
                    kept = sorted({c[g] for c in good})
                    if len(kept) < len(self.images[g]):
                        self.images[g] = kept
                        changed.add(g)


class Fact(NamedTuple):
    """The class survives to E_life and not beyond E_end. If `page` is not 0,
    `values` are the possible representatives of d_page."""

    life: int
    end: int
    page: int = 0
    values: frozenset[int] = frozenset()


type Facts = tuple[dict[int, Fact], dict[int, int]]


def _facts(match: Match, x: str, place: Place, top: int) -> Iterator[Facts]:
    """For each choice: what is known of each class, and from which page on
    a class is 0."""
    theirs = match.theirs
    rows = theirs.rows[x, place]
    basis = theirs.monomials(x, place)
    targets = {
        row.page: theirs.monomials(x, (place[0] - 1, place[1] + row.page))
        for row in rows
        if row.target is not None and row.page < NEVER
        if sum(place) + row.page - 1 <= top
    }
    all_monomials = basis + [m for ms in targets.values() for m in ms]
    for choice in match.choices(match.generators(x, all_monomials)):
        ours = [match.value(x, m, choice) for m in basis]
        if not independent(ours):
            continue
        bases = [image(ours, row.base) for row in rows]
        if not independent(bases) or len(bases) != len(ours):
            raise ValueError(f"the rows are no basis: {x} {place}")
        to = {}
        for r, ms in targets.items():
            columns = [match.value(x, m, choice) for m in ms]
            before = theirs.rows[x, (place[0] - 1, place[1] + r)]
            hit = [image(columns, y.base) for y in before if y.level < r]
            to[r] = columns, span(hit)
        if not all(independent(columns) for columns, _ in to.values()):
            continue
        facts = {}
        for some in range(1, 1 << len(rows)):
            chosen = [rows[i] for i in bits(some)]
            page = min(row.page for row in chosen)
            first = [row.target for row in chosen if row.page == page]
            fact = Fact(page, page)
            if None in first or page == NEVER:
                fact = Fact(page, NEVER)
            elif page in to:
                columns, hit_before = to[page]
                v = 0
                for target in first:
                    v ^= image(columns, target or 0)
                fact = Fact(
                    page, page, page, frozenset(v ^ w for w in hit_before)
                )
            facts[image(bases, some)] = fact
        hits: dict[int, int] = {}
        for level in sorted({row.level for row in rows if row.level < 5000}):
            low = zip(bases, rows, strict=True)
            for y in span(b for b, row in low if row.level <= level):
                hits.setdefault(y, level + 1)
        yield facts, hits


def _common(facts: list[Fact]) -> Fact:
    """What holds for each of the choices."""
    life, end = min(f.life for f in facts), max(f.end for f in facts)
    pages = {f.page for f in facts}
    if len(pages) > 1 or pages == {0}:
        return Fact(life, end)
    return Fact(
        life, end, pages.pop(), frozenset().union(*(f.values for f in facts))
    )


def lines(match: Match, top: int) -> Iterator[str]:
    yield "spectrum,stem,filtration,class,life,end,page,values,hit"
    for x, place in sorted(match.theirs.basis):
        if place == (0, 0) or sum(place) > top or (x == "S" and place[1] == 0):
            continue
        choices = list(_facts(match, x, place, top))
        for v in choices[0][0]:
            fact = _common([facts[v] for facts, _ in choices])
            hit = max(hits.get(v, NEVER) for _, hits in choices)
            values = " ".join(map(str, sorted(fact.values)))
            numbers = f"{x},{place[0]},{place[1]},{v},{fact.life},{fact.end}"
            yield f"{numbers},{fact.page},{values},{hit if hit < NEVER else 0}"


def main() -> None:
    top, tables, kervaire = (
        int(sys.argv[1]),
        Path(sys.argv[2]),
        Path(sys.argv[3]),
    )
    match = Match(Ours(tables, top), Theirs(kervaire, top))
    Path(sys.argv[4]).write_text(
        "\n".join(lines(match, top)) + "\n", encoding="utf-8"
    )
    several = {g: len(i) for g, i in match.images.items() if len(i) > 1}
    print(
        f"{len(match.images)} generators, conditions left out: {match.left_out}"
    )
    print(
        "more than one choice:",
        *(f"{g[0]}{match.theirs.at[g]}" for g in several),
    )


if __name__ == "__main__":
    main()
