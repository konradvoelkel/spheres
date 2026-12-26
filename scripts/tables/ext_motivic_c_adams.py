"""The Adams spectral sequence of the sphere over C at the prime 2 to stem 22: printed differentials and hidden extensions, matched with the
classes of our Ext table, and the pages E_3 and E_4 = E_infinity that follow.

    uv run python scripts/tables/ext_motivic_c_adams.py --write    # data/ext/motivic-c-adams-2.json, a few seconds
    uv run python scripts/tables/ext_motivic_c_adams.py --check

**From the sources**, read on the printed pages: the generators of E_2 with d_2, d_3 on the generators of E_3, and the hidden extensions by tau, 2,
eta and nu, from Isaksen, Wang and Xu (arXiv 2001.04511v3, chapter 8) and from Isaksen, Stable stems (arXiv 1407.8418v2, chapter 7). The two agree
in this range. They say that the lists are complete: Theorems 5.1, 5.7 and 5.37 of the first for the differentials (a generator that is
not listed has d_r = 0), Propositions 4.1.8, 4.1.14, 4.1.19 and 4.1.24 of the second for the extensions by tau, 2, eta and nu to stem 59. The first by
2 start in stem 23 (Table 15 of the first, Table 27 of the second).

**Computed here**, from `motivic-c-large.csv.gz`:

1. *Matching.* A printed name stands for a class in its printed degree (stem, filtration, weight), where the table has the monomials tau^j x. If there
   is one, that is the class (`Table.match`); f_0 is the only name with two, see `AMBIGUOUS`.
2. *Pages.* In each degree d_r is a linear map over F2 that commutes with tau, h_0, h_1, h_2. Its values on the classes that are no such multiples are
   those of the sources, or 0 by the Leibniz rule for the products in `PRODUCTS`. The program stops at a class that is neither, and if the
   values contradict each other.
3. *Groups.* On E_infinity, in a stem and a weight, multiplication by h_0 has cyclic summands. As no extension by 2 is hidden to stem 22, these are the
   summands of the group. `tests/test_ext_motivic_c_adams.py` compares them with the atlas.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
EXT = ROOT / "data" / "ext"
FILE = EXT / "motivic-c-adams-2.json"
LAST = 22  # the differentials into it come from stem 23

type Class = tuple[int, int, int]  # stem, filtration, index in the table
type Degree = tuple[int, int, int]  # stem, filtration, weight
type Vector = int  # over F2, a bit for each class of the degree

IWX, STABLE = "IsaksenWangXu2023", "Isaksen2019StableStems"
# (s, f, w), name, d_2 or "": Isaksen-Wang-Xu, Table 4, p. 101, the same in Stable stems, Table 8, p. 99
GENERATORS: list[tuple[Degree, str, str]] = [
    ((0, 1, 0), "h0", ""),
    ((1, 1, 1), "h1", ""),
    ((3, 1, 2), "h2", ""),
    ((7, 1, 4), "h3", ""),
    ((8, 3, 5), "c0", ""),
    ((9, 5, 5), "P h1", ""),
    ((11, 5, 6), "P h2", ""),
    ((14, 4, 8), "d0", ""),
    ((15, 1, 8), "h4", "h0 h3^2"),
    ((16, 7, 9), "P c0", ""),
    ((17, 4, 10), "e0", "h1^2 d0"),
    ((17, 9, 9), "P^2 h1", ""),
    ((18, 4, 10), "f0", "h0^2 e0"),
    ((19, 3, 11), "c1", ""),
    ((19, 9, 10), "P^2 h2", ""),
    ((20, 4, 11), "t g", ""),
    ((22, 8, 12), "P d0", ""),
    ((23, 5, 14), "h2 g", ""),
    ((23, 7, 12), "i", "P h0 d0"),
]
# Table 6, p. 110; Stable stems, Table 20, p. 115. The next row of either has stem 30, and the first d_4 comes from stem 31.
D3: list[tuple[Degree, str, str]] = [((15, 2, 8), "h0 h4", "h0 d0")]
# by, (s, f, w), from, to, from stems to LAST: Tables 14, 18, 21, pp. 123, 127, 131; Stable stems, Tables 25, 29, 31, pp. 120-122
HIDDEN: list[tuple[str, Degree, str, str]] = [
    ("tau", (22, 7, 13), "c0 d0", "P d0"),
    ("eta", (15, 4, 8), "h0^3 h4", "P c0"),
    ("eta", (21, 5, 11), "t^2 h1 g", "P d0"),
    ("eta", (21, 5, 12), "t h1 g", "c0 d0"),
    ("nu", (20, 6, 11), "t h0^2 g", "P h1 d0"),
    ("nu", (20, 6, 12), "h0^2 g", "h1 c0 d0"),
    ("nu", (22, 4, 13), "h2 c1", "h1^2 h4 c0"),
]
LOCATORS = {
    "d2": {IWX: "§8, Table 4 (v3, p. 101)", STABLE: "Table 8 (v2, p. 99)"},
    "d3": {IWX: "§8, Table 6 (v3, p. 110)", STABLE: "Table 20 (v2, p. 115)"},
    "tau": {IWX: "§8, Table 14 (v3, p. 123)", STABLE: "Table 25 (v2, p. 120)"},
    "eta": {IWX: "§8, Table 18 (v3, p. 127)", STABLE: "Table 29 (v2, p. 121)"},
    "nu": {IWX: "§8, Table 21 (v3, p. 131)", STABLE: "Table 31 (v2, p. 122)"},
}
# Classes that are no multiples by tau, h_0, h_1, h_2 and no generators, as products of generators x y with d_r(x) y = x d_r(y) = 0
PRODUCTS: dict[Class, str] = {
    (14, 2, 0): "h3^2",
    (22, 7, 0): "c0 d0",
    (23, 4, 0): "h4 c0",  # d_2: h0 h3^2 c0, in a degree without classes
}
# Printed names with more than one class of their degree: the class meant, up to classes with d_2 = 0
AMBIGUOUS: dict[Degree, Class] = {
    (18, 4, 10): (18, 4, 1)  # f_0, or f_0 + tau h_1^3 h_4
}
DEGREE: dict[str, Degree] = {
    "t": (0, 0, -1),
    "P": (8, 4, 4),
    "h0": (0, 1, 0),
    "h1": (1, 1, 1),
    "h2": (3, 1, 2),
    "h3": (7, 1, 4),
    "h4": (15, 1, 8),
    "c0": (8, 3, 5),
    "c1": (19, 3, 11),
    "d0": (14, 4, 8),
    "e0": (17, 4, 10),
    "f0": (18, 4, 10),
    "g": (20, 4, 12),
    "i": (23, 7, 12),
}
# what a hidden extension, or a differential d_r, adds to the stem and the weight
SHIFT = {"tau": (0, -1), "eta": (1, 1), "nu": (3, 2), "d": (-1, 0)}
BY = {0: (0, 1, 0), 1: (1, 1, 1), 2: (3, 1, 2)}


def degree(name: str) -> Degree:
    """The degree of a monomial like "t^2 h1 g"."""
    s = f = w = 0
    for word in name.split():
        x, _, n = word.partition("^")
        a, b, c = DEGREE[x]
        k = int(n or 1)
        s, f, w = s + k * a, f + k * b, w + k * c
    return s, f, w


def plus(a: Degree, b: Degree) -> Degree:
    return a[0] + b[0], a[1] + b[1], a[2] + b[2]


def bits(v: int) -> Iterable[int]:
    while v:
        low = v & -v
        yield low.bit_length() - 1
        v ^= low


class Span:
    """A subspace over F2 with a value for each vector, which adds up."""

    def __init__(self) -> None:
        self.rows: dict[int, tuple[Vector, Vector]] = {}

    def rest(self, v: Vector, value: Vector = 0) -> tuple[Vector, Vector]:
        while v and (hit := self.rows.get(v.bit_length())):
            v, value = v ^ hit[0], value ^ hit[1]
        return v, value

    def add(self, v: Vector, value: Vector = 0) -> bool:
        """Is v new? `value` is then what is left of it."""
        v, value = self.rest(v, value)
        if v:
            self.rows[v.bit_length()] = (v, value)
        return bool(v)

    def reduce(self, v: Vector) -> Vector:
        """The normal form modulo the subspace."""
        for n in sorted(self.rows, reverse=True):
            if v >> (n - 1) & 1:
                v ^= self.rows[n][0]
        return v


class Table:
    """Ext over C to stem LAST + 1 (its products to the stems above), as vector spaces: a class x of weight v gives tau^(v - w) x in each weight w."""

    def __init__(self) -> None:
        self.weight: dict[Class, int] = {}
        self.kill: dict[Class, int | None] = {}
        self.by: dict[tuple[Class, int], list[Class]] = {}
        self.places: dict[tuple[int, int], list[Class]] = {}
        with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as fh:
            for r in csv.DictReader(fh):
                x = (int(r["stem"]), int(r["filtration"]), int(r["index"]))
                # targets of hidden extensions by nu lie in stem 25; the tower over stem 0 has no end
                if x[0] > LAST + 3 or (x[0] == 0 and x[1] > LAST):
                    continue
                self.weight[x] = int(r["weight"])
                self.kill[x] = (
                    int(r["tau_torsion"]) if r["tau_torsion"] else None
                )
                self.places.setdefault(x[:2], []).append(x)
                for i, (ds, df, _) in BY.items():
                    self.by[x, i] = [
                        (x[0] + ds, x[1] + df, int(t.split("*")[-1]))
                        for t in r[f"h{i}"].split("+")
                        if t
                    ]
        names = json.loads((EXT / "names-c-2.json").read_text())["rows"]
        self.name: dict[Class, str] = {(s, f, i): n for s, f, i, n in names}

    def basis(self, d: Degree) -> list[Class]:
        """The classes x with tau^j x in the degree d and not 0."""
        out = []
        for x in self.places.get(d[:2], []):
            j, kill = self.weight[x] - d[2], self.kill[x]
            if j >= 0 and (kill is None or j < kill):
                out.append(x)
        return out

    def vector(self, some: Iterable[Class], d: Degree) -> Vector:
        """The sum of the classes, each times its power of tau, in the degree d."""
        out, basis = 0, self.basis(d)
        for x in some:
            if x in basis:
                out ^= 1 << basis.index(x)
        return out

    def times(self, i: int, v: Vector, d: Degree) -> Vector:
        """h_i v."""
        out, basis = 0, self.basis(d)
        for n in bits(v):
            out ^= self.vector(self.by[basis[n], i], plus(d, BY[i]))
        return out

    def tau(self, v: Vector, d: Degree) -> Vector:
        basis = self.basis(d)
        return self.vector([basis[n] for n in bits(v)], plus(d, DEGREE["t"]))

    def match(self, name: str, d: Degree) -> Class:
        """The class x of the table for a printed name, which means tau^j x in the degree d."""
        assert degree(name) == d, f"{name} is not in the degree {d}"
        found = self.basis(d)
        if d in AMBIGUOUS:
            assert len(found) > 1 and AMBIGUOUS[d] in found
            return AMBIGUOUS[d]
        assert len(found) == 1, f"{name}: {found}"
        return found[0]


class Page:
    """E_r: in each degree the cycles modulo the boundaries, as subspaces of E_2."""

    def __init__(self, table: Table) -> None:
        self.t = table
        self.cycles: dict[Degree, list[Vector]] = {}
        self.zero: dict[Degree, Span] = {}

    def at(self, d: Degree) -> tuple[Span, list[Vector]]:
        """The boundaries, and a basis of representatives."""
        n = len(self.t.basis(d))
        zero = self.zero.get(d, Span())
        seen = Span()
        for v, _ in zero.rows.values():
            seen.add(v)
        some = self.cycles.get(d, [1 << i for i in range(n)])
        out = [zero.reduce(v) for v in some if seen.add(v)]
        return zero, out

    def differential(
        self, r: int, printed: dict[Class, tuple[Degree, Class]]
    ) -> tuple[dict[Degree, Span], list[Class]]:
        """d_r in the stems to LAST + 1: in each degree a span of E_r with values. Also the classes on which it had to be given."""
        out: dict[Degree, Span] = {}
        given: list[Class] = []
        places = sorted(p for p in self.t.places if 0 < p[0] <= LAST + 1)
        for s, f in sorted(places, key=lambda p: (p[1], p[0])):
            for w in range(s + 1, -1, -1):  # tau goes down in the weight
                d = (s, f, w)
                zero, basis = self.at(d)
                if not basis:
                    continue
                u = (s - 1, f + r, w)
                below = self.at(u)[0]
                span = Span()
                for v, _ in zero.rows.values():
                    span.add(v)

                def learn(
                    v: Vector,
                    value: Vector,
                    span: Span = span,
                    below: Span = below,
                    d: Degree = d,
                ) -> None:
                    left, more = span.rest(v, value)
                    if left:
                        span.add(v, value)
                    else:
                        assert not below.reduce(more), f"contradiction in {d}"

                above = (s, f, w + 1)
                for v, value in out.get(above, Span()).rows.values():
                    learn(
                        self.t.tau(v, above),
                        self.t.tau(value, plus(u, (0, 0, 1))),
                    )
                for i, by in BY.items():
                    e = (s - by[0], f - by[1], w - by[2])
                    t = (u[0] - by[0], u[1] - by[1], u[2] - by[2])
                    for v, value in out.get(e, Span()).rows.values():
                        learn(
                            self.t.times(i, v, e),
                            self.t.times(i, value, t) if t[0] >= 0 else 0,
                        )
                for v in basis:
                    if not span.rest(v)[0]:
                        continue
                    here = self.t.basis(d)
                    # a class of v whose value is not known yet
                    x = next(
                        here[n]
                        for n in bits(v)
                        if span.rest(self.t.vector([here[n]], d))[0]
                    )
                    given.append(x)
                    value = 0
                    if x in printed:
                        assert printed[x][0] == d
                        value = self.t.vector([printed[x][1]], u)
                        assert value
                    span.add(v, value)
                out[d] = span
        return out, given

    def next(self, r: int, maps: dict[Degree, Span]) -> Page:
        page = Page(self.t)
        for d in maps.keys() | self.zero.keys() | self.cycles.keys():
            old = self.zero.get(d, Span())
            page.zero[d] = Span()
            for v, _ in old.rows.values():
                page.zero[d].add(v)
            s = (d[0] + 1, d[1] - r, d[2])
            for _, value in maps.get(s, Span()).rows.values():
                page.zero[d].add(value)
            if d not in maps:
                page.cycles[d] = self.at(d)[1]
                continue
            below = self.at((d[0] - 1, d[1] + r, d[2]))[0]
            images, kernel = Span(), []
            for v in self.at(d)[1]:
                left, value = maps[d].rest(v)
                assert not left
                # the second entry follows which sum of the basis it is
                rest, track = images.rest(below.reduce(value), v)
                if rest:
                    images.add(below.reduce(value), v)
                else:
                    kernel.append(track)
            page.cycles[d] = kernel
        return page


def groups(page: Page, stem: int, w: int) -> list[int]:
    """The exponents of the cyclic summands under h_0 on E_infinity in a stem and a weight."""
    t = page.t
    rank: list[int] = []  # of h_0^n
    places = sorted(p[1] for p in t.places if p[0] == stem)
    n = 0
    while not rank or rank[-1]:
        total = 0
        for f in places:
            image = Span()
            for x in page.at((stem, f, w))[1]:
                v = x
                for k in range(n):
                    v = t.times(0, v, (stem, f + k, w))
                zero = page.at((stem, f + n, w))[0]
                image.add(zero.reduce(v))
            total += len(image.rows)
        rank.append(total)
        n += 1
    rank += [0]
    out = []
    for k in range(1, len(rank) - 1):
        # summands of exponent k: r(k-1) - 2 r(k) + r(k+1)
        out += [k] * (rank[k - 1] - 2 * rank[k] + rank[k + 1])
    return sorted(out, reverse=True)


def printed(
    t: Table, rows: list[tuple[Degree, str, str]], r: int
) -> dict[Class, tuple[Degree, Class]]:
    """The values that are not 0: class -> its degree, and the class it goes to."""
    out = {}
    for d, name, value in rows:
        if value:
            u = (d[0] - 1, d[1] + r, d[2])
            x, y = t.match(name, d), t.match(value, u)
            assert t.weight[x] == d[2] == t.weight[y], "no power of tau"
            out[x] = (d, y)
    return out


def pages(t: Table) -> tuple[list[Page], list[dict[Degree, Span]]]:
    """E_2, E_3, E_4 with d_2 and d_3. Every class that needed a value is a generator of the source or in `PRODUCTS`."""
    second = Page(t)
    d2, given = second.differential(2, printed(t, GENERATORS, 2))
    known = {t.match(name, d) for d, name, _ in GENERATORS if d[0]}
    assert set(given) == known | set(PRODUCTS)
    assert all(
        degree(name) == (*x[:2], t.weight[x]) for x, name in PRODUCTS.items()
    )
    third = second.next(2, d2)
    d3, _ = third.differential(3, printed(t, D3, 3))
    return [second, third, third.next(3, d3)], [d2, d3]


def fates(
    t: Table, all_pages: list[Page], maps: list[dict[Degree, Span]]
) -> list[list[Any]]:
    """What becomes of each class: [class, r, class it goes to], for the d_r that are not 0, from the stems to LAST + 1."""
    out: list[list[Any]] = []
    for r, page, some in zip((2, 3), all_pages, maps, strict=False):
        for x in sorted(t.weight):
            if not 0 < x[0] <= LAST + 1:
                continue
            d = (x[0], x[1], t.weight[x])
            v, zero = t.vector([x], d), page.at(d)[0]
            if d not in some or not zero.reduce(v):
                continue
            span = Span()
            for b in [*(a for a, _ in zero.rows.values()), *page.at(d)[1]]:
                span.add(b)
            if span.rest(v)[0]:
                continue  # no cycle for the earlier differential
            u = (d[0] - 1, d[1] + r, d[2])
            value = page.at(u)[0].reduce(some[d].rest(v)[1])
            if value:
                basis = t.basis(u)
                (z,) = [basis[n] for n in bits(value)]
                assert t.weight[z] == d[2], "no power of tau in this range"
                out.append([list(x), r, list(z)])
    return out


def table() -> dict[str, Any]:
    t = Table()
    all_pages, maps = pages(t)
    last = all_pages[-1]
    moved = fates(t, all_pages, maps)
    gone = {tuple(z) for x, _, y in moved for z in (x, y)}
    rows = []
    for stem in range(1, LAST + 1):
        for x in sorted(x for x in t.weight if x[0] == stem):
            # x is on the last page in all its weights, or in none
            for w in range(t.weight[x], -1, -1):
                d = (*x[:2], w)
                if x not in t.basis(d):
                    break
                v = t.vector([x], d)
                span = Span()
                for y in last.cycles.get(d, []):
                    span.add(y)
                for y, _ in last.zero[d].rows.values():
                    span.add(y)
                stays = bool(last.zero[d].reduce(v)) and not span.rest(v)[0]
                assert stays == (x not in gone), (x, w)
        found: list[list[Any]] = []  # weight from, weight to, exponents
        for w in range(stem, -1, -1):
            g = groups(last, stem, w)
            if found and found[-1][2] == g:
                found[-1][1] = w
            else:
                found.append([w, w, g])
        found[-1][1] = None  # and all below: nothing starts under the weight 0
        rows.append([stem, [x for x in found if x[2]]])
    hidden = []
    for by, d, source, target in HIDDEN:
        s, w = SHIFT[by]
        x = t.match(source, d)
        u = degree(target)
        assert (u[0], u[2]) == (d[0] + s, d[2] + w)
        assert u[1] > d[1] + (by != "tau"), "it is hidden"
        goal = t.match(target, u)
        hidden.append([by, *d, source, list(x), target, list(goal)])
    return {
        "kind": "the Adams spectral sequence of the sphere over C at the prime 2, stems 0 to 22: printed differentials and hidden extensions, E_infinity and the groups",
        "program": "scripts/tables/ext_motivic_c_adams.py",
        "from_the_sources": "differentials and hidden_extensions, with the names as printed (t for tau, h0^2 g for the class h0 h2 e0)",
        "computed_here": "the class [stem, filtration, index] of motivic-c-large.csv.gz behind each name, d on all other classes, the last page and the groups",
        "names": "those of names-c-2.json are by Isaksen, Wang and Xu (doi:10.5281/zenodo.6987156, CC BY 4.0)",
        "locators": LOCATORS,
        "last_stem": LAST,
        "differentials": [
            [
                r,
                *d,
                name,
                list(t.match(name, d)),
                value,
                list(t.match(value, (d[0] - 1, d[1] + r, d[2]))),
            ]
            for r, some in ((2, GENERATORS), (3, D3))
            for d, name, value in some
            if value
        ],
        "hidden_extensions": hidden,
        "moved": moved,
        "columns": ["stem", "groups"],
        "groups": "[highest weight, lowest weight (null: all below), exponents of the cyclic summands]; the group is 0 in the other weights",
        "rows": rows,
    }


def dump(doc: dict[str, Any]) -> str:
    """One line per row."""
    parts = []
    for key, value in doc.items():
        if isinstance(value, list) and value and isinstance(value[0], list):
            text = ",\n".join(
                "  " + json.dumps(r, separators=(",", ":")) for r in value
            )
            parts.append(f' "{key}": [\n{text}\n ]')
        else:
            parts.append(f' "{key}": {json.dumps(value, ensure_ascii=False)}')
    return "{\n" + ",\n".join(parts) + "\n}\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    some = parser.add_mutually_exclusive_group(required=True)
    some.add_argument("--write", action="store_true")
    some.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = dump(table())
    if args.write:
        FILE.write_text(text)
    elif FILE.read_text() != text:
        print(f"{FILE.relative_to(ROOT)}: not what the program writes")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
