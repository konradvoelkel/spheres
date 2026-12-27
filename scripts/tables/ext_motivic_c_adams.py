"""The Adams spectral sequence of the sphere over C at the prime 2 to stem 40: printed differentials and hidden extensions, matched with the
classes of our Ext table, and the pages E_3, E_4 and E_5 = E_infinity that follow.

    uv run python scripts/tables/ext_motivic_c_adams.py --write    # data/ext/motivic-c-adams-2.json, a few seconds
    uv run python scripts/tables/ext_motivic_c_adams.py --check

**From the sources**, read on the printed pages: the generators of E_2 with d_2, d_3 and d_4 on the generators
of E_3 and E_4, and the hidden extensions by tau, 2,
eta and nu, from Isaksen, Wang and Xu (arXiv 2001.04511v3, chapter 8) and from Isaksen, Stable stems (arXiv 1407.8418v2, chapter 7). The two agree
in this range. They say that the lists are complete: Theorems 5.1, 5.7, 5.37, 5.58 and 5.68 of the first for the differentials (a generator that is
not listed has d_r = 0; the first d_5 comes from stem 56, the first later one from stem 68), Propositions 4.1.8, 4.1.14, 4.1.19 and 4.1.24 of the second for the extensions by tau, 2, eta and nu to stem 59, with a few
possible exceptions from stem 48 on.

**Computed here**, from `motivic-c-large.csv.gz`:

1. *Matching.* A printed name stands for a class in its printed degree (stem, filtration, weight), where the table has the monomials tau^j x. If there
   is one, that is the class (`Table.match`); for a few names there are two, see `AMBIGUOUS`.
2. *Pages.* In each degree d_r is a linear map over F2 that commutes with tau, h_0, h_1, h_2. Its values on the classes that are no such multiples are
   those of the sources, or follow by the Leibniz rule for the products in `PRODUCTS`. The program stops at a class that is neither, and if the
   values contradict each other. A value may hold only below some weight: tau h_1 d_0^2 is hit, h_1 d_0^2 is not.
3. *Groups.* On E_infinity, in a stem and a weight, multiplication by 2 is h_0 and the hidden extensions by 2. Where neither is there on a
   class, an element of it has order 2 (`research/c-motivic-stems-23-to-30.md`, step 6), so the cyclic summands on
   E_infinity are those of the group. `tests/test_ext_motivic_c_adams.py` compares them with the atlas, and the orders
   with the homotopy of the cofibre of tau.
"""

from __future__ import annotations

import argparse
import csv
import functools
import gzip
import json
import operator
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
EXT = ROOT / "data" / "ext"
FILE = EXT / "motivic-c-adams-2.json"
LAST = 40  # the differentials into it come from stem 41

type Class = tuple[int, int, int]  # stem, filtration, index in the table
type Degree = tuple[int, int, int]  # stem, filtration, weight
type Vector = int  # over F2, a bit for each class of the degree
type Printed = dict[Degree, list[tuple[Vector, Vector]]]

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
    ((24, 11, 13), "P^2 c0", ""),
    ((25, 8, 14), "P e0", "P h1^2 d0"),
    ((25, 13, 13), "P^3 h1", ""),
    ((26, 7, 14), "j", "P h0 e0"),
    ((27, 5, 16), "h3 g", "h0 h2^2 g"),
    ((27, 13, 14), "P^3 h2", ""),
    ((29, 7, 16), "k", "h0 d0^2"),
    ((30, 6, 16), "D h2^2", ""),
    ((30, 12, 16), "P^2 d0", ""),
    ((31, 1, 16), "h5", "h0 h4^2"),
    ((31, 5, 17), "n", ""),
    ((32, 4, 18), "d1", ""),
    ((32, 6, 17), "D h1 h3", ""),
    ((32, 7, 18), "l", "h0 d0 e0"),
    ((32, 15, 17), "P^3 c0", ""),
    ((33, 4, 18), "p", ""),
    ((33, 12, 18), "P^2 e0", "P^2 h1^2 d0"),
    ((33, 17, 17), "P^4 h1", ""),
    ((34, 11, 18), "P j", "P^2 h0 e0"),
    ((35, 7, 20), "m", "h0 e0^2"),
    ((35, 17, 18), "P^4 h2", ""),
    ((36, 6, 20), "T", ""),
    ((37, 5, 20), "x", ""),
    ((37, 8, 22), "e0 g", "h1^2 e0^2"),
    ((38, 4, 21), "e1", ""),
    ((38, 6, 20), "D h3^2", "h0^3 x"),
    ((38, 16, 20), "P^3 d0", ""),
    ((39, 7, 23), "c1 g", ""),
    ((39, 9, 21), "D h1 d0", ""),
    ((39, 15, 20), "P^2 i", "P^3 h0 d0"),
    ((40, 4, 22), "f1", ""),
    ((40, 8, 23), "t g^2", ""),
    ((40, 19, 21), "P^4 c0", ""),
    ((41, 3, 22), "c2", "h0 f1"),
    ((41, 10, 22), "D h0^2 e0", ""),
    ((41, 16, 22), "P^3 e0", "P^3 h1^2 d0"),
    ((41, 21, 21), "P^5 h1", ""),
]
# Table 6, p. 110; Stable stems, Table 20, p. 115, where D h_2^2 is called r
D3: list[tuple[Degree, str, str]] = [
    ((15, 2, 8), "h0 h4", "h0 d0"),
    ((30, 6, 16), "D h2^2", "t h1 d0^2"),
    ((31, 4, 16), "h0^3 h5", "h0 D h2^2"),
    ((31, 8, 17), "t d0 e0", "P c0 d0"),
    ((34, 2, 18), "h2 h5", "t h1 d1"),
    ((37, 8, 21), "t e0 g", "c0 d0^2"),
    ((38, 4, 21), "e1", "h1 T"),
    ((39, 12, 21), "t P d0 e0", "P^2 c0 d0"),
]
# Table 7, p. 113; Stable stems, Table 21, p. 116. The first d_5 of either comes from stem 56 (Table 8, p. 115; Table 22, p. 116).
D4: list[tuple[Degree, str, str]] = [
    ((31, 8, 16), "t^2 d0 e0 + h0^7 h5", "P^2 d0"),
    ((37, 8, 20), "t^2 e0 g", "P d0^2"),
    ((38, 2, 20), "h3 h5", "h0 x"),
    ((39, 12, 20), "t^2 P d0 e0", "P^3 d0"),
]
# by, (s, f, w), from, to, from stems to LAST: Tables 14, 15, 18, 21, pp. 123, 125, 127, 131; the same in Stable stems, Tables 25, 27, 29, 31, pp. 120-122
HIDDEN: list[tuple[str, Degree, str, str]] = [
    ("tau", (22, 7, 13), "c0 d0", "P d0"),
    ("tau", (23, 8, 14), "h1 c0 d0", "P h1 d0"),
    ("tau", (28, 6, 17), "h1 h3 g", "d0^2"),
    ("tau", (29, 7, 18), "h1^2 h3 g", "h1 d0^2"),
    ("tau", (40, 9, 23), "t h0 g^2", "D h1^2 d0"),
    ("2", (23, 6, 13), "t h0 h2 g", "P h1 d0"),
    ("2", (23, 6, 14), "h0 h2 g", "h1 c0 d0"),
    ("2", (40, 8, 22), "t^2 g^2", "D h1^2 d0"),
    ("eta", (15, 4, 8), "h0^3 h4", "P c0"),
    ("eta", (21, 5, 11), "t^2 h1 g", "P d0"),
    ("eta", (21, 5, 12), "t h1 g", "c0 d0"),
    ("eta", (23, 9, 12), "h0^2 i", "P^2 c0"),
    ("eta", (31, 11, 16), "h0^10 h5", "P^3 c0"),
    ("eta", (38, 4, 20), "h0^2 h3 h5", "t^2 c1 g"),
    ("eta", (39, 17, 20), "P^2 h0^2 i", "P^4 c0"),
    ("eta", (40, 8, 21), "t^3 g^2", "D h0^2 e0"),
    ("nu", (20, 6, 11), "t h0^2 g", "P h1 d0"),
    ("nu", (20, 6, 12), "h0^2 g", "h1 c0 d0"),
    ("nu", (22, 4, 13), "h2 c1", "h1^2 h4 c0"),
    ("nu", (26, 6, 15), "t h2^2 g", "h1 d0^2"),
    ("nu", (30, 2, 16), "h4^2", "p"),
    ("nu", (32, 6, 17), "D h1 h3", "t^2 h1 e0^2"),
    ("nu", (39, 9, 21), "D h1 d0", "t d0^3"),
    ("nu", (40, 10, 23), "t h0^2 g^2", "h1 d0^3"),
    ("nu", (40, 10, 24), "h0^2 g^2", "h1 c0 e0^2"),
]
LOCATORS = {
    "d2": {IWX: "§8, Table 4 (v3, p. 101)", STABLE: "Table 8 (v2, p. 99)"},
    "d3": {IWX: "§8, Table 6 (v3, p. 110)", STABLE: "Table 20 (v2, p. 115)"},
    "d4": {IWX: "§8, Table 7 (v3, p. 113)", STABLE: "Table 21 (v2, p. 116)"},
    "2": {IWX: "§8, Table 15 (v3, p. 125)", STABLE: "Table 27 (v2, p. 121)"},
    "tau": {IWX: "§8, Table 14 (v3, p. 123)", STABLE: "Table 25 (v2, p. 120)"},
    "eta": {
        IWX: "§8, Table 18 (v3, p. 127)",
        STABLE: "Table 29 (v2, pp. 121–122)",
    },
    "nu": {IWX: "§8, Table 21 (v3, p. 131)", STABLE: "Table 31 (v2, p. 122)"},
}
# Classes that are no multiples by tau, h_0, h_1, h_2 and no generators, as products of generators, and d_2 by the Leibniz rule
PRODUCTS: dict[Class, tuple[str, str]] = {
    (14, 2, 0): ("h3^2", ""),
    (22, 7, 0): ("c0 d0", ""),
    (23, 4, 0): ("h4 c0", ""),  # d_2: h0 h3^2 c0, in a degree without classes
    (25, 7, 0): ("c0 e0", "h1^2 c0 d0"),
    (28, 8, 0): ("d0^2", ""),
    (30, 2, 0): ("h4^2", ""),
    (30, 11, 0): ("P c0 d0", ""),
    (31, 8, 0): ("d0 e0", "h1^2 d0^2"),
    (33, 11, 0): ("P c0 e0", "P h1^2 c0 d0"),
    (34, 8, 0): ("e0^2", ""),
    (36, 11, 0): ("c0 d0^2", ""),
    (36, 12, 0): ("P d0^2", ""),
    (37, 11, 1): ("d0 i", "P h0 d0^2"),
    (38, 2, 0): ("h3 h5", ""),  # d_2: h0 h3 h4^2 = 0
    (38, 15, 1): ("P^2 c0 d0", ""),
    (39, 4, 0): ("h5 c0", ""),  # d_2: h0 h4^2 c0 = 0
    (39, 11, 0): ("c0 d0 e0", "h1^2 c0 d0^2"),
    (39, 12, 0): ("P d0 e0", "P h1^2 d0^2"),
    (40, 6, 1): ("P h1 h5", ""),  # d_2: P h1 h0 h4^2 = 0
    (40, 11, 1): ("d0 j", "P h0 d0 e0"),
    (41, 15, 1): ("P^2 c0 e0", "P^2 h1^2 c0 d0"),
}
# The other classes of E_3 whose d_3 could be nonzero for reasons of degree. It is 0: they are not in Table 6 (Isaksen-Wang-Xu, Theorem 5.7,
# p. 36; f_1 is listed there with the value 0), and the first three detect eta_4, nu_4 (Table 1 of Stable stems, p. 95) and sigma eta_4 (Lemma 4.2.83 there). For d_4 there is one, h_0 h_2 h_5 (Theorem 5.37, p. 43).
ZERO: list[tuple[int, Degree, str]] = [
    (3, (16, 2, 9), "h1 h4"),
    (3, (18, 2, 10), "h2 h4"),
    (3, (23, 4, 13), "h4 c0"),
    (3, (32, 2, 17), "h1 h5"),
    (3, (36, 6, 20), "T"),
    (3, (38, 2, 20), "h3 h5"),
    (3, (40, 4, 22), "f1"),
    (3, (40, 6, 21), "P h1 h5"),
    (3, (41, 10, 22), "D h0^2 e0"),
    (4, (34, 3, 18), "h0 h2 h5"),
]
# Printed names with more than one class of their degree: the class meant
AMBIGUOUS: dict[str, Class] = {
    "f0": (18, 4, 1),  # f_0, or f_0 + tau h_1^3 h_4; d_2 is the same on both
    # the others are products, which the table has
    "h0^2 i": (23, 9, 1),
    "t^2 d0 e0": (31, 8, 0),
    "h0^7 h5": (31, 8, 1),
    "D h3^2": (38, 6, 1),
    "h0^3 x": (37, 8, 1),
    "t^2 e0 g": (37, 8, 0),
    "f1": (40, 4, 0),
    "h0 f1": (40, 5, 0),
    "h0^2 h3 h5": (38, 4, 1),
    "P^2 h0^2 i": (39, 17, 2),
    "h1 d0^3": (43, 13, 0),
    "P h1 h5": (40, 6, 1),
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
    "D": (24, 4, 12),
    "j": (26, 7, 14),
    "k": (29, 7, 16),
    "h5": (31, 1, 16),
    "n": (31, 5, 17),
    "p": (33, 4, 18),
    "d1": (32, 4, 18),
    "l": (32, 7, 18),
    "m": (35, 7, 20),
    "T": (
        36,
        6,
        20,
    ),  # printed as t, which means tau here; the class T of our tables
    "x": (37, 5, 20),
    "e1": (38, 4, 21),
    "f1": (40, 4, 22),
    "c2": (41, 3, 22),
}
# what a hidden extension, or a differential d_r, adds to the stem and the weight
SHIFT = {"tau": (0, -1), "2": (0, 0), "eta": (1, 1), "nu": (3, 2)}
BY = {0: (0, 1, 0), 1: (1, 1, 1), 2: (3, 1, 2)}


def degree(name: str) -> Degree:
    """The degree of a monomial like "t^2 h1 g", or of a sum of such."""
    first, *more = name.split(" + ")
    if more:
        assert all(degree(x) == degree(first) for x in more)
        name = first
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
        if name in AMBIGUOUS:
            assert len(found) > 1 and AMBIGUOUS[name] in found
            return AMBIGUOUS[name]
        assert len(found) == 1, f"{name}: {found}"
        return found[0]

    def read(self, name: str, d: Degree) -> Vector:
        """The same for a sum, as a vector of the degree d."""
        return self.vector([self.match(x, d) for x in name.split(" + ")], d)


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
        self, r: int, printed: Printed
    ) -> tuple[dict[Degree, Span], list[tuple[Degree, Vector, Vector]]]:
        """d_r in the stems to LAST + 1: in each degree a span of E_r with values. Also the values that had to be given."""
        out: dict[Degree, Span] = {}
        given: list[tuple[Degree, Vector, Vector]] = []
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
                for v, value in printed.get(d, []):
                    assert value and span.rest(v)[0], f"{d}: known already"
                    given.append((d, v, value))
                    span.add(v, value)
                for v in basis:
                    if span.rest(v)[0]:
                        given.append((d, v, 0))
                        span.add(v)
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
    """The exponents of the cyclic summands of the group in a stem and a weight: those of multiplication by 2 on E_infinity, which is h_0 and
    the hidden extensions by 2."""
    t = page.t
    basis: list[tuple[int, Vector]] = []
    place: dict[int, Span] = {}  # the filtration -> its part of the basis
    for f in sorted(p[1] for p in t.places if p[0] == stem):
        span = Span()
        for v in page.at((stem, f, w))[1]:
            span.add(v, 1 << len(basis))
            basis.append((f, v))
        place[f] = span
    twice = [0] * len(basis)

    def add(n: int, f: int, v: Vector) -> None:
        left, value = place[f].rest(page.at((stem, f, w))[0].reduce(v))
        assert not left
        twice[n] ^= value

    for n, (f, v) in enumerate(basis):
        if (image := t.times(0, v, (stem, f, w))) and f + 1 in place:
            add(n, f + 1, image)
    for by, d, source, target in HIDDEN:
        if by != "2" or d[0] != stem or w > d[2]:
            continue
        x, y = (t.match(source, d), t.match(target, degree(target)))
        a, b = t.vector([x], (*x[:2], w)), t.vector([y], (*y[:2], w))
        (n,) = [n for n, (f, _) in enumerate(basis) if f == d[1]]
        if page.at((*y[:2], w))[0].reduce(b):
            assert basis[n][1] == a and not twice[n]
            add(n, y[1], b)
    rank = [len(basis)]  # of the powers of 2
    now = [1 << n for n in range(len(basis))]
    while rank[-1]:
        now = [
            functools.reduce(operator.xor, (twice[k] for k in bits(v)), 0)
            for v in now
        ]
        image_span = Span()
        for v in now:
            image_span.add(v)
        rank.append(len(image_span.rows))
    rank += [0]
    out = []
    for k in range(1, len(rank) - 1):
        # summands of exponent k: r(k-1) - 2 r(k) + r(k+1)
        out += [k] * (rank[k - 1] - 2 * rank[k] + rank[k + 1])
    return sorted(out, reverse=True)


def printed(t: Table, rows: list[tuple[Degree, str, str]], r: int) -> Printed:
    """The values that are not 0, as vectors of their degrees."""
    out: Printed = {}
    for d, name, value in rows:
        if value:
            u = (d[0] - 1, d[1] + r, d[2])
            assert degree(value) == u
            out.setdefault(d, []).append((t.read(name, d), t.read(value, u)))
    return out


def pages(t: Table) -> tuple[list[Page], list[dict[Degree, Span]]]:
    """E_2 to E_5 with d_2, d_3, d_4. Every class that needed a value for d_2 is a generator of the source or in `PRODUCTS`; for d_3 and d_4 the
    values that are not printed are 0 by their degree or in `ZERO`."""
    products = [
        ((*x[:2], t.weight[x]), name, value)
        for x, (name, value) in PRODUCTS.items()
    ]
    every = [Page(t)]
    maps = []
    for r, some in ((2, GENERATORS + products), (3, D3), (4, D4)):
        d, given = every[-1].differential(r, printed(t, some, r))
        if r == 2:
            known = {(p, t.read(name, p)) for p, name, _ in some if p[0]}
            assert {(p, v) for p, v, _ in given} == known
        else:
            doubt = {
                p
                for p, _, value in given
                if not value and every[-1].at((p[0] - 1, p[1] + r, p[2]))[1]
            }
            assert doubt == {p for q, p, _ in ZERO if q == r}, (r, doubt)
        maps.append(d)
        every.append(every[-1].next(r, d))
    return every, maps


def moves(
    t: Table, all_pages: list[Page], maps: list[dict[Degree, Span]]
) -> list[list[Any]]:
    """The d_r that are not 0, from the stems to LAST + 1: [classes, r, class, w] says that d_r of the sum of the classes is the class, each
    times its power of tau in the weight w; w is the highest such weight, and the multiples by tau follow."""
    out: list[list[Any]] = []
    for r, page, some in zip((2, 3, 4), all_pages, maps, strict=False):
        for d in sorted(some, key=lambda d: (d[0], d[1], -d[2])):
            zero, basis = page.at(d)
            u = (d[0] - 1, d[1] + r, d[2])
            below = page.at(u)[0]
            old = Span()  # the multiples by tau of what is here one weight up
            up = (*d[:2], d[2] + 1)
            for v in page.at(up)[1] if up in some else []:
                if page.at((u[0], u[1], u[2] + 1))[0].reduce(
                    some[up].rest(v)[1]
                ):
                    old.add(zero.reduce(t.tau(v, up)))
            for v in basis:
                value = below.reduce(some[d].rest(v)[1])
                if not value or not old.rest(v)[0]:
                    continue
                left, right = t.basis(d), t.basis(u)
                (z,) = [right[n] for n in bits(value)]
                out.append([[list(left[n]) for n in bits(v)], r, list(z), d[2]])
    return out


def weights(
    t: Table, last: Page, stem: int
) -> list[tuple[Class, int, int | None]]:
    """The classes of a stem that are not 0 on the last page, with the highest and the lowest weight (None: all below)."""
    out: list[tuple[Class, int, int | None]] = []
    for x in sorted(x for x in t.weight if x[0] == stem):
        here = []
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
            if last.zero[d].reduce(v) and not span.rest(v)[0]:
                here.append(w)
        if here:
            assert here == list(range(here[0], here[-1] - 1, -1))
            out.append((x, here[0], here[-1] or None))
    return out


def table() -> dict[str, Any]:
    t = Table()
    all_pages, maps = pages(t)
    last = all_pages[-1]
    rows, partly = [], []
    for stem in range(1, LAST + 1):
        for x, high, low in weights(t, last, stem):
            whole = t.weight[x] - (t.kill[x] or 0) + 1 if t.kill[x] else None
            if (high, low) != (t.weight[x], whole):
                partly.append([list(x), high, low])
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
        "kind": f"the Adams spectral sequence of the sphere over C at the prime 2, stems 0 to {LAST}: printed differentials and hidden extensions, E_infinity and the groups",
        "program": "scripts/tables/ext_motivic_c_adams.py",
        "from_the_sources": "differentials and hidden_extensions, with the names as printed (t for tau, D for Delta, h0^2 g for the class h0 h2 e0)",
        "computed_here": "the classes [stem, filtration, index] of motivic-c-large.csv.gz behind each name, d on all other classes, the last page and the groups",
        "names": "those of names-c-2.json are by Isaksen, Wang and Xu (doi:10.5281/zenodo.6987156, CC BY 4.0)",
        "locators": LOCATORS,
        "last_stem": LAST,
        "differentials": [
            [
                r,
                *d,
                name,
                [list(t.match(x, d)) for x in name.split(" + ")],
                value,
                list(t.match(value, (d[0] - 1, d[1] + r, d[2]))),
            ]
            for r, some in ((2, GENERATORS), (3, D3), (4, D4))
            for d, name, value in some
            if value
        ],
        "hidden_extensions": hidden,
        "moves": "[classes, r, class, w]: d_r of the sum of the classes is the class, each times its power of tau in the weight w; so for the multiples by tau, and in no higher weight",
        "moved": moves(t, all_pages, maps),
        "stays_partly": partly,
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
