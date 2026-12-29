"""The Adams spectral sequence over R at the prime 2 in the coweights 0 to 11, from the products of `ext_motivic_r_products.py` and the printed tables of
Belmont and Isaksen (arXiv 2001.03606v1), and what it forces about the stable groups over R.

1. **d_2.** The linear maps on Ext of the degree of d_2 that satisfy the Leibniz rule and commute with rho are computed. The printed values of the
   algebra generators (Table 12, and 0 for every other generator, Theorem 8.6) single one out; every row of Table 12 is either used or reproduced.
2. **d_3** likewise on E_3 (Table 13, Theorem 8.13). There are no longer differentials to coweight 12 (Theorem 8.13), so E_4 is E_infinity. This gives
   the order of each group.
3. **Extensions.** 2 = h + rho eta, h detected by h_0 (Remark 2.2), rho h = 0 and h eta = 0. Table 14 is read as the complete list of the hidden
   extensions by rho to coweight 11 (Proposition 9.1); of Tables 15 and 16 only the rows are used. `ext_motivic_r_groups.py` has the rules that follow
   for the groups, with their proofs, which are ours (`proofs/ext-r-groups.md`). A group with more than one possibility may still be determined by a better argument.

What is out of reach: the classes with stem + filtration above 39 or filtration above 16 are left out (they span an ideal that the differentials
respect). No group in the cells listed in `CELLS` sees them: `proofs/ext-r-groups.md`, step 2.

    uv run python scripts/tables/ext_motivic_r_adams.py --write    # data/ext/motivic-r-adams-2.json, about five minutes
    uv run python scripts/tables/ext_motivic_r_adams.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Callable, Iterable
from functools import cache
from pathlib import Path
from typing import Any

import ext_motivic_r as R
import ext_motivic_r_products as P

ROOT = Path(__file__).resolve().parents[2]
FILE = ROOT / "data" / "ext" / "motivic-r-adams-2.json"
TOTAL, LAST, COWEIGHT = 39, 16, 12
NAMED = 30  # the last stem of motivic-r-generators-2.json, which has the names

Degree = tuple[int, int, int]  # coweight, stem, filtration
Vector = int
Echelon = dict[int, int]

# the cells in which nothing is lost by the bounds TOTAL and LAST
CELLS = {
    **{c: range(1, 15) for c in (4, 5, 6)},
    7: range(1, 19),
    8: range(1, 25),
    9: range(1, 25),
    10: range(1, 27),
    11: range(1, 25),
}

NAMES: dict[str, P.Class] = {
    "h0": (0, 0, 1, 0),
    "h1": (0, 1, 1, 0),
    "th1": (1, 1, 1, 0),
    "h2": (1, 3, 1, 0),
    "t2h0": (2, 0, 1, 0),
    "t2h2": (3, 3, 1, 0),
    "h3": (3, 7, 1, 0),
    "t4h0": (4, 0, 1, 0),
    "t5h1": (5, 1, 1, 0),
    "t4h3": (7, 7, 1, 0),
    "h4": (7, 15, 1, 0),
    "th2^2": (3, 6, 2, 0),
    "t2h3^2": (8, 14, 2, 0),
    "c0": (3, 8, 3, 0),
    "tc0": (4, 8, 3, 0),
    "t5c0": (8, 8, 3, 0),
    "t9c0": (12, 8, 3, 0),
    "t3c1": (11, 19, 3, 0),
    "th0h3^2": (7, 14, 3, 0),
    "d0": (6, 14, 4, 0),
    "e0": (7, 17, 4, 0),
    "f0": (8, 18, 4, 1),
    "t2e0": (9, 17, 4, 0),
    "t2f0": (10, 18, 4, 1),
    "tPh1": (5, 9, 5, 0),
    "Ph2": (5, 11, 5, 0),
    "h2g": (9, 23, 5, 0),
    "h3g": (11, 27, 5, 0),
    "t2h1g": (10, 21, 5, 0),
    "t5h0^2d0": (11, 14, 6, 0),
    "tPc0": (8, 16, 7, 0),
    "t4Pc0": (11, 16, 7, 0),
    "t5Pc0": (12, 16, 7, 0),
    "j": (12, 26, 7, 0),
    "h0i": (11, 23, 8, 0),
    "Ph0d0": (10, 22, 9, 0),
    "tPh0^2d0": (11, 22, 10, 0),
    "P2c0": (11, 24, 11, 0),
    "tP2c0": (12, 24, 11, 0),
}

# Table 12 with the targets as products. Where Ext over R has a relation, the other rows follow from the first three (`Adams.second`).
TABLE_12 = {
    "h4": "h0 h3 h3",
    "th0h3^2": "r^2 h1 d0",
    "h3g": "h1 h1 h1 h4 c0",
    "e0": "h1 h1 d0",
    "f0": "h0 h0 e0",
    "t2e0": "th1 th1 d0",
    "t2f0": "h0 h0 t2e0 + r^3 th2^2 d0",
    "t2h1g": "r^2 c0 d0",
    "h0i": "h0 Ph0d0",
    "j": "Ph2 d0",
}
TABLE_13 = {
    "h0 h4": "h0 d0 + r h1 d0",
    "th2^2 t2e0": "r tPh1 d0",
    "r j": "tPh1 h1 d0",
}
HIDDEN = {
    "rho": {  # Table 14
        "h0 h0 h0 h4": "r^4 h1 e0",
        "h2 d0": "th1 h1 d0",
        "r th1 h4": "h0 t2h3^2",
        "r^3 f0": "t2h0 d0",
        "r^3 t2h2 h4": "t4h3 h0 h3",
        "r^3 t2f0": "t4h0 d0",
        "h1 tc0 d0": "Ph0d0",
        "t4h0 h0 h0 h4": "t5h0^2d0",
        "t2h0 t2e0": "t5h1 h1 d0",
        "r^3 f0 t2h2": "h0 t2h0 t2e0",
        "h0 h0i": "tPh0^2d0",
    },
    "h": {  # Table 15
        "r^6 e0": "t2h0 Ph2",
        "h2 f0": "r c0 d0",
        "h0 h2g": "h1 c0 d0",
        "tc0 d0": "Ph0d0",
        "t2h0 h2g": "tPh1 d0",
    },
    "eta": {  # Table 16
        "h0 h0 h0 h4": "r^3 h1 h1 e0",
        "t2h0 h0 h0 h0 h4": "r th1 tPc0",
        "h2 f0": "c0 d0",
        "h2 t2e0": "r tc0 d0",
        "r tc0 d0": "Ph0d0",
        "t4h0 h0 h0 h4": "t4Pc0",
        "h0 h0i": "P2c0",
    },
}
SHIFT: dict[str, Degree] = {"rho": (0, -1, 0), "h": (0, 0, 1), "eta": (0, 1, 1)}


def plus(a: Degree, b: Degree) -> Degree:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def echelon(vectors: Iterable[Vector]) -> Echelon:
    t: Echelon = {}
    for v in vectors:
        if w := rest(v, t):
            t[w.bit_length()] = w
    return t


def rest(v: Vector, t: Echelon) -> Vector:
    out = 0
    while v:
        if hit := t.get(v.bit_length()):
            v ^= hit
        else:
            top = 1 << (v.bit_length() - 1)
            v ^= top
            out |= top
    return out


def combine(v: int, vectors: list[Vector]) -> Vector:
    out = 0
    for i in R.bits(v):
        out ^= vectors[i]
    return out


def coordinates(v: Vector, zero: Echelon, basis: list[Vector]) -> int:
    """v as a combination of the basis, modulo the span of `zero`."""
    t = {k: (x, 0) for k, x in zero.items()}
    for i, x in enumerate(basis):
        track = 1 << i
        while x and (hit := t.get(x.bit_length())):
            x, track = x ^ hit[0], track ^ hit[1]
        assert x, "a basis"
        t[x.bit_length()] = (x, track)
    out = 0
    while v:
        hit = t[v.bit_length()]
        v, out = v ^ hit[0], out ^ hit[1]
    return out


def kernel(n: int, f: Callable[[Vector], Vector]) -> list[Vector]:
    t: dict[int, tuple[int, int]] = {}
    out = []
    for i in range(n):
        x = 1 << i
        y = f(x)
        while y and (hit := t.get(y.bit_length())):
            y, x = y ^ hit[0], x ^ hit[1]
        if y:
            t[y.bit_length()] = (y, x)
        else:
            out.append(x)
    return out


class Linear:
    """Linear equations over F2 in named unknowns; bit 0 is the constant term."""

    def __init__(self) -> None:
        self.number: dict[Any, int] = {}
        self.table: Echelon = {}  # by the lowest unknown

    def unknown(self, key: Any) -> int:
        return 1 << self.number.setdefault(key, len(self.number) + 1)

    def add(self, form: int) -> None:
        while form >> 1:
            low = (form & ~1) & -(form & ~1)
            if hit := self.table.get(low):
                form ^= hit
            else:
                self.table[low] = form
                return
        assert form == 0, "the equations contradict each other"

    def freedom(self) -> int:
        return len(self.number) - len(self.table)

    def solve(self) -> dict[Any, int]:
        """A solution; the unknowns that are free are 0."""
        value: dict[int, int] = {}
        for n in sorted(self.number.values(), reverse=True):
            form = self.table.get(1 << n, 0)
            value[n] = (form & 1) ^ (
                sum(value[k] for k in R.bits(form) if k > n) % 2
            )
        return {key: value[n] for key, n in self.number.items()}


class Page:
    """A subquotient of Ext in each degree: `cycles` and `boundaries` are given as vectors in Ext."""

    def __init__(
        self,
        cycles: Callable[[Degree], list[Vector]],
        boundaries: Callable[[Degree], list[Vector]],
    ) -> None:
        self.cycles, self.boundaries = cycles, boundaries
        self.known: dict[Degree, tuple[Echelon, list[Vector]]] = {}

    def at(self, d: Degree) -> tuple[Echelon, list[Vector]]:
        """The boundaries, and representatives of a basis."""
        if d not in self.known:
            zero = echelon(self.boundaries(d))
            t, basis = dict(zero), []
            for z in self.cycles(d):
                if v := rest(z, t):
                    t[v.bit_length()] = v
                    basis.append(v)
            self.known[d] = (zero, basis)
        return self.known[d]

    def coordinates(self, v: Vector, d: Degree) -> int:
        return coordinates(v, *self.at(d)) if v else 0


class Adams:
    def __init__(self, algebra: P.Algebra) -> None:
        self.algebra = algebra
        self.d2: dict[P.Class, Vector] = {}
        self.freedom: list[int] = []
        doc = json.loads(R.GENERATORS.read_text(encoding="utf-8"))
        self.names = {tuple(r[:4]): " or ".join(r[5]) for r in doc["rows"]}

    # Ext as a vector space

    @cache  # noqa: B019
    def basis(self, d: Degree) -> list[tuple[int, int, int]]:
        """(stem and number of the generator, power of rho)."""
        c, s, f = d
        if not (0 <= c <= COWEIGHT and 0 <= f <= LAST):
            return []
        if f == 0:
            return [(0, 0, -s)] if c == 0 and s <= 0 else []
        some = self.algebra.basis[c].multiples(f, s)
        return [(m, i, k) for _, m, i, k in some if m + f <= TOTAL]

    @cache  # noqa: B019
    def index(self, d: Degree) -> dict[tuple[int, int, int], int]:
        return {m: i for i, m in enumerate(self.basis(d))}

    def vector(self, some: P.Sum, k: int, d: Degree) -> Vector:
        """rho^k times a sum of multiples of generators, in the degree d."""
        out, where = 0, self.index(d)
        for m, i, j in some:
            if (m, i, j + k) in where:
                out ^= 1 << where[m, i, j + k]
        return out

    def rho(self, v: Vector, d: Degree, k: int = 1) -> Vector:
        basis = self.basis(d)
        return self.vector(
            [basis[i] for i in R.bits(v)], k, (d[0], d[1] - k, d[2])
        )

    def times(self, u: Vector, du: Degree, v: Vector, dv: Degree) -> Vector:
        d, out = plus(du, dv), 0
        for i in R.bits(u):
            m, a, k = self.basis(du)[i]
            for j in R.bits(v):
                n, b, l = self.basis(dv)[j]  # noqa: E741
                some: P.Sum
                if du[2] == 0:
                    some = [(n, b, 0)]
                elif dv[2] == 0:
                    some = [(m, a, 0)]
                elif m + n + d[2] > TOTAL or d[2] > LAST:
                    continue
                else:
                    some = self.algebra.times(
                        (du[0], m, du[2], a), (dv[0], n, dv[2], b)
                    )
                out ^= self.vector(some, k + l, d)
        return out

    def one(self, z: P.Class) -> tuple[Vector, Degree]:
        d = z[:3]
        return 1 << self.index(d)[z[1], z[3], 0], d

    def read(self, text: str) -> tuple[Vector, Degree]:
        """A class written as a sum of products of `NAMES`, with r^k for rho^k in front."""
        total, degree = 0, None
        for term in text.split(" + "):
            v, d, k = 1, (0, 0, 0), 0
            for word in term.split():
                if word == "r" or word.startswith("r^"):
                    k += int(word[2:] or 1)
                    continue
                x, e = self.one(NAMES[word])
                v, d = self.times(v, d, x, e), plus(d, e)
            v, d = self.rho(v, d, k), (d[0], d[1] - k, d[2])
            assert degree in (None, d), text
            total, degree = total ^ v, d
        assert degree is not None
        return total, degree

    def show(self, v: Vector, d: Degree) -> str:
        out = []
        for i in R.bits(v):
            m, n, k = self.basis(d)[i]
            power = f"rho^{k} " if k > 1 else "rho " if k else ""
            name = self.names.get((d[0], m, d[2], n), "?")
            out.append(power + (f"({name})" if " or " in name else name))
        return " + ".join(out) or "0"

    # d_2

    def second(self) -> Page:  # noqa: C901
        a, eq = self.algebra, Linear()

        def target(d: Degree) -> Degree:
            return (d[0] - 1, d[1] - 1, d[2] + 2)

        for z in a.classes:
            for key in self.basis(target(z[:3])):
                eq.unknown((z, key))

        def of(z: P.Class, k: int) -> list[int]:
            """d_2 of rho^k z in coordinates."""
            t = target(z[:3])
            u = (t[0], t[1] - k, t[2])
            out, where = [0] * len(self.basis(u)), self.index(u)
            for m, i, j in self.basis(t):
                if (m, i, j + k) in where:
                    out[where[m, i, j + k]] ^= eq.unknown((z, (m, i, j)))
            return out

        def partial(g: P.Class, x: P.Class, out: list[int]) -> None:
            """Add d_2(g) x."""
            t = target(g[:3])
            v, d = self.one(x)
            for j, key in enumerate(self.basis(t)):
                for i in R.bits(self.times(1 << j, t, v, d)):
                    out[i] ^= eq.unknown((g, key))

        for (g, x), y in list(a.products.items()):
            d = plus(g[:3], x[:3])
            if g not in a.maps or d[1] + d[2] > TOTAL or d[2] > LAST:
                continue
            total = [0] * len(self.basis(target(d)))
            for m, i, k in y:
                if m + d[2] <= TOTAL:
                    more = of((d[0], m, d[2], i), k)
                    total = [p ^ q for p, q in zip(total, more, strict=True)]
            partial(g, x, total)
            partial(x, g, total)
            for form in total:
                eq.add(form)
        for z, (_, r) in a.classes.items():
            for form in of(z, r) if r is not None else ():
                eq.add(form)
        self.freedom.append(eq.freedom())
        printed = {NAMES[x]: self.read(y) for x, y in TABLE_12.items()}
        for g in a.maps:
            t = target(g[:3])
            value, where = printed.get(g, (0, t))
            assert where == t
            for j, key in enumerate(self.basis(t)):
                eq.add(eq.unknown((g, key)) | (value >> j & 1))
        assert eq.freedom() == 0
        solution = eq.solve()
        for z in a.classes:
            t = target(z[:3])
            self.d2[z] = sum(
                solution.get((z, key), 0) << j
                for j, key in enumerate(self.basis(t))
            )

        def d2(v: Vector, d: Degree) -> Vector:
            out, u = 0, target(d)
            for i in R.bits(v):
                m, n, k = self.basis(d)[i]
                z = (d[0], m, d[2], n)
                keys = self.basis(target(z[:3]))
                some = [keys[j] for j in R.bits(self.d2[z])]
                out ^= self.vector(some, k, u)
            return out

        self.differential_2 = d2

        def boundaries(d: Degree) -> list[Vector]:
            s = (d[0] + 1, d[1] + 1, d[2] - 2)
            return [d2(1 << i, s) for i in range(len(self.basis(s)))]

        return Page(
            lambda d: kernel(len(self.basis(d)), lambda v: d2(v, d)), boundaries
        )

    # d_3

    def module(self, page: Page) -> dict[Degree, list[Vector]]:
        """Generators of a page over F2[rho]."""
        out = {}
        for f in range(1, LAST + 1):
            for c in range(COWEIGHT + 1):
                for s in range(TOTAL - f + 1):
                    zero, basis = page.at((c, s, f))
                    above = (c, s + 1, f)
                    t = echelon(
                        [
                            *zero.values(),
                            *(self.rho(v, above) for v in page.at(above)[1]),
                        ]
                    )
                    new = []
                    for v in basis:
                        if w := rest(v, t):
                            t[w.bit_length()] = w
                            new.append(w)
                    if new:
                        out[c, s, f] = new
        return out

    def indecomposable(
        self, page: Page, module: dict[Degree, list[Vector]]
    ) -> list[tuple[Degree, Vector]]:
        """Generators of a page as an algebra over F2[rho]."""
        found: list[tuple[Degree, Vector]] = []
        for d, some in module.items():
            above = (d[0], d[1] + 1, d[2])
            t = echelon(
                [
                    *page.at(d)[0].values(),
                    *(self.rho(v, above) for v in page.at(above)[1]),
                ]
            )
            for e, g in found:
                q = (d[0] - e[0], d[1] - e[1], d[2] - e[2])
                for x in module.get(q, []):
                    if w := rest(self.times(g, e, x, q), t):
                        t[w.bit_length()] = w
            for v in some:
                if w := rest(v, t):
                    t[w.bit_length()] = w
                    found.append((d, v))
        return found

    def third(self, page: Page) -> Page:  # noqa: C901, PLR0915
        module, eq = self.module(page), Linear()
        generators = self.indecomposable(page, module)
        self.generators_3 = generators

        def target(d: Degree) -> Degree:
            return (d[0] - 1, d[1] - 1, d[2] + 3)

        for d, some in module.items():
            t = target(d)
            for i in range(len(some)):
                for j in range(len(page.at(t)[1]) if t[0] >= 0 else 0):
                    eq.unknown((d, i, j))

        @cache
        def expand(v: Vector, d: Degree) -> frozenset[tuple[Degree, int, int]]:
            """A class as a sum of rho^k times module generators."""
            empty: frozenset[tuple[Degree, int, int]] = frozenset()
            t = {k: (x, empty) for k, x in page.at(d)[0].items()}
            for s in range(d[1], TOTAL - d[2] + 1):
                e = (d[0], s, d[2])
                for i, x in enumerate(module.get(e, [])):
                    y, track = (
                        self.rho(x, e, s - d[1]),
                        frozenset({(e, i, s - d[1])}),
                    )
                    while y and (hit := t.get(y.bit_length())):
                        y, track = y ^ hit[0], track ^ hit[1]
                    if y:
                        t[y.bit_length()] = (y, track)
            out = empty
            while v:
                hit = t[v.bit_length()]
                v, out = v ^ hit[0], out ^ hit[1]
            return out

        def of(d: Degree, i: int, k: int) -> list[int]:
            """d_3 of rho^k times a module generator, in coordinates of the page."""
            t = target(d)
            u = (t[0], t[1] - k, t[2])
            out = [0] * len(page.at(u)[1])
            for j, w in enumerate(page.at(t)[1]) if t[0] >= 0 else ():
                for n in R.bits(page.coordinates(self.rho(w, t, k), u)):
                    out[n] ^= eq.unknown((d, i, j))
            return out

        def of_vector(v: Vector, d: Degree) -> list[int]:
            out = [0] * len(page.at(target(d))[1])
            for e, i, k in expand(v, d):
                out = [p ^ q for p, q in zip(out, of(e, i, k), strict=True)]
            return out

        def partial(
            d: Degree, i: int, x: Vector, e: Degree, out: list[int]
        ) -> None:
            t = target(d)
            u = plus(t, e)
            for j, w in enumerate(page.at(t)[1]) if t[0] >= 0 else ():
                for n in R.bits(page.coordinates(self.times(w, t, x, e), u)):
                    out[n] ^= eq.unknown((d, i, j))

        for d, some in module.items():
            for i, x in enumerate(some):
                for k in range(1, d[1] + 1):
                    u = (d[0], d[1] - k, d[2])
                    if not rest(self.rho(x, d, k), page.at(u)[0]):
                        for form in of(d, i, k):
                            eq.add(form)
                        break
                for e, g in generators:
                    u = plus(d, e)
                    t = target(u)
                    if u[0] > COWEIGHT or u[1] + u[2] > TOTAL or u[2] > LAST:
                        continue
                    if t[0] < 0 or t[1] < 0 or not page.at(t)[1]:
                        continue
                    total = of_vector(self.times(g, e, x, d), u)
                    partial(e, module[e].index(g), x, d, total)
                    partial(d, i, g, e, total)
                    for form in total:
                        eq.add(form)
        self.freedom.append(eq.freedom())
        printed = {}
        for left, right in TABLE_13.items():
            (v, d), (w, t) = self.read(left), self.read(right)
            assert target(d) == t
            printed[d, page.coordinates(v, d)] = page.coordinates(w, t)
        for d, g in generators:
            t = target(d)
            value = printed.pop((d, page.coordinates(g, d)), 0)
            for j in range(len(page.at(t)[1]) if t[0] >= 0 else 0):
                key = (d, module[d].index(g), j)
                eq.add(eq.unknown(key) | (value >> j & 1))
        assert not printed, "the sources of Table 13 are generators of E_3"
        solution = eq.solve()

        def d3(v: Vector, d: Degree) -> Vector:
            t, out = target(d), 0
            if t[0] < 0:
                return 0
            forms = of_vector(v, d)
            for form, w in zip(forms, page.at(t)[1], strict=True):
                if sum(solution[key] for key in unknowns(form)) % 2:
                    out ^= w
            return out

        def unknowns(form: int) -> list[Any]:
            return [keys[n - 1] for n in R.bits(form)]

        keys = list(eq.number)
        solution = dict.fromkeys(keys, 0) | solution
        self.differential_3 = d3

        def cycles(d: Degree) -> list[Vector]:
            zero, basis = page.at(d)
            some = kernel(len(basis), lambda v: d3(combine(v, basis), d))
            return [*zero.values(), *(combine(v, basis) for v in some)]

        def boundaries(d: Degree) -> list[Vector]:
            zero, s = page.at(d)[0], (d[0] + 1, d[1] + 1, d[2] - 3)
            out = list(zero.values())
            if s[0] <= COWEIGHT and s[2] >= 1:
                out += [d3(v, s) for v in page.at(s)[1]]
            return out

        return Page(cycles, boundaries)


class Groups:
    """E_infinity in coordinates, with the products by rho, h_0 and h_1 and the printed hidden extensions. What this says about the groups:
    `ext_motivic_r_groups.py`."""

    def __init__(self, adams: Adams, page: Page) -> None:
        self.adams, self.page = adams, page
        self.hidden: dict[str, list[tuple[Degree, Degree, int, int]]] = {}
        for by, rows in HIDDEN.items():
            self.hidden[by] = []
            for left, right in rows.items():
                (v, d), (w, t) = adams.read(left), adams.read(right)
                x, y = page.coordinates(v, d), page.coordinates(w, t)
                u = plus(d, SHIFT[by])
                assert x and y, "source and target survive"
                assert u[:2] == t[:2] and t[2] > u[2], "it is hidden"
                assert not self.act(by, x, d), "the product is 0 on the page"
                self.hidden[by].append((d, t, y, x))

    def size(self, d: Degree) -> int:
        return len(self.page.at(d)[1])

    def act(self, by: str, v: int, d: Degree) -> int:
        """rho, h_0 or h_1 times a class, in coordinates."""
        t = plus(d, SHIFT[by])
        if t[2] > LAST:
            return 0
        x = combine(v, self.page.at(d)[1])
        if by == "rho":
            y = self.adams.rho(x, d)
        else:
            g = NAMES["h0" if by == "h" else "h1"]
            y = self.adams.times(*self.adams.one(g), x, d)
        return self.page.coordinates(y, t)


def differentials(adams: Adams, third: Page) -> list[list[Any]]:
    """The values of d_2 and d_3 that are not 0, on the generators of E_2 and E_3 over F2[rho] in the stems to `NAMED`."""
    of_2 = [(z[:3], adams.one(z)[0]) for z in sorted(adams.algebra.classes)]
    of_3 = [(d, v) for d, some in adams.module(third).items() for v in some]
    out: list[list[Any]] = []
    for r, some, map_ in (
        (2, of_2, adams.differential_2),
        (3, sorted(of_3), adams.differential_3),
    ):
        for d, v in some:
            if d[1] > NAMED or not (value := map_(v, d)):
                continue
            t = (d[0] - 1, d[1] - 1, d[2] + r)
            basis = [adams.basis(d)[i] for i in R.bits(v)]
            # the number of the generator in motivic-r-generators-2.json, if it is one
            number = (
                basis[0][1] if len(basis) == 1 and not basis[0][2] else None
            )
            out.append([r, *d, number, adams.show(v, d), adams.show(value, t)])
    return out


def table(adams: Adams | None = None) -> dict[str, Any]:
    """Of `adams`, which `ext_motivic_r_long.py` makes with larger bounds."""
    import ext_motivic_r_groups as G  # it imports this file

    if adams is None:
        adams = Adams(P.Algebra(P.Resolution(), COWEIGHT, LAST, TOTAL))
    algebra = adams.algebra
    third = adams.second()
    page = adams.third(third)
    groups = Groups(adams, page)
    bounds = G.Bounds(groups, G.multipliers(adams, page))
    rows = []
    for c, stems in CELLS.items():
        for s in stems:
            classes = [
                [f, adams.show(v, (c, s, f))]
                for f in range(1, LAST + 1)
                for v in page.at((c, s, f))[1]
            ]
            rank = sum(
                len(
                    echelon(
                        groups.act("rho", 1 << i, (c, s, f))
                        for i in range(groups.size((c, s, f)))
                    )
                )
                for f in range(1, LAST + 1)
            )
            possible = [list(p) for p in bounds.groups((c, s))]
            rows.append([c, s, len(classes), rank, possible, classes])
    return {
        "kind": "the Adams spectral sequence over R at the prime 2: E_infinity and what it says about the 2-completed stable groups",
        "program": "scripts/tables/ext_motivic_r_adams.py",
        "input": "Belmont and Isaksen, R-motivic stable stems, arXiv 2001.03606v1: Tables 12 and 13 with Theorems 8.6 and 8.13, Tables 14 to 16",
        "names": "those of Isaksen, Wang and Xu (doi:10.5281/zenodo.6987156, CC BY 4.0) for the class over C that a class reduces to, as in motivic-r-generators-2.json",
        "derivations": "the dimension of the space of maps of the degree of d_2, d_3 that satisfy the Leibniz rule",
        "derivations_2": adams.freedom[0],
        "derivations_3": adams.freedom[1],
        "algebra_generators_of_ext": len(algebra.maps),
        "algebra_generators_of_e3": len(adams.generators_3),
        "columns": [
            "coweight",
            "stem",
            "log2_order",
            "rank_of_rho",
            "possible",
            "classes",
        ],
        "groups": "rank_of_rho: of rho on the page, to the stem below, without Table 14; a group is the list of the exponents of its cyclic summands, [3, 1] for Z/8 + Z/2; `possible` has every group that the rules of scripts/tables/ext_motivic_r_groups.py leave, one: the group is forced",
        "differential_columns": [
            "page",
            "coweight",
            "stem",
            "filtration",
            "number",
            "class",
            "value",
        ],
        "differentials_note": f"every d_2 and d_3 that is not 0 on a generator over F2[rho] of E_2 or E_3, in the stems to {NAMED}, stem + filtration to {TOTAL}, filtration to {LAST}, coweight to {COWEIGHT}; d(rho x) = rho d(x); number: that of the generator in motivic-r-generators-2.json, null for a class of E_3 that is a sum or a multiple; a value of d_3 is right up to the targets of d_2",
        "differentials": differentials(adams, third),
        "rows": rows,
    }


def dump(doc: dict[str, Any]) -> str:
    """As `R.dump`, with one line per differential too."""
    lines = ",\n".join(
        "  " + json.dumps(r, separators=(",", ":"), ensure_ascii=False)
        for r in doc["differentials"]
    )
    text = R.dump(doc | {"differentials": []})
    return text.replace(
        '"differentials": []', '"differentials": [\n' + lines + "\n ]"
    )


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
