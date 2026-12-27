"""What the last page of the C2-equivariant Adams spectral sequence at the prime 2 (`ext_c2_adams.py`) says about the groups. The argument is ours and
unrefereed; the proofs, step by step, are in `research/ext-c2-groups.md`.

It uses Guillou and Isaksen, arXiv 2404.14627v1: the complete lists of the hidden extensions by rho, h and eta in the stems below 26 and the coweights -1
to 7 (Theorem 12.6 with Table 12.1, Theorem 13.1 with Table 13.1, Theorem 13.11 with Table 13.2; for eta the sources in the stems below 25), and
Proposition 11.4, that all classes in the stems below 8 and coweights -9 to -2 are permanent.

**What is computed.** M is the 2-completed group in the coweight c and stem s, with the Adams filtration F^p; gr of a subgroup is a subspace of
E_infinity. For each n three subspaces are kept in each cell:

    U_n, contained in gr(2^n M);   V_n, containing gr(2^n M);   L_n, contained in gr(M[2^n]), the elements killed by 2^n.

For M with cyclic summands of the exponents k_i, the sum of max(0, k_i - n) is dim gr(2^n M), so at least dim U_n, at most dim V_n and at most
dim E_infinity - dim L_n (`groups`). The group is forced if one list of exponents is left. In coweight 0, M = Z_2 + T, and all this is about the torsion
subgroup T (`tower`).

**The rules.** 2 = h - rho eta, so a class v is visible twice as (h_0 + rho h_1) v.

 1. Multiples (`multiples`). If the complete tables fix the class w of 2a = h a - rho eta a for every lift a of a class v in U_n, then w is in U_(n+1) (`twice`).
    If v is in L_n and w = (h_0 + rho h_1) v is not 0, w is in L_(n-1) (`order`).
 2. Subtraction (`subtract`). Let (h_0 + rho h_1)^n v = 0 and a a lift. 2^n a is in F^(f+n+1), for n = 1 in the lowest filtration that the tables allow
    (`at_least`). If each class that V_n allows there is a visible 2^n-multiple of a class of filtration > f, these can be subtracted, one filtration after
    the other, and v is in L_n.
 3. Ideals (`ideals`). 2^n M and M[2^n] are ideals in the ring of all stable groups; the factors are rho, eta and the permanent generators of Ext over R.
 4. Products with the negative coweights (`products`). If g is a class in the stems below 8 and coweights -9 to -2 and r one over R that detects an element
    of order 2^n, then g r is in L_n. For r in the coweights 8 to 11 the order is that over R (`motivic-r-adams-2.json`).
 5. Counting (`count`). If all groups that are left have dim gr(2^n M) = dim U_n, then V_n = U_n. If they are killed by 2^n, all classes are in L_n.
 6. Cells (`cells`). The kernel of the fixed point map is the image of pi_c of the stunted projective spectrum P_(-w), and rho collapses its lowest cell. For
    known elements x of the classical stems there are elements e on the k-th cell above it with rho^k e = the transfer of x and 2^n e = 0 (`lifts`).

    uv run python scripts/tables/ext_c2_groups.py --write    # data/ext/c2-adams-2.json, about five minutes, 1 GB
    uv run python scripts/tables/ext_c2_groups.py --check
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from collections.abc import Callable
from functools import cache, partial
from typing import Any

import ext_c2_adams as S
import ext_c2_maps as X
import ext_c2_printed as Printed
import ext_motivic_r as R
import ext_motivic_r_adams as A
from ext_c2_adams import Sequence
from ext_c2_maps import Degree, Vector
from ext_motivic_r_groups import (
    Cell,
    Graded,
    Space,
    elements,
    inside,
    meet,
    partitions,
    span,
)

FILE = R.ROOT / "data" / "ext" / "c2-adams-2.json"
OVER_R = R.ROOT / "data" / "ext" / "motivic-r-adams-2.json"
N = 7  # the largest exponent that is looked at
STEMS = range(1, 26)
COWEIGHTS = range(-1, 8)  # where the tables of hidden extensions are complete
ZERO = range(6, 18)  # the stems of coweight 0 in which the tower is found
TOP = 24  # higher filtrations have classes only in the tower of coweight 0
SHIFT = {"rho": (0, -1, 0), "h": (0, 0, 1), "eta": (0, 1, 1)}
OPERATOR = {"h": "h0", "eta": "h1"}
TABLES = {"rho": "12.1", "h": "13.1", "eta": "13.2"}
# the printed misprint, erratum guillou_isaksen_table_12_1_c_0
CORRECTED = {
    ("12.1", 15, 3, 3): r"\frac{Q}{\rho^{2}} h_1^3 c_0",
}
# classes over R that are products only with a power of tau taken in
SPELLED = {
    r"\tau h_1^2 d_0": ["th1", "h1", "d0"],
    r"\tau^2 P h_0 h_2": ["t2h0", "Ph2"],
}
# elements x of the classical stems, each the only class of its degree (stem, filtration): 2^n x = 0, and whether 2x = 0 and eta x = 0
ELEMENTS: dict[str, tuple[int, int, int, bool]] = {
    "nu^2": (6, 2, 1, True),
    "sigma^2": (14, 2, 1, True),
    "eta_4": (16, 2, 1, False),
    "nu_4": (18, 2, 3, False),
    "sigmabar": (19, 3, 1, True),
    "kappabar": (20, 4, 3, False),
    "nu nu_4": (21, 3, 1, True),
    "eta kappabar": (21, 5, 1, False),
    "nu sigmabar": (22, 4, 1, True),
    "eta^2 kappabar": (22, 8, 1, False),
    "sigma eta_4": (23, 4, 1, False),
    "nu kappabar": (23, 5, 3, False),
}
# 2^n kills x on the cell -13 of P_-15: research/ext-c2-groups.md, section 8
ON_THIRD_CELL = {"kappabar": 3, "nu_4": 1, "sigmabar": 1}
FIRST = (
    7,
    23,
)  # the group in (23,16): research/ext-c2-groups.md, section 8, step 14
NONE = 99  # a filtration above all
Rows = dict[Degree, list[tuple[Vector, int, Vector]]]


def landweber(n: int) -> int:
    """The image of the fixed point map from the stem n = weight to Z is 2 to this power (Landweber 1969, Theorem 2.2; Guillou and Isaksen, The
    Bredon-Landweber region, Corollary 1.2)."""
    return sum(k % 8 in (0, 1, 2, 4) for k in range(1, n)) + (
        2 if n % 4 == 0 else 1
    )


# the printed tables


def printed_rows(n: str, last: int) -> list[tuple[int, int, int, str, str]]:
    """Table 12.1 has one family, Q h_1^(k+4) -> h_1^(k+4), of which the file has the row for k = 0."""
    out = [(*r[:3], r[3], r[4]) for r in Printed.PRINTED[n]["rows"]]
    if n == "12.1":
        assert (5, 3, 0, "Q h_1^4", "h_1^4") in out
        out += [
            (k + 5, k + 3, 0, f"Q h_1^{{{k + 4}}}", f"h_1^{{{k + 4}}}")
            for k in range(1, last - 4)
        ]
    return out


class Reader:
    """Printed classes as vectors on E_2."""

    def __init__(self, t: X.Tables) -> None:
        self.t = t

    def apply(self, name: str, v: Vector, d: Degree) -> tuple[Vector, Degree]:
        if name == "rho":
            on, shift = self.t.rho, SHIFT["rho"]
        else:
            a = self.t.products[name]
            on, shift = a.on, a.degree
        return S.image(on.get(d), v), A.plus(d, shift)

    def over_r(self, tex: str) -> tuple[Vector, Degree]:
        words = SPELLED.get(tex)
        if words is None:
            words = []
            for letter, n in Printed.Term(tex).letters.items():
                words += [letter.lstrip("\\").replace("_", "")] * n
        words.sort(key=lambda w: w in ("rho", *X.HOPF))
        a = self.t.products[words[0]]
        v, d = a.vector, a.degree
        for w in words[1:]:
            v, d = self.apply(w, v, d)
        return v, d

    def on_cone(self, tex: str) -> tuple[Vector, Degree]:
        x = Printed.Term(tex)
        s, f, c = x.place()
        d = (c, s, f)
        vectors = [
            1 << self.t.names[d].index(("N", r[1], r[3], x.rho))
            for r in Printed.rows_with(x, (s, f, c))
        ]
        if len(vectors) != 1 and x.letters["h_0"]:  # h_0 times another class
            less = re.sub(
                r"h_0(?:\^\{?(\d+)\}?)? ?",
                lambda m: f"h_0^{int(m[1]) - 1} " if int(m[1] or 1) > 1 else "",
                tex,
            )
            v, e = self.on_cone(less)
            v, e = self.apply("h0", v, e)
            assert e == d, tex
            return v, d
        if len(vectors) > 1:  # two classes with one name: h_1 is not 0 on it
            vectors = [v for v in vectors if self.apply("h1", v, d)[0]]
        assert len(vectors) == 1, tex
        return vectors[0], d

    def read(self, tex: str) -> tuple[Vector, Degree]:
        out, places = 0, set()
        for part in tex.split(" + "):
            cone = Printed.Term(part).kind
            v, d = self.on_cone(part) if cone else self.over_r(part)
            out ^= v
            places.add(d)
        (d,) = places
        return out, d

    def rows(
        self, last: int
    ) -> dict[str, list[tuple[Vector, Degree, Vector, Degree]]]:
        """The tables of hidden extensions, for sources in the stems to `last`."""
        out: dict[str, list[tuple[Vector, Degree, Vector, Degree]]] = {}
        for by, n in TABLES.items():
            out[by] = [
                (
                    *self.read(source),
                    *self.read(CORRECTED.get((n, s, f, c), target)),
                )
                for s, f, c, source, target in printed_rows(n, last)
                if s <= last
            ]
        return out


def lifts(name: str, w: int) -> list[tuple[int, int]]:
    """Pairs (k, n): in the weight w there is e with rho^k e = the transfer of the element x, a unit multiple allowed, and 2^n e = 0. The proofs are in
    `research/ext-c2-groups.md`, section 8. With the lowest cell -w split off (4 | w, or 8 | w), what holds in the weight w - 1 holds one cell higher.
    """
    _, _, n, short = ELEMENTS[name]
    out = [(0, 1 if w % 2 else n)]
    if w % 4 == 0:
        out.append((1, 1))
    if short and (w % 2 or w % 4 == 0):
        out.append((1 + (w % 2 == 0), 1))
    if w % 8 in (7, 0):
        up = int(w % 8 == 0)
        if name in ON_THIRD_CELL:
            out.append((2 + up, ON_THIRD_CELL[name]))
        if name == "sigma^2":
            out.append((4 + up, 1))
    return sorted(out)


def combination(some: list[Vector], k: int) -> Vector:
    return A.combine(k, some)


class Bounds:
    def __init__(self, q: Sequence, off: frozenset[str] = frozenset()) -> None:
        self.q, self.t, self.page, self.off = q, q.t, q.last, off
        self.printed = Reader(q.t).rows(STEMS[-1] + 1)
        self.size: dict[Cell, dict[int, int]] = {}
        for c in COWEIGHTS:
            for s in ZERO if c == 0 else STEMS:
                self.size[c, s] = {
                    f: n
                    for f in range(TOP)
                    if (n := len(self.basis((c, s, f))))
                }
        for s in ZERO:
            self.without_tower(s)
        self.hidden: dict[str, Rows] = {by: {} for by in TABLES}
        for by, rows in self.printed.items():
            for v, d, w, e in rows:
                if self.there(d) and self.there(e):
                    self.hidden[by].setdefault(d, []).append(
                        (
                            self.page.coordinates(v, d),
                            e[2],
                            self.page.coordinates(w, e),
                        )
                    )
        self.factors = [
            k
            for k, a in self.t.products.items()
            if k not in ("h0", "h1")
            and self.q.known(a.degree)
            and S.inside(self.page, a.vector, a.degree)
        ]
        self.known: dict[tuple[str, Cell, int, Vector], Vector] = {}
        self.pairs = list(self.negative_products())
        self.lower = self.levels(lambda _: ())
        self.upper = self.levels(lambda n: self.full_of(n))
        self.small = self.levels(lambda _: ())
        for x, size in self.size.items():
            for f in size:
                self.lower[x][0][f] = self.full(x, f)
        self.settle()

    def basis(self, d: Degree) -> list[Vector]:
        return self.page.at(d)[1] if d in self.t.names else []

    def there(self, d: Degree) -> bool:
        return d[2] in self.size.get(d[:2], ())

    @staticmethod
    def full_of(n: int) -> Space:
        return tuple(1 << i for i in range(n))

    def full(self, x: Cell, f: int) -> Space:
        return self.full_of(self.size[x].get(f, 0))

    def levels(self, start: Callable[[int], Space]) -> dict[Cell, list[Graded]]:
        return {
            x: [{f: start(n) for f, n in size.items()} for _ in range(N + 1)]
            for x, size in self.size.items()
        }

    def settle(self) -> None:
        rules = [
            r
            for r in (self.multiples, self.subtract, self.ideals)
            if r.__name__ not in self.off
        ]
        self.changed = True
        while self.changed:
            self.changed = False
            for x in self.size:
                for n in range(1, N + 1):
                    for rule in rules:
                        rule(x, n)
                if "count" not in self.off:
                    self.count(x)
            if "products" not in self.off:
                self.products()
            if "cells" not in self.off:
                self.cells()

    # coweight 0

    def chain(self, v: Vector, d: Degree) -> int | None:
        """The filtration in which rho^s v ends in the stem 0, with the hidden extensions; None if it ends before."""
        while d[1]:
            e = (0, d[1] - 1, d[2])
            m = self.t.rho[d]
            w = (
                self.page.coordinates(
                    S.image(m, A.combine(v, self.basis(d))), e
                )
                if e in self.t.names
                else 0
            )
            if not w:
                for u, a, y, b in self.printed["rho"]:
                    if a == d and self.page.coordinates(u, a) == v:
                        w, e = self.page.coordinates(y, b), b
            if not w:
                return None
            v, d = w, e
        return d[2]

    def without_tower(self, s: int) -> None:
        """Leave the classes that rho never kills out of `size`. They are alone in their filtrations and above all others, and the lowest goes to
        the filtration k of the stem 0, where 2^k generates the image of the fixed point map. So F^p, for the lowest p, maps isomorphically to this image, and
        M is its sum with the torsion, which the other classes detect."""
        size = self.size[0, s]
        ends = {
            f: k
            for f, n in size.items()
            for v in range(1, 1 << n)
            if (k := self.chain(v, (0, s, f))) is not None
        }
        first = min(ends)
        assert ends[first] == landweber(s)
        assert [ends[f] for f in sorted(ends)] == [
            ends[first] + i for i in range(len(ends))
        ]
        assert all(size[f] == 1 for f in ends)
        assert set(ends) == {f for f in size if f >= first}
        self.size[0, s] = {f: n for f, n in size.items() if f < first}

    # products

    def act(self, by: str, v: Vector, x: Cell, f: int) -> Vector | None:
        """A product on the last page; None if it is not known."""
        if not v:
            return 0
        key = (by, x, f, v)
        if key not in self.known:
            d = (*x, f)
            y, g = self.to(by, x, f)
            out: Vector | None = 0
            # the tower is left out; past the edge of the cells the products still count
            if (*y, g) in self.t.names and (
                y not in self.size or self.there((*y, g))
            ):
                op = self.t.products.get(OPERATOR.get(by, by))
                m = (op.on if op else self.t.rho).get(d)
                w = X.times(m, A.combine(v, self.basis(d)))
                out = None if w is None else self.page.coordinates(w, (*y, g))
            if out is None:
                return None
            self.known[key] = out
        return self.known[key]

    def by(self, by: str, v: Vector, x: Cell, f: int) -> Vector:
        out = self.act(by, v, x, f)
        assert out is not None, (by, x, f)
        return out

    def to(self, by: str, x: Cell, f: int) -> tuple[Cell, int]:
        g = SHIFT.get(by) or self.t.products[by].degree
        return (x[0] + g[0], x[1] + g[1]), f + g[2]

    def rows(
        self, by: str, x: Cell, f: int
    ) -> list[tuple[Vector, int, Vector]]:
        return self.hidden[by].get((*x, f), [])

    def whole(self, by: str, x: Cell, p: int) -> Graded:
        """Contains gr(alpha F^p M): the visible products and the targets of the complete table."""
        out: dict[int, list[Vector]] = defaultdict(list)
        for f in self.size[x]:
            if f >= p:
                g = self.to(by, x, f)[1]
                out[g] += [self.by(by, v, x, f) for v in self.full(x, f)]
                for _, t, w in self.rows(by, x, f):
                    out[t].append(w)
        return {g: span(v) for g, v in out.items() if any(v)}

    def lowest(self, by: str, x: Cell, p: int) -> int:
        """alpha F^p M is in this filtration."""
        return min(self.whole(by, x, p), default=NONE)

    def leading(
        self, by: str, v: Vector, x: Cell, f: int
    ) -> tuple[tuple[int, Vector] | None, int]:
        """What the tables say about alpha a for the lifts a of v: (a class, the filtration from which more can be added to it)."""
        if not v:
            return None, self.lowest(by, x, f + 1)
        g = self.to(by, x, f)[1]
        more, rows = self.lowest(by, x, f + 1), self.rows(by, x, f)
        if w := self.by(by, v, x, f):
            return (g, w), max(more, g + 1)
        for u, t, w in rows:
            if u == v:
                return (t, w), more
        return None, min([more, *(t for _, t, _ in rows)])

    def double(self, v: Vector, x: Cell, f: int, n: int = 1) -> Vector:
        """(h_0 + rho h_1)^n v."""
        up = (x[0], x[1] + 1)
        for p in range(f, f + n):
            e = self.by("eta", v, x, p)
            v = self.by("h", v, x, p) ^ (
                self.by("rho", e, up, p + 1) if e else 0
            )
        return v

    def double_at(self, x: Cell, f: int, n: int, v: Vector) -> Vector:
        return self.double(v, x, f, n)

    def twice(self, v: Vector, x: Cell, f: int) -> tuple[int, Vector] | None:
        """The class of 2a = h a - rho eta a, if it is the same for every lift a of v and the tables give it."""
        if w := self.double(v, x, f):
            return f + 1, w
        up = (x[0], x[1] + 1)
        if up not in self.size:
            return None
        one, more = self.leading("h", v, x, f)
        eta, rest = self.leading("eta", v, x, f)
        if eta and eta[0] < rest:
            two, other = self.leading("rho", eta[1], up, eta[0])
        else:
            low = min(rest, eta[0] if eta else NONE)
            two, other = None, self.lowest("rho", up, low)
        found = [w for w in (one, two) if w]
        g = min((w[0] for w in found), default=NONE)
        out = 0
        for p, w in found:
            out ^= w if p == g else 0
        return (g, out) if out and g < min(more, other) else None

    def at_least(self, v: Vector, x: Cell, f: int) -> int:
        """2a is in this filtration, for each lift a of a class v that is not visible twice."""
        up = (x[0], x[1] + 1)
        if up not in self.size or self.by("h", v, x, f):
            return f + 2
        one, more = self.leading("h", v, x, f)
        eta, rest = self.leading("eta", v, x, f)
        low = min(rest, eta[0] if eta else NONE)
        return max(
            f + 2,
            min(more, one[0] if one else NONE, self.lowest("rho", up, low)),
        )

    def rank_of_rho(self, x: Cell) -> int:
        y = (x[0], x[1] - 1)
        out = 0
        for f in self.size[x]:
            d, e = (*x, f), (*y, f)
            m, zero = self.t.rho.get(d), self.page.at(e)[0]
            rows = [S.image(m, v) for v in self.basis(d)]
            out += len(A.echelon([*zero.values(), *rows])) - len(zero)
            out += len(self.rows("rho", x, f))
        return out

    # what a rule finds

    def restrict(self, x: Cell, n: int, f: int, some: Space) -> None:
        new = meet(self.upper[x][n][f], some)
        if len(new) < len(self.upper[x][n][f]):
            self.changed = True
            for k in range(n, N + 1):
                self.upper[x][k][f] = meet(self.upper[x][k][f], new)

    def multiple(self, x: Cell, n: int, f: int, v: Vector) -> None:
        if v and not inside(v, self.lower[x][n][f]):
            self.changed = True
            assert inside(v, self.upper[x][n][f])
            for k in range(1, n + 1):
                self.lower[x][k][f] = span([*self.lower[x][k][f], v])

    def order(self, x: Cell, n: int, f: int, v: Vector) -> None:
        """A lift of v is killed by 2^n."""
        assert n or not v
        if not v or inside(v, self.small[x][n][f]):
            return
        self.changed = True
        for k in range(n, N + 1):
            self.small[x][k][f] = span([*self.small[x][k][f], v])
        if w := self.double(v, x, f):
            self.order(x, n - 1, f + 1, w)

    # the rules

    def multiples(self, x: Cell, n: int) -> None:
        for f in self.size[x]:
            for v in elements(self.lower[x][n - 1][f])[1:]:
                if found := self.twice(v, x, f):
                    self.multiple(x, n, *found)

    def subtract(self, x: Cell, n: int) -> None:
        for f in sorted(self.size[x], reverse=True):
            some = A.kernel(self.size[x][f], partial(self.double_at, x, f, n))
            for v in elements(tuple(some))[1:] if n == 1 else some:
                low = self.at_least(v, x, f) if n == 1 else f + n + 1
                first = {g: self.full(x, g) for g in self.size[x] if g >= low}
                if self.absorbed(x, n, f, first):
                    self.order(x, n, f, v)

    def absorbed(self, x: Cell, n: int, f: int, first: Graded) -> bool:
        """An element of 2^n M with its class in `first` is 2^n b with b in F^(f+1)."""
        have = {
            g + n: span(self.double(v, x, g, n) for v in self.full(x, g))
            for g in self.size[x]
            if g > f
        }
        begun = False
        for g in sorted(self.size[x]):
            left = self.upper[x][n][g]
            if not begun:
                left = meet(left, first.get(g, ()))
            if left:
                begun = True
                if len(meet(left, have.get(g, ()))) < len(left):
                    return False
        return True

    def ideals(self, x: Cell, n: int) -> None:
        for f in self.size[x]:
            for by in ("rho", "eta", *self.factors):
                y, g = self.to(by, x, f)
                if not self.there((*y, g)) or any(
                    self.act(by, v, x, f) is None for v in self.full(x, f)
                ):
                    continue
                for v in self.small[x][n][f]:
                    self.order(y, n, g, self.by(by, v, x, f))
                for v in self.lower[x][n][f]:
                    self.multiple(y, n, g, self.by(by, v, x, f))
                keep = [
                    v
                    for v in elements(self.upper[x][n][f])
                    if inside(self.by(by, v, x, f), self.upper[y][n][g])
                ]
                self.restrict(x, n, f, span(keep))

    # products with the classes of negative coweight

    def cycle_over_r(self, v: Vector, d: Degree) -> bool:
        """v is a permanent cycle over R: d_2 = 0 and d_3 = 0 there."""
        for r in (2, 3):
            pairs = self.t.given[r].get(d, [])
            values = [w for _, w in pairs]
            some = A.kernel(len(pairs), partial(combination, values))
            zero = [A.combine(k, [w for w, _ in pairs]) for k in some]
            if r == 3:
                e = (d[0] + 1, d[1] + 1, d[2] - 2)
                zero += [w for _, w in self.t.given[2].get(e, [])]
            if A.rest(v, A.echelon(zero)):
                return False
        return True

    def words(self) -> list[tuple[tuple[str, ...], Vector, Degree]]:
        """Products of at most four generators over R, as vectors on E_2."""
        names = list(self.t.products)
        layer: list[tuple[tuple[str, ...], Vector, Degree]] = [
            ((k,), a.vector, a.degree)
            for k, a in self.t.products.items()
            if a.vector
        ]
        out = list(layer)
        for _ in range(3):
            more: list[tuple[tuple[str, ...], Vector, Degree]] = []
            for word, v, d in layer:
                for k in names[names.index(word[-1]) :]:
                    a = self.t.products[k]
                    e = A.plus(d, a.degree)
                    y = X.times(a.on.get(d), v)
                    if y and e in self.t.names and e[0] <= 11 and e[1] <= 26:
                        more.append(((*word, k), y, e))
            out += more
            layer = more
        return out

    def negative_products(
        self,
    ) -> list[tuple[Degree, Vector, Degree, Vector]]:
        """(the degree and class of r, those of g r)."""
        out = set()
        factors = [
            (g, d)
            for d in self.t.names
            if -9 <= d[0] <= -2 and d[1] < 8 and d[2] < 6
            for g in self.basis(d)
        ]
        for word, v, d in self.words():
            if not S.inside(self.page, v, d):
                continue
            if not self.there(d) and not self.cycle_over_r(v, d):
                continue
            for g, e in factors:
                if not self.there(A.plus(d, e)):
                    continue
                y: Vector | None = g
                at = e
                for k in word:
                    a = self.t.products[k]
                    y, at = X.times(a.on.get(at), y or 0), A.plus(at, a.degree)
                    if not y:
                        break
                if y and (z := self.page.coordinates(y, at)):
                    out.add((d, self.page.coordinates(v, d), at, z))
        return sorted(out)

    def products(self) -> None:
        for d, r, at, z in self.pairs:
            if n := self.exponent(d, r):
                self.order(at[:2], n, at[2], z)

    def exponent(self, d: Degree, r: Vector) -> int | None:
        """2^n kills a lift of the class r."""
        if self.there(d):
            small = self.small[d[:2]]
            return next(
                (n for n in range(1, N + 1) if inside(r, small[n][d[2]])), None
            )
        a = self.t.products["t3c1"]
        if d == a.degree and r == self.page.coordinates(a.vector, d):
            return 1  # research/ext-r-groups.md, step (d)
        return over_r().get(d[:2])

    # elements on the cells of the stunted projective spectra

    def power_of_rho(self, k: int, v: Vector, x: Cell, f: int) -> Vector:
        for i in range(k):
            v = self.by("rho", v, (x[0], x[1] - i), f)
        return v

    def cells(self) -> None:
        """The class of e: rho^k e has the class z in the filtration f. In a filtration g < f either rho^k is injective on the page, so e has no class
        there, or each class has a lift y, found here before, with rho^k y = 0 and 2^n y = 0, which is subtracted. In f itself e is known up to the
        kernel of rho^k, which must be in L_n."""
        for x in self.size:
            c, s = x
            done: list[tuple[int, int, int, Vector]] = []  # k, n, f, v
            some = [
                (k, n, name)
                for name, (stem, *_) in ELEMENTS.items()
                for k, n in lifts(name, s - c)
                if stem + k == s
            ]
            for k, n, name in sorted(some):
                stem, f = ELEMENTS[name][:2]
                d = (c, stem, f)
                m = self.t.transfer.get(d)
                if not self.there(d) or f not in self.size[x] or not m:
                    continue
                (image,) = m
                assert image is not None, name
                if not S.inside(self.page, image, d):
                    continue
                z = self.page.coordinates(image, d)
                if not z:
                    continue

                def down(g: int, v: Vector, x: Cell = x, k: int = k) -> Vector:
                    return self.power_of_rho(k, v, x, g)

                free = all(
                    down(g, v)
                    or inside(
                        v,
                        span(
                            u
                            for i, j, h, u in done
                            if i < k and j <= n and h == g
                        ),
                    )
                    for g in self.size[x]
                    if g < f
                    for v in elements(self.full(x, g))[1:]
                )
                all_v = elements(self.full(x, f))
                found = [v for v in all_v if down(f, v) == z]
                same = all(
                    inside(v, self.small[x][n][f])
                    for v in all_v
                    if not down(f, v)
                )
                if free and found and same:
                    self.order(x, n, f, found[0])
                    done.append((k, n, f, found[0]))
        self.four_times_kappabar()
        # the lift u of the class that a hidden extension by rho takes to the generator of Z/16 in (22,15): 16 u = 0
        ((u, _, _),) = self.rows("rho", FIRST, 8)
        self.order(FIRST, 4, 8, u)

    def four_times_kappabar(self) -> None:
        """On the cell -13, 4 i kappabar = eta^2 kappabar on the cell -15: the transfer in the weight 15, and rho takes the one in the weight 16 to it. The
        element has the filtration of z, and 2 kills it, which leaves one class."""
        c, s, f = 7, *ELEMENTS["eta^2 kappabar"][:2]
        image = self.t.transfer[c, s, f][0]
        assert image is not None
        z = self.page.coordinates(image, (c, s, f))
        for k in (0, 1):
            x = (c, s + k)
            (v,) = (
                v
                for v in elements(self.full(x, f))
                if self.power_of_rho(k, v, x, f) == z
                and not self.double(v, x, f)
            )
            self.multiple(x, 2, f, v)

    # the end

    def groups(self, x: Cell) -> list[tuple[int, ...]]:
        size = sum(self.size[x].values())

        def dim(g: Graded) -> int:
            return sum(map(len, g.values()))

        bounds = [
            (dim(u), min(dim(v), size - dim(k)))
            for u, v, k in zip(
                self.lower[x], self.upper[x], self.small[x], strict=True
            )
        ]
        return [
            p
            for p in partitions(size, N)
            if all(
                low <= sum(max(0, k - n) for k in p) <= high
                for n, (low, high) in enumerate(bounds)
                if n
            )
        ]

    def count(self, x: Cell) -> None:
        left = self.groups(x)
        assert left, x
        for n in range(1, N + 1):
            most = max(sum(max(0, k - n) for k in p) for p in left)
            if most == sum(map(len, self.lower[x][n].values())):
                for f in self.size[x]:
                    self.restrict(x, n, f, self.lower[x][n][f])
            if not most:
                for f in self.size[x]:
                    for v in self.full(x, f):
                        self.order(x, n, f, v)


@cache
def over_r() -> dict[Cell, int]:
    """The exponent of the group over R in the coweights 8 to 11, where it is forced and not 0."""
    rows = json.loads(OVER_R.read_text(encoding="utf-8"))["rows"]
    return {
        (c, s): possible[0][0]
        for c, s, _, _, possible, *_ in rows
        if c >= 8 and len(possible) == 1 and possible[0]
    }


# the data file


def text(t: X.Tables, v: Vector, d: Degree) -> str:
    """A class of E_2: "rho^2 h1 e0" over R, "g/t^3 h0 i /r^2" for x/rho^2 on the negative cone."""
    out = []
    for i in R.bits(v):
        part, m, n, k = t.names[d][i]
        name = (t.real if part == "R" else t.cone)[d[0], m, d[2], n]
        if " or " in name:
            name = f"({name})"
        power = f"^{k}" if k > 1 else ""
        if k and part == "R":
            name = f"rho{power} {name}"
        elif k:
            name = f"{name} /r{power}"
        out.append(name)
    return " + ".join(out) or "0"


def name_multiples_of_h1(t: X.Tables) -> None:
    """The names of the generators over R end at stem + filtration 39; above lie h_1-multiples of named ones."""
    for (c, s, f), names in sorted(t.names.items()):
        below = (c, s - 1, f - 1)
        for i, (part, m, n, k) in enumerate(names):
            if part == "N" or k or (c, m, f, n) in t.real:
                continue
            for j, (part_x, mx, nx, kx) in enumerate(t.names.get(below, [])):
                old = t.real.get((c, mx, f - 1, nx))
                y = X.times(t.products["h1"].on.get(below), 1 << j)
                if part_x == "R" and not kx and old and y == 1 << i:
                    t.real[c, m, f, n] = once_more(old)


def once_more(name: str) -> str:
    """h_1 times a name."""
    if m := re.search(r"\bh1(?:\^(\d+))?(?= |$)", name):
        return f"{name[: m.start()]}h1^{int(m[1] or 1) + 1}{name[m.end() :]}"
    return f"h1 {name}"


PRINTED_ZERO = (7, 19, 8)  # d_2(Q P h1^2 c0): a row of Table 11.3
THEOREMS = {2: "Theorem 11.7", 3: "Theorem 11.10"}  # later: Theorem 11.14


def differentials(q: Sequence) -> list[list[Any]]:
    """The values that are not 0 on a basis of each page."""
    out = []
    for step in q.steps:
        for c in S.SOURCES[0]:
            for s in S.SOURCES[1]:
                for f in range(TOP):
                    d = (c, s, f)
                    e = S.up(step.r)(d)
                    if d not in q.t.names or e not in q.t.names:
                        continue
                    out += [
                        [step.r, *d, text(q.t, v, d), text(q.t, w, e)]
                        for v in step.page.at(d)[1]
                        if (w := step.d(v, d))
                    ]
    return out


def group_rows(q: Sequence, b: Bounds) -> list[list[Any]]:
    """In coweight 8 nothing is said about extensions, as the tables of hidden extensions end at 7."""
    out: list[list[Any]] = []
    for c in (*COWEIGHTS, COWEIGHTS[-1] + 1):
        for s in ZERO if c == 0 else STEMS:
            places = {(c, s, f): b.basis((c, s, f)) for f in range(TOP)}
            assert all(q.known(d) for d, v in places.items() if v), (c, s)
            inside_t = b.size.get((c, s))
            classes = [
                [d[2], text(q.t, v, d)]
                for d, some in places.items()
                for v in some
                if inside_t is None or d[2] in inside_t
            ]
            possible: list[list[int]] | None = None
            if inside_t is not None or not classes:
                possible = (
                    [list(p) for p in b.groups((c, s))] if classes else [[]]
                )
            rank = b.rank_of_rho((c, s)) if c and inside_t is not None else None
            out.append(
                [c, s, int(c == 0), len(classes), rank, possible, classes]
            )
    return out


def document(q: Sequence) -> dict[str, Any]:
    b = Bounds(q)
    name_multiples_of_h1(q.t)
    return {
        "kind": "the Adams spectral sequence over C2 at the prime 2: differentials, the last page and what it says about the 2-completed stable groups",
        "base": "C2",
        "prime": 2,
        "programs": [
            "scripts/tables/ext_c2_maps.py",
            "scripts/tables/ext_c2_adams.py",
            "scripts/tables/ext_c2_groups.py",
        ],
        "input": "Belmont and Isaksen, arXiv 2001.03606v1: the differentials over R; Guillou and Isaksen, arXiv 2404.14627v1: two rows of Table 11.3, "
        "Propositions 3.6, 3.7 and 11.4, Theorems 11.7, 11.10 and 11.14, Tables 12.1, 13.1 and 13.2 as complete lists",
        "verification": "computed by the atlas, not refereed; compared with the printed Tables 11.3 and 11.4, with all finite groups of the atlas in the range, "
        "and with the classical stems by the exact sequence (12.1) (tests/test_ext_c2_adams.py)",
        "names": 'as in c2-2.json and motivic-r-generators-2.json; "x /r^k" is x/rho^k; a name holds up to classes that are divisible by a higher power of rho',
        "differential_columns": [
            "page",
            "coweight",
            "stem",
            "f",
            "class",
            "value",
        ],
        "differentials_range": f"sources in the coweights {S.SOURCES[0][0]} to {S.SOURCES[0][-1]} and the stems {S.SOURCES[1][0]} to {S.SOURCES[1][-1]}, filtration "
        f"to {TOP - 1}: every d_r that is not 0 on a basis of E_r; from E_3 on the classes and values are representatives",
        "decided_note": "the bits that the equations leave open, all 0 by the named theorem or printed value of Guillou and Isaksen: page, coweight, stem, filtration, the class, what "
        "its differential could have contained, theorem",
        "decided": [
            [
                step.r,
                *d,
                text(q.t, v, d),
                text(q.t, w, S.up(step.r)(d)),
                "Table 11.3"
                if d == PRINTED_ZERO
                else THEOREMS.get(step.r, "Theorem 11.14"),
            ]
            for step in q.steps
            for d, v, w in step.decided
        ],
        "columns": [
            "coweight",
            "stem",
            "rank",
            "log2_order",
            "rank_of_rho",
            "possible",
            "classes",
        ],
        "rank_of_rho": "log2 of the order of rho times the group, in the stem below: visible multiples and rows of Table 12.1; null in the coweights 0 and 8",
        "groups": "a group is the list of the exponents of its cyclic summands, [3, 1] for Z/8 + Z/2; `possible` has every group that the rules of "
        "ext_c2_groups.py leave, one: the group is forced; null in coweight 8: only the order. In coweight 0 the group is Z_2 + the torsion subgroup "
        "(rank 1), and the row is about the torsion; the stems 1 to 5 and 18 to 25 are left out there",
        "rows": group_rows(q, b),
        "differentials": differentials(q),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    out = dump(document(S.run(X.tables())))
    if args.write:
        FILE.write_text(out, encoding="utf-8")
    elif FILE.read_text(encoding="utf-8") != out:
        print(f"{FILE.relative_to(R.ROOT)}: not what the program writes")
        return 1
    return 0


def dump(doc: dict[str, Any]) -> str:
    """One line for each row."""
    lists = ("decided", "rows", "differentials")
    out = json.dumps(
        {k: f"@{k}" if k in lists else v for k, v in doc.items()},
        ensure_ascii=False,
        indent=1,
    )
    for k in lists:
        lines = ",\n".join(
            "  " + json.dumps(r, ensure_ascii=False, separators=(",", ":"))
            for r in doc[k]
        )
        out = out.replace(f'"@{k}"', f"[\n{lines}\n ]")
    return out + "\n"


if __name__ == "__main__":
    sys.exit(main())
