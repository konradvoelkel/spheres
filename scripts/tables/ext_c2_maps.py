"""Ext over C2 as matrices: the spaces M = Ext over R + negative cone and classical Ext, and the maps between them that `ext_c2_adams.py` uses.

All of it lives in one resolution over R (`ext_motivic_r.resolution`): the summand Ext over R as in `ext_motivic_r.py`, the negative cone as in `ext_c2.py`, and
classical Ext as the cohomology for rho = 0 and tau = 1. Multiplication by a class of Ext over R is its chain map (`ext_motivic_r_products.py`), and on the
negative cone the same chain map acts on the coefficients gamma/(rho^j tau^k).

Degrees are (coweight, stem, filtration)."""

from __future__ import annotations

import json
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from functools import cache

import ext_c2 as C2
import ext_motivic_r as R
import ext_motivic_r_adams as A
import ext_motivic_r_products as P

# what is computed: coweights, stems, filtrations
LOW, HIGH, STEM, LAST = -12, 12, 33, 29
PRODUCTS = 45  # the chain maps are used up to this degree t = stem + filtration

Degree = A.Degree
Vector = A.Vector
Place = tuple[int, int]  # classical: stem, filtration
Name = tuple[
    str, int, int, int
]  # ("R", m, i, k): rho^k times the generator i of stem m; ("N", m, i, k): x/rho^k, x the tower i of stem m
Column = Vector | None  # None: the product is not known
Matrix = list[Column]
Operator = dict[Degree, Matrix]


class Space:
    """Classes given by cochains: a named basis and the boundaries."""

    def __init__(
        self, names: list[Name], vectors: list[int], zero: list[int]
    ) -> None:
        self.names, self.vectors, self.zero = names, vectors, zero
        self.tables: dict[int, dict[int, tuple[int, int]]] = {}

    def table(self, mask: int) -> dict[int, tuple[int, int]]:
        if mask not in self.tables:
            t: dict[int, tuple[int, int]] = {}
            for v in self.zero:
                v &= mask
                while v and (hit := t.get(v.bit_length())):
                    v ^= hit[0]
                if v:
                    t[v.bit_length()] = (v, 0)
            for i, v in enumerate(self.vectors):
                v, k = v & mask, 1 << i
                while v and (hit := t.get(v.bit_length())):
                    v, k = v ^ hit[0], k ^ hit[1]
                assert v, "a basis"
                t[v.bit_length()] = (v, k)
            self.tables[mask] = t
        return self.tables[mask]

    def coordinates(self, v: int, mask: int = -1) -> Vector:
        t, v, out = self.table(mask), v & mask, 0
        while v:
            hit = t[v.bit_length()]
            v, out = v ^ hit[0], out ^ hit[1]
        return out


EMPTY = Space([], [], [])
HOPF = ("h0", "h1", "h2", "h3")


class Cochains:
    """M and classical Ext in one resolution over R, to stem + filtration `C2.TOP`."""

    def __init__(self, stages: list[list[R.Generator]]) -> None:
        self.stages, self.top = stages, C2.TOP
        self.cone = C2.Cone(stages, self.top)
        self.over_r = {c: R.Basis(stages, c, self.top) for c in range(HIGH + 1)}
        self.last = len(stages) - 2

    def stem(self, f: int, g: int) -> int:
        return self.stages[f][g][0] - f

    def coweight(self, f: int, g: int) -> int:
        t, w, _ = self.stages[f][g]
        return t - f - w

    def outside(self, s: int, f: int) -> bool:
        return not 0 <= f <= self.last or s + f > self.top - 1

    @cache  # noqa: B019
    def real(self, d: Degree) -> Space:
        """The summand Ext over R in the stems >= 0; the class 1 is left out."""
        c, s, f = d
        if not 0 <= c <= HIGH or s < 0 or f == 0 or self.outside(s, f):
            return EMPTY
        some = self.over_r[c].multiples(f, s)
        return Space(
            [("R", m, i, k) for _, m, i, k in some],
            [x for x, *_ in some],
            self.over_r[c].groups.boundaries(f, s),
        )

    @cache  # noqa: B019
    def negative(self, d: Degree) -> Space:
        c, s, f = d
        if s < 0 or self.outside(s, f):
            return EMPTY
        below, some = self.cone.below(f, s), self.cone.basis(f, s, c)
        zero = (
            [
                x & below
                for g, x in self.cone.coboundary(f - 1, c + 1).items()
                if self.cone.stem(f - 1, g) <= s + 1
            ]
            if f
            else []
        )
        towers = self.cone.towers(f, c)
        return Space(
            [
                (
                    "N",
                    b.stem,
                    [a for a in towers if a.stem == b.stem].index(b),
                    s - b.stem,
                )
                for b in some
            ],
            [b.x & below for b in some],
            zero,
        )

    @cache  # noqa: B019
    def coboundary(self, f: int) -> list[int]:
        """For rho = 0 and tau = 1."""
        out = [0] * len(self.stages[f])
        for h, (_, _, d) in enumerate(self.stages[f + 1]):
            for q, g in d:
                if q == () and self.stem(f + 1, h) == self.stem(f, g) - 1:
                    out[g] ^= 1 << h
        return out

    @cache  # noqa: B019
    def classical(self, s: int, f: int) -> Space:
        if s < 0 or self.outside(s, f):
            return EMPTY
        up = self.coboundary(f)
        some = [g for g in range(len(self.stages[f])) if self.stem(f, g) == s]
        cycles = [
            sum(1 << some[i] for i in R.bits(x))
            for x in A.kernel(len(some), lambda v: up[some[v.bit_length() - 1]])
        ]
        zero = [
            z
            for g, z in enumerate(self.coboundary(f - 1) if f else [])
            if z and self.stem(f - 1, g) == s + 1
        ]
        reduced, basis = R.Reduced(zero), []
        for x in cycles:
            if y := reduced.rest(x):
                reduced.table[y.bit_length()] = y
                basis.append(x)
        return Space([("C", s, i, 0) for i in range(len(basis))], basis, zero)

    def names(self, d: Degree) -> list[Name]:
        return self.real(d).names + self.negative(d).names

    # the maps

    def rho(self, d: Degree) -> Matrix:
        at = {n: i for i, n in enumerate(self.names((d[0], d[1] - 1, d[2])))}
        out: Matrix = []
        for part, m, i, k in self.names(d):
            to = at.get((part, m, i, k + 1 if part == "R" else k - 1))
            out.append(0 if to is None else 1 << to)
        return out

    def underlying(self, d: Degree) -> Matrix:
        _, s, f = d
        here = sum(
            1 << g for g in range(len(self.stages[f])) if self.stem(f, g) == s
        )
        to = self.classical(s, f)
        return [
            *(to.coordinates(x & here) for x in self.real(d).vectors),
            *(0 for _ in self.negative(d).vectors),
        ]

    def transfer(self, d: Degree) -> Matrix:
        """x -> gamma/tau^k x."""
        c, s, f = d
        keep = sum(
            1 << g
            for g in range(len(self.stages[f]))
            if self.stem(f, g) == s and self.coweight(f, g) - c >= 2
        )
        shift, to = len(self.real(d).vectors), self.negative(d)
        return [
            to.coordinates(x & keep) << shift
            for x in self.classical(s, f).vectors
        ]


Terms = Callable[[int, int], Sequence[tuple[R.Seq, int]]]


def on_tau(q: R.Seq, n: int | None) -> int:
    """Sq^q on tau^n, up to the power of rho; None: for rho = 0 and tau = 1."""
    return int(q == ()) if n is None else R.on_tau(q, n)


@dataclass
class Product:
    """Multiplication by a class of Ext over R on cochains.

    For a generator h of the filtration f + degree[2], `terms(f, h)` gives pairs (Steenrod operation q, generator g of the filtration f); `value(q, n)` is what
    the pair contributes to h if the cochain is tau^n on g."""

    on: Cochains
    degree: Degree
    terms: Terms
    limit: int  # of the degree t of the generators
    value: Callable[[R.Seq, int | None], int] = on_tau

    def mask(self, f: int) -> int:
        some = self.on.stages[f]
        return sum(1 << g for g, x in enumerate(some) if x[0] <= self.limit)

    def run(
        self,
        y: int,
        f: int,
        keep: Callable[[int, int], bool],
        tau: Callable[[int], int | None],
    ) -> int:
        """The product with the cochain y of the filtration f, on the generators (stem, coweight) to `keep`."""
        some, up, out = set(R.bits(y)), f + self.degree[2], 0
        if not some:
            return 0
        for h, (t, _, _) in enumerate(self.on.stages[up]):
            if t <= self.limit and keep(
                self.on.stem(up, h), self.on.coweight(up, h)
            ):
                n = sum(
                    self.value(q, tau(g))
                    for q, g in self.terms(f, h)
                    if g in some
                )
                out |= (n % 2) << h
        return out

    def matrix(self, d: Degree) -> Matrix | None:
        """On M; None where the target is out of range."""
        (c, _, f), on, e = d, self.on, A.plus(d, self.degree)
        up = e[2]
        if e[0] > HIGH or on.outside(e[1], up) or e[1] + up >= self.limit:
            return None
        to_r, to_cone, mask = on.real(e), on.negative(e), self.mask(up)
        lost = any(n[1] + up >= self.limit for n in to_r.names)
        shift = len(to_r.vectors)

        def over_r(x: int) -> Column:
            if lost:
                return None
            y = self.run(
                x,
                f,
                lambda stem, cw: stem >= e[1] and cw <= e[0],
                lambda g: c - on.coweight(f, g),
            )
            return to_r.coordinates(y, mask)

        def on_cone(x: int) -> Column:
            y = self.run(
                x,
                f,
                lambda stem, cw: stem <= e[1] and cw >= e[0] + 2,
                lambda g: C2.PERIOD - (on.coweight(f, g) - c - 1),
            )
            return to_cone.coordinates(y, mask) << shift

        return [
            *map(over_r, on.real(d).vectors),
            *map(on_cone, on.negative(d).vectors),
        ]

    def classical(self, p: Place) -> Matrix | None:
        (s, f), on = p, self.on
        e = (s + self.degree[1], f + self.degree[2])
        if on.outside(*e) or sum(e) >= self.limit:
            return None
        to, mask = on.classical(*e), self.mask(e[1])
        return [
            to.coordinates(
                self.run(x, f, lambda stem, _: stem == e[0], lambda _: None),
                mask,
            )
            for x in on.classical(s, f).vectors
        ]


def chain_map(on: Cochains, cm: P.ChainMap, d: Degree) -> Product:
    def terms(k: int, g: int) -> list[tuple[R.Seq, int]]:
        if cm.f + k >= len(cm.res.stages):
            return []
        names = cm.res.module(k).names
        return [names[r] for r in R.bits(cm.value(k, g))]

    return Product(on, d, terms, PRODUCTS)


def hopf(on: Cochains, i: int) -> Product:
    """h_i, as the coefficient of Sq^(2^i) in the differential."""
    q = (2**i,)
    return Product(
        on,
        A.NAMES[f"h{i}"][:3],
        lambda f, h: on.stages[f + 1][h][2],
        C2.TOP,
        lambda s, n: int(s == q if n is None else q in R.right_of(s, n)),
    )


@dataclass
class Action:
    """Multiplication by one class, on M and on classical Ext."""

    degree: Degree
    on: Operator
    classical: dict[Place, Matrix]
    vector: Vector = 0  # the class itself, in M


@dataclass
class Tables:
    """All that is used of Ext, as matrices."""

    names: dict[Degree, list[Name]] = field(default_factory=dict)
    classical: dict[Place, int] = field(default_factory=dict)  # dimensions
    rho: Operator = field(default_factory=dict)
    underlying: Operator = field(default_factory=dict)
    transfer: Operator = field(default_factory=dict)
    products: dict[str, Action] = field(default_factory=dict)
    # d_2 of a generator, if it is not 0, as an operator
    second: dict[str, Action] = field(default_factory=dict)
    # d_2 and d_3 on the summand Ext over R: pairs (class, value) by degree
    given: dict[int, dict[Degree, list[tuple[Vector, Vector]]]] = field(
        default_factory=dict
    )
    # names of the generators over R and of the towers x of the negative cone, by (coweight, stem, filtration, number)
    real: dict[tuple[int, int, int, int], str] = field(default_factory=dict)
    cone: dict[tuple[int, int, int, int], str] = field(default_factory=dict)


def times(m: Matrix | None, v: Vector) -> Column:
    """The image of v; None if it is not known."""
    out = 0
    if m is None:
        return 0 if v == 0 else None
    for i in R.bits(v):
        x = m[i]
        if x is None:
            return None
        out ^= x
    return out


def compose(t: Tables, *factors: str) -> Action:
    """The product of generators, the last one first; "rho" is allowed."""
    first, *more = reversed(factors)
    out = t.products[first]
    for name in more:
        a = t.products[name] if name != "rho" else None
        shift = a.degree if a else A.SHIFT["rho"]
        on = a.on if a else t.rho
        now: Operator = {}
        for d, m in out.on.items():
            e = A.plus(d, out.degree)
            if e in on or e not in t.names:
                now[d] = [None if x is None else times(on.get(e), x) for x in m]
        out = Action(A.plus(out.degree, shift), now, {})
    return out


def add(a: Action, b: Action) -> Action:
    assert a.degree == b.degree
    return Action(
        a.degree,
        {
            d: [
                None if x is None or y is None else x ^ y
                for x, y in zip(m, b.on[d], strict=True)
            ]
            for d, m in a.on.items()
            if d in b.on
        },
        {},
    )


def degrees() -> list[Degree]:
    return [
        (c, s, f)
        for c in range(LOW, HIGH + 1)
        for s in range(STEM + 1)
        for f in range(LAST + 1)
    ]


class Builder:
    """`Tables` from a resolution and the algebra Ext over R."""

    def __init__(
        self, stages: list[list[R.Generator]], algebra: P.Algebra
    ) -> None:
        self.on, self.algebra = Cochains(stages), algebra
        for f, some in enumerate(algebra.res.stages):
            assert stages[f][: len(some)] == some, "one resolution"
        self.adams = A.Adams(algebra)
        third = self.adams.second()
        self.adams.third(third)
        self.t = Tables()
        self.spaces()
        self.actions()
        self.given(third)
        self.t.real = dict(self.adams.names)
        self.t.cone = cone_names()

    def spaces(self) -> None:
        on, t = self.on, self.t
        t.names = {d: n for d in degrees() if (n := on.names(d))}
        t.classical = {
            (s, f): k
            for s in range(STEM + 2)
            for f in range(LAST + 1)
            if (k := len(on.classical(s, f).vectors))
        }
        for d in t.names:
            t.rho[d], t.underlying[d] = on.rho(d), on.underlying(d)
        for d in degrees():
            if d[1:] in t.classical:
                t.transfer[d] = on.transfer(d)

    def action(self, p: Product) -> Action:
        some = {
            d: m
            for d in self.t.names
            if d[1] + p.degree[1] <= STEM and (m := p.matrix(d)) is not None
        }
        below = {
            q: m
            for q in self.t.classical
            if q[0] + p.degree[1] <= STEM + 1
            and (m := p.classical(q)) is not None
        }
        return Action(p.degree, some, below)

    def coordinates(self, v: Vector, d: Degree) -> Vector:
        """A class of `ext_motivic_r_adams` in the basis of M."""
        y = 0
        for i in R.bits(v):
            m, n, _ = self.adams.basis(d)[i]
            y ^= self.algebra.classes[d[0], m, d[2], n][0]
        some = self.on.stages[d[2]]
        mask = sum(1 << g for g, x in enumerate(some) if x[0] <= PRODUCTS)
        return self.on.real(d).coordinates(y, mask)

    def actions(self) -> None:
        names = {z: x for x, z in A.NAMES.items()}
        a, t = self.algebra, self.t
        for z, cm in a.maps.items():
            name = names.get(z, "z{}_{}_{}_{}".format(*z))
            d = z[:3]
            i = HOPF.index(name) if name in HOPF else None
            t.products[name] = self.action(
                chain_map(self.on, cm, d) if i is None else hopf(self.on, i)
            )
            t.products[name].vector = self.coordinates(self.adams.one(z)[0], d)
            if v := self.adams.d2[z]:
                e, y = (d[0] - 1, d[1] - 1, d[2] + 2), 0
                for i in R.bits(v):
                    m, n, _ = self.adams.basis(e)[i]
                    y ^= a.classes[e[0], m, e[2], n][0]
                cy = P.ChainMap(a.res, y, e[1], e[2], e[0])
                t.second[name] = self.action(chain_map(self.on, cy, e))

    def given(self, third: A.Page) -> None:
        """d_2 and d_3 on Ext over R, in the degrees where the algebra of `ext_motivic_r_products.py` is complete."""

        def inside(d: Degree, extra: int) -> bool:
            some = self.on.real(d).names
            return d[2] + extra <= A.LAST and all(
                n[1] + d[2] + extra < A.TOTAL for n in some
            )

        ad, second, both = self.adams, {}, {}
        for d in self.t.names:
            (c, s, f), e2 = d, (d[0] - 1, d[1] - 1, d[2] + 2)
            if c < 0 or f == 0 or not inside(d, 0):
                continue
            if f + 2 <= A.LAST and inside(e2, -1):
                second[d] = [
                    (
                        self.coordinates(1 << i, d),
                        self.coordinates(ad.differential_2(1 << i, d), e2)
                        if c and s
                        else 0,
                    )
                    for i in range(len(ad.basis(d)))
                ]
            e3 = (c - 1, s - 1, f + 3)
            if f + 3 <= A.LAST and s and inside(e3, -1):
                both[d] = [
                    (
                        self.coordinates(v, d),
                        self.coordinates(ad.differential_3(v, d), e3)
                        if c
                        else 0,
                    )
                    for v in third.at(d)[1]
                ]
        self.t.given = {2: second, 3: both}


def cone_names() -> dict[tuple[int, int, int, int], str]:
    rows = json.loads(C2.FILE.read_text(encoding="utf-8"))["rows"]
    return {(c, s, f, i): " or ".join(r[0]) for c, s, f, i, _, *r in rows}


def tables() -> Tables:
    return Builder(R.resolution(C2.TOP), P.Algebra(P.Resolution(), HIGH)).t
