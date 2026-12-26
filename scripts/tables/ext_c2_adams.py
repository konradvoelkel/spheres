"""The Adams spectral sequence of the C2-equivariant sphere at the prime 2: from Ext over C2 to the last page, in the stems 1 to 25 and the coweights -1 to 7.

Ext over C2 is M = Ext over R + the part of the negative cone, a sum of modules over Ext over R (`ext_c2.py`). The spectral sequence is no such sum:
differentials lead from the second part to the first. So d_r is computed as one unknown linear map on M, together with d_r on classical Ext.
Degrees are (coweight, stem, filtration); d_r goes to (c - 1, s - 1, f + r).

**The equations.** They hold for the true d_r and are linear over F2.

 1. d_r commutes with rho, since rho is a permanent cycle.
 2. On the summand Ext over R, d_2 and d_3 are those of `ext_motivic_r_adams.py` (Belmont and Isaksen, arXiv 2001.03606v1), since C2-equivariant realization
    makes this summand the image of the spectral sequence over R; and d_r = 0 there for r > 3 (their Theorem 8.13).
 3. The underlying map U from M to classical Ext sets rho = 0 and tau = 1, and is 0 on the negative cone. It commutes with d_r.
 4. The transfer x -> gamma/tau^k x from classical Ext to M commutes with d_r. It comes from the map C2_+ -> S^0 (Guillou and Isaksen, arXiv
    2404.14627v1, Propositions 3.6 and 3.7).
 5. The Leibniz rule d_r(a x) = d_r(a) x + a d_r(x), for each algebra generator a of Ext over R in the range and x in M. d_2(a) is that of 2; for r > 2 the a
    with d_2(a) = 0 are used, on E_3 also the three classes with a d_3 in `TABLE_13` of `ext_motivic_r_adams.py`. For r > 2 the generators are permanent.

**What they leave open.** A solution exists on each page, and few of its bits are free.

 6. d_2(Q P h1^4) = rho^2 h1^6 c0 and d_2(Q P^2 h1^4) = rho^6 h1^9 e0 (`NAMED`): Guillou and Isaksen, Table 11.3. Their proof is that
    otherwise these h1-towers survive, against Proposition 8.1 on the eta-periodic stems.
 7. The other bits that the equations do not fix are 0 for sources in the stems 1 to 26 and coweights -1 to 8, by the theorems that say which differentials
    there are: Theorem 11.7 for d_2 (stems below 31), Theorem 11.10 for d_3 (stems below 30), Theorem 11.14 for r > 3 (stems below 27). `Step.decided` has them.
    d_2(Q P h1^2 c0) is in Table 11.3; there the printed value has no term from the negative cone.

So of the printed Tables 11.3 and 11.4 only the two values of 6 go in; the other rows come out (`tests/test_ext_c2_adams.py`). Outside these stems and
coweights the bits that stay free are set to 0 without a reason; nothing is claimed there.

**Where a page is known** is tracked degree by degree (`Step.known`): E_(r+1) is known where E_r is, together with the two degrees that d_r connects to it.
Only the filtrations to 29 are computed; the last pages have classes above the filtration of the stem only in coweight 0.

The groups and the data file: `ext_c2_groups.py`.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field

import ext_motivic_r as R
import ext_motivic_r_adams as A
from ext_c2_maps import (
    HIGH,
    LAST,
    LOW,
    STEM,
    Action,
    Degree,
    Matrix,
    Name,
    Operator,
    Place,
    Tables,
    Vector,
    times,
)

PAGES = 15  # the last d_r that is computed; later ones leave the filtrations that have classes
CLASSICAL = 30  # classical d_r are unknowns in the stems to this one
# the differentials that are claimed: coweights and stems of the sources
SOURCES = (range(-1, 9), range(1, 27))
# source and target, as (degree, stem of the generator, power of rho); the target lies in Ext over R
NAMED: list[tuple[Degree, Degree, int]] = [
    ((4, 13, 7), (3, 12, 9), 14),
    ((8, 21, 11), (7, 20, 13), 26),
]
Key = tuple[
    str, Degree, int, int
]  # "M" or "C", the source, the numbers of the basis elements


@dataclass
class Step:
    """One page of M: the classes, where they are known, and d_r."""

    r: int
    page: A.Page
    known: Callable[[Degree], bool]
    d: Callable[[Vector, Degree], Vector]
    decided: list[tuple[Degree, Vector, Vector]] = field(default_factory=list)
    undecided: list[Key] = field(default_factory=list)


@dataclass
class Sequence:
    t: Tables
    steps: list[Step]
    last: A.Page
    known: Callable[[Degree], bool]
    classical: A.Page


def step(c: int, r: int, s: int = -1) -> Callable[[Degree], Degree]:
    return lambda d: (d[0] + c, d[1] + s, d[2] + r)


def up(r: int) -> Callable[[Degree], Degree]:
    """The degree of d_r."""
    return step(-1, r)


def image(some: Matrix | None, v: Vector) -> Vector:
    out = times(some, v)
    assert out is not None
    return out


def compose(t: Tables, *factors: str) -> Action:
    """The product of classes, the last one acts first; "rho" is allowed."""
    *more, first = factors
    out = t.products[first]
    for name in reversed(more):
        a = None if name == "rho" else t.products[name]
        on, shift = (a.on, a.degree) if a else (t.rho, A.SHIFT["rho"])
        now: Operator = {}
        for d, m in out.on.items():
            some = on.get(A.plus(d, out.degree))
            now[d] = [None if x is None else times(some, x) for x in m]
        out = Action(A.plus(out.degree, shift), now, {})
    return out


def total(a: Action, b: Action) -> Action:
    assert a.degree == b.degree

    def plus(m: Matrix, n: Matrix) -> Matrix:
        return [
            None if x is None or y is None else x ^ y
            for x, y in zip(m, n, strict=True)
        ]

    on = {d: plus(m, b.on[d]) for d, m in a.on.items() if d in b.on}
    return Action(a.degree, on, {})


def third(t: Tables) -> list[tuple[Action, Action]]:
    """The classes of E_3 over R that are no permanent cycles, with d_3."""
    return [
        (
            compose(t, "h0", "h4"),
            total(compose(t, "h0", "d0"), compose(t, "rho", "h1", "d0")),
        ),
        (
            compose(t, "th2^2", "t2e0"),
            compose(t, "rho", "tPh1", "d0"),
        ),
        (compose(t, "rho", "j"), compose(t, "tPh1", "h1", "d0")),
    ]


class Equations:
    """The linear conditions on d_r, on M and on classical Ext."""

    def __init__(
        self,
        t: Tables,
        r: int,
        page: A.Page,
        classical: A.Page,
        known: Callable[[Degree], bool],
    ) -> None:
        self.t, self.r, self.page, self.c = t, r, page, classical
        self.known, self.up = known, up(r)
        self.eq = A.Linear()
        self.some = [d for d in t.names if self.usable(d) and page.at(d)[1]]
        self.below = [
            p
            for p in t.classical
            if p[0] <= CLASSICAL
            and p[1] + r <= LAST
            and classical.at(self.c3(p))[1]
        ]
        for d in self.some:
            self.unknowns("M", d, page.at(d)[1], self.room(d))
        for p in self.below:
            q = self.c3(p)
            self.unknowns("C", q, classical.at(q)[1], self.room_c(p))

    def unknowns(
        self, kind: str, d: Degree, basis: list[Vector], room: int
    ) -> None:
        for i in range(len(basis)):
            for j in range(room):
                self.eq.unknown((kind, d, i, j))

    # classical Ext has two degrees; as (0, stem, filtration) it can use the class Page

    @staticmethod
    def c3(p: Place) -> Degree:
        return (0, *p)

    def usable(self, d: Degree) -> bool:
        e = self.up(d)
        return self.known(d) and (vanishes(self.t, e) or self.known(e))

    def room(self, d: Degree) -> int:
        e = self.up(d)
        return len(self.page.at(e)[1]) if e in self.t.names else 0

    def room_c(self, p: Place) -> int:
        return len(self.c.at((0, p[0] - 1, p[1] + self.r))[1])

    def form(
        self, kind: str, page: A.Page, v: Vector, d: Degree, room: int
    ) -> list[int]:
        """d_r(v) in the coordinates of the page."""
        out = [0] * room
        if room and v:
            for i in R.bits(page.coordinates(v, d)):
                for j in range(room):
                    out[j] ^= self.eq.unknown((kind, d, i, j))
        return out

    def on_m(self, v: Vector, d: Degree) -> list[int]:
        return self.form("M", self.page, v, d, self.room(d))

    def on_c(self, v: Vector, p: Place) -> list[int]:
        return self.form("C", self.c, v, self.c3(p), self.room_c(p))

    def push(
        self,
        form: list[int],
        source: tuple[A.Page, Degree],
        m: Matrix | None,
        target: tuple[A.Page, Degree],
    ) -> list[int] | None:
        """The matrix m applied to a class of a page with unknown coordinates."""
        (p, d), (q, e) = source, target
        out = [0] * len(q.at(e)[1])
        for x, w in zip(form, p.at(d)[1] if form else [], strict=True):
            if out and x:
                if (y := times(m, w)) is None:
                    return None
                for n in R.bits(q.coordinates(y, e)):
                    out[n] ^= x
        return out

    def add(self, *forms: list[int]) -> None:
        for row in zip(*forms, strict=True):
            x = 0
            for y in row:
                x ^= y
            self.eq.add(x)

    def module(
        self, m: Operator, shift: Degree, dm: Operator | None = None
    ) -> None:
        """d(a x) = a d(x) + d(a) x on M; `dm` is the product with d(a)."""
        for d in self.some:
            e = A.plus(d, shift)
            if e not in self.t.names or not self.usable(e) or not self.room(e):
                continue
            t, u = self.up(d), self.up(e)
            for v in self.page.at(d)[1]:
                y = times(m.get(d), v)
                more = times(dm.get(d), v) if dm is not None else 0
                if y is None or more is None:
                    continue
                right = self.push(
                    self.on_m(v, d), (self.page, t), m.get(t), (self.page, u)
                )
                if right is None:
                    continue
                k = self.page.coordinates(more, u)
                self.add(
                    self.on_m(y, e),
                    right,
                    [k >> j & 1 for j in range(len(right))],
                )

    def product(self, a: Action, da: Action | None) -> None:
        self.module(a.on, a.degree, da.on if da else None)
        for p in self.below:
            q = (p[0] + a.degree[1], p[1] + a.degree[2])
            m = a.classical.get(p)
            if m is None or q[0] > CLASSICAL or q[1] + self.r > LAST:
                continue
            t, u = (
                (p[0] - 1, p[1] + self.r),
                (0, q[0] - 1, q[1] + self.r),
            )
            for v in self.c.at(self.c3(p))[1]:
                more = times(da.classical.get(p), v) if da else 0
                right = self.push(
                    self.on_c(v, p),
                    (self.c, self.c3(t)),
                    a.classical.get(t),
                    (self.c, u),
                )
                if right is None or more is None:
                    continue
                k = self.c.coordinates(more, u)
                self.add(
                    self.on_c(image(m, v), q),
                    right,
                    [k >> j & 1 for j in range(len(right))],
                )

    def underlying(self) -> None:
        for d in self.some:
            p, t = (d[1], d[2]), self.up(d)
            if p[0] > CLASSICAL or p[1] + self.r > LAST or not self.room_c(p):
                continue
            for v in self.page.at(d)[1]:
                right = self.push(
                    self.on_m(v, d),
                    (self.page, t),
                    self.t.underlying.get(t),
                    (self.c, (0, *t[1:])),
                )
                assert right is not None
                self.add(self.on_c(image(self.t.underlying[d], v), p), right)

    def transfer(self) -> None:
        for d, m in self.t.transfer.items():
            p, t = (d[1], d[2]), self.up(d)
            if (
                d not in self.t.names
                or not self.usable(d)
                or not self.room(d)
                or p[0] > CLASSICAL
            ):
                continue
            for v in self.c.at(self.c3(p))[1]:
                right = self.push(
                    self.on_c(v, p),
                    (self.c, (0, *t[1:])),
                    self.t.transfer.get(t),
                    (self.page, t),
                )
                assert right is not None
                self.add(self.on_m(image(m, v), d), right)

    def given(self) -> None:
        """d_r on Ext over R. The class or the value may lie outside the page only if it is known on an earlier one."""
        for d, some in self.t.given[min(self.r, 3)].items():
            if (
                d not in self.t.names
                or d[2] + self.r > A.LAST
                or not self.usable(d)
                or not self.room(d)
            ):
                continue
            t = self.up(d)
            for v, w in some:
                if self.r > 3 and w:
                    continue
                if not (inside(self.page, v, d) and inside(self.page, w, t)):
                    continue
                k = self.page.coordinates(w, t)
                form = self.on_m(v, d)
                self.add(form, [k >> j & 1 for j in range(len(form))])


def inside(page: A.Page, v: Vector, d: Degree) -> bool:
    zero, basis = page.at(d)
    return not A.rest(v, A.echelon([*zero.values(), *basis]))


def vanishes(t: Tables, d: Degree) -> bool:
    """Known to be 0 on E_2, in the degrees that matter: a negative stem (there rho has no torsion left), a filtration above the stem, or the stem 0 in
    coweight -1 (over stem 0 the negative cone has the towers of gamma/tau^k, k >= 1, in the coweights -1 - k)."""
    c, s, f = d
    return (
        s < 0
        or f < 0
        or (1 <= s < f and c != 0)
        or (s == 0 and c == -1)
        or (LOW <= c <= HIGH and s <= STEM and f <= LAST and d not in t.names)
    )


def symbolic(eq: A.Linear) -> dict[int, int]:
    """Each unknown as a constant (bit 0) plus a sum of free unknowns."""
    value: dict[int, int] = {}
    for n in sorted(eq.number.values(), reverse=True):
        form = eq.table.get(1 << n)
        if form is None:
            value[n] = 1 << n
            continue
        out = form & 1
        for k in R.bits(form):
            if k > n:
                out ^= value[k]
        value[n] = out
    return value


def claimed(key: Key) -> bool:
    return key[0] == "M" and key[1][0] in SOURCES[0] and key[1][1] in SOURCES[1]


def named(t: Tables, page: A.Page) -> Iterable[tuple[Key, Degree]]:
    """The two values of `NAMED`."""
    for d, e, m in NAMED:
        q = [
            i
            for i, n in enumerate(t.names[d])
            if n[0] == "N" and is_named(t, d, n)
        ]
        x = [j for j, n in enumerate(t.names[e]) if n[0] == "R" and n[1] == m]
        assert len(q) == len(x) == 1, "one class each"
        i, j = page.at(d)[1].index(1 << q[0]), page.at(e)[1].index(1 << x[0])
        yield ("M", d, i, j), e


def is_named(t: Tables, d: Degree, n: Name) -> bool:
    """Not divisible by rho: the class Q P^k h1^4 itself, which rho kills."""
    return n[3] == 0 and "Q(P" in t.cone.get((d[0], n[1], d[2], n[2]), "")


def decide(
    t: Tables, e: Equations
) -> tuple[dict[Key, int], list[Key], list[Key]]:
    """A value for each unknown; the claimed ones that the theorems decide; the others that stay free."""
    eq, keys = e.eq, {n: k for k, n in e.eq.number.items()}
    if e.r == 2:
        for key, _ in named(t, e.page):
            before = eq.freedom()
            eq.add(eq.unknown(key) | 1)
            assert eq.freedom() == before - 1, "one bit each"
    first: list[Key] = []
    rest: list[Key] = []
    order = sorted(keys, key=lambda n: (not claimed(keys[n]), n))
    value = symbolic(eq)
    for n in order:
        if value[n] >> 1:
            (first if claimed(keys[n]) else rest).append(keys[n])
            eq.add(1 << n)
            value = symbolic(eq)
    return {keys[n]: v & 1 for n, v in value.items()}, first, rest


def next_known(
    t: Tables, page: A.Page, known: Callable[[Degree], bool], r: int
) -> Callable[[Degree], bool]:
    memo: dict[Degree, bool] = {}

    def fine(d: Degree) -> bool:
        return vanishes(t, d) or known(d)

    def now(d: Degree) -> bool:
        if d not in memo:
            memo[d] = known(d) and (
                not page.at(d)[1]
                or (fine(up(r)(d)) and fine((d[0] + 1, d[1] + 1, d[2] - r)))
            )
        return memo[d]

    return now


def turn(
    page: A.Page,
    d: Callable[[Vector, Degree], Vector],
    source: Callable[[Degree], Degree],
) -> A.Page:
    def cycles(e: Degree) -> list[Vector]:
        zero, basis = page.at(e)
        some = A.kernel(len(basis), lambda v: d(A.combine(v, basis), e))
        return [*zero.values(), *(A.combine(v, basis) for v in some)]

    def boundaries(e: Degree) -> list[Vector]:
        s = source(e)
        return [
            *page.at(e)[0].values(),
            *(d(v, s) for v in page.at(s)[1]),
        ]

    return A.Page(cycles, boundaries)


def differential(
    kind: str,
    page: A.Page,
    solution: dict[Key, int],
    to: Callable[[Degree], Degree],
) -> Callable[[Vector, Degree], Vector]:
    def d(v: Vector, e: Degree) -> Vector:
        out = 0
        if v and page.at(to(e))[1]:
            for i in R.bits(page.coordinates(v, e)):
                for j, w in enumerate(page.at(to(e))[1]):
                    if solution.get((kind, e, i, j)):
                        out ^= w
        return out

    return d


def artefact(t: Tables, d: Degree, n: Name) -> bool:
    """A class over R of high stem that looks rho-periodic only because the resolution ends: Ext over R modulo rho-torsion is classical Ext, with the stem in the
    place of the coweight (Dugger and Isaksen, Low-dimensional Milnor-Witt stems over R, Theorem 4.1)."""
    return (
        n[0] == "R"
        and n[1] > 30
        and (d[0], d[2]) not in t.classical
        and ("R", n[1], n[2], n[1]) in t.names.get((d[0], 0, d[2]), ())
    )


def run(t: Tables) -> Sequence:
    def in_range(d: Degree) -> bool:
        return LOW <= d[0] <= HIGH and 0 <= d[1] <= STEM and 0 <= d[2] <= LAST

    known: Callable[[Degree], bool] = in_range
    page = A.Page(
        lambda d: [1 << i for i in range(len(t.names.get(d, ())))],
        lambda d: [
            1 << i
            for i, n in enumerate(t.names.get(d, ()))
            if artefact(t, d, n)
        ],
    )
    c = A.Page(
        lambda d: [1 << i for i in range(t.classical.get(d[1:], 0))],
        lambda _: [],
    )
    steps = []
    for r in range(2, PAGES + 1):
        e = Equations(t, r, page, c, known)
        e.module(t.rho, A.SHIFT["rho"])
        e.given()
        e.underlying()
        e.transfer()
        for name, a in t.products.items():
            if r == 2 or name not in t.second:
                e.product(a, t.second.get(name))
        for a, da in third(t) if r == 3 else ():
            e.module(a.on, a.degree, da.on)
        solution, decided, undecided = decide(t, e)
        d = differential("M", page, solution, up(r))
        dc = differential("C", c, solution, step(0, r))
        steps.append(
            Step(
                r,
                page,
                known,
                d,
                [
                    (
                        k[1],
                        page.at(k[1])[1][k[2]],
                        page.at(up(r)(k[1]))[1][k[3]],
                    )
                    for k in decided
                ],
                undecided,
            )
        )
        known = next_known(t, page, known, r)
        page, c = (
            turn(page, d, step(1, -r, 1)),
            turn(c, dc, step(0, -r, 1)),
        )
    return Sequence(t, steps, page, known, c)
