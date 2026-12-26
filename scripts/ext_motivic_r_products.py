"""All products in Ext over the R-motivic Steenrod algebra at the prime 2, by chain maps of the minimal resolution of `ext_motivic_r.py`.

A cocycle x: P_f -> M is lifted to a chain map P_(f+k) -> P_k, and a cocycle y on P_k composed with it represents the product. Nothing is filtered by
powers of rho here: the product of two classes is exact. What a product depends on is the choice of the two classes; a name (which fixes a class over
C) leaves a class over R open up to multiples of rho.

Elements of a free module are bit vectors over the pairs (Sq^s, generator), as in `ext_motivic_r.Stage`; the powers of tau and rho are forced by the
bidegree. The bidegree of a class is (stem, filtration, coweight), and rho has (-1, 0, 0).
"""

from __future__ import annotations

from functools import cached_property

import ext_motivic_r as R


class Free:
    """One module P_k of the resolution with the boundary to P_(k-1), and preimages under it."""

    def __init__(
        self, stages: list[list[R.Generator]], k: int, top: int
    ) -> None:
        self.new, self.old = stages[k], stages[k - 1] if k else []
        self.top = top
        self.basis = R.admissible(top)
        self.of_degree: list[tuple[int, R.Seq, int]] = sorted(
            (R.degree(s) + t, s, g)
            for g, (t, _, _) in enumerate(self.new)
            for s in self.basis
            if R.degree(s) + t <= top
        )
        self.names = [(s, g) for _, s, g in self.of_degree]
        self.row = {name: i for i, name in enumerate(self.names)}
        self.tables: dict[int, dict[int, tuple[int, int, int]]] = {}

    def steenrod(self, s: R.Seq, x: int, p: int, w: int) -> int:
        """Sq^s times an element of the bidegree (p, w)."""
        for k in reversed(s):
            out = 0
            for r in R.bits(x):
                j, h = self.names[r]
                t, v, _ = self.new[h]
                for q in R.past_tau(k, R.tau_power(p - t, w - v, j)):
                    for z in R.times(q, j):
                        out ^= 1 << self.row[z, h]
            x, p, w = out, p + k, w + k // 2
        return x

    def boundaries(self, below: Free) -> None:
        """The boundary of each Sq^s g, in P_(k-1)."""
        self.image: list[int] = [0] * len(self.names)
        for i, (p, s, g) in enumerate(self.of_degree):
            _, w, d = self.new[g]
            if not s:
                self.image[i] = sum(1 << below.row[y] for y in d)
                continue
            rest = s[1:]
            self.image[i] = below.steenrod(
                s[:1],
                self.image[self.row[rest, g]],
                p - s[0],
                w + R.weight(rest),
            )

    def table(self, e: int) -> dict[int, tuple[int, int, int]]:
        """The boundaries in the bidegrees with degree - weight = e in echelon form: leading row -> (boundary, chain, degree)."""
        if e not in self.tables:
            table: dict[int, tuple[int, int, int]] = {}
            for i, (p, s, g) in enumerate(self.of_degree):
                if e > p - R.weight(s) - self.new[g][1]:
                    continue
                x, track = self.image[i], 1 << i
                while x and (hit := table.get(x.bit_length())):
                    x ^= hit[0]
                    track ^= hit[1]
                if x:
                    table[x.bit_length()] = (x, track, p)
            self.tables[e] = table
        return self.tables[e]

    def preimage(self, y: int, p: int, w: int) -> int:
        """A chain of the bidegree (p, w) with the boundary y."""
        table, out = self.table(p - w), 0
        while y:
            x, track, q = table[y.bit_length()]
            assert q <= p, "the resolution is exact in each degree"
            y ^= x
            out ^= track
        return out


class Resolution:
    def __init__(self, top: int = R.TOP) -> None:
        self.stages, self.top = R.resolution(top), top
        self.free: list[Free] = []

    def module(self, k: int) -> Free:
        while len(self.free) <= k:
            n = len(self.free)
            self.free.append(Free(self.stages, n, self.top))
            if n:
                self.free[n].boundaries(self.free[n - 1])
        return self.free[k]

    @cached_property
    def rows_at(self) -> list[dict[int, int]]:
        """For each generator of P_k the row of 1 times it."""
        return [
            {g: self.module(k).row[(), g] for g in range(len(st))}
            for k, st in enumerate(self.stages)
        ]


class ChainMap:
    """The chain map over a cocycle x of the degree (stem, f, coweight)."""

    def __init__(
        self, res: Resolution, x: int, stem: int, f: int, coweight: int
    ) -> None:
        self.res, self.f = res, f
        self.t, self.w = stem + f, stem - coweight
        self.coweight = coweight
        self.values: dict[tuple[int, int], int] = {(0, g): 1 for g in R.bits(x)}

    def value(self, k: int, g: int) -> int:
        """The image in P_k of the generator g of P_(f+k)."""
        if (k, g) in self.values:
            return self.values[k, g]
        if k == 0:
            return 0
        t, w, d = self.res.stages[self.f + k][g]
        p, v = t - self.t, w - self.w
        if p < 0:
            return 0
        below, y = self.res.module(k - 1), 0
        for s, h in d:
            th, wh, _ = self.res.stages[self.f + k - 1][h]
            if x := self.value(k - 1, h):
                y ^= below.steenrod(s, x, th - self.t, wh - self.w)
        out = self.res.module(k).preimage(y, p, v) if y else 0
        self.values[k, g] = out
        return out

    def times(self, y: int, k: int, coweight: int, stem: int = -99) -> int:
        """The cocycle x y for a cocycle y of the filtration k; the generators of a stem below `stem` cannot occur and are left out."""
        if self.f + k >= len(self.res.stages):
            return 0
        out, some = 0, set(R.bits(y))
        free = self.res.module(k)
        for g, (t, w, _) in enumerate(self.res.stages[self.f + k]):
            if (
                t - self.f - k < stem
                or t - self.f - k - w > coweight + self.coweight
            ):
                continue
            n = 0
            for r in R.bits(self.value(k, g)):
                s, h = free.names[r]
                if h in some:
                    th, wh, _ = free.new[h]
                    n ^= R.on_tau(s, coweight - (th - k - wh))
            if n:
                out |= 1 << g
        return out


Class = tuple[
    int, int, int, int
]  # coweight, stem, filtration, number in `Basis.at`
Sum = list[
    tuple[int, int, int]
]  # (stem, number, power of rho) in one coweight and filtration


class Algebra:
    """Ext over R in the coweights <= `coweight`, filtrations 1 to `last` and stem + filtration <= `total`: the F2[rho]-generators, a set of algebra
    generators among them, and the product of each algebra generator with each F2[rho]-generator."""

    def __init__(
        self,
        res: Resolution,
        coweight: int = 12,
        last: int = 16,
        total: int = 39,
    ) -> None:
        self.res, self.coweight, self.last, self.total = (
            res,
            coweight,
            last,
            total,
        )
        self.basis = {
            c: R.Basis(res.stages, c, res.top) for c in range(coweight + 1)
        }
        self.classes: dict[Class, tuple[int, int | None]] = {
            (c, s, f, i): xr
            for f in range(1, last + 1)
            for c in range(coweight + 1)
            for s in range(total - f + 1)
            for i, xr in enumerate(self.basis[c].at(f, s))
        }
        self.maps: dict[Class, ChainMap] = {}
        self.others: dict[Class, ChainMap] = {}
        self.products: dict[tuple[Class, Class], Sum] = {}
        by_filtration: dict[int, list[Class]] = {}
        for x in self.classes:
            by_filtration.setdefault(x[2], []).append(x)
        for f in range(1, last + 1):
            seen: dict[tuple[int, int], list[int]] = {}
            for g in self.maps:
                for x in by_filtration.get(f - g[2], []):
                    c, s = g[0] + x[0], g[1] + x[1]
                    if c <= coweight and s + f <= total:
                        y = self.product(g, x)
                        seen.setdefault((c, s), []).append(
                            sum(1 << j for _, j, k in y if k == 0)
                        )
            for x in by_filtration.get(f, []):
                some = seen.setdefault((x[0], x[1]), [])
                if R.Reduced(some).rest(1 << x[3]):
                    some.append(1 << x[3])
                    c, s, _, _ = x
                    self.maps[x] = ChainMap(res, self.classes[x][0], s, f, c)

    def product(self, g: Class, x: Class) -> Sum:
        """The product of an algebra generator and an F2[rho]-generator."""
        if (g, x) not in self.products:
            c, s, f = g[0] + x[0], g[1] + x[1], g[2] + x[2]
            y = self.maps[g].times(self.classes[x][0], x[2], x[0], s)
            self.products[g, x] = self.basis[c].express(y, f, s)
        return self.products[g, x]

    def times(self, a: Class, b: Class) -> Sum:
        """The product of any two F2[rho]-generators."""
        if a in self.maps:
            return self.product(a, b)
        if b in self.maps:
            return self.product(b, a)
        a, b = min(a, b), max(a, b)
        if (a, b) not in self.products:
            c, s, f = a[0] + b[0], a[1] + b[1], a[2] + b[2]
            if a not in self.others:
                x = self.classes[a][0]
                self.others[a] = ChainMap(self.res, x, a[1], a[2], a[0])
            y = self.others[a].times(self.classes[b][0], b[2], b[0], s)
            self.products[a, b] = self.basis[c].express(y, f, s)
        return self.products[a, b]
