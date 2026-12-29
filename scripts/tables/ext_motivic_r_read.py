"""What `ext_motivic_r_products.py` computes, read from the output of `programs/rmot products` instead.

`rmot` gives the F2[rho]-generators, the algebra generators and the product of each algebra generator with each F2[rho]-generator. A product of two other
classes follows: such a class is a sum of multiples by rho of algebra generators and of products g y of an algebra generator g with a class y of smaller
filtration, and x b = g (y b)."""

from __future__ import annotations

from collections.abc import Iterable
from pathlib import Path

import ext_motivic_r_products as P

# one term: rho^k times the algebra generator g times the class y, or rho^k g alone
Term = tuple[int, P.Class, P.Class | None]


class Basis:
    """What `R.Basis` says about a degree, of one coweight."""

    def __init__(self, algebra: Algebra, coweight: int) -> None:
        self.algebra, self.coweight = algebra, coweight

    def multiples(self, f: int, stem: int) -> list[tuple[int, int, int, int]]:
        """An F2-basis of Ext in a degree: (0, stem and number of the generator, power of rho)."""
        c = self.coweight
        out = []
        for m in range(stem, self.algebra.total - f + 1):
            for i in range(self.algebra.number.get((c, m, f), 0)):
                r = self.algebra.classes[c, m, f, i][1]
                if r is None or m - stem < r:
                    out.append((0, m, i, m - stem))
        return out


class Algebra(P.Algebra):
    def __init__(
        self, lines: Iterable[str], coweight: int, last: int, total: int
    ) -> None:
        self.coweight, self.last, self.total = coweight, last, total
        self.classes = {}
        self.number: dict[tuple[int, int, int], int] = {}
        self.maps = {}
        self.products = {}
        for line in lines:
            kind, *words = line.split()
            x = (int(words[0]), int(words[1]), int(words[2]), int(words[3]))
            if kind == "class":
                r = None if words[4] == "-" else int(words[4])
                # the representative is not used
                self.classes[x] = (0, r)
                self.number[x[:3]] = x[3] + 1
            elif kind == "generator":
                self.maps[x] = None  # type: ignore[assignment]
            else:
                y = (int(words[4]), int(words[5]), int(words[6]), int(words[7]))
                terms = [tuple(map(int, t.split(","))) for t in words[8:]]
                self.products[x, y] = [(m, i, k) for m, i, k in terms]
        self.basis = {c: Basis(self, c) for c in range(coweight + 1)}  # type: ignore[misc]
        self.expressions: dict[P.Class, list[Term]] = {}
        self.degrees: dict[
            tuple[int, int, int], dict[int, tuple[int, set[Term]]]
        ] = {}

    def vanishes(self, c: int, m: int, i: int, f: int, k: int) -> bool:
        r = self.classes[c, m, f, i][1]
        return r is not None and k >= r

    def rows(self, c: int, s: int, f: int) -> dict[int, tuple[int, set[Term]]]:
        """An echelon basis of what the algebra generators and their products span in a degree, each row with the terms it is the sum of."""
        if (c, s, f) not in self.degrees:
            where = {
                (m, i): n
                for n, (_, m, i, _) in enumerate(self.basis[c].multiples(f, s))
            }
            table: dict[int, tuple[int, set[Term]]] = {}

            def add(v: int, term: Term) -> None:
                terms = {term}
                while v and (hit := table.get(v.bit_length())):
                    v, terms = v ^ hit[0], terms ^ hit[1]
                if v:
                    table[v.bit_length()] = (v, terms)

            def vector(some: P.Sum, k: int) -> int:
                v = 0
                for m, i, j in some:
                    if (m, i) in where and not self.vanishes(c, m, i, f, j + k):
                        v ^= 1 << where[m, i]
                return v

            for g in self.maps:
                if g[0] > c or g[2] > f:
                    continue
                if g[2] == f:
                    if g[0] == c and g[1] >= s:
                        add(
                            vector([(g[1], g[3], 0)], g[1] - s),
                            (g[1] - s, g, None),
                        )
                    continue
                for m in range(s - g[1], self.total - f - g[1] + 1):
                    y0 = (c - g[0], m, f - g[2])
                    for j in range(self.number.get(y0, 0)):
                        y, k = (*y0, j), m + g[1] - s
                        add(vector(self.products[g, y], k), (k, g, y))
            self.degrees[c, s, f] = table
        return self.degrees[c, s, f]

    def expression(self, x: P.Class) -> list[Term]:
        if x not in self.expressions:
            c, s, f, i = x
            table = self.rows(c, s, f)
            v = next(
                1 << n
                for n, (_, m, j, _) in enumerate(self.basis[c].multiples(f, s))
                if (m, j) == (s, i)
            )
            terms: set[Term] = set()
            while v:
                row = table[
                    v.bit_length()
                ]  # KeyError: the generators do not span
                v, terms = v ^ row[0], terms ^ row[1]
            self.expressions[x] = sorted(terms, key=repr)
        return self.expressions[x]

    def times(self, a: P.Class, b: P.Class) -> P.Sum:
        """The product of any two F2[rho]-generators."""
        if a in self.maps:
            return self.products[a, b]
        if b in self.maps:
            return self.products[b, a]
        a, b = min(a, b), max(a, b)
        if (a, b) not in self.products:
            c, f = a[0] + b[0], a[2] + b[2]
            out: set[tuple[int, int, int]] = set()
            for k, g, y in self.expression(a):
                if y is None:
                    out ^= self.shifted(self.products[g, b], c, f, k)
                    continue
                # a term of stem + filtration above the bound is in the ideal that is left out
                for m, i, j in self.times(y, b):
                    z = (y[0] + b[0], m, y[2] + b[2], i)
                    if z in self.classes:
                        out ^= self.shifted(
                            self.products.get((g, z), []), c, f, j + k
                        )
            self.products[a, b] = sorted(out)
        return self.products[a, b]

    def shifted(
        self, some: P.Sum, c: int, f: int, k: int
    ) -> set[tuple[int, int, int]]:
        """rho^k times a sum."""
        out: set[tuple[int, int, int]] = set()
        for m, i, j in some:
            if (c, m, f, i) in self.classes and not self.vanishes(
                c, m, i, f, j + k
            ):
                out ^= {(m, i, j + k)}
        return out


def read(path: Path, coweight: int, last: int, total: int) -> Algebra:
    with path.open(encoding="utf-8") as lines:
        return Algebra(lines, coweight, last, total)
