"""Ext of the unstable Adams spectral sequence of odd spheres at an odd prime.

The lambda algebra at p of Bousfield, Curtis, Kan, Quillen, Rector and
Schlesinger. The relations are from memory; tests/test_toda_odd_parts.py checks
that d^2 = 0 and compares with known groups. Generators λ_i, i >= 1, of
stem 2i(p-1) - 1 and μ_i, i >= 0, of stem 2i(p-1). For S^{2m+1} the admissible
words whose first index is at most m form a subcomplex; its homology is Ext.
The orders in `toda_odd_parts` for the stems 43 to 50 are checked with it: a
way that uses nothing of Toda's.

    uv run python scripts/tables/odd_lambda.py P FIRST LAST

prints the dimensions of Ext by filtration for each odd sphere up to the one
where the complex is stable. p = 5 in the stems 43 to 50 takes some seconds.
"""

import argparse
from collections.abc import Iterable, Iterator
from functools import cache

type Letter = tuple[int, int]  # (0, i) is λ_i, (1, i) is μ_i
type Word = tuple[Letter, ...]
type Vector = dict[Word, int]


def binomial(n: int, k: int, p: int) -> int:
    """n over k mod p; 0 for n < 0."""
    if k < 0 or k > n:
        return 0
    out = 1
    while n or k:
        a, b = n % p, k % p
        if b > a:
            return 0
        c = 1
        for t in range(b):
            c = c * (a - t) // (t + 1)
        out = out * c % p
        n, k = n // p, k // p
    return out


class Lambda:
    """The lambda algebra at p."""

    def __init__(self, p: int) -> None:
        self.p = p
        self.q = 2 * (p - 1)
        self.normal = cache(self._normal)
        self.info = cache(self._info)

    def stem(self, x: Letter) -> int:
        return self.q * x[1] - 1 + x[0]

    def sums(self, n: int, first: int, letter: int) -> Iterator[Vector]:
        """The sum over j that relations and differential share: the words
        x_{first+n-j} y_j without the shift of the second index."""
        e, f = divmod(letter, 2)
        for j in range(n + 1):
            top = (self.p - 1) * (n - j)
            if c := (-1) ** (j + 1) * binomial(top - 1, j, self.p) % self.p:
                yield {((e, first + n - j), (f, j)): c}
            if (e, f) == (0, 1) and (
                c := (-1) ** j * binomial(top, j, self.p) % self.p
            ):
                yield {((1, first + n - j), (0, j)): c}

    def collect(self, terms: Iterable[tuple[Word, int]]) -> Vector:
        out: Vector = {}
        for w, c in terms:
            out[w] = (out.get(w, 0) + c) % self.p
        return {w: c for w, c in out.items() if c}

    def relation(self, x: Letter, y: Letter) -> Vector:
        """The product of an inadmissible pair in admissible words, one step."""
        shift = self.p * x[1] + x[0]
        return self.collect(
            ((a, (f, j + shift)), c)
            for part in self.sums(y[1] - shift, x[1], 2 * x[0] + y[0])
            for (a, (f, j)), c in part.items()
        )

    def differential(self, x: Letter) -> Vector:
        """d of a generator; λ_0 is no generator."""
        return self.collect(
            (w, c)
            for part in self.sums(x[1], 0, x[0])
            for w, c in part.items()
            if (0, 0) not in w
        )

    def _normal(self, w: Word) -> Vector:
        for a in range(len(w) - 1):
            x, y = w[a], w[a + 1]
            if y[1] >= self.p * x[1] + x[0]:
                return self.collect(
                    (v, c * d)
                    for pair, c in self.relation(x, y).items()
                    for v, d in self.normal(w[:a] + pair + w[a + 2 :]).items()
                )
        return {w: 1}

    def d(self, w: Word) -> Vector:
        terms: list[tuple[Word, int]] = []
        sign = 1
        for a, x in enumerate(w):
            for pair, c in self.differential(x).items():
                new = self.normal(w[:a] + pair + w[a + 1 :])
                terms += [(v, sign * c * e) for v, e in new.items()]
            sign *= (-1) ** self.stem(x)
        return self.collect(terms)

    def words(self, m: int, stem: int, s: int) -> Iterator[Word]:
        """The admissible words of length s with first index at most m."""
        if s == 0:
            if stem == 0:
                yield ()
            return
        for i in range(m + 1):
            for e in (0, 1):
                left = stem - self.stem((e, i))
                if (e or i) and left >= 0:
                    for w in self.words(self.p * i - 1 + e, left, s - 1):
                        yield ((e, i), *w)

    def rank(self, rows: Iterable[Vector]) -> int:
        pivots: dict[Word, Vector] = {}
        for row in rows:
            while row:
                top = max(row)
                if top not in pivots:
                    inverse = pow(row[top], -1, self.p)
                    pivots[top] = {
                        w: c * inverse % self.p for w, c in row.items()
                    }
                    break
                c = row[top]
                row = self.collect(
                    [*row.items()]
                    + [(w, -c * x) for w, x in pivots[top].items()]
                )
        return len(pivots)

    def _info(self, m: int, stem: int, s: int) -> tuple[int, int]:
        """The number of words and the rank of d on them."""
        if s < 0 or stem < 0:
            return 0, 0
        words = list(self.words(m, stem, s))
        return len(words), self.rank(self.d(w) for w in words)

    def ext(self, n: int, stem: int, s: int) -> int:
        """The dimension of Ext for S^n, n odd, in this stem and filtration."""
        # letters of a larger index do not fit into the stem
        m = min((n - 1) // 2, (stem + 2) // self.q)
        size, rank = self.info(m, stem, s)
        return size - rank - self.info(m, stem + 1, s - 1)[1]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("p", type=int)
    ap.add_argument("first", type=int)
    ap.add_argument("last", type=int)
    args = ap.parse_args()
    algebra = Lambda(args.p)
    for k in range(args.first, args.last + 1):
        for m in range(1, (k + 2) // algebra.q + 1):
            row = {
                s: dim
                for s in range(k // algebra.q + 4)
                if (dim := algebra.ext(2 * m + 1, k, s))
            }
            print(f"stem {k}, S^{2 * m + 1}: {row}", flush=True)


if __name__ == "__main__":
    main()
