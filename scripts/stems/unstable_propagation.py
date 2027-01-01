"""The 2-primary groups π_{n+s}(S^n), 33 ≤ s ≤ 50, that the last pages
determine with the maps E, H, P, the compositions and the known groups.

Notation: (n, s) is the 2-primary part G of π_{n+s}(S^n), F^f its Adams
filtration, E^f = F^f / F^{f+1} the page after d8 (a longer differential is
excluded below, or the cell is left out). For j ≥ 1 let

    K(j, f, g) ⊂ E^f   the classes with a representative x, 2^j x ∈ F^g,
    D(j, f, h) ⊂ E^f   the classes that detect some 2^j x with x ∈ F^h

(g = NEVER: 2^j x = 0). These are subspaces, and each is known between two
bounds, a lower and an upper one. The rules:

1. Page. Doubling is h0: E^f → E^{f+1}. So 2^j on E^f → E^{f+j} is h0^j; that
   gives K(j, f, f+j+1) and D(j, f+j, f). The other inclusions are
   K(j, f, g) ⊂ K(j+1, f, g+1), D(j+1, f, h) ⊂ D(j, f, h+1), and h0 takes
   K(j+1, f, g) to K(j, f+1, g) and D(j, f, h) to D(j+1, f+1, h).
2. Counting. In F^h / F^g the kernel and the image of 2^j have together the
   order of the group: Σ dim K(j, f, g) + Σ dim D(j, f, h) = Σ dim E^f, sums
   over h ≤ f < g. The same for a single pair f < g, where 2^j is a
   differential of the filtration: dim D(j, g, f) - dim D(j, g, f+1)
   = dim K(j, f, g) - dim K(j, f, g+1). If the order of 2^j G is known (group
   in the atlas; 4 = 0 on S^3), then Σ dim D(j, f, 0) is known.
3. Maps. E, H, P, y∘- and -∘z, z a suspension, are homomorphisms on homotopy
   groups and raise the filtration by 0, -1, 2, |y|, |z|. So they take K to K
   and D to D; a lower bound goes forward by the image, an upper bound comes
   back by the preimage. On the page they are the computed matrices.
   Composites through a cell that is left out are used as one map.
4. Splittings. π(S^2) = π(S^3) with the stem down by 1, and (4, s), (8, s) are
   (3, s) ⊕ (7, s-3) and (7, s) ⊕ (15, s-7).
5. Two published stable extensions by 2, in the stems 40 and 47: 2x is detected
   by a class although h0 is 0 there. See `hidden_doubles`.

G is known when the order of each 2^j G is.

Longer differentials: a class is permanent if it is stable, if it is the image
of a permanent class under one of the maps, if no target is left for it, or if
the exact EHP sequences give the cell the order of its page. A map y∘- or -∘z
is used only when y is a class proved permanent, z a suspension of one: never
the other way round. A class is not hit if its image under such a map is not
hit, if it is P of an element of the image of J (see `image_of_j_survives`),
or if there is no source. What remains is left out, with its target.

    uv run python scripts/stems/unstable_propagation.py DIR [FIXTURE]

DIR holds the tables of our own programs (`unstable_own`), to stem + filtration
84, so that every target from the stems up to 51 is in the range; to compare,
it can be Baer's unpacked archive adams-ehp-v1.0.0 (doi 10.5281/zenodo.22820890,
the charts E8). DECIDED, OPEN_TOO, KERNELS, DOUBTFUL and EITHER are for his
data, the constants OWN_... for ours; the rest is for both.
Prints the groups; writes for tests/test_unstable_propagation.py, for those in
the atlas, the pages, the matrices that are used, and the steps in their order,
without the superfluous ones. About a minute.
"""

import csv
import json
import re
import sys
from collections import defaultdict
from collections.abc import Iterable, Iterator, Mapping, Sequence, Set
from functools import cache
from itertools import pairwise
from pathlib import Path
from typing import Any, NamedTuple

from unstable_own import OwnPages
from unstable_pages import reduce

type Table = Mapping[str, Any]  # of the atlas
type Fixture = dict[str, list[Any] | dict[str, Any]]

type Cell = tuple[int, int]
type Partition = tuple[int, ...]
type Matrix = tuple[int, ...]  # the images of the basis, as bit sets
# ("K" or "D", j, filtration of the class, bound); see `CellState`
type Key = tuple[str, int, int, int]
# f -> dimension, h0; None: h0 is not known there, so it says nothing
type Rows = Mapping[int, tuple[int, Matrix | None]]

NEVER = 99  # the filtration of 0
MANY = 51  # more than any other filtration here


# A subspace of (Z/2)^d is the bit set of its elements; bit 0 is always set.
@cache
def join(a: int, b: int) -> int:
    """The sum of two subspaces."""
    out = a
    for v in range(b.bit_length()):
        if b >> v & 1 and not out >> v & 1:
            out |= _shift(out, v)
    return out


def _shift(space: int, v: int) -> int:
    return sum(
        1 << (x ^ v) for x in range(space.bit_length()) if space >> x & 1
    )


@cache
def dim(space: int) -> int:
    return space.bit_count().bit_length() - 1


def times(matrix: Matrix, x: int) -> int:
    out = 0
    for i, column in enumerate(matrix):
        if x >> i & 1:
            out ^= column
    return out


@cache
def image(matrix: Matrix, space: int) -> int:
    out = 0
    for x in range(space.bit_length()):
        if space >> x & 1:
            out |= 1 << times(matrix, x)
    return out


@cache
def preimage(matrix: Matrix, space: int) -> int:
    return sum(
        1 << x for x in range(1 << len(matrix)) if space >> times(matrix, x) & 1
    )


class Contradiction(Exception):
    pass


class Change(NamedTuple):
    """One bound got better: number i of the log is log[i - 1]."""

    cell: Cell
    key: tuple[str, Key] | None  # "low" or "high"; None: the ranks
    why: tuple[int, ...]  # the changes it depends on


class State:
    """What is known about K and D for one group."""

    def __init__(
        self,
        rows: Rows,
        ranks: Mapping[int, int],
        log: list[Change] | None = None,
        name: Cell = (0, 0),
    ) -> None:
        self.rows, self.name = rows, name
        self.log = log  # None: the reasons are not wanted
        self.last: dict[tuple[str, Key], int] = {}
        self.learned: tuple[int, ...] = ()
        self.fs = sorted(rows)
        self.ends = [*self.fs, NEVER]
        self.top = len(self.fs)  # 2^top G = 0
        self.total = sum(d for d, _ in rows.values())
        self.ranks = dict(ranks)
        self.low: dict[Key, int] = {}
        self.high: dict[Key, int] = {}
        self.dirty: set[int] = set(range(1, self.top + 1))
        self._start()
        self._keys: dict[int, list[Key]] = defaultdict(list)
        for key in self.low:
            self._keys[key[1]].append(key)
        self._links: dict[int, list[tuple[Key, Matrix | None, Key]]] = {}
        for j in range(1, self.top + 1):
            links = list(self._inclusions(j))
            for link in links:
                self._through(*link)
            # one of the two spaces known from the start: nothing more to learn
            self._links[j] = [
                x for x in links if x[0] in self.low and x[2] in self.low
            ]

    def why(self, *keys: tuple[str, Key]) -> tuple[int, ...]:
        if self.log is None:
            return ()
        return tuple(self.last[k] for k in keys if k in self.last)

    def reasons(self) -> tuple[int, ...]:
        """what the group depends on"""
        sides = [
            (side, k)
            for k in self.low
            if k[0] == "K" and k[3] == NEVER
            for side in ("low", "high")
        ]
        return self.why(*sides) + self.learned

    def learn(self, ranks: Mapping[int, int], why: Iterable[int]) -> None:
        """the orders of the groups 2^j G"""
        self.ranks = dict(ranks)
        if self.log is not None:
            self.log.append(Change(self.name, None, tuple(why)))
            self.learned = (len(self.log),)
        self.dirty = set(range(1, self.top + 1))

    def up(self, f: int) -> int:
        return next((g for g in self.fs if g >= f), NEVER)

    def full(self, f: int) -> int:
        return (1 << (1 << self.rows[f][0])) - 1

    def h0(self, f: int) -> Matrix | None:
        d, h = self.rows[f]
        return h if f + 1 in self.rows else (0,) * d

    def _start(self) -> None:
        for f in self.fs:
            for j in range(1, self.top + 1):
                power = self._power(f, j)
                kernel = self.full(f) if power is None else preimage(power, 1)
                for g in self.ends:
                    if g <= f:
                        continue
                    key = ("K", j, f, g)
                    self.low[key] = self.high[key] = self.full(f)
                    if g > f + j:
                        self.high[key] = kernel
                        known = power is not None and g == self.up(f + j + 1)
                        self.low[key] = kernel if known else 1
                for g in self.fs:
                    if g <= f:
                        continue
                    key = ("D", j, g, f)
                    self.low[key] = 1
                    self.high[key] = 1 if g < f + j else self.full(g)
                    if g == f + j and power is not None:
                        self.low[key] = self.high[key] = image(
                            power, self.full(f)
                        )

    def _power(self, f: int, j: int) -> Matrix | None:
        """h0^j on E^f, or None if a step is not known."""
        out = tuple(1 << i for i in range(self.rows[f][0]))
        for i in range(j):
            if f + i not in self.rows:
                return (0,) * len(out)
            step = self.h0(f + i)
            if step is None:
                return None
            out = tuple(times(step, v) for v in out)
        return out

    def lower(self, key: Key) -> int:
        """what is known to lie in the space"""
        return self._trivial(key) or self.low[key]

    def upper(self, key: Key) -> int:
        return self._trivial(key) or self.high[key]

    def _trivial(self, key: Key) -> int:
        kind, j, f, bound = key
        if kind == "D":
            return 1 if bound >= f or j > self.top else 0
        return self.full(f) if bound <= f or j > self.top else 0

    def put(self, key: Key, space: int, why: Iterable[int] = ()) -> bool:
        """All of `space` lies in the space `key`."""
        if trivial := self._trivial(key):
            if space & ~trivial:
                raise Contradiction(self.name, key)
            return False
        new = join(self.low[key], space)
        if new == self.low[key]:
            return False
        if new & ~self.high[key]:
            raise Contradiction(self.name, key)
        self.low[key] = new
        self._note(("low", key), why)
        return True

    def cut(self, key: Key, space: int, why: Iterable[int] = ()) -> bool:
        """The space `key` lies in `space`."""
        if self._trivial(key):
            return False
        new = self.high[key] & space
        if new == self.high[key]:
            return False
        if self.low[key] & ~new:
            raise Contradiction(self.name, key)
        self.high[key] = new
        self._note(("high", key), why)
        return True

    def _note(self, side: tuple[str, Key], why: Iterable[int]) -> None:
        if self.log is not None:
            reasons = tuple({*why, *self.why(side)})
            self.log.append(Change(self.name, side, reasons))
            self.last[side] = len(self.log)
        j = side[1][1]
        self.dirty |= {j - 1, j, j + 1}

    def _through(self, small: Key, matrix: Matrix | None, big: Key) -> None:
        """The matrix (None: identity) sends the space `small` into `big`."""
        low, high = self.lower(small), self.upper(big)
        if matrix is not None:
            low, high = image(matrix, low), preimage(matrix, high)
        if low & ~self.lower(big):
            self.put(big, low, self.why(("low", small)))
        if self.upper(small) & ~high:
            self.cut(small, high, self.why(("high", big)))

    def close(self) -> None:
        while self.dirty:
            js = sorted(j for j in self.dirty if 1 <= j <= self.top)
            self.dirty = set()
            for j in js:
                for link in self._links[j]:
                    self._through(*link)
                if any(self.low[k] != self.high[k] for k in self._keys[j]):
                    self._counts(j)
                    self._jumps(j)

    def _inclusions(self, j: int) -> Iterator[tuple[Key, Matrix | None, Key]]:
        """Pairs of spaces, the first one sent into the second."""
        for f in self.fs:
            h0 = self.h0(f)
            for a, b in pairwise(g for g in self.ends if g > f):
                yield ("K", j, f, b), None, ("K", j, f, a)
            for a, b in pairwise([h for h in self.fs if h < f]):
                yield ("D", j, f, b), None, ("D", j, f, a)
            for g in self.ends:
                after = self.up(g + 1)
                if g > f:
                    yield ("K", j, f, g), None, ("K", j + 1, f, after)
                    if h0 is not None and f + 1 in self.rows and g > f + 1:
                        yield ("K", j + 1, f, g), h0, ("K", j, f + 1, g)
                if g < f:
                    yield ("D", j + 1, f, g), None, ("D", j, f, after)
                    if h0 is not None and f + 1 in self.rows:
                        yield ("D", j, f, g), h0, ("D", j + 1, f + 1, g)

    def _balance(self, terms: Sequence[tuple[Key, int]], total: int) -> None:
        """Σ sign · dim(space) = total."""
        low = high = 0
        for key, sign in terms:
            a, b = dim(self.low[key]), dim(self.high[key])
            low += a if sign > 0 else -b
            high += b if sign > 0 else -a
        if not low <= total <= high:
            raise Contradiction(self.name, terms, total)
        if low == high or low < total < high:
            return
        # every term takes its least value (way = 1), or its greatest (-1)
        way = 1 if total == low else -1
        why = self.learned + self.why(
            *(("low" if s == way else "high", k) for k, s in terms)
        )
        for key, sign in terms:
            if sign == way:
                self.cut(key, self.low[key], why)
            else:
                self.put(key, self.high[key], why)

    def _counts(self, j: int) -> None:
        for a, h in enumerate(self.fs):
            for b in range(a + 1, len(self.ends)):
                part = self.fs[a:b]
                self._balance(
                    [(("K", j, f, self.ends[b]), 1) for f in part]
                    + [(("D", j, f, h), 1) for f in part[1:]],
                    sum(self.rows[f][0] for f in part),
                )
        if j in self.ranks:
            self._balance(
                [(("K", j, f, NEVER), 1) for f in self.fs],
                self.total - self.ranks[j],
            )
            self._balance(
                [(("D", j, f, self.fs[0]), 1) for f in self.fs[1:]],
                self.ranks[j],
            )

    def _jumps(self, j: int) -> None:
        for a, f in enumerate(self.fs):
            for b in range(a + 1, len(self.fs)):
                g = self.fs[b]
                terms: list[tuple[Key, int]] = [
                    (("D", j, g, f), 1),
                    (("K", j, f, g), -1),
                    (("K", j, f, self.ends[b + 1]), 1),
                ]
                if self.fs[a + 1] < g:
                    terms.append((("D", j, g, self.fs[a + 1]), -1))
                self._balance(terms, 0)

    def rank(self, j: int) -> tuple[int, int]:
        """The least and the greatest value of log2 of the order of 2^j G."""
        if j in self.ranks:
            return self.ranks[j], self.ranks[j]
        if j > self.top:
            return 0, 0
        ks = [("K", j, f, NEVER) for f in self.fs]
        return (
            self.total - sum(dim(self.high[k]) for k in ks),
            self.total - sum(dim(self.low[k]) for k in ks),
        )

    def group(self) -> Partition | None:
        ranks = [self.total]
        for j in range(1, self.top + 2):
            least, most = self.rank(j)
            if least != most:
                return None
            ranks.append(least)
        steps = [a - b for a, b in pairwise(ranks)]
        return conjugate(steps)


def conjugate(steps: Iterable[int]) -> Partition:
    s = [x for x in steps if x]
    return tuple(sum(x > i for x in s) for i in range(s[0] if s else 0))


def partitions(total: int, most: int) -> Iterator[Partition]:
    if not total:
        yield ()
    for first in range(min(total, most), 0, -1):
        for rest in partitions(total - first, first):
            yield first, *rest


def with_order_in_j(state: State, e: int) -> list[Partition]:
    """The groups that the bounds allow and the rule for `ORDER_IN_J`."""
    out = []
    for g in partitions(state.total, state.total):
        ranks = ranks_of(g)
        if all(
            low <= ranks[j] <= high
            for j in range(1, state.top + 2)
            for low, high in (state.rank(j),)
        ) and (g[0] == e or g[0] > e <= (*g, 0)[1]):
            out.append(g)
    return out


def ranks_of(group: Partition) -> dict[int, int]:
    """log2 of the order of 2^j G, j ≥ 1"""
    return {j: sum(max(x - j, 0) for x in group) for j in range(1, MANY)}


def moved(key: Key, shift: int, target: State) -> Key:
    """Where a map that raises the filtration by `shift` sends the space."""
    kind, j, f, bound = key
    after = NEVER if bound == NEVER else target.up(bound + shift)
    return kind, j, f + shift, after


# ---------------------------------------------------------------- the archive


type Tri = tuple[int, int, int]  # sphere, stem, filtration
type Class = tuple[Tri, int]  # a vector of the last page
type Table2 = dict[Tri, dict[int, tuple[Tri, int]]]  # a map on E2
type Products = dict[tuple[Tri, Tri], dict[tuple[int, int], int]]

TOP_STEM = 50
LAST = TOP_STEM + 1  # of the maps; differentials come from one stem more
CHART = "charts/data/E{}_76.csv"

# Open at the source, or missing there; not 0 by the orders of the groups that
# the EHP sequence gives (`check_decided`): source, target.
DECIDED = {
    "13_30_5": "13_29_9",
    "14_30_5": "14_29_9",
    "15_30_5": "15_29_9",
    "16_30_5_1": "16_29_9",
    "8_37_6_1": "8_36_10",
    "14_42_7": "14_41_10_0",
    "20_50_8": "20_49_12",
    "21_50_8": "21_49_12",
}
# not marked as open in the charts
OPEN_TOO = {"16_47_16": "16_46_20", "10_24_5_0": "10_23_9_0;10_23_9_1"}
# d4 on (20, 49, 8) has rank 1 and its kernel is not known from the pages. E
# is onto (21, 49), for π_29 = 0; so the kernel has a class with image 21_49_8,
# and it is the sum of the two (added here to the class on the chart).
KERNELS = {"20_49_8": "17 6 3 3 6 6 5 3"}
# In (10, 24, 5), (18, 32, 5), (26, 40, 5), (34, 48, 5) the class shown is the
# kernel: else the image of H has rho_15 + a·ηκ, but P(rho_15 + a·ηκ) ≠ 0, as
# [ι_m, ι_m] = Ew with H(w) = η, m = n - 1, and η·rho_15 is not divisible by 2.
# rank known, kernel not: no maps from these classes, no compositions with them
DOUBTFUL = {(12, 41, 8), (7, 50, 10), (8, 50, 10)}
# there h0, E and H take the same value on both candidates; these are used
EITHER = (12, 41, 8)
# the boundary known only up to a sum
DOUBTFUL |= {(7, 49, 14), (8, 49, 14)}
# 5_47_10 supports no d12. Its target 5_46_22 is H of an element y of π_51(S^3)
# detected by 3_48_23, which is ηρ_47 in the stable group. H(y) ≠ 0: else
# y = η_3∘Ez, z ∈ π_50(S^3), 4z = 0; but ηa = ηρ_47 needs a of order 32.
PERMANENT = {"5_47_10": "5_46_22"}
# Not hit, with K(1)-local homotopy of P^m as in `image_of_j_survives`:
# 8(σ_9∘r) ≠ 0 for a generator r of the image of J in the stem 39; so 9_46_22
# survives, and 9_46_18, for a hit would raise the filtration of 8(σ_9∘r) too
# far. 27_50_14 detects E^3 V ≠ 0, V ∈ π_74(S^24) detected by 24_50_14. For the
# others see proofs/unstable-groups.md, sections 10, 13 and 15. The tops of the
# towers of stem 46 on S^13 to S^19 are in section 30.
NOT_HIT = (
    "6_35_16",
    "9_46_18",
    "9_46_22",
    "13_46_18",
    "13_46_22",
    "14_46_18",
    "14_46_20",
    "14_46_21",
    "15_46_18",
    "15_46_20",
    "17_46_18",
    "18_46_18",
    "19_46_18",
    "20_44_14",
    "21_46_17",
    "22_38_11",
    "26_50_15",
    "27_50_14",
)


# An element of order 2^e whose value in J_*(P^{n-1}) has order 2^e, where 2^e
# kills that group (proofs/unstable-groups.md, section 14, by hand).
# So an element of higher order brings Z/2^(e+1) ⊕ Z/2^e with it.
ORDER_IN_J: dict[Cell, int] = {
    (18, 34): 3,
    (9, 38): 4,
    (10, 38): 4,
    (11, 38): 4,
    (13, 38): 4,
    (7, 42): 3,
    (15, 42): 3,
    (17, 42): 3,
    (9, 46): 4,
    (34, 50): 3,
}


# The same for our own pages. The orders decide (`check_decided`), so two of
# the d3 that Baer decided by hand are not needed as input: source, target.
OWN_DECIDED: dict[Tri, Tri] = {
    **{(n, 30, 5): (n, 29, 9) for n in (13, 14, 15, 16)},
    (8, 37, 6): (8, 36, 10),
    (14, 42, 7): (14, 41, 10),
    (10, 38, 10): (10, 37, 13),
    (10, 46, 14): (10, 45, 17),
}
# Not by the orders: (14, 35, 10) detects P(η²κ̄) = [ι_14, η²]∘κ̄, and this is 0
# as [ι_n, η²] = 0 for n = 2 mod 4 (Hilton and Whitehead); so the class is hit,
# and only one differential can do it.
OWN_BY_HAND: dict[Tri, Tri] = {(14, 36, 7): (14, 35, 10)}
# A class that dies by d3 or by d4: source, target, r. (10, 46) has two classes
# too many. One is that of filtration 14, which is no cycle by the line above;
# so d4 of (10, 47, 10) cannot hit it, and d3 is not 0.
OWN_HITS: dict[Tri, tuple[Tri, int]] = {(10, 47, 10): ((10, 46, 13), 3)}
# The arguments above for the classes 5 of (10, 24), ... and for KERNELS: the
# kernel is what H takes to 0, or what E does not take to 0.
OWN_KERNELS: dict[Tri, tuple[str, bool]] = {
    **{(n, n + 14, 5): ("H", True) for n in (10, 18, 26, 34)},
    (20, 49, 8): ("E", False),
}


def tri(name: str) -> tuple[Tri, int]:
    n, s, f, *i = (int(x) for x in name.split("_"))
    return (n, s, f), (i[0] if i else 0)


class Echelon:
    """Vectors with different leading bits, and coordinates for each."""

    def __init__(self, zero: Iterable[int] = ()) -> None:
        self.rows: dict[int, tuple[int, int]] = {}
        for v in zero:
            self.add(v)

    def reduce(self, v: int, c: int = 0) -> tuple[int, int]:
        while v and v.bit_length() in self.rows:
            w, d = self.rows[v.bit_length()]
            v, c = v ^ w, c ^ d
        return v, c

    def add(self, v: int, c: int = 0) -> int:
        v, c = self.reduce(v, c)
        if v:
            self.rows[v.bit_length()] = v, c
        return v


def rows_of(path: Path) -> Iterator[dict[str, str]]:
    with path.open() as file:
        yield from csv.DictReader(file)


class Archive:
    """The last page: for each tridegree representatives in the basis of E2 and
    the boundaries, and the classes that may support an open differential."""

    doubtful = DOUBTFUL
    either: Tri | None = EITHER
    # may support a differential whose target is hit in any case, and so is
    # not on the last page
    loose: Set[Tri] = frozenset()
    # may be hit from a class that is not on the last page
    perhaps_hit: Set[Tri] = frozenset()

    def __init__(self, root: Path, decided: Mapping[str, str]) -> None:
        self.root = root
        named: dict[Tri, dict[str, int]] = defaultdict(dict)
        for name, label in json.loads(
            (root / "data" / "names.json").read_text()
        ).items():
            t, i = tri(name)
            named[t][label] = i
        self.named = named
        self.zero: dict[Tri, list[int]] = defaultdict(list)
        for r in range(2, 8):
            page, targets = self._chart(r)
            for target in targets.values():
                t, _ = tri(target[0])
                self.zero[t].append(self._sum(page, target))
        page, _ = self._chart(8)
        self.reps: dict[Tri, list[int]] = defaultdict(list)
        for name, v in page.items():
            t, i = tri(name)
            if name in KERNELS:
                v ^= 1 << named[t][KERNELS[name]]
            assert i == len(self.reps[t])
            self.reps[t].append(v)
        # tridegree -> least length of a differential that is still open
        self.open: dict[Tri, int] = {}
        self._decide(page, decided)
        self._coordinates: dict[Tri, Echelon] = {}

    def _chart(self, r: int) -> tuple[dict[str, int], dict[str, list[str]]]:
        page, targets = {}, {}
        for row in rows_of(self.root / CHART.format(r)):
            t, _ = tri(row["name"])
            if t[0] == 0 or t[1] > TOP_STEM + 3:
                continue
            page[row["name"]] = (
                sum(1 << self.named[t][x] for x in row["label"].split(" + "))
                if row["label"]
                else 1
            )
            if row["drtarget"]:
                targets[row["name"]] = row["drtarget"].split(";")
        return page, targets

    @staticmethod
    def _sum(page: Mapping[str, int], names: Iterable[str]) -> int:
        out = 0
        for name in names:
            out ^= page[name]
        return out

    def _decide(
        self, page: Mapping[str, int], decided: Mapping[str, str]
    ) -> None:
        opens = {k: v.split(";") for k, v in OPEN_TOO.items()}
        for row in rows_of(self.root / CHART.format(8)):
            if row["nulldif"] and row["name"] in page:
                opens[row["name"]] = row["nulldif"].split(";")
        for source, targets in opens.items():
            t, i = tri(source)
            if source in decided:
                (u, k) = tri(decided[source])
                self.zero[u].append(self.reps[u][k])
                # the class shown is the source; the others are in the kernel
                del self.reps[t][i], self.reps[u][k]
            else:
                length = min(tri(x)[0][2] for x in targets) - t[2]
                self.open[t] = min(length, self.open.get(t, length))

    def usable(self, m: "Map") -> bool:
        if m.source == self.either:
            return m.name[0] in "EH"
        return not (
            m.source in self.doubtful
            or (m.factor and m.factor[0] in self.doubtful)
        )

    def coordinates(self, t: Tri, v: int) -> int | None:
        """None: not a cycle on the charts. This happens where they know the
        rank of a differential and not the kernel; then no map is used."""
        if t not in self._coordinates:
            table = Echelon(self.zero.get(t, ()))
            for i, x in enumerate(self.reps.get(t, ())):
                assert table.add(x, 1 << i)
            self._coordinates[t] = table
        rest, c = self._coordinates[t].reduce(v)
        return None if rest else c

    def table(self, x: str) -> Table2:
        """The map x on E2, by tridegree and number in the basis."""
        out: Table2 = defaultdict(dict)
        for row in rows_of(self.root / "data" / f"{x}.csv"):
            t, i = tri(row["element"])
            out[t][i] = self._names(row["image"])
        return out

    def products(self) -> Products:
        """The compositions on E2 of tridegrees that are on the last page."""
        out: Products = defaultdict(dict)
        for row in rows_of(self.root / "data" / "compositions.csv"):
            y, i = tri(row["factor1"])
            z, k = tri(row["factor2"])
            if y[1] + z[1] <= LAST and y in self.reps and z in self.reps:
                out[y, z][i, k] = self._names(row["result"])[1]
        return out

    @staticmethod
    def _names(text: str) -> tuple[Tri, int]:
        v = 0
        t = (0, 0, 0)
        for name in text.replace(" + ", ";").split(";"):
            t, i = tri(name)
            v ^= 1 << i
        return t, v


class Own(Archive):
    """The same from our own programs. What `decided` names is zero or not by
    the orders of the groups, as for Baer's data; here by tridegrees, with the
    value that the program leaves."""

    either = None

    def __init__(self, folder: Path, decided: bool) -> None:
        self.pages = p = OwnPages(folder, TOP_STEM + 3)
        self.zero = p.boundaries
        self.open = {}
        self._coordinates = {}
        for x, (name, zero) in OWN_KERNELS.items():
            if x in p.kernels:
                p.choose_kernel(x, name, zero)
        self.doubtful = p.kernels | p.images
        loose, died = set(), set[Tri]()
        known = OWN_BY_HAND | (OWN_DECIDED if decided else {})
        for (t, i), targets in sorted(p.sources.items(), reverse=True):
            if u := known.get(t):
                # 0 if the target is hit in any case
                values = {reduce(v, p.boundaries[u]) for v in targets[u]}
                if values != {0}:
                    (v,) = values - {0}
                    p.kill(u, v)
                if t in died:  # the rank is 1, and the kernel not known
                    self.doubtful.add(t)
                    continue
                died.add(t)
                del p.last[t][i]
                continue
            length = min(u[2] for u in targets) - t[2]
            self.open[t] = min(length, self.open.get(t, length))
            if any(
                p.coordinates(u, v) == 0
                for u, vs in targets.items()
                for v in vs
            ):
                loose.add(t)
        if decided:
            for t, (u, r) in OWN_HITS.items():
                if u not in p.perhaps_hit:  # decided on larger tables
                    continue
                (v,) = {
                    v
                    for c in p.classes[t].values()
                    if c.end == r + 1
                    for v in c.values[r]
                    if v
                }
                p.kill(u, v)
                p.perhaps_hit -= {
                    (t[0], t[1] - 1, t[2] + q) for q in (r, r + 1)
                }
        self.reps = defaultdict(list, p.last)
        self.loose, self.perhaps_hit = loose, p.perhaps_hit

    def table(self, x: str) -> Table2:
        out: Table2 = defaultdict(dict)
        for (t, i), v in self.pages.maps[x].items():
            if v:
                out[t][i] = self.pages.apply(x, t, 1 << i)
        return out

    def products(self) -> Products:
        out: Products = defaultdict(dict)
        for ((y, i), (z, k)), v in self.pages.products.items():
            if y[1] + z[1] <= LAST and y in self.reps and z in self.reps:
                out[y, z][i, k] = v
        return out


class Map(NamedTuple):
    """A homomorphism, on one filtration. `factor`: the class y or z of the
    composition, and whether it has to be a suspension."""

    name: str
    source: Tri
    target: Tri
    matrix: Matrix
    factor: tuple[Tri, int, bool] | None = None

    @property
    def unstable_right(self) -> bool:
        return self.name[0] == "∘" and "stable" not in self.name


def cell(t: Tri) -> Cell:
    return t[0], t[1]


def infinite(c: Cell) -> bool:
    """(n, s) contains a Z"""
    return c[1] == 0 or (c[0] % 2 == 0 and c[1] == c[0] - 1)


class Maps:
    """All maps between the last pages of the cells (n, s), n ≤ s + 2; a
    sphere in the stable range is replaced by S^{s+2}."""

    def __init__(self, archive: Archive) -> None:
        self.a = archive
        self.maps: list[Map] = []
        self.undefined: set[tuple[str, Tri]] = set()
        self.unclear: set[Tri] = set()  # the same for a class y in y∘z
        self.e2 = {x: archive.table(x) for x in "EHP"}
        self._to_edge: dict[Tri, tuple[Matrix, Matrix]] = {}
        for x, table in self.e2.items():
            for t in list(archive.reps):
                if self._inside(t):
                    self._published(x, table, t)
        self._compositions()

    def _inside(self, t: Tri) -> bool:
        return 1 <= t[1] <= LAST and t[0] >= 2 and bool(self.a.reps.get(t))

    def _apply(
        self, table: Mapping[Tri, Mapping[int, tuple[Tri, int]]], t: Tri, v: int
    ) -> tuple[Tri, int]:
        target, out = (0, 0, 0), 0
        for i, (u, w) in table.get(t, {}).items():
            if v >> i & 1:
                target, out = u, out ^ w
        return target, out

    def _published(
        self,
        x: str,
        table: Mapping[Tri, Mapping[int, tuple[Tri, int]]],
        t: Tri,
    ) -> None:
        if x != "P" and t[0] > t[1] + 1:
            return
        target = (0, 0, 0)
        matrix = []
        for v in self.a.reps[t]:
            u, w = self._apply(table, t, v)
            c = self.a.coordinates(u, w) if w else 0
            if c is None:
                self.undefined.add((f"{x}({t[0]})", t))
                return
            target = u if w else target
            matrix.append(c)
        if any(matrix) and self._inside(target):
            self._add(f"{x}({t[0]})", t, target, matrix)

    def _edge(self, t: Tri) -> tuple[Matrix, Matrix]:
        """The iterated suspension from S^{s+2}, on the page, and its inverse."""
        if t not in self._to_edge:
            u = (t[1] + 2, t[1], t[2])
            there = []
            for v in self.a.reps[u]:
                w, x = u, v
                while w[0] < t[0]:
                    w, x = self._apply(self.e2["E"], w, x)
                c = self.a.coordinates(t, x)
                assert c is not None
                there.append(c)
            table = Echelon()
            for i, v in enumerate(there):
                assert table.add(v, 1 << i)
            back = [table.reduce(1 << i)[1] for i in range(len(there))]
            self._to_edge[t] = tuple(there), tuple(back)
        return self._to_edge[t]

    def _add(
        self,
        name: str,
        source: Tri,
        target: Tri,
        matrix: Sequence[int],
        factor: tuple[Tri, int, bool] | None = None,
    ) -> None:
        m = tuple(matrix)
        if target[0] > target[1] + 2:
            back = self._edge(target)[1]
            m = tuple(times(back, v) for v in m)
            target = (target[1] + 2, *target[1:])
        if source[0] > source[1] + 2:
            m = tuple(times(m, v) for v in self._edge(source)[0])
            source = (source[1] + 2, *source[1:])
        if any(m):
            self.maps.append(Map(name, source, target, m, factor))

    def _compositions(self) -> None:
        reps = self.a.reps
        self.h0: dict[Tri, Matrix] = {}
        # y with a product y∘h0 that the tables do not give: not zero, unknown
        self.unknown_h0: set[Tri] = {
            y
            for y in reps
            if (y[0] + y[1], 0, 1) not in reps and self._raises(y)
        }
        for (y, z), table in self.a.products().items():
            t = (y[0], y[1] + z[1], y[2] + z[2])
            if t not in reps:
                continue
            found = [
                [self._product(t, table, v, w) for w in reps[z]]
                for v in reps[y]
            ]
            rows = [[c for c in row if c is not None] for row in found]
            if sum(map(len, rows)) < len(reps[y]) * len(reps[z]):
                self.undefined |= {
                    (self._left(y, i), z) for i in range(len(rows))
                }
                self.unclear.add(y)
                if z[1] == 0 and z[2] == 1:
                    self.unknown_h0.add(y)
                continue
            if z[1] == 0:
                if z[2] == 1 and rows:
                    self.h0[y] = tuple(row[0] for row in rows)
            elif self._inside(y) and self._inside(z) and t[0] <= t[1] + 2:
                self._composition(y, z, t, rows)

    def _raises(self, y: Tri) -> bool:
        """There is a class that h0 y could be."""
        return bool(self.a.reps.get((y[0], y[1], y[2] + 1)))

    def h0_of(self, t: Tri, dimension: int) -> Matrix | None:
        """The row of a page: h0 on t, zero if no product is listed."""
        if t in self.unknown_h0:
            return None
        return self.h0.get(t, (0,) * dimension)

    def _product(
        self, t: Tri, table: Mapping[tuple[int, int], int], v: int, w: int
    ) -> int | None:
        out = 0
        for (i, k), x in table.items():
            if v >> i & 1 and w >> k & 1:
                out ^= x
        return self.a.coordinates(t, out) if out else 0

    def _left(self, y: Tri, i: int) -> str:
        index = f"_{i}" if len(self.a.reps[y]) > 1 else ""
        return f"{y[0]}_{y[1]}_{y[2]}{index}∘"

    def _composition(
        self, y: Tri, z: Tri, t: Tri, rows: Sequence[Sequence[int]]
    ) -> None:
        for i, row in enumerate(rows):
            self._add(self._left(y, i), z, t, row, (y, 1 << i, False))
        columns = len(self.a.reps[z])
        if z[0] >= z[1] + 3:
            suspended = [1 << k for k in range(columns)]
        else:
            before = (z[0] - 1, z[1], z[2])
            suspended = []
            for v in self.a.reps.get(before, ()):
                _, w = self._apply(self.e2["E"], before, v)
                if c := self.a.coordinates(z, w):
                    suspended.append(c)
        for w in sorted(set(suspended)):
            if z[0] >= z[1] + 3:
                v = times(self._edge(z)[1], w)
                name = f"∘{z[1]}_{z[2]}[{v}] stable"
            else:
                name = f"∘{z[0]}_{z[1]}_{z[2]}[{w}]"
            self._add(
                name,
                y,
                t,
                [times(tuple(row), w) for row in rows],
                (z, w, True),
            )


# ------------------------------------------------ orders, longer differentials


class Range:
    """A number between two bounds, for the orders of groups (log2)."""

    changed = False

    def __init__(self, low: int, high: int) -> None:
        self.low, self.high = low, high

    def within(self, low: int, high: int) -> None:
        low, high = max(low, self.low), min(high, self.high)
        if low > high:
            raise Contradiction(low, high)
        if (low, high) != (self.low, self.high):
            self.low, self.high = low, high
            Range.changed = True


def stable(c: Cell) -> Cell:
    return min(c[0], c[1] + 2), c[1]


def orders(
    sizes: Mapping[Cell, tuple[int, int]],
    ranks: Mapping[tuple[str, Cell], int],
) -> dict[Cell, Range]:
    """The orders of the groups, from the bounds `sizes`: the EHP sequence
        (2n+1, s-n+1) -P→ (n, s) -E→ (n+1, s) -H→ (2n+1, s-n) -P→ (n, s-1)
    says |n+1, s| = |n, s| / |im P| · |2n+1, s-n| / |im P'|, and the same for
    the splittings. `ranks`: the ranks of E out of a cell and of P into it."""
    e = {
        (n, s): Range(*sizes.get((n, s), (0, 0)))
        for s in range(1, TOP_STEM + 1)
        for n in range(2, s + 3)
    }
    kernel = {  # of E on (n, s), that is the image of P
        c: Range(
            ranks.get(("P", c), 0) if c[0] < c[1] + 2 else 0,
            x.high - ranks.get(("E", c), 0) if c[0] < c[1] + 2 else 0,
        )
        for c, x in e.items()
    }
    while True:
        Range.changed = False
        for s in range(2, TOP_STEM + 1):
            for n in range(2, s + 2):
                _exact(e, kernel, n, s)
            if s > 2:
                _equal(e[2, s], e[3, s - 1])
            for n, k in ((4, 3), (8, 7)):
                if s > 8 and not infinite((2 * n - 1, s - k)):
                    _sum(e[n, s], e[n - 1, s], e[stable((2 * n - 1, s - k))])
        if not Range.changed:
            return e


def _equal(a: Range, b: Range) -> None:
    a.within(b.low, b.high)
    b.within(a.low, a.high)


def _sum(a: Range, b: Range, c: Range) -> None:
    """a = b + c"""
    a.within(b.low + c.low, b.high + c.high)
    b.within(a.low - c.high, a.high - c.low)
    c.within(a.low - b.high, a.high - b.low)


def _exact(
    e: Mapping[Cell, Range], kernel: Mapping[Cell, Range], n: int, s: int
) -> None:
    a, b, before = (n, s), (n + 1, s), (n, s - 1)
    third = stable((2 * n + 1, s - n))
    if s == n or any(infinite(c) for c in (a, b, before)):
        return
    if s > n and infinite(third):
        return
    h = e[third] if s > n else Range(0, 0)
    p, q = kernel[a], kernel[before] if before in kernel else Range(0, 0)
    q.within(0, h.high)
    p.within(0, e[a].high)
    # e[b] + p + q = e[a] + h
    plus, minus = (e[b], p, q), (e[a], h)
    for side, other in ((plus, minus), (minus, plus)):
        for x in side:
            rest = [y for y in side if y is not x]
            x.within(
                sum(y.low for y in other) - sum(y.high for y in rest),
                sum(y.high for y in other) - sum(y.low for y in rest),
            )


def image_of_j_survives(n: int, s: int) -> bool:
    """Is P(z) ≠ 0 in π_{2n+s-1}(S^n), for n even and z of order 2 in the image
    of J in the stem s ≡ 3 mod 4?

    If not, z is a Hopf invariant, and by Mahowald's maps Ω^n S^n → QP^{n-1}
    (Ann. of Math. 116 (1982), p. 65) z on the top cell comes from the K(1)-
    local homotopy of P^n. That gives a generator c of C = KO_{n+s}(P^n), which
    is cyclic of order 2^(q+1), with (ψ^3 - 1)c = (9^j - 1)c = 0, j =
    (n+s+1)/4. So q + 1 ≤ 3 + v(j). For n ≡ 2 mod 4 one takes KU: C has order
    2^(n/2), and ψ^3 - 1 is 2 mod 4 if s ≡ 7 mod 8."""
    if n % 4 == 2:
        return n >= 6 and s % 8 == 7
    j = (n + s + 1) // 4
    cells = (0, 1, 2, 4) if j % 2 else (0, 4, 5, 6)
    q = sum(i % 8 in cells for i in range(1, n + 1)) - 1
    return q >= 3 + (j & -j).bit_length() - 1


class Late:
    """Which classes are permanent cycles that are not hit."""

    def __init__(
        self, archive: Archive, maps: Maps, given: Mapping[Cell, Partition]
    ) -> None:
        self.dims = {
            t: len(v)
            for t, v in archive.reps.items()
            if v and 2 <= t[0] <= t[1] + 2 and 1 <= t[1] <= LAST + 1
        }
        self.open, self.loose = archive.open, archive.loose
        self.perhaps_hit = archive.perhaps_hit
        self.doubtful = archive.doubtful - {archive.either}
        self._stable_unknown = archive.doubtful
        self.maps = [m for m in maps.maps if archive.usable(m)]
        self.maps += [
            Map("h0", t, (t[0], t[1], t[2] + 1), m)
            for t, m in maps.h0.items()
            if any(m) and t in self.dims and t not in archive.doubtful
        ]
        self.undefined, self.unclear = maps.undefined, maps.unclear
        self._works = [False] * len(self.maps)
        self.out: dict[Tri, set[int]] = defaultdict(set)
        self.into: dict[Tri, set[int]] = defaultdict(set)
        for i, m in enumerate(self.maps):
            self.out[m.source].add(i)
            self.into[m.target].add(i)
        self.cells: dict[Cell, list[int]] = defaultdict(list)
        for t in self.dims:
            self.cells[cell(t)].append(t[2])
        self.given = {c: sum(g) for c, g in given.items()}
        self.cycles = dict.fromkeys(self.dims, 1)
        self.hit = {t: self._full(t) for t in self.dims}
        for t in self.dims:
            c = cell(t)
            size = sum(self.dims[*c, f] for f in self.cells[c])
            if t[0] == t[1] + 2 or self.given.get(c) == size:
                self.sure(t)
        for source, target in PERMANENT.items():
            t = tri(source)[0]
            self.cycles[t] = self._full(t)
            self.hit[tri(target)[0]] = 1
        for target in NOT_HIT:
            self.hit[tri(target)[0]] = 1
        self.orders: dict[Cell, Range] = {}
        self.no: set[tuple[Tri, Tri]] = set()
        while True:
            self._propagate()
            if not (
                self._by_naturality()
                or self._by_images_of_j()
                or self._by_orders()
            ):
                break

    def _full(self, t: Tri) -> int:
        return (1 << (1 << self.dims[t])) - 1

    def sure(self, t: Tri) -> None:
        self.cycles[t], self.hit[t] = self._full(t), 1

    def active(self, m: Map) -> bool:
        """is the factor an element, and z the suspension of one?"""
        if m.factor is None:
            return True
        (n, s, f), v, suspended = m.factor
        if n >= s + 2 + suspended:
            return True
        if not suspended:
            return bool(self.cycles[n, s, f] >> v & 1)
        return any(
            image(e.matrix, self.cycles[e.source]) >> v & 1
            for e in (self.maps[i] for i in self.into.get((n, s, f), ()))
            if e.name[:2] == "E("
        )

    def possible(self) -> Iterator[tuple[Tri, Tri]]:
        """the differentials that are not excluded"""
        for t in self.dims:
            if self.cycles[t] != self._full(t):
                for f in self.cells.get((t[0], t[1] - 1), ()):
                    u = (t[0], t[1] - 1, f)
                    if (
                        f - t[2] >= self.open.get(t, 9)
                        and self.hit[u] != 1
                        and (t, u) not in self.no
                    ):
                        yield t, u

    def _by_naturality(self) -> bool:
        """dx = y is excluded by F, one of E, H, P, h0, w∘- and
        -∘z with z stable, if F(x) is permanent (or 0 on the last page) and
        F(y) ≠ 0: for then F(y) would have to be hit by a shorter differential, and there is no source for one."""
        by_source: dict[Tri, dict[str, Map]] = defaultdict(dict)
        for i, m in enumerate(self.maps):
            if self._works[i] and not m.unstable_right:
                by_source[m.source][m.name] = m
        found = set()
        for a, b in self.possible():
            left = self.hit[b]
            for x, m in by_source[b].items():
                (n, s, f), shift = m.target, m.target[2] - b[2]
                if x in by_source[a]:
                    k = by_source[a][x]
                    space = image(k.matrix, self._full(a))
                    if space & ~self.cycles[k.target]:
                        continue
                elif (
                    max(a[1], s + 1) > LAST  # F(a), in stem s + 1, is not built
                    or a[0] > a[1]
                    or (x, a) in self.undefined
                    or (x[0] == "∘" and a in self.unclear)
                ):
                    continue
                shorter = any(
                    a[2] + shift < g <= f - self.open.get((n, s + 1, g), 9)
                    and self.cycles[n, s + 1, g] != self._full((n, s + 1, g))
                    for g in self.cells.get((n, s + 1), ())
                )
                if not shorter:
                    left &= preimage(m.matrix, 1)
            if left == 1:
                found.add((a, b))
        self.no |= found
        return bool(found)

    def _propagate(self) -> None:
        todo = set(range(len(self.maps)))
        while todo:
            while todo:
                m = self.maps[i := todo.pop()]
                if not self._works[i]:
                    self._works[i] = self.active(m)
                if self._works[i]:
                    a, b = m.source, m.target
                    todo |= self._set(
                        b, join(self.cycles[b], image(m.matrix, self.cycles[a]))
                    )
                    kept = self.hit[a] & preimage(m.matrix, self.hit[b])
                    todo |= self._set(a, self.cycles[a], kept)
            left = list(self.possible())
            sources = {a for a, _ in left} | self.loose
            targets = {b for _, b in left} | self.perhaps_hit
            for t in self.dims:
                todo |= self._set(
                    t,
                    self.cycles[t] if t in sources else self._full(t),
                    self.hit[t] if t in targets or t[1] > LAST else 1,
                )
            todo |= {
                i
                for i, m in enumerate(self.maps)
                if not self._works[i] and self.active(m)
            }

    def _set(self, t: Tri, cycles: int, hit: int | None = None) -> set[int]:
        """New bounds; the maps for which this matters."""
        hit = self.hit[t] if hit is None else hit
        out: set[int] = set()
        if cycles != self.cycles[t]:
            self.cycles[t] = cycles
            out |= self.out[t]
        if hit != self.hit[t]:
            self.hit[t] = hit
            out |= self.into[t]
        return out

    def _by_images_of_j(self) -> bool:
        """If z, of order 2 in the image of J, has P(z) ≠ 0, then P(z) is
        detected by a class of filtration ≥ |z| + 2 that is stably 0, for
        EP(z) = 0. If there is only one, it is not hit."""
        found = False
        for n in range(4, TOP_STEM + 2, 2):
            for s in range(3, TOP_STEM + 2 - n + 1, 4):
                if not image_of_j_survives(n, s):
                    continue
                top = max(self.cells[s + 2, s])
                z = (*stable((2 * n + 1, s)), top)
                if self.cycles.get(z) != 3 or self._stably_zero(z) != 1:
                    continue
                left = {
                    t: zero
                    for f in self.cells.get((n, n + s - 1), ())
                    if f >= top + 2
                    and (zero := self._stably_zero(t := (n, n + s - 1, f))) != 1
                }
                assert left, (n, s)
                if len(left) == 1:
                    ((t, zero),) = left.items()
                    if dim(zero) == 1 and self.hit[t] != 1:
                        # what is hit is stably 0
                        self.hit[t] = 1
                        found = True
        return found

    def _stably_zero(self, t: Tri) -> int:
        """The classes whose stable image on the last page is 0 or unknown."""
        if t[0] == t[1] + 2:
            return 1
        name = f"E({t[0]})"
        if (name, t) in self.undefined or t in DOUBTFUL:
            return self._full(t)
        for i in self.out[t]:
            m = self.maps[i]
            if m.name == name:
                return preimage(m.matrix, self._stably_zero(m.target))
        return self._full(t)

    def _by_orders(self) -> bool:
        """The cells whose group has the order of the page."""
        sizes, ranks = {}, defaultdict[tuple[str, Cell], int](int)
        for c, fs in self.cells.items():
            size = sum(self.dims[*c, f] for f in fs)
            lost = sum(
                self.dims[*c, f]
                - dim(self.cycles[*c, f])
                + dim(self.hit[*c, f])
                for f in fs
            )
            sizes[c] = (
                (self.given[c],) * 2
                if c in self.given
                else (max(size - lost, 0), size)
            )
        for m in self.maps:
            if m.name[0] in "EP":
                a, b = m.source, m.target
                r = dim(
                    join(image(m.matrix, self.cycles[a]), self.hit[b])
                ) - dim(self.hit[b])
                ranks[m.name[0], cell(a if m.name[0] == "E" else b)] += r
        self.orders = orders(sizes, ranks)
        found = False
        for c, x in self.orders.items():
            page = [(*c, f) for f in self.cells.get(c, ())]
            if x.low == sum(self.dims[t] for t in page) and any(
                (self.cycles[t], self.hit[t]) != (self._full(t), 1)
                for t in page
            ):
                found = True
                for t in page:
                    self.sure(t)
        return found

    def unsure(self) -> set[Cell]:
        out = {cell(t) for pair in self.possible() for t in pair}
        out |= {
            cell(t)
            for t in self.loose
            if t in self.dims and self.cycles[t] != self._full(t)
        }
        out |= {
            cell(t)
            for t in self.perhaps_hit
            if t in self.dims and self.hit[t] != 1
        }
        return out | {cell(t) for t in self.doubtful}


# ------------------------------------------------------------ the propagation


class Step(NamedTuple):
    """How information enters a cell from another one."""

    round: int
    way: str  # ">": a lower bound goes along the map; "<": an upper one back
    path: tuple[int, ...]  # maps, one after the other
    key: Key  # the space at the start: for "<" that of the last target


class Move(NamedTuple):
    """What a step says about the cell at its end."""

    step: Step
    cell: Cell
    key: Key
    space: int
    why: tuple[int, ...]


def moves(
    states: Mapping[Cell, State],
    path: tuple[int, ...],
    a: Tri,
    b: Tri,
    matrix: Matrix,
    number: int,
    keys: Iterable[Key],
) -> Iterator[Move]:
    """What a map from a to b says that is new, for these spaces at a."""
    source, target = states[cell(a)], states[cell(b)]
    for here in keys:
        there = moved(here, b[2] - a[2], target)
        space = image(matrix, source.lower(here))
        if space & ~target.lower(there):
            yield Move(
                Step(number, ">", path, here),
                cell(b),
                there,
                space,
                source.why(("low", here)),
            )
        space = preimage(matrix, target.upper(there))
        if source.upper(here) & ~space:
            yield Move(
                Step(number, "<", path, here),
                cell(a),
                here,
                space,
                target.why(("high", there)),
            )


def known_ranks(
    c: Cell, rows: Rows, given: Mapping[Cell, Partition]
) -> dict[int, int]:
    """log2 |2^j G|: from the atlas, or because 4 = 0 on S^3 and S^2."""
    g = given.get(c)
    if g is not None and sum(g) == sum(d for d, _ in rows.values()):
        return ranks_of(g)
    return dict.fromkeys(range(2, MANY), 0) if c[0] in (2, 3) else {}


def double(state: State, start: int, end: int) -> None:
    """The class of filtration `start` has a representative x such that 2x is
    detected by the class of filtration `end`; one class in each."""
    assert state.rows[start][0] == state.rows[end][0] == 1
    state.put(("D", 1, end, start), state.full(end))


class Propagation:
    def __init__(
        self,
        pages: Mapping[Cell, Rows],
        given: Mapping[Cell, Partition],
        maps: Sequence[Map],
        doubles: Mapping[Cell, tuple[int, int]],
    ) -> None:
        self.given, self.maps = given, maps
        self.log: list[Change] = []
        self.steps: dict[int, Step] = {}  # number of the change -> step
        self.split: dict[int, tuple[int, Cell]] = {}
        self.ruled: dict[int, tuple[int, Cell]] = {}
        self.states = {
            c: State(rows, known_ranks(c, rows, given), self.log, c)
            for c, rows in pages.items()
        }
        self.doubles = doubles
        for c, (start, end) in doubles.items():
            double(self.states[c], start, end)
        self.paths = list(self._paths())
        self._run()

    def _paths(self) -> Iterator[tuple[tuple[int, ...], Tri, Tri, Matrix]]:
        """The maps between the cells, with composites through the others."""
        out: dict[Tri, list[int]] = defaultdict(list)
        for i, m in enumerate(self.maps):
            out[m.source].append(i)
        seen = set()
        for i, m in enumerate(self.maps):
            if cell(m.source) not in self.states:
                continue
            todo: list[tuple[tuple[int, ...], Tri, Matrix]] = [
                ((i,), m.target, m.matrix)
            ]
            while todo:
                path, t, matrix = todo.pop()
                if cell(t) in self.states:
                    if (m.source, t, matrix) not in seen:
                        seen.add((m.source, t, matrix))
                        yield path, m.source, t, matrix
                    continue
                for k in out[t]:
                    new = self.maps[k]
                    # suspensions, and at most one other map at an end
                    names = [self.maps[x].name[:2] for x in path]
                    others = sum(x != "E(" for x in names)
                    if new.name[:2] != "E(" and others:
                        continue
                    both = tuple(times(new.matrix, v) for v in matrix)
                    if any(both):
                        todo.append(((*path, k), new.target, both))

    def _run(self) -> None:
        at: dict[Cell, list[int]] = defaultdict(list)
        for i, (_, a, b, _) in enumerate(self.paths):
            at[cell(a)].append(i)
            if cell(b) != cell(a):
                at[cell(b)].append(i)
        dirty = set(self.states)
        number = 0
        while dirty:
            number += 1
            for c in dirty:
                self.states[c].close()
            dirty |= set(self._splittings(number))
            dirty |= set(self._orders_in_j(number))
            todo = sorted({i for c in dirty for i in at[c]})
            found = [
                x
                for path, a, b, matrix in (self.paths[i] for i in todo)
                for x in moves(
                    self.states, path, a, b, matrix, number, self._keys(a)
                )
            ]
            dirty = set()
            for step, c, key, space, why in found:
                state = self.states[c]
                act = state.put if step.way == ">" else state.cut
                if act(key, space, why):
                    self.steps[len(self.log)] = step
                    dirty.add(c)

    def _keys(self, t: Tri) -> Iterator[Key]:
        state = self.states[cell(t)]
        for j in range(1, state.top + 1):
            for g in state.ends:
                if g != t[2]:
                    yield "K" if g > t[2] else "D", j, t[2], g

    def _splittings(self, number: int) -> Iterator[Cell]:
        for c, state in self.states.items():
            if c[0] not in (2, 4, 8) or state.group() is not None:
                continue
            parts = summands(c)
            if any(infinite(p) for p in parts):
                continue
            groups = [
                self.states[p].group() if p in self.states else None
                for p in parts
            ]
            if None in groups:
                continue
            g = tuple(x for p in groups if p is not None for x in p)
            if sum(g) == state.total:
                why = [i for p in parts for i in self.states[p].reasons()]
                state.learn(ranks_of(g), why)
                self.split[len(self.log)] = number, c
                state.close()
                yield c

    def _orders_in_j(self, number: int) -> Iterator[Cell]:
        for c, e in ORDER_IN_J.items():
            if c in self.states and self.group(c) is None:
                state = self.states[c]
                left = with_order_in_j(state, e)
                if len(left) == 1:
                    state.learn(ranks_of(left[0]), state.reasons())
                    self.ruled[len(self.log)] = number, c
                    state.close()
                    yield c

    def group(self, c: Cell) -> Partition | None:
        return self.states[c].group() if c in self.states else None

    def needed(self, cells: Iterable[Cell]) -> set[int]:
        """The changes that the groups of these cells depend on."""
        return self.needed_by(
            i for c in cells for i in self.states[c].reasons()
        )

    def needed_by(self, changes: Iterable[int]) -> set[int]:
        out: set[int] = set()
        todo = list(changes)
        while todo:
            i = todo.pop()
            if i not in out:
                out.add(i)
                todo += self.log[i - 1].why
        return out

    def suspensions(self, c: Cell) -> list[int]:
        return [
            i
            for i, m in enumerate(self.maps)
            if m.name[:2] == "E(" and cell(m.source) == c
        ]


def summands(c: Cell) -> list[Cell]:
    n, s = c
    if n == 2:
        return [(3, s - 1)]
    return [(n - 1, s), stable((2 * n - 1, s - n + 1))]


# ------------------------------------------------------ one group by its kernel


# (29, 45): the page leaves two groups, by whether the class of filtration 11
# is twice an element of F^6. E is onto (30, 45) = Q (its ranks on the page add
# up to the order), and its kernel is a quotient of (19, 17) = (Z/2)^4, killed
# by 2. Then 2^j Q / 2^(j+1) Q maps onto 2^(j+1) G / 2^(j+2) G by doubling.
KERNEL_CASE = ((29, 45), (30, 45), (19, 17), ("D", 1, 11, 6))


def cases(state: State, key: Key) -> set[Partition | None]:
    """The groups if the space `key` is as large, and as small, as it can be;
    `low` and `high` have to be all there is between."""
    if dim(state.high[key]) != dim(state.low[key]) + 1:
        return {None}
    out = set()
    for big in (True, False):
        case = State(state.rows, state.ranks)
        for k in state.low:
            case.put(k, state.low[k])
            case.cut(k, state.high[k])
        if big:
            case.put(key, state.high[key])
        else:
            case.cut(key, state.low[key])
        case.close()
        out.add(case.group())
    return out


def doubles_onto(quotient: Partition, group: Partition) -> bool:
    """2^j Q / 2^(j+1) Q has at least the rank of 2^(j+1) G / 2^(j+2) G."""
    return all(
        sum(x > j for x in quotient) >= sum(x > j + 1 for x in group)
        for j in range(MANY)
    )


def by_kernel(
    states: Mapping[Cell, State],
    maps: Iterable[Map],
    given: Mapping[Cell, Partition],
) -> Partition | None:
    c, onto, kernel, key = KERNEL_CASE
    quotient = states[onto].group()
    if quotient is None or max(given[kernel]) > 1:
        return None
    ranks = sum(
        dim(image(m.matrix, states[c].full(m.source[2])))
        for m in maps
        if m.name[:2] == "E(" and cell(m.source) == c
    )
    if ranks != sum(quotient):
        return None
    left = cases(states[c], key)
    if None in left:
        return None
    fit = [g for g in left if g is not None and doubles_onto(quotient, g)]
    return fit[0] if len(fit) == 1 else None


# ------------------------------------------------- the atlas, and the fixture


# read off Baer's pages: not used as given
DERIVED = {
    "unstable_last_page_groups_stems_36_45",
    "baer_order_two_stems_36_48",
    "unstable_groups_stems_33_50",
    "unstable_groups_stems_36_to_45_all_inputs",
    "unstable_compared_groups_stems_34_49",
    "integral_unstable_stems_33_42",
    "integral_unstable_stems_43_50",
}


def exponents(plain: str) -> Partition | None:
    """The 2-primary part of a finite group written out; else None."""
    out: list[int] = []
    for term in plain.split(" + ") if plain != "0" else []:
        m = re.fullmatch(r"\(?Z/(\d+)\)?(?:\^(\d+))?", term)
        if not m:
            return None
        order = int(m[1])
        out += [(order & -order).bit_length() - 1] * int(m[2] or 1)
    return tuple(sorted((x for x in out if x), reverse=True))


def two_primary(table: Table) -> Iterator[tuple[Cell, Partition]]:
    """The 2-primary groups in a table, 2 ≤ n ≤ s + 2, 1 ≤ s ≤ 50."""
    stably = table["atlas"] == "classical_stable"
    if (
        not (stably or table["atlas"] == "classical_unstable")
        or table["base"]["id"] not in ("integral", "two_primary")
        or (table.get("localization") or {"at": 2})["at"] != 2
    ):
        return
    for row in table["cells"]:
        s = row["source"]["k" if stably else "i"]
        n = s + 2 if stably else row["target"]["n"]
        s = s if stably else s - n
        g = exponents(row["value"]["plain"])
        if g is not None and 2 <= n <= s + 2 and 1 <= s <= TOP_STEM:
            yield (n, s), g


def atlas_groups(
    tables: Iterable[Table], derived: bool
) -> dict[Cell, Partition]:
    """From the tables in DERIVED, or from the others: these are given."""
    out: dict[Cell, Partition] = {}
    for table in tables:
        if (table["id"] in DERIVED) == derived:
            for c, g in two_primary(table):
                assert out.setdefault(c, g) == g, (table["id"], c)
    return out


STABLE_CHART = "ext/iwx-classical-einfty-2.json"


def hidden_doubles(chart: Mapping[str, Any]) -> dict[Cell, tuple[int, int]]:
    """The stable extensions by 2 that h0 does not show, 33 ≤ s ≤ 50, from
    data/ext/iwx-classical-einfty-2.json (Isaksen, Wang, Xu)."""
    rows = [dict(zip(chart["columns"], x, strict=True)) for x in chart["rows"]]
    place = {(x["stem"], x["name"]): x["f"] for x in rows}
    return {
        (x["stem"] + 2, x["stem"]): (x["f"], place[x["stem"], x["h0"]])
        for x in rows
        if x["h0info"] == "h" and 33 <= x["stem"] <= TOP_STEM
    }


def read_pages(root: Path, decided: bool = True) -> Archive:
    """Baer's archive, or the folder with the tables of our own programs."""
    if (root / CHART.format(8)).exists():
        return Archive(root, DECIDED if decided else {})
    return Own(root, decided)


def run(
    root: Path,
    given: Mapping[Cell, Partition],
    doubles: Mapping[Cell, tuple[int, int]],
) -> tuple[Propagation, Late]:
    archive = read_pages(root)
    maps = Maps(archive)
    late = Late(archive, maps, given)
    out = late.unsure()
    pages: dict[Cell, dict[int, tuple[int, Matrix | None]]] = defaultdict(dict)
    for t, v in archive.reps.items():
        c = cell(t)
        if (
            v
            and 2 <= t[0] <= t[1] + 2
            and 1 <= t[1] <= TOP_STEM
            and not infinite(c)
            and c not in out
        ):
            pages[c][t[2]] = len(v), maps.h0_of(t, len(v))
    used = [
        m
        for m in maps.maps
        if archive.usable(m) and max(m.source[1], m.target[1]) <= TOP_STEM
    ]
    return Propagation(pages, given, used, doubles), late


def check_decided(root: Path, given: Mapping[Cell, Partition]) -> None:
    """Without the differentials decided by hand the page of each of their
    targets is too large for the exact sequences, by what they take away."""
    archive = read_pages(root, decided=False)
    late = Late(archive, Maps(archive), given)
    after = read_pages(root)

    def size(a: Archive, c: Cell) -> int:
        return sum(len(v) for t, v in a.reps.items() if cell(t) == c)

    own = isinstance(archive, Own)
    targets = (
        {*OWN_DECIDED.values(), *OWN_DECIDED, *OWN_HITS}
        if own
        else {tri(name)[0] for name in DECIDED.values()}
    )
    for c in {cell(t) for t in targets}:
        assert size(archive, c) >= late.orders[c].high == size(after, c), c


def fixture(
    p: Propagation, late: Late, groups: Mapping[Cell, Partition]
) -> Fixture:
    """What the test needs for these groups."""
    c, onto, kernel, _ = KERNEL_CASE
    keep = [x for x in groups if x != c] + [onto]
    needed = p.needed(keep)
    if c in groups:
        needed |= {i for i, x in enumerate(p.log, 1) if x.cell == c and x.key}
        needed |= p.needed_by(needed)
    steps = sorted({p.steps[i] for i in needed if i in p.steps})
    splittings = sorted({p.split[i] for i in needed if i in p.split})
    ruled = sorted({p.ruled[i] for i in needed if i in p.ruled})
    used = sorted({i for step in steps for i in step.path})
    if c in groups:
        used = sorted({*used, *p.suspensions(c)})
    place = {i: k for k, i in enumerate(used)}
    maps = [p.maps[i] for i in used]
    cells = {*groups, onto, *(x for _, x in splittings + ruled)}
    cells |= {q for _, x in splittings for q in summands(x)}
    for step in steps:
        cells.add(cell(p.maps[step.path[0]].source))
        cells.add(cell(p.maps[step.path[-1]].target))
    cells = {x for x in cells if x in p.states}
    return {
        "maps": [[m.name, m.source, m.target, m.matrix] for m in maps],
        "cells": {
            f"{n},{s}": [
                [f, d, h if h is None or any(h) else 0]
                for f, (d, h) in sorted(p.states[n, s].rows.items())
            ]
            for n, s in sorted(cells)
        },
        "given": {
            f"{n},{s}": p.given[n, s]
            for n, s in sorted({*cells, kernel})
            if (n, s) in p.given
        },
        "doubles": {
            f"{n},{s}": x for (n, s), x in p.doubles.items() if (n, s) in cells
        },
        "steps": [
            [r, way, [place[i] for i in path], *key]
            for r, way, path, key in steps
        ],
        "splittings": [[r, *x] for r, x in splittings],
        "orders_in_j": [[r, *x] for r, x in ruled],
        # log2 |π_{n+s}(S^n)|, s = 1, 2, …, for the count of ranks on S^5
        "orders": {
            str(n): [
                _exactly(late.orders[stable((n, s))]) for s in range(1, 49)
            ]
            for n in (3, 5)
        },
        "groups": {f"{n},{s}": g for (n, s), g in sorted(groups.items())},
    }


def _exactly(x: Range) -> int:
    assert x.low == x.high
    return x.low


def main() -> None:
    sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
    from atlas.loader import load_plain

    root = Path(sys.argv[1])
    data = Path(__file__).resolve().parents[2] / "data"
    tables = load_plain(data / "atlas.yaml")["tables"]
    given = atlas_groups(tables, derived=False)
    known = atlas_groups(tables, derived=True)
    doubles = hidden_doubles(json.loads((data / STABLE_CHART).read_text()))
    p, late = run(root, given, doubles)
    groups = {
        c: g
        for c in p.states
        if c[1] > 32 and c not in given and (g := p.group(c)) is not None
    }
    check_decided(root, given)
    if g := by_kernel(p.states, p.maps, given):
        groups[KERNEL_CASE[0]] = g
    for (n, s), g in sorted(groups.items(), key=lambda x: x[0][::-1]):
        print(n, s, list(g), "" if (n, s) in known else "not in the atlas")
    if len(sys.argv) > 2:
        kept = {c: g for c, g in groups.items() if c in known}
        text = "\n".join(lines(fixture(p, late, kept)))
        Path(sys.argv[2]).write_text(text + "\n")


def lines(data: Fixture) -> Iterator[str]:
    """JSON with a line for each entry."""
    yield "{"
    for i, (name, part) in enumerate(data.items()):
        listed = isinstance(part, list)
        entries = (
            [
                json.dumps(x, ensure_ascii=False, separators=(",", ":"))
                for x in part
            ]
            if isinstance(part, list)
            else [
                f"{json.dumps(k)}: {json.dumps(v, separators=(',', ':'))}"
                for k, v in part.items()
            ]
        )
        yield f' "{name}": ' + ("[" if listed else "{")
        yield ",\n".join(entries)
        yield ("]" if listed else "}") + ("," if i + 1 < len(data) else "")
    yield "}"


if __name__ == "__main__":
    main()
