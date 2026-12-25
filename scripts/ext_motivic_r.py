"""Ext over the R-motivic Steenrod algebra at the prime 2 as a module over F2[rho], by a minimal resolution.

The coefficients are M = F2[tau, rho] with tau in degree (0, 1) and rho in (1, 1) (topological degree, weight). The algebra A is free over M
(coefficients on the left) on the admissible Sq^I. In a fixed bidegree the powers of tau and rho at each Sq^I are forced, so an element is a set of
admissible sequences and its bidegree. Used:

- the Cartan formula, in the form Sq^2i tau = tau Sq^2i + tau rho Sq^(2i-1), Sq^(2i+1) tau = tau Sq^(2i+1) + rho Sq^2i + rho^2 Sq^(2i-1);
- the motivic Adem relations (`adem`); `tests/test_ext_motivic_r.py` checks them on the cohomology of a product of three copies of B(mu_2).

Fix the difference e = degree - weight. Then rho acts on the free modules of the resolution as an inclusion, and one pass over the degrees gives the
cycles as a free F2[rho]-module. The cohomology of Hom_A(P, M) is a persistence problem over F2[rho] for each coweight (stem - weight), because rho
does not change the coweight; the coboundary lowers it by 1. A bar of length r >= 1 from x to y is a differential d_r(x) = rho^r y of the rho-Bockstein spectral sequence, and a summand
F2[rho]/rho^r of Ext generated in the degree of y.

A bar is found when stem + filtration of y is at most the bound TOP; none below the bound is missing.

    uv run python scripts/ext_motivic_r.py --write    # data/ext/motivic-r-2.json
    uv run python scripts/ext_motivic_r.py --check    # the stored file is what the program writes
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT / "data" / "ext" / "motivic-r-2.json"
TOP = 45
COWEIGHT = 13

Seq = tuple[int, ...]
Terms = frozenset[Seq]


def odd(n: int, k: int) -> bool:
    """Whether the binomial coefficient is odd."""
    return 0 <= k <= n and n & k == k


def degree(s: Seq) -> int:
    return sum(s)


def weight(s: Seq) -> int:
    return sum(k // 2 for k in s)


def adem(a: int, b: int) -> list[tuple[int, int]]:
    """Sq^a Sq^b for a < 2b as the sum of Sq^i Sq^j; the coefficients in tau and rho are forced by the bidegree."""
    out = []
    for j in range(a // 2 + 1):
        c = odd(b - 1 - j, a - 2 * j)
        if a % 2 == 0:
            if c:
                out.append((a + b - j, j))
                if b % 2 and j % 2:
                    out.append((a + b - j - 1, j))
        elif c and (j - b) % 2 == 0:
            out.append((a + b - j, j))
        elif b % 2 == 0 and j % 2 and odd(b - 1 - j, a - 1 - 2 * j):
            out.append((a + b - j - 1, j))
    return out


@cache
def past_tau(k: int, a: int) -> frozenset[int]:
    """The j with Sq^k tau^a = sum of (tau, rho)-monomials times Sq^j."""
    if a == 0:
        return frozenset({k})
    out: frozenset[int] = frozenset()
    for j in (k, k - 1) if k % 2 == 0 else (k, k - 1, k - 2):
        if j >= 0:
            out ^= past_tau(j, a - 1)
    return out


def tau_power(p: int, w: int, s: Seq) -> int:
    """The exponent of tau at Sq^s in an element of the bidegree (p, w)."""
    return w - (p - degree(s)) - weight(s)


@cache
def times(k: int, s: Seq) -> Terms:
    """Sq^k Sq^s in the admissible basis."""
    if k == 0:
        return frozenset({s})
    if not s or k >= 2 * s[0]:
        return frozenset({(k, *s)})
    rest = s[1:]
    out: Terms = frozenset()
    for i, j in adem(k, s[0]):
        for y in times(j, rest):
            e = tau_power(j + degree(rest), j // 2 + weight(rest), y)
            for q in past_tau(i, e):
                out ^= times(q, y)
    return out


@cache
def on_tau(s: Seq, n: int) -> int:
    """1 if Sq^s acts on tau^n in M not as zero (the value is then the monomial of that bidegree)."""
    for k in reversed(s):
        if 0 not in past_tau(k, n):
            return 0
        n += k // 2 - k
    return 1


def admissible(top: int) -> list[Seq]:
    out: list[Seq] = []

    def rec(s: Seq, d: int) -> None:
        out.append(s)
        for k in range(2 * s[0] if s else 1, top - d + 1):
            rec((k, *s), d + k)

    rec((), 0)
    return sorted(out, key=lambda s: (degree(s), s))


Generator = tuple[int, int, tuple[tuple[Seq, int], ...]]  # t, weight, boundary


def bits(x: int) -> list[int]:
    out = []
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


Element = tuple[tuple[Seq, int], ...]  # the terms Sq^s g
Cycles = list[dict[int, list[Element]]]  # for each e, by degree


class Stage:
    """One free module of the resolution, built degree by degree over the last one, `old`."""

    def __init__(self, old: list[Generator], cycles: Cycles, top: int) -> None:
        self.old, self.cycles, self.top = old, cycles, top
        self.basis = admissible(top)
        self.names = [
            (s, g)
            for g, (t, _, _) in enumerate(old)
            for s in self.basis
            if degree(s) <= top - t
        ]
        self.row = {name: i for i, name in enumerate(self.names)}
        self.new: list[Generator] = []
        self.images: dict[tuple[Seq, int], int] = {}
        self.columns: list[tuple[Seq, int]] = []
        self.echelon: list[dict[int, tuple[int, int]]] = [
            {} for _ in range(top + 1)
        ]
        self.found: list[list[tuple[int, int]]] = [[] for _ in range(top + 1)]

    def vector(self, x: Element) -> int:
        return sum(1 << self.row[y] for y in x)

    def image(self, s: Seq, g: int) -> int:
        """The boundary of Sq^s g."""
        t, w, d = self.new[g]
        if not s:
            return self.vector(d)
        k, rest = s[0], s[1:]
        p, v = t + degree(rest), w + weight(rest)
        out = 0
        for r in bits(self.images[rest, g]):
            j, h = self.names[r]
            e = tau_power(p - self.old[h][0], v - self.old[h][1], j)
            for q in past_tau(k, e):
                for z in times(q, j):
                    out ^= 1 << self.row[z, h]
        return out

    def enter(self, p: int, g: int) -> None:
        """The columns Sq^s g of degree p, in every e where they and new generators can occur."""
        t, w, _ = self.new[g]
        for s in self.basis:
            if degree(s) != p - t:
                continue
            self.images[s, g] = self.image(s, g)
            column = 1 << len(self.columns)
            self.columns.append((s, g))
            for e in range((p + 1) // 2, p - weight(s) - w + 1):
                x, track, table = self.images[s, g], column, self.echelon[e]
                while x and (hit := table.get(x.bit_length())):
                    x ^= hit[0]
                    track ^= hit[1]
                if x:
                    table[x.bit_length()] = (x, track)
                else:
                    self.found[e].append((p, track))

    def cover(self, p: int, e: int) -> None:
        """New generators for the cycles that are no boundaries yet."""
        table = self.echelon[e]
        for cycle in self.cycles[e].get(p, []):
            x = self.vector(cycle)
            while x and (hit := table.get(x.bit_length())):
                x ^= hit[0]
            if x:
                boundary = tuple(self.names[r] for r in bits(x))
                self.new.append((p, p - e, boundary))
                self.enter(p, len(self.new) - 1)

    def run(self) -> Cycles:
        """Build the stage; the cycles in it, for the next one."""
        for p in range(1, self.top + 1):
            for g in range(len(self.new)):
                self.enter(p, g)
            for e in range(p, (p + 1) // 2 - 1, -1):
                self.cover(p, e)
        out: Cycles = [defaultdict(list) for _ in self.found]
        for e, some in enumerate(self.found):
            for p, track in some:
                out[e][p].append(tuple(self.columns[c] for c in bits(track)))
        return out


def resolution(top: int) -> list[list[Generator]]:
    """The generators of a minimal resolution in the topological degrees <= top, with their boundaries."""
    cycles: Cycles = [defaultdict(list) for _ in range(top + 1)]
    for s in admissible(top)[1:]:
        for e in range((degree(s) + 1) // 2, degree(s) - weight(s) + 1):
            cycles[e][degree(s)].append(((s, 0),))
    stages: list[list[Generator]] = [[(0, 0, ())]]
    while any(cycles):
        stage = Stage(stages[-1], cycles, top)
        cycles = stage.run()
        if stage.new:
            stages.append(stage.new)
    return stages


class Cochains:
    """Hom_A(P, M) in one coweight and filtration, as a complex of free F2[rho]-modules.

    A cochain is a set of generators of the resolution (a bit vector); the powers of tau and rho are forced by its coweight and stem."""

    def __init__(self, stages: list[list[Generator]], coweight: int) -> None:
        self.stages, self.coweight = stages, coweight

    def stem(self, f: int, g: int) -> int:
        return self.stages[f][g][0] - f

    def tau(self, f: int, g: int) -> int:
        t, w, _ = self.stages[f][g]
        return self.coweight - (t - f - w)

    def generators(self, f: int) -> list[int]:
        """Those with a power of tau >= 0, the high stems first."""
        some = [g for g in range(len(self.stages[f])) if self.tau(f, g) >= 0]
        return sorted(some, key=lambda g: (-self.stem(f, g), g))

    def coboundary(self, f: int, g: int) -> int:
        n, out = self.tau(f, g), 0
        for h, (_, _, d) in enumerate(self.stages[f + 1]):
            if sum(on_tau(s, n) for s, x in d if x == g) % 2:
                out ^= 1 << h
        return out

    def bars(self, f: int) -> list[tuple[int, int, int, int]]:
        """(source, cocycle or cochain, target cocycle, length) for each bar from filtration f to f + 1."""
        if f + 1 >= len(self.stages):
            return []
        order = sorted(
            range(len(self.stages[f + 1])),
            key=lambda h: (-self.stem(f + 1, h), h),
        )
        rank = {h: i for i, h in enumerate(order)}
        table: dict[int, tuple[int, int]] = {}
        out = []
        for g in self.generators(f):
            y = sum(1 << rank[h] for h in bits(self.coboundary(f, g)))
            x = 1 << g
            while y and (hit := table.get(y.bit_length())):
                y ^= hit[0]
                x ^= hit[1]
            if y:
                table[y.bit_length()] = (y, x)
                last = order[y.bit_length() - 1]
                length = self.stem(f + 1, last) - self.stem(f, g) + 1
                target = sum(1 << order[i] for i in bits(y))
                out.append((g, x, target, length))
        return out


@cache
def right_of(s: Seq, n: int) -> Terms:
    """Sq^s tau^n in the admissible basis."""
    out: Terms = frozenset({()})
    p, w = 0, n
    for k in reversed(s):
        step: Terms = frozenset()
        for y in out:
            for q in past_tau(k, tau_power(p, w, y)):
                step ^= times(q, y)
        out, p, w = step, p + k, w + k // 2
    return out


class Reduced:
    """A subspace of F2^n, in echelon form."""

    def __init__(self, vectors: list[int]) -> None:
        self.table: dict[int, int] = {}
        for v in vectors:
            if v := self.rest(v):
                self.table[v.bit_length()] = v

    def rest(self, v: int) -> int:
        out = 0
        while v:
            if hit := self.table.get(v.bit_length()):
                v ^= hit
            else:
                top = 1 << (v.bit_length() - 1)
                v ^= top
                out |= top
        return out


class Groups:
    """Ext over R in one coweight: cocycles, multiples of rho, and the products with h_0 and h_1."""

    def __init__(self, stages: list[list[Generator]], coweight: int) -> None:
        self.complex = Cochains(stages, coweight)
        self.above = Cochains(
            stages, coweight + 1
        )  # the coboundary lowers the stem
        self.stages = stages

    @cache  # noqa: B019
    def cocycles(self, f: int, stem: int) -> list[int]:
        """A basis of the cocycles in a stem."""
        table: dict[int, tuple[int, int]] = {}
        out = []
        for g in self.complex.generators(f):
            if self.complex.stem(f, g) < stem:
                continue
            y, x = self.complex.coboundary(f, g), 1 << g
            while y and (hit := table.get(y.bit_length())):
                y ^= hit[0]
                x ^= hit[1]
            if y:
                table[y.bit_length()] = (y, x)
            else:
                out.append(x)
        return out

    @cache  # noqa: B019
    def boundaries(self, f: int, stem: int) -> list[int]:
        if f == 0:
            return []
        return [
            self.above.coboundary(f - 1, g)
            for g in self.above.generators(f - 1)
            if self.above.stem(f - 1, g) > stem
        ]

    def divisible(self, x: int, f: int, stem: int) -> int | None:
        """The largest m such that the class of x is a multiple of rho^m; None if the class is 0."""
        zero = self.boundaries(f, stem)
        if not Reduced(zero).rest(x):
            return None
        m = 0
        while not Reduced(zero + self.cocycles(f, stem + m + 1)).rest(x):
            m += 1
        return m

    def product(self, i: int, x: int, f: int) -> int:
        """h_i x for a cocycle x."""
        out = 0
        some = set(bits(x))
        for h, (_, _, d) in enumerate(self.stages[f + 1]):
            n = sum(
                (2**i,) in right_of(s, self.complex.tau(f, g))
                for s, g in d
                if g in some
            )
            if n % 2:
                out ^= 1 << h
        return out

    def extensions(self, i: int, f: int, stem: int) -> list[int | None]:
        """For each class of the stem that is no multiple of rho: how often h_i times it can be divided by rho (None: the product is 0)."""
        done = Reduced(self.boundaries(f, stem) + self.cocycles(f, stem + 1))
        classes = Reduced(self.boundaries(f, stem))
        basis = []
        for x in self.cocycles(f, stem):
            if rest := classes.rest(x):
                classes.table[rest.bit_length()] = rest
                basis.append(x)
        out = []
        for choice in range(1, 1 << len(basis)):
            x = 0
            for j in bits(choice):
                x ^= basis[j]
            if done.rest(x):
                out.append(
                    self.divisible(self.product(i, x, f), f + 1, stem + i)
                )
        return out


def table(top: int, coweight: int) -> dict[str, Any]:
    stages = resolution(top)
    count: Counter[tuple[int, int, int, int]] = Counter()
    for c in range(coweight + 1):
        complex_ = Cochains(stages, c)
        for f in range(len(stages)):
            for g, _, _, r in complex_.bars(f):
                if r:
                    s = complex_.stem(f, g)
                    count[s, f, s - c, r] += 1
    return {
        "kind": "rho-Bockstein differentials from Ext over C to Ext over R at the prime 2, by degree",
        "program": "scripts/ext_motivic_r.py",
        "stem_plus_filtration_of_the_target_to": top,
        "coweight_to": coweight,
        "generators": sum(len(s) for s in stages),
        "columns": ["stem", "f", "w", "r", "number"],
        "rows": [[*k, n] for k, n in sorted(count.items())],
    }


def dump(doc: dict[str, Any]) -> str:
    head = {k: v for k, v in doc.items() if k != "rows"}
    rows = ",\n".join(
        "  " + json.dumps(r, separators=(",", ":")) for r in doc["rows"]
    )
    return (
        json.dumps(head, indent=1)[:-2] + ',\n "rows": [\n' + rows + "\n ]\n}\n"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = dump(table(TOP, COWEIGHT))
    if args.write:
        FILE.write_text(text)
        return 0
    if FILE.read_text() != text:
        print(f"{FILE.relative_to(ROOT)}: not what the program writes")
        return 1
    print("ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
