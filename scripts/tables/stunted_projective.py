"""The 2-primary stable homotopy of the stunted projective spectra P_n = RP^oo/RP^(n-1): orders and groups of pi_(n+k)(P_n).

`research/stunted-projective-groups.md` has the argument with numbered steps; this program does the finite part of it. It reads
`data/ext/stunted-projective-2.txt.gz`: Ext over the Steenrod algebra and over A(2) for the sphere, for P_n and for the same smashed
with the Moore spectrum of Z/2, with the maps between them and the products, all from `stunted_ext.cpp` (its head says how to run it).
The differentials follow by the rules of `spectra_engine.py` from those of the sphere, which stand below. No group of P_n goes in, and no table.

    uv run python scripts/tables/stunted_projective.py     # the groups, a line each; about 30 seconds

Degrees are (k, filtration, 0): k is the stem above the bottom cell, so that the class belongs to pi_(n+k)."""

from __future__ import annotations

import gzip
import sys
from collections import defaultdict
from collections.abc import Callable, Iterator, Sequence
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "stems"))

from cofibre_transport import Space, bits  # noqa: E402
from spectra_engine import (  # noqa: E402
    INF,
    Deg,
    Engine,
    Map,
    Spectrum,
    Table,
    Triangle,
    plus,
)

FILE = ROOT / "data" / "ext" / "stunted-projective-2.txt.gz"
FIRST, LAST = 15, 42  # the n of the file
# Ext, its products and maps to stem 24 depend on n modulo 32 only. A negative n stands for P_(n+M), M = 2^20: by James periodicity its homotopy
# is that of P_n, in the stems used here
FAR = 2**20 - 32
TOP = 23  # differentials to this stem; Ext to the one after it
FILTRATIONS = 17
Place = tuple[int, int]  # stem, filtration
Matrix = dict[Place, list[int]]  # columns by degree of the source
Group = tuple[int, ...]  # (3, 1) is Z/8 + Z/2
Range = tuple[int, int]

# the differentials of the sphere: the first page of d_r on the class of (stem, filtration); all these places have dimension 1
SPHERE = {
    (15, 1): 2,
    (15, 2): 3,
    (15, 3): 3,
    (17, 4): 2,
    (18, 5): 2,
    (23, 7): 2,
    (23, 8): 2,
}
# permanent cycles whose products are used, by (stem, filtration): h0, h1, h2, h3, c0, Ph1, Ph2, d0, h3^2, h1h4, h2h4, c1, g, h0^3h4, Pc0, P^2h1, P^2h2
FACTORS = {
    "h0": (0, 1),
    "h1": (1, 1),
    "h2": (3, 1),
    "h3": (7, 1),
    "c0": (8, 3),
    "Ph1": (9, 5),
    "Ph2": (11, 5),
    "d0": (14, 4),
    "h3^2": (14, 2),
    "h1h4": (16, 2),
    "h2h4": (18, 2),
    "c1": (19, 3),
    "g": (20, 4),
    "h0^3h4": (15, 4),
    "Pc0": (16, 7),
    "P2h1": (17, 9),
    "P2h2": (19, 9),
}
# log2 of the order of the 2-primary stable stems 1 to 22
STEMS = [0, 1, 1, 3, 0, 0, 1, 4, 2, 3, 1, 3, 0, 0, 2, 6, 2, 4, 4, 4, 3, 2, 2]
# where the element of order 2 of the image of J in the stem is seen
IMAGE_OF_J = {7: 4, 15: 8}


class Ext:
    """The file: bases by degree, products and maps as matrices."""

    def __init__(self, path: Path = FILE) -> None:
        self.stem: dict[str, dict[Place, int]] = {}
        self.products: dict[str, list[tuple[int, ...]]] = {}
        self.maps: dict[str, list[tuple[int, ...]]] = {}
        rows: list[tuple[int, ...]] = []
        gens: dict[Place, int] = {}
        kind = ""
        with gzip.open(path, "rt") as f:
            for line in f:
                w = line.split()
                if w[0] == "R":
                    kind = "R"
                    gens = self.stem.setdefault(w[1], {})
                elif w[0] in "YM":
                    kind, rows = w[0], []
                    where = self.products if kind == "Y" else self.maps
                    where[" ".join(w[1:])] = rows
                elif kind == "R":
                    gens[int(w[0]), int(w[1])] = int(w[2])
                else:
                    rows.append(tuple(map(int, w)))
        # (filtration, number) -> degree and place in the basis there
        self.place: dict[str, dict[Place, tuple[Place, int]]] = {}
        self.dims: dict[str, dict[Place, int]] = {}
        for name, found in self.stem.items():
            d: dict[Place, int] = defaultdict(int)
            p = self.place[name] = {}
            for (s, i), k in sorted(found.items()):
                p[s, i] = (k, s), d[k, s]
                d[k, s] += 1
            self.dims[name] = dict(d)

    def matrix(
        self, rows: Iterator[tuple[Place, Place]], a: str, b: str
    ) -> Matrix:
        out: Matrix = {}
        for x, y in rows:
            if x not in self.place[a] or y not in self.place[b]:
                continue  # beyond the last stem
            deg, i = self.place[a][x]
            _, j = self.place[b][y]
            out.setdefault(deg, [0] * self.dims[a][deg])[i] ^= 1 << j
        return out

    def map(self, name: str, a: str, b: str) -> Matrix:
        rows = self.maps[name]
        return self.matrix((((r[0], r[1]), (r[2], r[3])) for r in rows), a, b)

    def product(self, name: str, by: Place) -> Matrix:
        """By the class of the sphere in this degree, which has dimension 1 there."""
        sphere = "tS" if name[0] == "t" else "S"
        (y,) = (y for y, (deg, _) in self.place[sphere].items() if deg == by)
        rows = self.products[name]
        return self.matrix(
            (((r[2], r[3]), (r[4], r[5])) for r in rows if r[:2] == y),
            name,
            name,
        )


def radon_hurwitz(m: int) -> int:
    return int(8 * (m // 4) + 2 ** (m % 4))


def bottom_life(n: int, k: int) -> Range:
    """The class of the cell n + k in filtration 0, where it is a cycle under all primary operations (step 4): the pages on which it lives.

    P_n^(n+k) has its top cell split off if and only if k + 1 <= rho(n + k + 1), Adams's theorem on vector fields."""
    size = n + k + 1
    if size % 2:
        return 2, INF
    m = (size & -size).bit_length() - 1
    return (INF, INF) if k + 1 <= radon_hurwitz(m) else (2, max(k + 1, 15))


class Computation:
    """The spectra S, P_n, their smash products with the Moore spectrum (M, Qn) and Ext over A(2) of all of them (names with t)."""

    def __init__(self, ns: range, ext: Ext, far: int = 0) -> None:
        # the computation is for P_(n+far), far a multiple of 32
        self.ns, self.ext, self.far, self.en = ns, ext, far, Engine()
        self.lines: dict[tuple[str, int, int], list[Deg]] = {}
        self.sphere = self.the_sphere()
        self.maps: dict[str, Map] = {}
        self.en.given = self.given
        for t in ("", "t"):
            for x in ["S", *map(str, ns)]:
                if t + x != "S":
                    self.spectrum(t + x)
                self.spectrum(t + self.moore(x))
        for t in ("", "t"):
            for x in ["S", *map(str, ns)]:
                self.one_spectrum(t, x)
            for n in ns:
                self.one_sequence(t, n)
        self.en.outside.append(self.image_of_j)
        # log2 of the orders: from the last page, and with the exact sequences
        self.seen: dict[Place, Range] = {}
        self.orders: dict[Place, Range] = {}
        self.run()

    @staticmethod
    def moore(x: str) -> str:
        return "M" if x == "S" else "Q" + x

    def at(self, name: str) -> Spectrum | Table:
        return self.sphere if name == "S" else self.en.spectra[name]

    def the_sphere(self) -> Table:
        s = Table("S")
        s.last = TOP
        s.dims = {
            (k, f, 0): d for (k, f), d in self.ext.dims["S"].items() if k <= TOP
        }
        # in (18, 4) are h0^2 h2h4 and f0; d2(f0) = h0^2 e0
        old = self.ext.product("S", (0, 1))[18, 3][0]
        for (k, f, w), d in s.dims.items():
            if (k, f) == (18, 4):
                f0 = 1 if old != 1 else 2
                s.rows[k, f, w] = [(old, 0, 0, INF), (f0, 2, 1, INF)]
            elif (k, f) in SPHERE:
                assert d == 1
                s.rows[k, f, w] = [(1, SPHERE[k, f], 1, INF)]
            else:
                s.rows[k, f, w] = [(1 << j, 0, 0, INF) for j in range(d)]
        return s

    def given(self, name: str, deg: Deg, x: int) -> Range:
        if deg[0] <= 1:  # nothing in the stems -1 and 0 can be hit
            return INF, INF
        if name.isdigit() and deg[1] == 0:
            return bottom_life(int(name) + self.far, deg[0])
        return 2, INF

    def spectrum(self, name: str) -> None:
        dims = self.ext.dims[name]

        def dim(deg: Deg) -> int | None:
            if deg[0] < 0 or deg[1] < 0:
                return 0
            return None if deg[0] > TOP + 1 else dims.get(deg[:2], 0)

        self.en.spectrum(name, dim)
        for k, f in sorted(dims):
            if k <= TOP:
                self.lines.setdefault((name, k, 0), []).append((k, f, 0))

    def add(self, name: str, a: str, b: str, by: Place, m: Matrix) -> Map:
        dims = self.ext.dims[a]

        def columns(deg: Deg) -> Sequence[int]:
            return m.get(deg[:2], [0] * dims.get(deg[:2], 0))

        f = Map(name, self.at(a), self.at(b), (*by, 0), columns)
        self.maps[name] = f
        return self.en.add(f)

    def one_spectrum(self, t: str, x: str) -> None:
        """Products, the restriction to A(2), and X -2-> X -> X/2 -> X."""
        a, q = t + x, t + self.moore(x)
        few = {h: FACTORS[h] for h in ("h0", "h1", "h2")}
        for name in (a, q):
            only = {"h0": (0, 1)} if name == "S" else few if t else FACTORS
            for h, by in only.items():
                m = self.ext.product(name, by)
                self.add(f"{h} {name}", name, name, by, m)
        if not t:
            m = self.ext.map(f"res {x}", x, "t" + x)
            self.add(f"res {x}", x, "t" + x, (0, 0), m)
        j = self.add(f"j {a}", a, q, (0, 0), self.ext.map(f"{t}j {x}", a, q))
        p = self.add(f"q {a}", q, a, (-1, 0), self.ext.map(f"{t}q {x}", q, a))
        self.en.cofibres += Triangle(self.maps[f"h0 {a}"], j, p).turned()

    def one_sequence(self, t: str, n: int) -> None:
        """S^n -> P_n -> P_(n+1) -> S^(n+1), and the same with the Moore spectrum."""
        for q in ("", "Q"):
            s, a, b = t + ("M" if q else "S"), f"{t}{q}{n}", f"{t}{q}{n + 1}"
            m = self.ext.map(f"{t}i{q} {n}", s, a)
            i = self.add(f"i {a}", s, a, (0, 0), m)
            if n + 1 not in self.ns:
                continue
            m = self.ext.map(f"{t}g{q} {n}", a, b)
            g = self.add(f"g {a}", a, b, (-1, 0), m)
            m = self.ext.map(f"{t}p{q} {n + 1}", b, s)
            p = self.add(f"p {b}", b, s, (0, 1), m)
            self.en.cofibres += Triangle(i, g, p).turned()

    # The two arguments beside the rules

    def image_of_j(self) -> None:
        """Step 5: for even n the image of J of the stems 7 and 15 stays on the bottom cell, so its last class is not hit."""
        for n in self.ns[self.ns.start % 2 :: 2]:
            sp = self.en.spectra[str(n)]
            for k, f in IMAGE_OF_J.items():
                deg = (k, f, 0)
                table = self.maps[f"i {n}"].table(deg)
                above = range(f + 1, FILTRATIONS)
                if (
                    not table
                    or not table[1]
                    or sp.dim(deg) != 1
                    or any(sp.dim((k, g, 0)) for g in above)
                ):
                    continue
                for r in range(2, f + 1):
                    src = (k + 1, f - r, 0)
                    for x in range(1, 1 << (sp.dim(src) or 0)):
                        st = sp.state(src, x)
                        if (
                            st.life <= r <= st.end
                            and st.life < INF
                            and sp.cell(src, x, r) != 1
                        ):
                            self.en.begin("image of J", n, k, r, x)
                            self.en.set_cell(sp, src, x, r, 1)

    def exact_sequences(self) -> dict[Place, Range]:
        """Step 6: |pi_(n+k)(P_n)| = |pi_k| - r(k) + |pi_(n+k)(P_(n+1))| - r(k-1), in logarithms; r(k) is the rank of P_(n+1) -> S^(n+1) on pi_(n+1+k)."""
        o = dict(self.seen)
        r = {(n, k): (0, STEMS[k]) for n in self.ns for k in range(1, TOP)}

        def cut(d: dict[Place, Range], key: Place, low: int, high: int) -> bool:
            a = d[key]
            d[key] = max(a[0], low), min(a[1], high)
            assert d[key][0] <= d[key][1], (key, a, low, high)
            return d[key] != a

        changed = True
        while changed:
            changed = False
            for n in self.ns[:-1]:
                for k in range(2, TOP):
                    s, here, up = STEMS[k], (n, k), (n + 1, k - 1)
                    old = n, k - 1
                    (al, ah), (ql, qh) = o[here], o[up]
                    (xl, xh), (yl, yh) = r[here], r[old]
                    changed |= cut(o, here, s - xh + ql - yh, s - xl + qh - yl)
                    changed |= cut(o, up, al - s + xl + yl, ah - s + xh + yh)
                    changed |= cut(r, here, s + ql - yh - ah, s + qh - yl - al)
                    changed |= cut(r, old, s + ql - xh - ah, s + qh - xl - al)
                    changed |= cut(r, old, 0, o[up][1])
        return o

    def run(self) -> None:
        """The rules, then the exact sequences; where they say that all that may survive does, or no more than is known, back to the rules."""
        while True:
            self.en.run(self.lines)
            for n in self.ns:
                for k in range(1, TOP):
                    self.seen[n, k] = self.order(str(n), k)
            self.orders = self.exact_sequences()
            known = len(self.en.facts)
            for (n, k), (low, high) in self.orders.items():
                now = self.seen[n, k]
                if now[0] < now[1] and low == now[1]:
                    self.all_survive(self.en.spectra[str(n)], n, k)
                elif now[0] < now[1] and high == now[0]:
                    self.no_more_survive(self.en.spectra[str(n)], n, k)
            assert not self.en.disputes, self.en.disputes[:3]
            if len(self.en.facts) == known:
                return

    def degrees(self, sp: Spectrum, k: int) -> Iterator[tuple[Deg, int]]:
        for f in range(FILTRATIONS + 1):
            if d := sp.dim((k, f, 0)):
                yield (k, f, 0), d

    def all_survive(self, sp: Spectrum, n: int, k: int) -> None:
        en = self.en
        en.begin("order", n, k, "all")
        for deg, d in self.degrees(sp, k):
            for x in range(1, 1 << d):
                st = sp.state(deg, x)
                if st.end == INF and st.life < INF:
                    en.set_life(sp, deg, x, INF)
            low = sp.low(deg, INF)
            mask = sum(1 << v for v in range(1 << d) if v in low)
            for r in range(2, deg[1] + 1):
                src = (k + 1, deg[1] - r, 0)
                for x in range(1, 1 << (sp.dim(src) or 0)):
                    st = sp.state(src, x)
                    if st.life <= r <= st.end and st.life < INF:
                        en.set_cell(sp, src, x, r, mask)

    def no_more_survive(self, sp: Spectrum, n: int, k: int) -> None:
        en = self.en
        en.begin("order", n, k, "no more")
        for deg, d in self.degrees(sp, k):
            may = [x for x in range(1, 1 << d) if sp.state(deg, x).end == INF]
            if d == 1 and may and sp.state(deg, 1).life < INF:
                en.set_end(sp, deg, 1, max(15, k + 1))
            hit = self.may_be_hit(sp, deg)
            for v in hit.rows.values():
                if len(hit) == 1 and v not in sp.low(deg, INF):
                    en.set_hit(sp, deg, v, 15)

    # What the last page says

    @staticmethod
    def may_be_hit(sp: Spectrum, deg: Deg) -> Space:
        out = Space()
        for v in bits(sp.high(deg, 40)):
            if v:
                out.add(v)
        return out

    def order(self, name: str, k: int, last: int = FILTRATIONS) -> Range:
        """Bounds for log2 of the order of the last page in stem k, to this filtration."""
        sp = self.en.spectra[name]
        low = high = 0
        for deg, d in self.degrees(sp, k):
            if deg[1] > last:
                break
            stay, may = Space(), Space()
            for x in range(1, 1 << d):
                st = sp.state(deg, x)
                if st.life == INF:
                    stay.add(x)
                if st.end == INF:
                    may.add(x)
            low += max(0, len(stay) - len(self.may_be_hit(sp, deg)))
            high += len(may) - len(sp.low(deg, INF).rows)
        return low, high

    def h0_ranks(self, n: int, k: int) -> list[int]:
        """|2^j G| is at least the rank of h0^j on the last page."""
        sp, h0 = self.en.spectra[str(n)], self.maps[f"h0 {n}"]
        out = []
        for j in range(9):
            total = 0
            for deg, d in self.degrees(sp, k):
                space = Space()
                for y in range(1, 1 << (sp.dim((k, deg[1] + j, 0)) or 0)):
                    if y in sp.low((k, deg[1] + j, 0), INF):
                        space.add(y)
                before = len(space)
                for x in range(1, 1 << d):
                    y = x if sp.state(deg, x).life == INF else 0
                    for i in range(j):
                        table = h0.table((k, deg[1] + i, 0)) if y else None
                        y = table[y] if table else 0
                    if y:
                        space.add(y)
                total += len(space) - before
            out.append(total)
        return out

    def summands_of_order_2(self, n: int, k: int) -> int:
        """At least so many: the rank of P/2 -> P -> P/2 on the last page, from stem k + 1 to stem k (step 9)."""
        sp, q = self.en.spectra[f"Q{n}"], self.maps[f"q {n}"]
        j = self.maps[f"j {n}"]
        total = 0
        for deg, d in self.degrees(sp, k + 1):
            to = plus(deg, (-1, 0, 0))
            if not sp.dim(to):
                continue
            space = self.may_be_hit(sp, to)
            before = len(space)
            down, up = q.table(deg), j.table(to)
            for x in range(1, 1 << d):
                if down and up and sp.state(deg, x).life == INF:
                    space.add(up[down[x]])
            total += len(space) - before
        return total

    def possible(self, n: int, last: int) -> dict[int, list[Group]]:
        """The groups pi_(n+k)(P_n), k <= last, that these bounds leave (steps 7 to 9)."""
        # the number of cyclic summands of finite order in stem k - 1
        low = high = n % 2
        out: dict[int, list[Group]] = {}
        for k in range(1, last + 1):
            a, b = self.order(f"Q{n}", k)
            ranks, z = self.h0_ranks(n, k), self.summands_of_order_2(n, k)
            above = [  # an upper bound for the part of filtration >= s
                self.order(str(n), k)[1]
                - (self.order(str(n), k, s - 1)[0] if s else 0)
                for s in range(FILTRATIONS + 1)
            ]
            start = next((s for s, v in enumerate(above) if v < above[0]), 1)
            start -= 1
            o = self.orders[n, k]
            out[k] = [
                g
                for size in range(o[0], o[1] + 1)
                for g in partitions(size, size)
                if a - high <= len(g) <= b - low
                and g.count(1) >= z
                and all(
                    ranks[j] <= sum(max(0, x - j) for x in g)
                    and sum(max(0, x - j) for x in g)
                    <= above[min(FILTRATIONS, start + j)]
                    for j in range(9)
                )
            ]
            low = min(map(len, out[k]))
            high = max(map(len, out[k]))
        return out


def partitions(n: int, largest: int) -> Iterator[Group]:
    if n == 0:
        yield ()
    for a in range(min(n, largest), 0, -1):
        for p in partitions(n - a, a):
            yield (a, *p)


# Steps 10 to 13, 20 and 21, by hand: what a group of the list may not be, with n and k
BY_HAND: dict[Place, Callable[[Group], bool]] = {
    (18, 15): lambda g: 5 in g,  # Z/32 is a direct summand
    (20, 15): lambda g: g[0] <= 6,  # no element of order 128
    (20, 16): lambda g: g[0] <= 2,  # no element of order 8
    (21, 15): lambda g: g[0] <= 2,  # no element of order 8
    (24, 11): lambda g: g[0] <= 3,  # no element of order 16
    (25, 16): lambda g: g[0] <= 1,  # no element of order 4
    (32, 3): lambda g: 3 in g,  # Z/8 is a direct summand
    (33, 16): lambda g: g[0] <= 1,  # no element of order 4
}
# the same steps for n - 32
BY_HAND |= {(n - 32, k): BY_HAND[n, k] for n, k in ((20, 15), (20, 16))}


@cache
def computation() -> Computation:
    return Computation(range(FIRST, LAST + 1), Ext())


@cache
def computation_far() -> Computation:
    return Computation(range(FIRST, 27), Ext(), FAR)


@cache
def groups(n: int) -> dict[int, list[Group]]:
    """The groups that are possible for pi_(n+k)(P_n), by k from 1 to 17; for n <= 37, and for -14 <= n <= -9."""
    if n < 0:
        found = computation_far().possible(n + 32, 17)
    else:
        found = computation().possible(n, 17)
    return {
        k: [g for g in gs if (n, k) not in BY_HAND or BY_HAND[n, k](g)]
        for k, gs in found.items()
    }


if __name__ == "__main__":
    for n in (*range(17, 38), -12):
        for k, gs in groups(n).items():
            text = " or ".join(
                " + ".join(f"Z/{2**a}" for a in g) or "0" for g in gs
            )
            print(f"n = {n}, k = {k}: {text}")
