"""The sphere, the cofibre of tau and the cofibres of 2, eta and nu as data for `spectra_engine.py`.

    uv run python scripts/stems/spectra_tables.py --tables DIR --cofibre DIR --complexes DIR --products DIR [--classical FILE] [--duality orders] [--out DIR]

The arguments are those of `complex_transport.py`, and the tables are read by the same code. No published differential of the sphere is
an input; `--classical` and `--duality orders` add what they add there.

    S          Ext over the C-motivic Steenrod algebra; its differentials are to be found
    Ctau       from a table, all of it an input; also C2/tau, Ceta/tau and Cnu/tau
    C2, ...    the cofibres M over C. There is no table of Ext(M), but 0 -> Ext(S)/h -> Ext(M) -> ker h -> 0 is exact: a basis is one of
               Ext(S)/h and a lift of each element of a basis of ker h. Their differentials are found with those of S.

The map of M to M/tau on a lift is what rule M of `complex_transport.py` says about it, and `loose` where it is known up to a space only.
"""

from __future__ import annotations

import argparse
import csv
import json
import time
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Sequence
from functools import cache, partial
from pathlib import Path

import cofibre_transport as ct
from cofibre_transport import Space
from complex_transport import COMPLEXES, Complex, Sphere, Unknown, rows, solve
from duality_transport import ORDERS
from hidden_extensions import Homotopy
from mmf import Identify, Mmf
from product_transport import TAU, Products
from proof_trace import Ids, Ledger
from spectra_engine import (
    INF,
    Deg,
    Engine,
    Fact,
    Map,
    Pairing,
    Spectrum,
    Table,
    Triangle,
    added,
    image,
    plus,
)

# the factors of the products on the sphere that go to a named generator of Ext over A(2)
MMF_FACTORS = {"h0": "h0", "h1": "h1", "h2": "h2", "c0": "c", "d0": "d"}

type Columns = Callable[[Deg], Sequence[int] | None]


def tried(function: Columns) -> Columns:
    """None where the tables do not say."""

    def columns(deg: Deg) -> Sequence[int] | None:
        try:
            return function(deg)
        except Unknown:
            return None

    return columns


def read_table(
    name: str,
    folder: Path,
    dims: dict[Deg, int],
    last: int,
    vec: Callable[[Deg, str], int | None],
) -> Table:
    out = Table(name)
    out.dims, out.last = dims, last
    for deg, r in rows(folder / "differentials.csv"):
        page = int(r["page"])
        src = vec(deg, r["source"])
        tgt = vec((deg[0] - 1, deg[1] + page, deg[2]), r["target"])
        if src and tgt:
            out.rows[deg].append((src, page, tgt, INF))
    for deg, r in rows(folder / "permanent.csv"):
        v, through = vec(deg, r["class"]), r["zero_through"]
        if v:
            out.rows[deg].append(
                (v, 0, 0, INF if through == "all" else int(through))
            )
    for deg, r in rows(folder / "degrees.csv"):
        if r["differentials"] not in ("complete", "h1"):
            out.not_complete.add(deg)
    return out


class Cone:
    """The cofibre M of h over C: Ext(S)/h and lifts of ker h, and its maps."""

    def __init__(self, table: Complex, sphere: Sphere, s: Spectrum) -> None:
        self.t, self.sphere, self.s = table, sphere, s
        self.shift = -table.stem, 0, -table.weight
        self.bottom = cache(self._bottom)
        self.kernel = cache(self._kernel)
        self.reduction = cache(self._reduction)

    def _h(self, deg: Deg) -> Sequence[int]:
        if not self.s.dim(deg):
            return []
        return self.sphere.h(self.t.h, deg)

    def _bottom(self, deg: Deg) -> tuple[int, list[int], list[int]]:
        """The dimension of Ext(S)/h, the coordinates of each basis element of Ext(S), and the elements that are its basis."""
        h = ct.PERMANENT_H[self.t.h]
        below = deg[0] - h[0], deg[1] - 1, deg[2] - h[1]
        pivots: dict[int, tuple[int, int]] = {}

        def reduce(v: int) -> tuple[int, int]:
            x = 0
            while v and v.bit_length() in pivots:
                a = pivots[v.bit_length()]
                v, x = v ^ a[0], x ^ a[1]
            return v, x

        for v in self._h(below) if below[1] >= 0 else ():
            v, _ = reduce(v)
            if v:
                pivots[v.bit_length()] = v, 0
        columns: list[int] = []
        basis: list[int] = []
        for b in range(self.s.dim(deg) or 0):
            v, x = reduce(1 << b)
            if v:
                new = 1 << len(basis)
                basis.append(1 << b)
                pivots[v.bit_length()] = v, x ^ new
                x = new
            columns.append(x)
        return len(basis), columns, basis

    def _kernel(self, top: Deg) -> tuple[list[int], int, dict[int, int]]:
        """A basis of ker h; its first members are multiples of tau, their number, and an e' with tau e' = e for these."""
        found = Space()
        for v in solve(self._h(top), 0):
            found.add(v)
        kernel = found
        over = top[0], top[1], top[2] + 1
        tau: dict[int, int] = {}
        d = self.s.dim(over) or 0
        if d:
            columns = self.sphere.tau(over)
            for v in range(1, 1 << d):
                tau.setdefault(image(columns, v), v)
        span = Space()
        first: list[int] = []
        first.extend(
            e for e in sorted(tau) if e and e in kernel and span.add(e)
        )
        rest = [e for e in kernel.rows.values() if span.add(e)]
        return first + rest, len(first), tau

    def dim(self, deg: Deg) -> int | None:
        top = plus(deg, self.shift)
        if deg[1] < 0 or deg[0] < 0:
            return 0
        if self.s.dim(deg) is None or self.s.dim(top) is None:
            return None
        try:
            return self.bottom(deg)[0] + len(self.kernel(top)[0])
        except Unknown:
            return None

    def j(self, deg: Deg) -> Sequence[int]:
        return self.bottom(deg)[1]

    def q(self, deg: Deg) -> Sequence[int]:
        return [0] * self.bottom(deg)[0] + self.kernel(plus(deg, self.shift))[0]

    def _reduction(self, deg: Deg) -> tuple[list[int], int, Space]:
        """The map to M/tau; which columns are known up to the space only."""
        top = plus(deg, self.shift)
        n, _, basis = self.bottom(deg)
        lifts, tau_many, tau = self.kernel(top)
        j = self.t.bottom_columns(deg)
        i = self.sphere.i(deg) if self.s.dim(deg) else []
        columns = [image(j, image(i, b)) for b in basis]
        seen, more = Space(), Space()
        for v in i:
            seen.add(image(j, v))
        for v in j:
            v = seen.reduce(v)
            if v:
                seen.add(v)
                more.add(v)
        for k, e in enumerate(lifts):
            if k < tau_many:
                over = top[0], top[1], top[2] + 1
                want = image(self._h(over), tau[e])
                ys = solve(self.sphere.p(deg), want)
                if not ys:
                    raise Unknown("a preimage under p")
                columns.append(image(j, ys[0]))
            else:
                found = solve(
                    self.t.top_columns(deg), image(self.sphere.i(top), e)
                )
                if not found:
                    raise Unknown("a lift to the complex")
                columns.append(found[0])
        which = (1 << len(columns)) - (1 << (n + tau_many))
        return columns, which if len(more) else 0, more

    def times(self, f: Map, deg: Deg) -> Sequence[int] | None:
        """The product by a class y of the sphere, f being the product by y there: j(a) goes to j(y a), and a lift of e to the lift of y e."""
        up = plus(deg, f.shift)
        on_bottom, on_top = f.table(deg), f.table(plus(deg, self.shift))
        if on_bottom is None or on_top is None:
            return None
        j, (n, _, _) = self.bottom(up)[1], self.bottom(up)
        out = [image(j, on_bottom[b]) for b in self.bottom(deg)[2]]
        lifts = self.kernel(plus(up, self.shift))[0]
        for e in self.kernel(plus(deg, self.shift))[0]:
            found = solve(lifts, on_top[e])
            if not found:
                raise ArithmeticError(f"{f.name} leaves the kernel at {deg}")
            out.append(found[0] << n)
        return out

    def times_loose(self, f: Map, deg: Deg) -> tuple[int, Space]:
        """On a lift the product is known up to the image of the sphere only: no table has Ext(M) as a module."""
        space = Space()
        for b in range(self.bottom(plus(deg, f.shift))[0]):
            space.add(1 << b)
        n, d = self.bottom(deg)[0], self.dim(deg) or 0
        return ((1 << d) - (1 << n) if len(space) else 0), space

    def loose(self, deg: Deg) -> tuple[int, Space]:
        try:
            _, which, space = self.reduction(deg)
        except Unknown:
            return 0, Space()
        return which, space


def product_columns(
    products: Products, s: Spectrum, name: str, deg: Deg
) -> Sequence[int] | None:
    out = []
    s.dim(deg)
    for e in products.s.basis(deg):
        got = products.times(name, e)
        if got is None:
            return None
        out.append(got[1])
    return out


class Words:
    """Classes of S as sums of products of the factors and tau, and with them the product by such a class.

    A word is a product of factors. In each tridegree with stem + filtration <= `last` words are kept that span what words reach there.
    """

    def __init__(
        self, products: Sequence[Products], s: Spectrum, last: int
    ) -> None:
        self.s, self.last = s, last
        # each factor with the first table that has it, and its degree
        self.factors: dict[str, tuple[Products, Deg]] = {}
        for table in products:
            for name, (_, shift) in table.factors.items():
                self.factors.setdefault(name, (table, shift))
        self.spans: dict[Deg, list[tuple[int, tuple[str, ...]]]] = {
            (0, 0, 0): [(1, ())]
        }
        self.maps: dict[tuple[Deg, int], Map | None] = {}
        self.sums: dict[Deg, dict[int, tuple[tuple[str, ...], ...]]] = {}

    def span(self, deg: Deg) -> list[tuple[int, tuple[str, ...]]]:
        """Independent vectors in this degree, each with its word."""
        n, f, w = deg
        if n < 0 or f < 0 or n + f > self.last or w > n:
            return []
        if deg not in self.spans:
            found, seen = [], {0}
            for name, (table, shift) in self.factors.items():
                at = plus(deg, shift, -1)
                if not self.s.dim(deg) or w - n - f > 0:
                    break
                if name == TAU and not self.s.dim(at):
                    continue
                for v, word in self.span(at):
                    y = table.times_vector(name, at, v)
                    if y is not None and y not in seen:
                        seen |= {y ^ a for a in seen}
                        found.append((y, (*word, name)))
            self.spans[deg] = found
        return self.spans[deg]

    def sum_of(self, deg: Deg, y: int) -> tuple[tuple[str, ...], ...] | None:
        """y as a sum of words."""
        if deg not in self.sums:
            out: dict[int, tuple[tuple[str, ...], ...]] = {0: ()}
            for v, word in self.span(deg):
                out |= {a ^ v: (*words, word) for a, words in out.items()}
            self.sums[deg] = out
        return self.sums[deg].get(y)

    def multiple(self, deg: Deg, y: int) -> Map | None:
        key = deg, y
        if key not in self.maps:
            words = self.sum_of(deg, y)
            self.maps[key] = (
                None
                if not words
                else Map(
                    f"by {deg[0]}.{deg[1]}.{deg[2]}.{y}",
                    self.s,
                    self.s,
                    deg,
                    partial(self.columns, words),
                    (self.s, deg, y),
                )
            )
        return self.maps[key]

    def columns(
        self, words: Sequence[tuple[str, ...]], deg: Deg
    ) -> Sequence[int] | None:
        out = [0] * (self.s.dim(deg) or 0)
        for word in words:
            for k in range(len(out)):
                at, v = deg, 1 << k
                for name in word:
                    table, shift = self.factors[name]
                    got = table.times_vector(name, at, v)
                    if got is None:
                        return None
                    at, v = plus(at, shift), got
                    if not v:
                        break
                    if self.s.dim(at) is None:
                        return None
                out[k] ^= v
        return out


class View(Ledger):
    """The basis elements of S as the old ledger would show them, for `hidden_extensions.Homotopy`; the numbers are those of our facts."""

    def __init__(self, data: Data) -> None:
        super().__init__()
        self.numbers: dict[ct.Elt, Ids] = {}
        en, sp = data.engine, data.s
        for (deg, x), s in list(sp.states.items()):
            if not x or x & (x - 1) or deg[0] < 1:
                continue
            e = data.sphere.basis(deg)[x.bit_length() - 1]
            en.begin("page", sp.name, deg, x)
            if s.life == INF:
                sp.life(deg, x)
                v = ct.Verdict("survives", "engine")
            else:
                sp.life(deg, x), sp.end(deg, x)
                pages = [
                    r
                    for r in en.places(sp, deg)
                    if s.life <= r <= s.end and not en.zero(sp, deg, x, r)
                ]
                known = s.cells.get(pages[0]) if len(pages) == 1 else None
                detail = ""
                if s.end < INF and known and known[0].bit_count() == 1:
                    to = deg[0] - 1, deg[1] + pages[0], deg[2]
                    y = ct.describe(data.ext, to, known[0].bit_length() - 1)
                    detail = f"d_{pages[0]}(x) = {y}"
                    en.note(known[1])
                v = ct.Verdict(
                    "dies" if s.end < INF else "open",
                    "engine",
                    detail,
                    ",".join(map(str, pages)),
                )
            dict.__setitem__(self, e, v)
            self.numbers[e] = frozenset(en.reads)

    def ids(self, e: ct.Elt) -> Ids:
        return self.numbers.get(e, frozenset())


class Data:
    """The engine with all spectra and maps, and the lines to be studied."""

    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        args.max_filtration = 10**6
        ext, co, maps, above = ct.read_inputs(args, True)
        self.ext, self.last = ext, args.max_stem
        listed = self.degrees()
        self.sphere = Sphere(ext, co, maps)
        self.engine = en = Engine()

        def dim(deg: Deg) -> int | None:
            if deg[0] < 0 or deg[1] < 0:
                return 0
            return len(self.sphere.basis(deg)) if deg[0] <= above else None

        self.s = s = en.spectrum("S", dim)
        assert co.vec is not None
        ctau = read_table(
            "Ctau",
            args.cofibre,
            {d: len(v) for d, v in co.basis.items()},
            max(d[0] for d in co.basis),
            co.vec,
        )
        tau = en.add(Map("tau", s, s, (0, 0, -1), self.sphere.tau))
        i = en.add(Map("i", s, ctau, (0, 0, 0), tried(self.sphere.i)))
        p = en.add(Map("p", ctau, s, (-1, 1, 1), tried(self.sphere.p)))
        en.triangles.append(Triangle(tau, i, p))
        if args.leibniz:
            en.cofibres += en.triangles[0].turned()
        self.lines: dict[tuple[str, int, int], list[Deg]] = defaultdict(list)
        for d in sorted(listed):
            self.lines["S", d[0], d[2]].append(d)
        if args.products:
            self.read_products(above)
        self.cones: dict[str, Cone] = {}
        if args.complexes:
            for name in COMPLEXES:
                self.read_complex(name, listed)
        if args.mmf:
            self.read_mmf(args.mmf, args.tmf, listed)
        if args.classical_d2:
            self.classical_d2 = self.read_d2(args.classical_d2)
            en.outside.append(self.tell_d2)
        self.gone = ct.read_gone(args.classical) if args.classical else {}
        self.orders = self.read_orders() if args.duality == "orders" else {}
        en.given = self.given
        if args.groups:
            self.homotopy = Homotopy(args.groups, args.groups_cofibre)
            en.outside.append(self.ask_homotopy)

    def degrees(self) -> list[Deg]:
        """Where S is studied. A free tower of tau has no end: we go down as long as a class begins or ends in this stem or in one next to it."""
        weights: dict[int, set[int]] = defaultdict(set)
        places: dict[int, set[int]] = defaultdict(set)
        for n, f, w in self.ext.basis:
            weights[n] |= {w, w - 1}
            places[n].add(f)
        return [
            (n, f, w)
            for n in range(self.last + 1)
            for w in sorted(weights[n - 1] | weights[n] | weights[n + 1])
            for f in sorted(places[n])
            if self.ext.nonzero((n, f, w))
        ]

    @cache  # noqa: B019
    def no_torsion(self, n: int) -> int:
        """A weight from which on tau is an isomorphism on Ext in the stems n - 1, n and n + 1; it is one of those studied."""
        return min(
            w - (self.ext.torsion[g] or 0)
            for g, w in self.ext.weight.items()
            if abs(g[0] - n) <= 1
        )

    def read_products(self, above: int) -> None:
        table = Products(self.args.products, self.sphere, above)
        for name, (e, shift) in table.factors.items():
            if name == TAU:
                continue
            deg, x = shift, 1 << self.index(e, shift)
            columns = partial(product_columns, table, self.s, name)
            by = None if name == "h0" else (self.s, deg, x)
            f = Map(name, self.s, self.s, shift, columns, by)
            self.engine.add(f)
            self.engine.factors[name] = f, deg, x
        self.tables = tables = [table]
        if self.args.more_products:
            more = Products(
                self.args.more_products,
                self.sphere,
                above,
                self.args.more_products_to - 1,
            )
            tables.append(more)
            for name, (e, shift) in more.factors.items():
                if name not in table.factors:
                    x = 1 << self.index(e, shift)
                    columns = partial(product_columns, more, self.s, name)
                    self.engine.add(
                        Map(
                            f"times {name}",
                            self.s,
                            self.s,
                            shift,
                            columns,
                            (self.s, shift, x),
                        )
                    )
        if self.args.product:
            self.words = words = Words(tables, self.s, self.args.product + 20)
            self.engine.multiple = words.multiple
            self.engine.candidates = [
                d
                for d in sorted(
                    (d for line in self.lines.values() for d in line),
                    key=lambda d: (d[0] + d[1], -d[2]),
                )
                if 0 < d[0] + d[1] <= self.args.product and words.span(d)
            ]

    def permanent_products(self) -> list[Map]:
        """tau and the factors, as maps of the sphere. Where the class of a factor is open the map says nothing (`Engine.holds`)."""
        s = self.s
        return [f for f in self.engine.maps if f.source is s and f.to is s]

    def ask_homotopy(self) -> None:
        """Rule E of the old ledger: a product that is not zero in the homotopy of Ctau, and that no class can detect."""
        en, sp, view = self.engine, self.s, View(self)
        dead, cycles = self.homotopy.study(view, set())
        for e, _ in (*dead.items(), *cycles.items()):
            if not 1 <= e[0][0] <= self.last:
                continue
            deg = e[0][0], e[0][1], self.ext.weight[e[0]] - e[1]
            x = 1 << self.index(e, deg)
            en.begin("outside", "homotopy", deg, x)
            en.reads |= self.homotopy.read[e]
            if e in dead:
                en.set_end(sp, deg, x, en.pages(deg)[-1])
            else:
                en.set_life(sp, deg, x, INF)
        for d in view.disputes:
            deg = d.elt[0][0], d.elt[0][1], self.ext.weight[d.elt[0]] - d.elt[1]
            en.reads = set(d.premises)
            en.dispute(sp, deg, 1 << self.index(d.elt, deg), d.text)

    def read_d2(self, path: Path) -> dict[Deg, list[int]]:
        """The table of `ext_d2_classical.py`: for each basis element the set of possible values of d_2, by the least weight of the stem.

        There tau is an isomorphism on Ext in this stem and in those beside it, so d_2 over C is the classical one.
        """
        found: dict[tuple[int, int], dict[int, str]] = defaultdict(dict)
        with path.open() as fh:
            for r in csv.DictReader(fh):
                if int(r["stem"]) <= self.last:
                    place = int(r["stem"]), int(r["filtration"])
                    found[place][int(r["index"])] = r["d2"]
        out = {}
        for (n, f), values in found.items():
            deg = n, f, self.no_torsion(n)
            to = n - 1, f + 2, deg[2]
            there = {e[0][2]: b for b, e in enumerate(self.sphere.basis(to))}
            sets = []
            for e in self.sphere.basis(deg):
                cell = values.get(e[0][2])
                if cell is None:  # every value is possible
                    sets.append(self.s.full(to))
                    continue
                one = 0
                for v in cell.split("|"):
                    terms = v.split("+") if v != "-" else []
                    one |= 1 << sum(1 << there[int(k)] for k in terms)
                sets.append(one)
            out[deg] = sets
        return out

    def tell_d2(self) -> None:
        for deg, sets in self.classical_d2.items():
            for x in range(1, 1 << len(sets)):
                out = 1
                for b in ct.bits(x):
                    out = added(out, sets[b])
                old = self.s.cell(deg, x, 2)
                self.engine.begin("outside", "classical d2", deg, x)
                if old & ~out:
                    self.engine.set_cell(self.s, deg, x, 2, out)

    def index(self, e: ct.Elt, deg: Deg) -> int:
        self.sphere.basis(deg)
        return self.ext.index[e][1]

    def read_complex(self, name: str, listed: Iterable[Deg]) -> None:
        en, s = self.engine, self.s
        t = Complex(self.args.complexes, name, self.sphere)
        place = {
            (deg, x): k for deg, v in t.basis.items() for k, x in enumerate(v)
        }

        def vec(deg: Deg, cell: str) -> int | None:
            if "?" in cell or cell == "":
                return None
            return sum(
                1 << place[deg, x] for x in cell.split("+") if cell != "-"
            )

        flat = read_table(
            f"{name}/tau",
            self.args.complexes / name,
            {d: len(v) for d, v in t.basis.items()},
            t.last,
            vec,
        )
        self.cones[name] = cone = Cone(t, self.sphere, s)
        m = en.spectrum(name, cone.dim)
        j = en.add(Map(f"j {name}", s, m, (0, 0, 0), tried(cone.j)))
        q = en.add(Map(f"q {name}", m, s, cone.shift, tried(cone.q)))
        en.add(
            Map(
                f"mod tau {name}",
                m,
                flat,
                (0, 0, 0),
                tried(lambda d: cone.reduction(d)[0]),
                loose=cone.loose,
            )
        )
        if self.args.leibniz and f"h{t.h}" in en.factors:
            en.cofibres += Triangle(en.factors[f"h{t.h}"][0], j, q).turned()
        if self.args.duality:
            en.pairings.append(Pairing(j, q))
        for f in self.permanent_products() if self.args.modules else ():
            en.add(
                Map(
                    f"{f.name} on {name}",
                    m,
                    m,
                    f.shift,
                    tried(partial(cone.times, f)),
                    f.by,
                    partial(cone.times_loose, f),
                )
            )
        both = {d for x in listed for d in (x, plus(x, cone.shift, -1))}
        for d in sorted(both):
            self.lines[name, d[0], d[2]].append(d)

    def read_mmf(
        self, folder: Path, tmf: Path | None, listed: Iterable[Deg]
    ) -> None:
        """mmf with the unit map; with `tmf` also the published differentials of tmf, through the map that inverts tau."""
        en, s = self.engine, self.s
        self.mmf = m = Mmf(folder)
        sp = en.spectrum("mmf", m.dim)
        en.add(
            Map(
                "unit",
                s,
                sp,
                (0, 0, 0),
                lambda d: m.unit(d, self.sphere.basis(d)),
            )
        )
        en.add(Map("tau on mmf", sp, sp, (0, 0, -1), m.tau))
        for name, own in MMF_FACTORS.items():
            if name in en.factors:
                f = en.factors[name][0]
                columns = partial(self.mmf_columns, own, f)
                en.add(Map(f"{name} on mmf", sp, sp, f.shift, columns, f.by))
        if tmf:
            found = Identify(m, tmf)
            en.add(
                Map("invert tau", sp, found.table(), (0, 0, 0), found.loc)
            )
        for n, w in sorted({(d[0], d[2]) for d in listed if d[0] <= m.stem}):
            for f in sorted(f for k, f in m.at if k == n):
                if m.dim((n, f, w)):
                    self.lines["mmf", n, w].append((n, f, w))

    def mmf_columns(self, name: str, f: Map, deg: Deg) -> list[int] | None:
        return self.mmf.times(name, plus(deg, f.shift), deg)

    def read_orders(self) -> dict[tuple[str, Deg, int], str]:
        out = {}
        for (name, e), why in ORDERS.items():
            deg = e[0][0], e[0][1], self.ext.weight[e[0]] - e[1]
            if deg[0] <= self.last and name in self.cones:
                x = 1 << self.index(e, deg)
                out[name, deg, image(self.cones[name].j(deg), x)] = why
        return out

    def given(self, name: str, deg: Deg, x: int) -> tuple[int, int]:
        if (name, deg, x) in self.orders:
            return INF, INF
        last = self.gone.get((deg[0], deg[1])) if name == "S" else None
        if last is not None:
            basis = self.sphere.basis(deg)
            if any(self.ext.torsion[basis[b][0]] is None for b in ct.bits(x)):
                return 2, last
        return 2, INF


def write(folder: Path, data: Data) -> None:
    en = data.engine
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "facts.csv").open("w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(
            [
                *("id", "kind", "spectrum", "stem", "filtration", "weight"),
                *("vector", "page", "value", "rule", "args", "premises"),
            ]
        )
        for f in en.facts:
            w.writerow(
                [
                    *(f.id, f.kind, f.spectrum, *f.deg, f.x, f.page),
                    *(hex(f.value), f.rule, json.dumps(f.args)),
                    " ".join(map(str, f.premises)),
                ]
            )
    with (folder / "classes.csv").open("w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(
            [
                *("stem", "filtration", "weight", "vector", "class"),
                *("status", "life", "end", "open_pages", "value", "fact"),
            ]
        )
        for deg in sorted(
            d for line in data.lines if line[0] == "S" for d in data.lines[line]
        ):
            if deg[0] < 1:
                continue
            elts = data.sphere.basis(deg)
            for x in range(1, 1 << (data.s.dim(deg) or 0)):
                w.writerow([*deg, x, *describe(data, deg, x, elts)])


def write_ledger(path: Path, data: Data) -> None:
    """The basis elements in the format of `cofibre_transport.py`, for the programs that read a ledger.

    `rule` is the last rule of the engine, with +C if the classical deaths (`--classical`) are among the premises: `ext_pages.py` wrote them, and
    must not read them back.
    """
    used = inputs(data.engine.facts)
    with path.open("w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(ct.LEDGER_COLUMNS)
        lines = []
        for line, degrees in data.lines.items():
            for deg in degrees if line[0] == "S" and line[1] else ():
                for b, e in enumerate(data.sphere.basis(deg)):
                    lines.append(ledger_row(data, used, deg, b, e))
        w.writerows(sorted(lines))


def ledger_row(
    data: Data, used: list[frozenset[str]], deg: Deg, b: int, e: ct.Elt
) -> list[object]:
    status, pages, number = verdict(data, deg, 1 << b)
    detail = ""
    if status == "dies":
        detail = "a differential on one of these pages"
        if pages.isdigit():
            detail = value_of(data, deg, 1 << b, int(pages))
    reads = premises(data, deg, 1 << b)
    if data.ext.torsion[e[0]] is not None:
        classical = "-"
    else:
        low = deg[0], deg[1], data.no_torsion(deg[0])
        x = 1 << data.index((e[0], data.ext.weight[e[0]] - low[2]), low)
        there = verdict(data, low, x)
        classical = classical_verdict(status, detail, pages, *there[:2])
        reads |= premises(data, low, x)
    inputs(data.engine.facts, used)
    rests = frozenset[str]().union({"ext"}, *(used[p] for p in reads))
    rule = data.engine.facts[number - 1].rule if number else "-"
    if status != "open" and "classical" in rests:
        rule += "+C"
    return [
        *(*e[0], e[1], status, rule, detail, classical),
        ct.rests_on(ct.Verdict(status, rule), rests),
        "" if status == "dies" and pages.isdigit() else pages,
    ]


def verdict(data: Data, deg: Deg, x: int) -> tuple[str, str, int]:
    """Status, the pages that are left, and the number of the last fact."""
    row = describe(data, deg, x, data.sphere.basis(deg))
    s = data.s.state(deg, x)
    return str(row[1]), str(row[4]), s.life_id if s.life == INF else s.end_id


def classical_verdict(
    status: str, detail: str, pages: str, low: str, low_pages: str
) -> str:
    """The same class in the classical spectral sequence, for a tau-free generator.

    In a weight below all tau-torsion of this stem and its neighbours, tau is an isomorphism from there on, so Ext and its differentials are the
    classical ones: `low` is the verdict there. A death counts here only with its value, and only if the page is the same there: the detail
    of the row is then the classical differential. Else it is open, as in `cofibre_transport.classical_verdict`.
    """
    if low == "survives":
        return "survives"
    if status == low == "dies" and pages == low_pages and " = " in detail:
        return "dies"
    return "open"


def premises(data: Data, deg: Deg, x: int) -> set[int]:
    """The facts that the verdict on x and its value rest on."""
    en, sp = data.engine, data.s
    en.begin("page", sp.name, deg, x)
    s = sp.state(deg, x)
    sp.life(deg, x)
    if s.life < INF:
        sp.end(deg, x)
        for r in en.places(sp, deg):
            if not s.life <= r <= s.end or en.zero(sp, deg, x, r):
                continue
            if sp.cell(deg, x, r).bit_count() > 1:
                sp.high((deg[0] - 1, deg[1] + r, deg[2]), r)
    return set(en.reads)


def inputs(
    facts: Sequence[Fact], out: list[frozenset[str]] | None = None
) -> list[frozenset[str]]:
    """For each fact the tables and theorems in its proof tree, in the words of `cofibre_transport.INPUTS`; place 0 is empty.

    `out` is what an earlier call gave, and is continued: a question to the engine (`Spectrum.high`) may add a fact.
    """
    if out is None:
        out = [frozenset()]
    known: dict[frozenset[str], frozenset[str]] = {}
    for f in facts[len(out) - 1 :]:
        found = own_inputs(f).union(*(out[p] for p in f.premises))
        out.append(known.setdefault(found, found))
    return out


def own_inputs(f: Fact) -> frozenset[str]:
    out = {"ext"}
    name = str(f.args[0]) if f.args else ""
    if f.spectrum == "mmf" or name == "unit":
        out.add("tmf" if name == "invert tau" else "mmf")
    elif f.spectrum != "S" or name.startswith(("j ", "q ", "mod tau ")):
        out.add("complexes")
    elif f.rule in ("pull", "push") and name not in ("i", "p", "tau"):
        out.add("products")
    if f.rule == "triangle" or (f.rule in ("pull", "push") and name in "ip"):
        out |= {"algnov", "maps"}
    if f.rule == "pairing":
        out |= {"complexes", "products"}
    if f.rule == "product":
        out.add("products")
    if f.rule == "leibniz":
        out |= (
            {"algnov", "maps"}
            if name in ("i", "p", "tau")
            else {"complexes", "products"}
        )
    if f.rule == "outside" and name == "classical d2":
        out.add("d2")
    elif f.rule == "outside":
        out |= {"algnov", "maps", "groups"}
    if f.rule == "axiom":
        out.add("classical" if f.spectrum == "S" else "orders")
    return frozenset(out)


def value_of(data: Data, deg: Deg, x: int, r: int) -> str:
    """The value of d_r(x), if there is one up to what may be hit."""
    sp, to = data.s, (deg[0] - 1, deg[1] + r, deg[2])
    values = list(ct.bits(sp.cell(deg, x, r)))
    high = sp.high(to, r)
    if all(high >> (v ^ values[0]) & 1 for v in values):
        return f"d_{r}(x) = {ct.describe(data.ext, to, min(values))}"
    return f"d_{r}(x) is not zero"


def describe(
    data: Data, deg: Deg, x: int, elts: Sequence[ct.Elt]
) -> list[object]:
    en, sp = data.engine, data.s
    s = sp.state(deg, x)
    name = "+".join(
        ".".join(map(str, elts[b][0]))
        + (f"*tau^{elts[b][1]}" if elts[b][1] else "")
        for b in ct.bits(x)
        if b < len(elts)
    )
    if s.life == INF:
        return [name, "survives", "", "", "", "", s.life_id]
    en.begin("page", sp.name, deg, x)
    pages = [
        r
        for r in en.pages(deg)
        if s.life <= r <= s.end and not en.zero(sp, deg, x, r)
    ]
    value = ""
    if s.end < INF and len(pages) == 1 and pages[0] in s.cells:
        mask = s.cells[pages[0]][0]
        value = " ".join(map(str, ct.bits(mask)))
    return [
        name,
        "dies" if s.end < INF else "open",
        s.life,
        "" if s.end == INF else s.end,
        ",".join(map(str, pages)),
        value,
        s.end_id,
    ]


def arguments() -> argparse.ArgumentParser:
    ap = ct.arguments(lambda *_: None)  # type: ignore[arg-type]
    ap.add_argument(
        "--no-leibniz",
        dest="leibniz",
        action="store_false",
        help="without the rule `leibniz`, to see what it gives",
    )
    ap.add_argument(
        "--more-products",
        type=Path,
        help="a second folder like --products, with more factors in a shorter range",
    )
    ap.add_argument(
        "--more-products-to",
        type=int,
        default=170,
        metavar="T",
        help="the stem + filtration to which that folder is complete",
    )
    ap.add_argument(
        "--product",
        type=int,
        default=0,
        metavar="T",
        help="the rule `product`, with the classes y of stem + filtration <= T; 0: without it",
    )
    ap.add_argument(
        "--mmf",
        type=Path,
        help="the folder of `ext_mmf.py`: Ext over A(2) over C and the map from the sphere",
    )
    ap.add_argument(
        "--tmf",
        type=Path,
        help="with --mmf: also the published differentials of tmf (Lin, Wang and Xu, Zenodo 14272279)",
    )
    ap.add_argument(
        "--classical-d2",
        type=Path,
        help="the published classical d_2 in our basis, written by `ext_d2_classical.py`",
    )
    ap.add_argument(
        "--modules",
        action="store_true",
        help="products by tau and the permanent factors on the cofibres of 2, eta and nu too",
    )
    return ap


def main() -> None:
    ap = arguments()
    args = ap.parse_args()
    start = time.time()
    data = Data(args)
    read = time.time()
    en = data.engine
    rounds = en.run(data.lines)
    done = time.time()
    count = Counter[str]()
    for line, degrees in data.lines.items():
        for deg in degrees if line[0] == "S" and line[1] else ():
            for b in range(data.s.dim(deg) or 0):
                s = data.s.state(deg, 1 << b)
                count[
                    "survives"
                    if s.life == INF
                    else "dies"
                    if s.end < INF
                    else "open"
                ] += 1
    print(
        json.dumps(
            {
                "seconds to read": round(read - start, 1),
                "seconds to conclude": round(done - read, 1),
                "rounds": rounds,
                "basis elements of S": dict(count),
                "facts": len(en.facts),
                "facts by kind": Counter(f.kind for f in en.facts),
                "facts by rule": Counter(f.rule for f in en.facts),
                "facts by spectrum": Counter(f.spectrum for f in en.facts),
                "contradictions": len(en.disputes),
                "classes y of the rule product": len(en.active),
            },
            indent=1,
        )
    )
    for d in en.disputes[:20]:
        print(d)
    if args.out:
        write(args.out, data)
        write_ledger(args.out / "ledger.csv", data)


__all__ = ["Data", "Fact"]

if __name__ == "__main__":
    main()
