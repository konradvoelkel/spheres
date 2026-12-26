"""Hidden extensions by tau from the exact sequence of the cofibre of tau, and what they force for 2, eta, nu and sigma.

    uv run python scripts/stems/tau_extensions.py --facts DIR/facts.csv --out OUT [the options of the run that wrote it]

The facts are those of `complex_transport.py --out DIR`. OUT gets exactness.csv (hidden values of tau, i and p), extensions.csv (hidden
extensions) and conflicts.csv. The column `premises` has the numbers of the facts that were used. The proofs are ours and nobody has
refereed them: `research/tau-extensions.md`. No published extension is an input.

EXACTNESS. The sequence  S(n, w+1) -tau-> S(n, w) -i-> Ctau(n, w) -p-> S(n-1, w+1)  of homotopy groups is exact, and the three maps do not lower
the Adams filtration (p raises it by one). So on E_infinity it is a complex, and what is left over in its homology,

    Z = ker(tau)/im(p),    Y = ker(i)/im(tau),    C = ker(p)/im(i),

cancels in pairs: a Z with a Y of the same stem (a hidden tau extension), a Y with a C (a hidden value of i), a C with a Z one stem lower (a
hidden value of p), always to a higher filtration than the map has on E_infinity. The program looks at all ways to pair them. What holds in each is
forced. A degree in which the ledger or the cofibre leaves something open may take or give any number.

SQUARES. Let m, f be two of tau, 2, eta, nu, sigma. "a goes to b by m" means here: m alpha is detected by b for EVERY alpha detected by a.
S1. If a goes to b by m and to z by f, and z goes to y by m, then f beta is detected by y for some beta detected by b: beta = m alpha.
S2. If a goes to b by m and b to c by f, then f alpha is not zero for any alpha detected by a, as m f alpha is detected by c.
"""

from __future__ import annotations

import csv
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path

import cofibre_transport as ct
from cofibre_transport import Elt, Space, Trideg
from complex_transport import RuleM, Sphere, Unknown, apply, elements, span
from hidden_extensions import Homotopy, searches
from product_transport import Products
from proof_trace import (
    Ids,
    Ledger,
    Remembered,
    fresh,
    note,
    note_ids,
    reads,
)
from replay_proofs import list_named, read_facts

# stem, filtration, weight of the class that detects the factor
SHIFT = {
    "tau": (0, 0, -1),
    "2": (0, 1, 0),
    "eta": (1, 1, 1),
    "nu": (3, 1, 2),
    "sigma": (7, 1, 4),
}
FACTORS = ("2", "eta", "nu", "sigma")
LISTED = 4  # every element of a group of at most 2^4 is looked at

type Node = tuple[str, int, int]  # Z, Y or C; stem; filtration
type Unit = tuple[Node, int]  # one dimension of a node
type Place = tuple[Trideg, int]  # a class of E_infinity: degree and normal form


def normal(space: Space, v: int) -> int:
    """The one representative of v modulo the space that has no leading bit of it."""
    for lead in sorted(space.rows, reverse=True):
        if v >> lead & 1:
            v ^= space.rows[lead]
    return v


def new_ones(vectors: Iterable[int], modulo: Space) -> list[int]:
    """Those of the vectors that are independent of `modulo` and of the ones before."""
    seen = span(modulo.rows.values())
    return [v for v in vectors if seen.add(v)]


def kernel(vectors: Sequence[int], images: Sequence[int]) -> list[int]:
    """A basis of the sums of the vectors whose images have sum zero."""
    rows: dict[int, tuple[int, int]] = {}
    out = []
    for given, image in zip(vectors, images, strict=True):
        v, w = given, image
        while w and (row := rows.get(w.bit_length())):
            v, w = v ^ row[0], w ^ row[1]
        if w:
            rows[w.bit_length()] = v, w
        else:
            out.append(v)
    return out


@dataclass
class Page:
    """E_infinity in one degree: cycles modulo targets."""

    basis: list[int] = field(default_factory=list)
    hits: Space = field(default_factory=Space)

    def normal(self, v: int) -> int:
        return normal(self.hits, v)

    def classes(self) -> list[int]:
        """Every class that is not zero."""
        return sorted({self.normal(v) for v in elements(self.basis) if v} - {0})


EMPTY = Page()


@dataclass
class Fate:
    """A basis of Ext in one degree: permanent cycles, classes with their first differential, and what is open with its pages."""

    cycles: list[int] = field(default_factory=list)
    dying: list[tuple[int, int, int]] = field(default_factory=list)
    open: list[tuple[int, set[int]]] = field(default_factory=list)


class Infinity:
    """The E_infinity pages of the sphere and of the cofibre of tau. None: something is open there."""

    def __init__(
        self,
        sphere: Sphere,
        out: Ledger,
        last: int,
        products: Products | None = None,
    ) -> None:
        """`last`: the last stem of the ledger, so E_infinity can be known one stem below."""
        self.s, self.co, self.out, self.last = sphere, sphere.co, out, last
        self.products = products
        self.fate = Remembered(self._fate, lambda: out)
        self.page = Remembered(self._page, lambda: out)
        self.cofibre = Remembered(self._cofibre, lambda: out)

    def _fate(self, deg: Trideg) -> Fate:
        """The classes in one degree, sorted by what they do; for a sum of classes with the same differential, by what the sum does."""
        n, f, w = deg
        out = Fate()
        todo: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for k, e in enumerate(self.s.basis(deg)):
            got = self.s.hidden.before(e, n + 3) or self.multiple(e)
            if got is None:
                out.open.append((1 << k, self.pages(e, n)))
            elif got[0] and not got[1]:
                out.open.append((1 << k, set(range(got[0] + 1, n + 3))))
            elif got[0]:
                todo[got[0]].append((1 << k, got[1]))
            else:
                out.cycles.append(1 << k)
        for r in sorted(todo):
            to = n - 1, f + r, w
            rows: list[tuple[int, int]] = []
            for given, value in todo[r]:
                x, v = given, value
                # another class with this value: the sum lives longer
                for y, u in rows:
                    if v ^ u < v:
                        x, v = x ^ y, v ^ u
                hit = self.s.targets(to, r)
                chosen = span([*hit.rows.values(), *(u for _, u in rows)])
                if v not in chosen:
                    rows = sorted([*rows, (x, v)], key=lambda y: -y[1])
                elif v in self.s.proved(to, r):
                    if self.permanent(deg, x):
                        out.cycles.append(x)
                    else:
                        out.open.append((x, set(range(r + 1, n + 3))))
                else:
                    out.open.append((x, set(range(r, n + 3))))
            out.dying += [(x, r, v) for x, v in rows]
        return with_sums(out, n + 2)

    def multiple(self, e: Elt) -> tuple[int, int] | None:
        """If d_r(x) = t is known and e = tau^k x is not in the ledger: d_r(e) = tau^k t, on E_r. The ledger lists only some of the
        multiples of a free class."""
        g, j = e
        if e in self.out:
            return None
        for i in reversed(range(j)):
            if (g, i) in self.s.hidden.known:
                r, deg, y = self.s.hidden.known[g, i]
                note(self.out, (g, i))
                return r, self.s.hidden.tau(deg, y, j - i)[1]
        return None

    def pages(self, e: Elt, n: int) -> set[int]:
        """The pages on which e may support a differential."""
        v = self.out.get(e)
        every = set(range(2, n + 3))
        if v is None or v.pages in ("", "all"):
            return every
        note(self.out, e)
        return every & set(map(int, v.pages.split(",")))

    def permanent(self, deg: Trideg, x: int) -> bool:
        """Is this sum proved to be a permanent cycle, or is there nothing that it could hit?"""
        if self.products is not None and self.products.permanent(deg, x):
            return True
        n, f, w = deg
        return all(
            not self.s.ext.nonzero((n - 1, f + r, w)) for r in range(2, n + 3)
        )

    def _page(self, deg: Trideg) -> Page | None:
        n, f, w = deg
        if not self.s.basis(deg):
            return EMPTY
        if not 1 <= n < self.last:
            return None
        here = self.fate(deg)
        if here.open:
            return None
        hits = Space()
        for r in range(2, f + 1):
            src = self.fate((n + 1, f - r, w))
            if any(r in pages for _, pages in src.open):
                return None
            for _, page, v in src.dying:
                if page == r and not hits.add(v):
                    return None
        return Page(new_ones(here.cycles, hits), hits)

    def _cofibre(self, deg: Trideg) -> Page | None:
        co, (n, f, w) = self.co, deg
        dim = co.dim(deg)
        if not dim:
            return EMPTY
        if n > self.last or co.unnamed.get(deg) is not None:
            return None
        if any(
            co.cycles_through.get((n + 1, f - q, w), q) < q
            for q in range(2, f + 1)
        ):
            return None
        proved = (
            co.permanent.get(deg)
            if deg in co.proved
            else co.proved_span.get(deg)
        ) or Space()
        dying = [
            src for page in co.diff.values() for src, _, _ in page.get(deg, ())
        ]
        if len(new_ones(dying, proved)) + len(proved) < dim:
            return None
        hits = span(
            v
            for q in range(2, f + 1)
            for _, v, _ in co.diff.get(q, {}).get((n + 1, f - q, w), ())
        )
        return Page(new_ones(proved.rows.values(), hits), hits)

    # the maps on E_infinity, for lists of classes; `Unknown` if a map is not known there

    def times(self, m: str, deg: Trideg, v: int) -> Place:
        """The product in Ext."""
        d = SHIFT[m]
        to = deg[0] + d[0], deg[1] + d[1], deg[2] + d[2]
        if m == "tau":
            return to, self.s.hidden.tau(deg, v, 1)[1]
        ext, h = self.s.ext, ("2", "eta", "nu", "sigma").index(m)
        basis, out = self.s.basis(deg), 0
        self.s.basis(to)
        for b in ct.bits(v):
            g, j = basis[b]
            terms = ext.products.get((h, g))
            if terms is None or any(t not in ext.torsion for t, _ in terms):
                raise Unknown("a product in Ext of the sphere")
            for t, k in terms:
                order = ext.torsion[t]
                if order is None or j + k < order:
                    out ^= 1 << ext.index[t, j + k][1]
        return to, out

    def left_over(self, node: Node, w: int) -> list[int] | None:
        """A basis of Z, Y or C, as classes; None if it is not known. Z is in weight w + 1, the others in weight w."""
        kind, n, f = node
        try:
            return {"Z": self._z, "Y": self._y, "C": self._c}[kind](n, f, w)
        except Unknown:
            return None

    def _z(self, n: int, f: int, w: int) -> list[int] | None:
        here, there = self.page((n, f, w + 1)), self.page((n, f, w))
        if here is not None and not here.basis:
            return []
        above = self.cofibre((n + 1, f - 1, w))
        if here is None or there is None or above is None:
            return None
        images = [
            there.normal(self.s.hidden.tau((n, f, w + 1), v, 1)[1])
            for v in here.basis
        ]
        modulo = span(here.hits.rows.values())
        columns = self.s.p((n + 1, f - 1, w))
        for v in above.basis:
            modulo.add(apply(columns, v))
        return new_ones(kernel(here.basis, images), modulo)

    def _y(self, n: int, f: int, w: int) -> list[int] | None:
        here = self.page((n, f, w))
        if here is not None and not here.basis:
            return []
        source, there = self.page((n, f, w + 1)), self.cofibre((n, f, w))
        if here is None or source is None or there is None:
            return None
        columns = self.s.i((n, f, w))
        images = [there.normal(apply(columns, v)) for v in here.basis]
        modulo = span(here.hits.rows.values())
        for v in source.basis:
            modulo.add(self.s.hidden.tau((n, f, w + 1), v, 1)[1])
        return new_ones(kernel(here.basis, images), modulo)

    def _c(self, n: int, f: int, w: int) -> list[int] | None:
        here = self.cofibre((n, f, w))
        if here is not None and not here.basis:
            return []
        source, there = self.page((n, f, w)), self.page((n - 1, f + 1, w + 1))
        if here is None or source is None or there is None:
            return None
        columns, i = self.s.p((n, f, w)), self.s.i((n, f, w))
        images = [there.normal(apply(columns, v)) for v in here.basis]
        modulo = span(here.hits.rows.values())
        for v in source.basis:
            modulo.add(apply(i, v))
        return new_ones(kernel(here.basis, images), modulo)


def goes_to(a: Node, b: Node) -> bool:
    """May something of a cancel with something of b, a being the source of the map?"""
    kinds = a[0] + b[0]
    if kinds in ("ZY", "YC"):
        return a[1] == b[1] and b[2] > a[2]
    return kinds == "CZ" and b[1] == a[1] - 1 and b[2] > a[2] + 1


class Pairing:
    """The left-overs of one weight, joined where they may cancel."""

    def __init__(self, sizes: dict[Node, int | None]) -> None:
        """`None`: not known, so any number."""
        self.sizes = {k: v for k, v in sizes.items() if v != 0}
        by_stem = defaultdict(list)
        for a in self.sizes:
            by_stem[a[0], a[1]].append(a)
        self.edges = {
            (a, b)
            for a in self.sizes
            for key in (("Y", a[1]), ("C", a[1]), ("Z", a[1] - 1))
            for b in by_stem.get(key, ())
            if goes_to(a, b)
        }

    def parts(self) -> Iterator[set[Node]]:
        """The connected parts; an unknown node joins nothing, as it can serve every neighbour at once."""
        near = defaultdict(set)
        for a, b in self.edges:
            near[a].add(b)
            near[b].add(a)
        seen: set[Node] = set()
        for start, size in self.sizes.items():
            if start in seen or size is None:
                continue
            part, todo = {start}, [start]
            while todo:
                for b in near[todo.pop()]:
                    if b not in part:
                        part.add(b)
                        if self.sizes[b] is not None:
                            todo.append(b)
            seen |= {a for a in part if self.sizes[a] is not None}
            yield part

    def possible(
        self, part: set[Node], without: Iterable[tuple[Node, Node]] = ()
    ) -> bool:
        """Can everything in this part cancel, without these pairs?

        The graph has two sides. If one matching covers all that must be covered on one side, and another all on the other side, then
        one matching covers both (Mendelsohn and Dulmage), so the sides are tried one after the other.
        """
        gone = set(without)
        near = defaultdict(list)
        for a, b in self.edges:
            if (a, b) not in gone and a in part and b in part:
                near[a].append(b)
                near[b].append(a)

        # the order of the sequence is C(n), Z(n-1), Y(n-1), C(n-1): the sides alternate along it
        sides: tuple[list[Unit], list[Unit]] = [], []
        for a in sorted(part):
            size = self.sizes[a]
            sides[("ZYC".index(a[0]) + a[1]) % 2].extend(
                (a, k) for k in range(size or 0)
            )
        return all(self.covers(units, near) for units in sides)

    def covers(self, units: list[Unit], near: dict[Node, list[Node]]) -> bool:
        """Is there a matching that covers these units?"""
        taken: dict[Unit, Unit] = {}

        def find(unit: Unit, seen: set[Unit]) -> bool:
            for b in near[unit[0]]:
                size = self.sizes[b]
                if size is None:
                    return True
                for other in ((b, k) for k in range(size)):
                    if other in seen:
                        continue
                    seen.add(other)
                    if other not in taken or find(taken[other], seen):
                        taken[other] = unit
                        return True
            return False

        return all(find(unit, set()) for unit in units)

    def forced(self, part: set[Node]) -> list[tuple[Node, Node]]:
        """The pairs that occur in every way to cancel."""
        return sorted(
            (a, b)
            for a, b in self.edges
            if a in part
            and b in part
            and self.sizes[a] is not None
            and self.sizes[b] is not None
            and not self.possible(part, [(a, b)])
        )


@dataclass(frozen=True)
class Extension:
    factor: str
    source: Place
    targets: tuple[Place, ...]  # the classes that may detect the product
    every: bool  # for every element that the source detects, not only for some
    rule: str
    premises: Ids


class Extensions:
    """Hidden extensions, closed under the two rules on squares."""

    def __init__(self, inf: Infinity) -> None:
        self.inf, self.out = inf, inf.out
        self.known: dict[tuple[str, Place], Extension] = {}
        self.conflicts: list[tuple[str, Ids]] = []
        self.exact: list[tuple[str, Place, Place | None, Ids]] = []
        self.tally: Counter[str] = Counter()

    def conflict(self, text: str, ids: Ids) -> None:
        self.conflicts.append((text, ids))

    # exactness

    def exactness(self, w: int) -> None:
        """Everything in the chain of groups of weight w and w + 1."""
        inf, last = self.inf, self.inf.last
        sizes: dict[Node, int | None] = {}
        found: dict[Node, list[int]] = {}
        why: dict[Node, Ids] = {}
        for n in range(1, min(last, 2 * w + 3) + 1):
            for f in range(n + 3):
                for kind in "ZYC":
                    node = kind, n, f
                    fresh(self.out)
                    got = inf.left_over(node, w)
                    why[node] = reads(self.out)
                    sizes[node] = None if got is None else len(got)
                    found[node] = got or []
        graph = Pairing(sizes)
        for part in graph.parts():
            known = [a for a in part if graph.sizes[a] is not None]
            ids = frozenset().union(*(why[a] for a in part))
            if not graph.possible(part):
                self.conflict(
                    f"weight {w}: nothing cancels {sorted(known)}", ids
                )
                continue
            forced = graph.forced(part)
            for a, b in forced:
                self.pair(a, b, w, found, graph, ids)
            self.tally["left over"] += sum(graph.sizes[a] or 0 for a in known)
            self.tally["forced pairs"] += len(forced)

    def pair(
        self,
        a: Node,
        b: Node,
        w: int,
        found: dict[Node, list[int]],
        graph: Pairing,
        ids: Ids,
    ) -> None:
        kind = {"ZY": "tau", "YC": "i", "CZ": "p"}[a[0] + b[0]]
        one = len(found[a]) == len(found[b]) == 1
        source = (a[1], a[2], w + (a[0] == "Z")), found[a][0]
        target = (b[1], b[2], w + (b[0] == "Z")), found[b][0]
        self.exact.append((kind, source, target if one else None, ids))
        if kind != "tau" or not one:
            return
        fresh(self.out)
        note_ids(self.out, ids)
        every = self.no_crossing_of_tau(a, b, w, graph)
        page = self.inf.page(target[0])
        here = self.inf.page(source[0])
        assert page is not None and here is not None
        ext = Extension(
            "tau",
            (source[0], here.normal(source[1])),
            ((target[0], page.normal(target[1])),),
            every,
            "exactness",
            reads(self.out),
        )
        self.known["tau", ext.source] = ext

    def no_crossing_of_tau(
        self, a: Node, b: Node, w: int, graph: Pairing
    ) -> bool:
        """Does tau take no class above a to a filtration up to that of b?"""
        for f in range(a[2] + 1, b[2] + 1):
            deg = a[1], f, w + 1
            here, there = self.inf.page(deg), self.inf.page((a[1], f, w))
            if here is None or there is None:
                return False
            if ("Z", a[1], f) in graph.sizes:
                return False
            if any(
                there.normal(self.inf.s.hidden.tau(deg, v, 1)[1])
                for v in here.basis
            ):
                return False
        return True

    # what the homotopy of the cofibre forces: research/hidden-extensions.md, section 1

    def from_cofibre(self, homotopy: Homotopy) -> None:
        sphere = homotopy.sphere
        sphere.learn(self.out, set())
        for s in searches(
            homotopy.groups, homotopy.maps, homotopy.boundaries, sphere
        ):
            for degree, x, found in s.bottom():
                if not found or not sphere.permanent(degree, x):
                    continue
                page = self.inf.page(degree)
                if page is None:
                    continue
                source = degree, page.normal(self.vector(degree, x))
                targets = []
                for to, y in found:
                    end = self.inf.page(to)
                    v = self.vector(to, y)
                    targets.append((to, end.normal(v) if end else v))
                self.add(
                    Extension(
                        s.factor,
                        source,
                        tuple(dict.fromkeys(targets)),
                        True,
                        "Ctau",
                        reads(self.out),
                    )
                )

    def vector(self, deg: Trideg, x: Iterable[tuple[int, int]]) -> int:
        basis = self.inf.s.basis(deg)
        return sum(1 << basis.index(((deg[0], deg[1], g), j)) for g, j in x)

    # squares

    def goes(self, m: str, a: Place) -> Place | str | None:
        """Where a goes by m, for every element. "zero": the product in E_infinity is zero, and nothing more is known; None: nothing known."""
        try:
            to, v = self.inf.times(m, *a)
        except Unknown:
            return None
        if not v:
            v, known = 0, self.known.get((m, a))
        else:
            page = self.inf.page(to)
            if page is None:
                return None
            v, known = page.normal(v), self.known.get((m, a))
        if v:
            return to, v
        if known and known.every and len(known.targets) == 1:
            note_ids(self.out, known.premises)
            return known.targets[0]
        return "zero"

    def add(self, x: Extension) -> bool:
        old = self.known.get((x.factor, x.source))
        if old is None:
            self.known[x.factor, x.source] = x
            return True
        both = [t for t in old.targets if t in x.targets]
        if old.every and x.every and not both:
            self.conflict(
                f"{x.factor} on {self.name(x.source)}: "
                f"{self.names(old.targets)} by {old.rule}, "
                f"{self.names(x.targets)} by {x.rule}",
                old.premises | x.premises,
            )
            return False
        better = (x.every, -len(x.targets)) > (old.every, -len(old.targets))
        if better:
            self.known[x.factor, x.source] = x
        return better

    def close(self) -> None:
        """Apply S1 and S2 until nothing new comes."""
        places = [
            (deg, v)
            for deg in list(self.inf.s.ext.basis)
            if 1 <= deg[0] < self.inf.last and deg[2] >= deg[0] // 2 - 1
            for page in [self.inf.page(deg)]
            if page is not None and 0 < len(page.basis) <= LISTED
            for v in page.classes()
        ]
        again = True
        while again:
            again = False
            for a in places:
                for m in SHIFT:
                    for f in SHIFT:
                        if m != f:
                            again |= self.square(a, m, f)

    def square(self, a: Place, m: str, f: str) -> bool:
        fresh(self.out)
        self.inf.page(a[0])
        b = self.goes(m, a)
        if b is None or isinstance(b, str):
            return False
        z, y2 = self.goes(f, a), self.goes(f, b)
        if y2 is None or z is None:
            return False
        if isinstance(z, str):
            return not isinstance(y2, str) and self.divided(a, m, f, y2)
        y = self.goes(m, z)
        if y is None or isinstance(y, str):
            return False
        if isinstance(y2, str):
            return self.add(
                Extension(
                    f,
                    b,
                    (y,),
                    self.no_crossing(f, b[0], y[0][1]),
                    f"square with {m}",
                    reads(self.out),
                )
            )
        if y != y2:
            self.conflict(
                f"{m} and {f} on {self.name(a)}: {self.name(y)} one way, "
                f"{self.name(y2)} the other",
                reads(self.out),
            )
        return False

    def divided(self, a: Place, m: str, f: str, c: Place) -> bool:
        """S2: the classes w that may detect f alpha, as m f alpha is detected by c."""
        d, (n, g, w) = SHIFT[f], a[0]
        targets = []
        for k in range(g + d[1] + 1, c[0][1] - SHIFT[m][1] + 1):
            deg = n + d[0], k, w + d[2]
            if not self.inf.s.basis(deg):
                continue
            page = self.inf.page(deg)
            if page is None or len(page.basis) > LISTED:
                return False
            for v in page.classes():
                to = self.goes(m, (deg, v))
                if isinstance(to, tuple) and to != c:
                    continue
                targets.append((deg, v))
        if not targets:
            self.conflict(
                f"{f} on {self.name(a)} is not zero, as {m} times it is "
                f"{self.name(c)}, and no class detects it",
                reads(self.out),
            )
            return False
        return self.add(
            Extension(
                f,
                a,
                tuple(targets),
                True,
                f"divided by {m}",
                reads(self.out),
            )
        )

    def no_crossing(self, f: str, deg: Trideg, end: int) -> bool:
        """Is there no class above `deg` whose product with f could have filtration up to `end`?"""
        for k in range(deg[1] + 1, end - SHIFT[f][1] + 1):
            page = self.inf.page((deg[0], k, deg[2]))
            if page is None or page.basis:
                return False
        return True

    # output

    def name(self, x: Place) -> str:
        return (
            ct.describe(self.inf.s.ext, *x)
            or f"0 in {'.'.join(map(str, x[0]))}"
        )

    def names(self, xs: Iterable[Place]) -> str:
        return " | ".join(self.name(x) for x in xs)

    def cofibre_name(self, x: Place) -> str:
        basis = self.inf.co.basis[x[0]]
        return " + ".join(
            f"{x[0][0]}.{x[0][1]}.{basis[b]}" for b in ct.bits(x[1])
        )

    def write(self, folder: Path) -> None:
        folder.mkdir(parents=True, exist_ok=True)
        with (folder / "exactness.csv").open("w", newline="") as fh:
            out = csv.writer(fh)
            head = "map stem filtration weight source target_filtration target premises"
            out.writerow(head.split())
            for kind, a, b, why in sorted(self.exact, key=lambda r: r[:2]):
                say = self.cofibre_name if kind == "p" else self.name
                end = self.cofibre_name if kind == "i" else self.name
                out.writerow(
                    [
                        *(kind, *a[0], say(a)),
                        *((b[0][1], end(b)) if b else ("", "")),
                        numbers(why),
                    ]
                )
        with (folder / "extensions.csv").open("w", newline="") as fh:
            out = csv.writer(fh)
            head = "factor stem filtration weight source targets every rule premises"
            out.writerow(head.split())
            for x in sorted(
                self.known.values(), key=lambda x: (x.factor, x.source)
            ):
                out.writerow(
                    [
                        *(x.factor, *x.source[0], self.name(x.source)),
                        self.names(x.targets),
                        "yes" if x.every else "",
                        *(x.rule, numbers(x.premises)),
                    ]
                )
        with (folder / "conflicts.csv").open("w", newline="") as fh:
            out = csv.writer(fh)
            out.writerow(["conflict", "premises"])
            out.writerows([text, numbers(why)] for text, why in self.conflicts)


def with_sums(fate: Fate, last: int) -> Fate:
    """The open classes with the pages of their sums.

    If x and y both support a differential on page r, their values can agree, and then x + y lives longer. So an open class that may
    support d_r beside another class that does or may gets every later page too.
    """
    wide = []
    for k, (x, pages) in enumerate(fate.open):
        others = {r for _, r, _ in fate.dying}
        others.update(*(q for j, (_, q) in enumerate(fate.open) if j != k))
        both = pages & others
        wide.append(
            (x, pages | set(range(min(both), last + 1)) if both else pages)
        )
    return replace(fate, open=wide)


def numbers(ids: Ids) -> str:
    return " ".join(map(str, sorted(ids)))


def ledger_of(path: Path) -> Ledger:
    """The ledger as the run left it, with the numbers of its facts."""
    out = Ledger()
    out.facts = read_facts(path)
    for f in out.facts:
        if f.kind == "verdict":
            dict.__setitem__(out, f.elt, f.verdict)
            out.at[f.elt] = f.id
    return out


def main() -> None:
    ap = ct.arguments(RuleM)
    ap.description = (__doc__ or "").splitlines()[0]
    ap.add_argument("--facts", type=Path, required=True)
    args = ap.parse_args()
    ext, co, maps, above = ct.read_inputs(args, True)
    sphere = Sphere(ext, co, maps)
    out = ledger_of(args.facts)
    list_named(out.facts, sphere.rules)
    sphere.know(out, args.max_stem)
    products = None
    if args.products:
        products = Products(args.products, sphere, above)
        products.learn(out, args.max_stem)
    found = Extensions(Infinity(sphere, out, args.max_stem, products))
    for w in range(1, args.max_stem + 2):
        found.exactness(w)
    if args.groups:
        found.from_cofibre(Homotopy(args.groups, args.groups_cofibre))
    found.close()
    print("exactness:", dict(found.tally))
    print("values:", dict(Counter(x[0] for x in found.exact)))
    rules = Counter((x.factor, x.rule) for x in found.known.values())
    for (factor, rule), n in sorted(rules.items()):
        print(f"  {factor}, {rule}: {n}")
    if args.out:
        found.write(args.out)
    if found.conflicts:
        for text, _ in found.conflicts[:20]:
            print("conflict:", text)
        sys.exit(f"{len(found.conflicts)} conflicts, not resolved")


if __name__ == "__main__":
    main()
