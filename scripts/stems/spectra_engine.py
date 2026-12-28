"""Differentials of several spectra at once: the rules. The tables are read by `spectra_tables.py`; the plan is `research/several-spectra-plan.md`.

What is known about a class x of E_2 of a spectrum X, for every x of a degree and not only for a basis:

    life   x survives to E_r
    end    x does not survive to E_(r+1)
    cell   if x survives to E_r, then every y in E_2 that represents d_r(x) lies in a stated set C_r(x)

and about a degree T of targets, B_r being the group of all classes hit by differentials shorter than d_r:

    hit    y lies in B_r
    may    B_r lies in a stated set
    exact  d_r(x + c) = y for some permanent cycle c, and y itself, not only up to B_r. The triangle needs this, and gives it again

The representatives of d_r(x) are a coset of B_r. So d_r(x) = 0 if and only if all of them lie in B_r, if and only if 0 is one of them.
Nothing here is a statement about a basis, and what is not known is a set that is too large, never a zero.

RULES. Each only makes a set smaller, a life longer or an end earlier.

    pull      f: X -> Y a map: f takes representatives of d_r(x) to representatives of d_r(f x)
    push      the same read the other way: C_r(f x) lies in f(C_r(x)) + B_r if x survives to E_r; if f x = 0 then f(d_r x) is hit
    sum       d_r is linear
    square    a value is a permanent cycle, and one more hit does not change it
    page      the definition of the next page
    target    what is hit is a permanent cycle
    triangle  A -f-> B -g-> C -p-> A: d_r(x) = p(z) and d_s(z) = g(w) give d_(r+s-1)(f x) = w, if nothing crosses
    leibniz   A -f-> B -g-> C -p-> A: what d_r(x) = v and the differentials on the z over v say about f(x), about v, and about z
    pairing   d_r(u z) = d_r(u) z + u d_r(z)
    product   d_r(y x) = d_r(y) x + y d_r(x), y and x in the sphere, neither of them a permanent cycle
    axiom     an input: classical deaths, and published theorems
    outside   an argument that is no rule here, with what it read as premises; the engine asks for these when nothing else is new

A map may be a product by a permanent cycle; then the fact that it is one is a premise. The conditions of `product` are in
`research/stems-procedure.md` §11. Every fact has a number and the numbers of its
premises, and `replay` derives it again from these alone. All rules but `triangle`, `leibniz` and `pairing` are the definition of a map of
spectral sequences; the proof of `triangle` is ours and in `research/tau-multiples.md`, that of `leibniz` is ours and in
`research/several-spectra-plan.md` §10. It is the Generalized Leibniz Rule and the Generalized Mahowald Trick of Lin, Wang and Xu
(arXiv 2412.10879, Theorems 6.1 and 6.12) read together and for sets of values: what they exclude as a crossing is here one more value.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, field
from functools import partial

from cofibre_transport import Space, bits
from proof_trace import Span

INF = 10**6
WIDE = 12  # no group of more than 2^12 elements is listed

type Deg = tuple[int, int, int]  # stem, filtration, weight
type Shift = tuple[int, int, int]


def plus(a: Deg, b: Shift, sign: int = 1) -> Deg:
    return a[0] + sign * b[0], a[1] + sign * b[1], a[2] + sign * b[2]


def target(deg: Deg, r: int) -> Deg:
    return deg[0] - 1, deg[1] + r, deg[2]


def members(mask: int) -> Iterator[int]:
    """A set of vectors is a number: bit v is set if the vector v is in it."""
    return bits(mask)


def moved(mask: int, by: int) -> int:
    """The set mask + by."""
    if not by:
        return mask
    return sum(1 << (v ^ by) for v in bits(mask))


def has(mask: int, v: int) -> bool:
    return bool(mask >> v & 1)


def added(a: int, b: int) -> int:
    """All sums of an element of a and one of b."""
    if a.bit_count() < b.bit_count():
        a, b = b, a
    out = 0
    for v in bits(b):
        out |= moved(a, v)
    return out


def image(columns: Sequence[int], v: int) -> int:
    out = 0
    for b in bits(v):
        out ^= columns[b]
    return out


@dataclass(frozen=True, slots=True)
class Fact:
    id: int
    kind: str  # life, end, cell, hit, may, exact
    spectrum: str
    deg: Deg
    x: int  # the vector; 0 for `may`
    page: int
    value: int  # the set for cell and may
    rule: str
    args: tuple[object, ...]
    premises: tuple[int, ...]


class Values:
    """The possible representatives of one d_r: value + space, everything, or nothing if the class is gone before E_r."""

    def __init__(self, value: int, space: Space | None, gone: bool = False):
        self.value, self.space, self.gone = value, space, gone

    def __contains__(self, v: int) -> bool:
        return not self.gone and (
            self.space is None or v ^ self.value in self.space
        )


class Table:
    """A spectrum whose differentials are read from a table, as far as the table goes."""

    def __init__(self, name: str) -> None:
        self.name = name
        self.dims: dict[Deg, int] = {}
        self.last = -1  # no stem above it is in the table
        # source, page (0: none), target, the last page about which the row speaks
        self.rows: dict[Deg, list[tuple[int, int, int, int]]] = defaultdict(
            list
        )
        self.not_complete: set[Deg] = set()
        self._full: dict[Deg, int] = {}
        self._first: dict[tuple[Deg, int], tuple[int, int, int] | None] = {}
        self._high: dict[tuple[Deg, int], Space | None] = {}

    def dim(self, deg: Deg) -> int | None:
        return self.dims.get(deg, 0) if deg[0] <= self.last else None

    def through(self, deg: Deg) -> int:
        """The last page through which every differential out of this degree is known."""
        if deg not in self._full:
            d, rows = self.dim(deg), self.rows.get(deg, [])
            span = Space()
            for r in rows:
                span.add(r[0])
            self._full[deg] = (
                INF
                if d == 0
                else 1
                if d is None or len(span) < d or deg in self.not_complete
                else min(r[3] for r in rows)
            )
        return self._full[deg]

    def high(self, deg: Deg, r: int) -> Space | None:
        """A space that contains B_r, None for the whole group."""
        key = deg, r
        if key not in self._high:
            out: Space | None = Space()
            for q in range(2, r):
                src = deg[0] + 1, deg[1] - q, deg[2]
                if src[1] < 0:
                    break
                if self.through(src) < q:
                    out = None
                    break
                for _, page, y, _ in self.rows.get(src, ()):
                    if page == q and out is not None:
                        out.add(y)
            self._high[key] = out
        return self._high[key]

    def first(self, deg: Deg, x: int) -> tuple[int, int, int] | None:
        """The first differential on x and its value, or 0, 0; and the last page about which this is known."""
        key = deg, x
        if key not in self._first:
            rows = self.rows.get(deg, [])
            rest, used = x, 0
            basis: dict[int, tuple[int, int]] = {}
            for k, row in enumerate(rows):
                v, by = row[0], 1 << k
                while v and v.bit_length() in basis:
                    a = basis[v.bit_length()]
                    v, by = v ^ a[0], by ^ a[1]
                if v:
                    basis[v.bit_length()] = v, by
            while rest and rest.bit_length() in basis:
                a = basis[rest.bit_length()]
                rest, used = rest ^ a[0], used ^ a[1]
            if rest:
                self._first[key] = None
            else:
                parts = [rows[k] for k in bits(used)]
                last = min((p[3] for p in parts), default=INF)
                page = min((p[1] for p in parts if p[1]), default=0)
                value = 0
                for p in parts:
                    value ^= p[2] if p[1] == page else 0
                self._first[key] = (
                    (page, value, INF) if 0 < page <= last else (0, 0, last)
                )
        return self._first[key]

    def life(self, deg: Deg, x: int) -> int:
        found = self.first(deg, x)
        if found is None:
            return 2
        page, _, last = found
        return page or (INF if last == INF else last + 1)

    def end(self, deg: Deg, x: int) -> int:
        """x is gone after this page, if its value there is not hit before."""
        found = self.first(deg, x)
        if found is None or not found[0]:
            return INF
        high = self.high(target(deg, found[0]), found[0])
        return INF if high is None or found[1] in high else found[0]

    def values(self, deg: Deg, x: int, r: int) -> Values:
        high = self.high(target(deg, r), r)
        if not x:
            return Values(0, high)
        if self.end(deg, x) < r:
            return Values(0, None, gone=True)
        found = self.first(deg, x)
        if found is None:
            return Values(0, None)
        page, value, last = found
        if page:
            if r > page:
                return Values(0, None)
            return Values(value if r == page else 0, high)
        return Values(0, high if r <= last else None)

    # The same questions as to a spectrum that is studied; the answers are sets, and need no premise.

    def full(self, deg: Deg) -> int:
        return (1 << (1 << (self.dim(deg) or 0))) - 1

    def high_set(self, deg: Deg, r: int) -> int:
        return coset(0, self.high(deg, r), self.full(deg))

    def cell(self, deg: Deg, x: int, r: int) -> int:
        found = self.values(deg, x, r)
        if found.gone:
            return 0
        return coset(found.value, found.space, self.full(target(deg, r)))


def coset(v: int, space: Space | None, full: int) -> int:
    """The set v + space; `full` if the space is not known."""
    if space is None:
        return full
    out = 1 << v
    for row in space.rows.values():
        out |= moved(out, row)
    return out


@dataclass(slots=True)
class State:
    """What is known about one class: life and end with the numbers of their facts, and the cells."""

    life: int = 2
    life_id: int = 0
    end: int = INF
    end_id: int = 0
    cells: dict[int, tuple[int, int]] = field(default_factory=dict)


class Spectrum:
    """A spectrum whose differentials are to be found."""

    def __init__(
        self, name: str, dim: Callable[[Deg], int | None], engine: Engine
    ) -> None:
        self.name, self._dim, self.engine = name, dim, engine
        self.dims: dict[Deg, int | None] = {}
        self.states: dict[tuple[Deg, int], State] = {}
        self.hits: dict[Deg, list[tuple[int, int, int]]] = defaultdict(list)
        self.spans: dict[Deg, dict[int, Span]] = defaultdict(dict)
        self.pages_of: dict[Deg, list[int]] = {}
        self.exact: dict[tuple[Deg, int], dict[int, tuple[int, int]]] = {}
        # with the version of the line of sources for which it was found
        self.highs: dict[tuple[Deg, int], tuple[int, int, int]] = {}
        self.version: dict[tuple[int, int], int] = defaultdict(int)

    def dim(self, deg: Deg) -> int | None:
        if deg not in self.dims:
            d = self._dim(deg)
            self.dims[deg] = None if d is not None and d > WIDE else d
        return self.dims[deg]

    def full(self, deg: Deg) -> int:
        d = self.dim(deg)
        assert d is not None
        return (1 << (1 << d)) - 1

    def state(self, deg: Deg, x: int) -> State:
        return self.states.get((deg, x)) or self.states.setdefault(
            (deg, x), State()
        )

    def life(self, deg: Deg, x: int) -> int:
        if not x:
            return INF
        s = self.state(deg, x)
        self.engine.note(s.life_id)
        return s.life

    def end(self, deg: Deg, x: int) -> int:
        if not x:
            return INF
        s = self.state(deg, x)
        self.engine.note(s.end_id)
        return s.end

    def cell(self, deg: Deg, x: int, r: int) -> int:
        """The set of possible representatives, 0 if x is gone."""
        if not x:
            return self.high(target(deg, r), r)
        s = self.state(deg, x)
        if s.end < r:
            self.engine.note(s.end_id)
            return 0
        if r < s.life:  # d_r(x) = 0
            self.engine.note(s.life_id)
            return self.high(target(deg, r), r)
        found = s.cells.get(r)
        if found is None:
            return self.full(target(deg, r))
        self.engine.note(found[1])
        return found[0]

    def low(self, deg: Deg, r: int) -> Span:
        """What is proved to lie in B_r."""
        spans = self.spans[deg]
        if r not in spans:
            span = Span()
            for y, page, number in self.hits.get(deg, ()):
                if page <= r:
                    span.add(y, frozenset((number,)))
            spans[r] = span
        return spans[r]

    def high(self, deg: Deg, r: int) -> int:
        """A set that contains B_r."""
        if not self.dim(deg):
            return 1
        if r <= 2:
            return 1
        line = deg[0] + 1, deg[2]
        key = deg, r
        found = self.highs.get(key)
        now = self.version[line]
        if found is None or found[2] != now:
            found = self.engine.study_high(self, deg, r, now, found)
            self.highs[key] = found
        self.engine.note(found[1])
        return found[0]

    high_set = high


@dataclass
class Map:
    """A map of spectral sequences that raises the degree by `shift`. `columns` gives its matrix in a degree, None if it is not known."""

    name: str
    source: Spectrum | Table
    to: Spectrum | Table
    shift: Shift
    columns: Callable[[Deg], Sequence[int] | None]
    # a product by a class of this spectrum: a map of spectral sequences only if the class is a permanent cycle
    by: tuple[Spectrum, Deg, int] | None = None
    # basis vectors whose image is known up to a space only
    loose: Callable[[Deg], tuple[int, Space]] | None = None
    tables: dict[Deg, list[int] | None] = field(default_factory=dict)
    inverse: dict[Deg, dict[int, list[int]] | None] = field(
        default_factory=dict
    )

    def table(self, deg: Deg) -> list[int] | None:
        """The image of every vector."""
        if deg not in self.tables:
            d, e = self.source.dim(deg), self.to.dim(plus(deg, self.shift))
            columns = (
                None
                if d is None or e is None
                else [0] * d
                if not e or not d
                else self.columns(deg)
            )
            if columns is None:
                self.tables[deg] = None
            else:
                out = [0]
                for c in columns:
                    out += [v ^ c for v in out]
                self.tables[deg] = out
        return self.tables[deg]

    def over(self, deg: Deg) -> dict[int, list[int]]:
        """The vectors over each vector of the target in this degree, where the map is known exactly."""
        if deg not in self.inverse:
            src = plus(deg, self.shift, -1)
            table = self.table(src) if src[1] >= 0 else None
            if table is None or (self.loose and self.loose(src)[0]):
                self.inverse[deg] = None
            else:
                out: dict[int, list[int]] = defaultdict(list)
                for x, y in enumerate(table):
                    if x:
                        out[y].append(x)
                self.inverse[deg] = dict(out)
        return self.inverse[deg] or {}

    def about(self, deg: Deg, x: int) -> list[int]:
        """What the image of x may differ by."""
        if self.loose is None:
            return [0]
        which, space = self.loose(deg)
        if not which & x:
            return [0]
        out = [0]
        for row in space.rows.values():
            out += [v ^ row for v in out]
        return out


@dataclass
class Triangle:
    """A -f-> B -g-> C -p-> A, a cofibre sequence, p of degree -1 on stems. The rule `triangle` asks for A = B."""

    f: Map
    g: Map
    p: Map

    def turned(self) -> list[Triangle]:
        """The same cofibre sequence, begun at each of its three maps."""
        f, g, p = self.f, self.g, self.p
        return [self, Triangle(g, p, f), Triangle(p, f, g)]


@dataclass
class Origin:
    """One possible d_r(x), a coset of what is known to be hit; and for each v in it what has become of f(x)."""

    r: int
    coset: list[int]
    # f(x) may still be alive with nothing seen of v; it may be alive, and v says no more; v is possible
    waits: set[int]
    free: set[int] = field(default_factory=set)
    possible: set[int] = field(default_factory=set)
    # what d_(r+j)(f x) may be, by v and j
    seen: dict[tuple[int, int], int] = field(default_factory=dict)
    # the z over v
    over: dict[int, tuple[Deg, list[int]] | None] = field(default_factory=dict)


@dataclass
class Pairing:
    """M ^ M -> S for a spectrum M with maps j: S -> M and q: M -> S, by <j(y), z> = y q(z)."""

    j: Map
    q: Map


@dataclass(frozen=True)
class Dispute:
    spectrum: str
    deg: Deg
    x: int
    text: str
    premises: tuple[int, ...]


class Engine:
    def __init__(self) -> None:
        self.spectra: dict[str, Spectrum] = {}
        self.maps: list[Map] = []
        self.out_of: dict[str, list[Map]] = defaultdict(list)
        self.into: dict[str, list[Map]] = defaultdict(list)
        self.triangles: list[Triangle] = []
        # cofibre sequences for the rule `leibniz`, each in the three ways to begin it
        self.cofibres: list[Triangle] = []
        self.pairings: list[Pairing] = []
        # products by a class of S, by name, with this class
        self.factors: dict[str, tuple[Map, Deg, int]] = {}
        # the product by any class of S that is a sum of products of the factors: (degree, class) -> the map, None if there is none
        self.multiple: Callable[[Deg, int], Map | None] = lambda *_: None
        # the classes y tried in the rule `product`, and the degrees they are taken from
        self.active: dict[tuple[Deg, int], Map] = {}
        self.candidates: list[Deg] = []
        self.seen: dict[tuple[Deg, int], int] = {}
        # life and end given from outside: (spectrum, degree, x) -> pages
        self.given: Callable[[str, Deg, int], tuple[int, int]] = lambda *_: (
            2,
            INF,
        )
        self.outside: list[Callable[[], None]] = []
        self.facts: list[Fact] = []
        self.disputes: list[Dispute] = []
        self.reads: set[int] = set()
        self.rule: tuple[str, tuple[object, ...]] = "", ()
        self.dirty: set[tuple[str, int, int]] = set()
        self.on = True  # off while a fact is replayed
        # what a rule read when it was last tried: it is not tried again before that changes
        self.stamps: dict[tuple[str, str, Deg], tuple[int, ...]] = {}

    # What there is

    def spectrum(self, name: str, dim: Callable[[Deg], int | None]) -> Spectrum:
        self.spectra[name] = Spectrum(name, dim, self)
        return self.spectra[name]

    def add(self, f: Map) -> Map:
        self.maps.append(f)
        self.out_of[f.source.name].append(f)
        self.into[f.to.name].append(f)
        return f

    # Facts

    def note(self, number: int) -> None:
        if number:
            self.reads.add(number)

    def begin(self, rule: str, *args: object) -> None:
        self.rule, self.reads = (rule, args), set()

    def new(
        self, kind: str, sp: Spectrum, deg: Deg, x: int, page: int, value: int
    ) -> int:
        number = len(self.facts) + 1
        self.facts.append(
            Fact(
                number,
                kind,
                sp.name,
                deg,
                x,
                page,
                value,
                *self.rule,
                tuple(sorted(self.reads)),
            )
        )
        return number

    def dispute(self, sp: Spectrum, deg: Deg, x: int, text: str) -> None:
        if all(
            (d.spectrum, d.deg, d.x) != (sp.name, deg, x) for d in self.disputes
        ):
            self.disputes.append(
                Dispute(sp.name, deg, x, text, tuple(sorted(self.reads)))
            )

    def changed(self, sp: Spectrum, deg: Deg) -> None:
        """Something is new in this degree: the lines that may read it are to be studied again."""
        n, _, w = deg
        sp.version[n, w] += 1
        if not self.on:
            return
        self.dirty |= {(sp.name, n, w), (sp.name, n + 1, w)}
        for f in self.out_of[sp.name]:
            self.dirty.add((f.to.name, n + f.shift[0], w + f.shift[2]))
        for f in self.into[sp.name]:
            self.dirty.add((f.source.name, n - f.shift[0], w - f.shift[2]))
        for t in self.cofibres:
            if t.p.source is sp:  # x with d(x) = p(z), z being here
                a, b = n + t.p.shift[0] + 1, w + t.p.shift[2]
                self.dirty.add((t.f.source.name, a, b))

    def set_life(self, sp: Spectrum, deg: Deg, x: int, page: int) -> None:
        """x survives to E_page."""
        s = sp.state(deg, x)
        if not x or page <= s.life:
            return
        if page > s.end:
            self.note(s.end_id)
            self.dispute(
                sp, deg, x, f"survives to E_{page}, yet gone after {s.end}"
            )
            return
        s.life, s.life_id = page, self.new("life", sp, deg, x, page, 0)
        self.changed(sp, deg)

    def set_end(self, sp: Spectrum, deg: Deg, x: int, page: int) -> None:
        """x does not survive to E_(page + 1)."""
        s = sp.state(deg, x)
        if page >= s.end:
            return
        if not x or page < s.life:
            self.note(s.life_id)
            self.dispute(
                sp, deg, x, f"gone after {page}, yet survives to E_{s.life}"
            )
            return
        s.end, s.end_id = page, self.new("end", sp, deg, x, page, 0)
        self.changed(sp, deg)

    def set_cell(
        self, sp: Spectrum, deg: Deg, x: int, r: int, value: int
    ) -> None:
        s = sp.state(deg, x)
        old = s.cells[r] if r in s.cells else (sp.full(target(deg, r)), 0)
        value &= old[0]
        if value == old[0] or s.end < r:
            return
        self.note(old[1])
        if not value:
            self.set_end(sp, deg, x, r - 1)
            return
        s.cells[r] = value, self.new("cell", sp, deg, x, r, value)
        self.changed(sp, deg)

    def set_hit(self, sp: Spectrum, deg: Deg, y: int, r: int) -> None:
        """y lies in B_r."""
        if y in sp.low(deg, r):
            return
        sp.hits[deg].append((y, r, self.new("hit", sp, deg, y, r, 0)))
        sp.spans[deg].clear()
        self.changed(sp, deg)
        if self.on:
            self.dirty.add((sp.name, deg[0] + 1, deg[2]))

    def set_exact(self, sp: Spectrum, deg: Deg, x: int, r: int, y: int) -> None:
        old = sp.exact.setdefault((deg, x), {})
        if r not in old:
            old[r] = y, self.new("exact", sp, deg, x, r, y)
            self.changed(sp, deg)
        elif old[r][0] != y:
            # c is not unique, so two values may differ by an element of B_r
            high = sp.high(target(deg, r), r)
            if not high >> (y ^ old[r][0]) & 1:
                self.note(old[r][1])
                self.dispute(sp, deg, x, f"two exact values of d_{r}")

    def study_high(
        self,
        sp: Spectrum,
        deg: Deg,
        r: int,
        version: int,
        old: tuple[int, int, int] | None,
    ) -> tuple[int, int, int]:
        """may: every element of B_r represents a d_q with q < r."""
        rule, reads = self.rule, self.reads
        self.begin("may", sp.name, deg, r)
        full, out = sp.full(deg), sp.high(deg, r - 1)
        src = deg[0] + 1, deg[1] - (r - 1), deg[2]
        if src[1] >= 0 and out != full:
            d = sp.dim(src)
            if d is None:
                out = full
            else:
                for x in range(1, 1 << d):
                    out |= sp.cell(src, x, r - 1)
                    if out == full:
                        break
        if old:
            out &= old[0]
        if old and old[0] == out:
            found = old[0], old[1], version
        elif out == full:
            found = full, 0, version
        else:
            if old:
                self.note(old[1])
            found = out, self.new("may", sp, deg, 0, r, out), version
        self.rule, self.reads = rule, reads
        return found

    # Rules. Each begins an argument, reads and concludes.

    def pages(self, deg: Deg) -> range:
        return range(2, max(deg[0] + 1, 15) + 1)

    def places(self, sp: Spectrum, deg: Deg) -> list[int]:
        """The pages on which there is something to hit, as far as is known."""
        if deg not in sp.pages_of:
            sp.pages_of[deg] = [
                r for r in self.pages(deg) if sp.dim(target(deg, r))
            ]
        return sp.pages_of[deg]

    def map_named(self, name: str) -> Map:
        if name.startswith("by "):
            n, f, w, y = map(int, name[3:].split("."))
            found = self.multiple((n, f, w), y)
            assert found is not None
            return found
        return next(f for f in self.maps if f.name == name)

    def holds(self, f: Map) -> bool:
        """Is this product a map of spectral sequences?"""
        return f.by is None or f.by[0].life(f.by[1], f.by[2]) == INF

    def pull(self, f: Map, deg: Deg, x: int) -> None:  # noqa: C901
        sp = f.source
        assert isinstance(sp, Spectrum)
        table, up = f.table(deg), plus(deg, f.shift)
        if table is None:
            return
        about = [table[x] ^ u for u in f.about(deg, x)]
        self.begin("pull", f.name, deg, x)
        if not self.holds(f):
            return
        end = max(f.to.end(up, y) if y else INF for y in about)
        if end < INF:
            self.set_end(sp, deg, x, end)
        s = sp.state(deg, x)
        for r in self.places(sp, deg):
            if r > s.end:
                break
            to = target(deg, r)
            if r < s.life:
                continue
            there = f.table(to)
            if there is None:
                continue
            self.begin("pull", f.name, deg, x)
            self.holds(f)
            free = list(f.about(to, (1 << (sp.dim(to) or 0)) - 1))
            sets: list[Callable[[int], bool]] = []
            top = target(up, r)
            for y in about:
                if isinstance(f.to, Table):
                    values = f.to.values(up, y, r)
                    if values.space is None and not values.gone:
                        break
                    sets.append(values.__contains__)
                else:
                    if f.to.dim(top) is None:
                        break
                    mask = f.to.cell(up, y, r)
                    if mask == f.to.full(top):
                        break
                    sets.append(partial(has, mask))
            else:
                old, out = sp.cell(deg, x, r), 0
                for v in members(old):
                    loose = free if len(free) > 1 else (0,)
                    if len(free) > 1 and f.about(to, v) == [0]:
                        loose = (0,)
                    if any(
                        inside(there[v] ^ u) for u in loose for inside in sets
                    ):
                        out |= 1 << v
                if out != old:
                    self.set_cell(sp, deg, x, r, out)

    def push(self, f: Map, deg: Deg, x: int) -> None:  # noqa: C901
        """What x, in the source of f, says about f x."""
        sp, up = f.to, plus(deg, f.shift)
        assert isinstance(sp, Spectrum)
        table = f.table(deg)
        if table is None or f.about(deg, x) != [0]:
            return
        y = table[x]
        self.begin("push", f.name, deg, x)
        if not self.holds(f):
            return
        life = f.source.life(deg, x)
        if y:
            self.set_life(sp, up, y, life)
        s = sp.state(up, y)
        for r in self.places(sp, up):
            if r > life or r > s.end:
                break
            top, to = target(up, r), target(deg, r)
            if y and r < s.life:
                continue
            there = f.table(to)
            if there is None:
                continue
            self.begin("push", f.name, deg, x)
            self.holds(f)
            f.source.life(deg, x)
            out = 0
            if isinstance(f.source, Table):
                values = f.source.values(deg, x, r)
                if values.gone:
                    continue
                rows: Iterable[int] = (
                    (1 << b for b in range(f.source.dim(to) or 0))
                    if values.space is None
                    else values.space.rows.values()
                )
                space = Space()
                for row in rows:
                    space.add(there[row])
                out = 1 << there[values.value]
                for row in space.rows.values():
                    out |= moved(out, row)
            else:
                for v in members(f.source.cell(deg, x, r)):
                    for u in f.about(to, v):
                        out |= 1 << (there[v] ^ u)
            if not y:
                if out.bit_count() == 1 and out != 1:
                    self.set_hit(sp, top, out.bit_length() - 1, r)
                continue
            if out == sp.full(top):
                continue
            self.set_cell(sp, up, y, r, added(out, sp.high(top, r)))

    def sum(self, sp: Spectrum, deg: Deg, a: int, b: int) -> None:
        """What a and b say about a + b."""
        x, p, q = a ^ b, sp.state(deg, a), sp.state(deg, b)
        life = min(p.life, q.life)
        self.begin("sum", sp.name, deg, a, b)
        s = sp.state(deg, x)
        if life > s.life:
            self.set_life(sp, deg, x, min(sp.life(deg, a), sp.life(deg, b)))
        for one, two in ((a, b), (b, a)):
            end = sp.state(deg, two).end
            if end < s.end and sp.state(deg, one).life > end:
                self.begin("sum", sp.name, deg, a, b)
                sp.life(deg, one)
                self.set_end(sp, deg, x, sp.end(deg, two))
        for r in range(s.life, min(life, s.end) + 1):
            if any(r not in s.cells and r >= s.life for s in (p, q)):
                continue  # one of them may be anything
            self.begin("sum", sp.name, deg, a, b)
            sp.life(deg, a), sp.life(deg, b)
            out = added(sp.cell(deg, a, r), sp.cell(deg, b, r))
            self.set_cell(sp, deg, x, r, out)

    def square(self, sp: Spectrum, deg: Deg, x: int) -> None:
        s = sp.state(deg, x)
        for r in self.places(sp, deg):
            to = target(deg, r)
            if r < s.life:
                continue
            if r > s.end:
                break
            self.begin("square", sp.name, deg, x)
            old = out = sp.cell(deg, x, r)
            for v in members(old):
                if v and sp.state(to, v).end < INF:
                    sp.end(to, v)
                    out &= ~(1 << v)
            for row, ids in sp.low(to, r).rows.values():
                less = out & moved(out, row)
                if less != out:
                    self.reads |= ids
                    out = less
            if out != old:
                self.set_cell(sp, deg, x, r, out)

    def zero(self, sp: Spectrum, deg: Deg, x: int, r: int) -> bool:
        """Is d_r(x) = 0 proved, if x survives to E_r? The premises are noted if it is."""
        d = sp.dim(target(deg, r))
        if not d:
            return d == 0
        reads = set(self.reads)
        low = sp.low(target(deg, r), r)
        for v in members(sp.cell(deg, x, r)):
            why = low.why(v)
            if why is None:
                self.reads = reads
                return False
            self.reads |= why
        return True

    def page(self, sp: Spectrum, deg: Deg, x: int) -> None:
        s = sp.state(deg, x)
        self.begin("page", sp.name, deg, x)
        for r in self.places(sp, deg):
            if r > s.end:
                break
            if not sp.cell(deg, x, r) & 1:
                self.reads = set()
                sp.cell(deg, x, r)
                self.set_end(sp, deg, x, r)
                break
        self.begin("page", sp.name, deg, x)
        r, last = sp.life(deg, x), self.pages(deg)[-1]
        while r <= min(last, s.end) and self.zero(sp, deg, x, r):
            r += 1
        if r > last and s.end == INF:
            self.set_life(sp, deg, x, INF)
            return
        if r > s.life:
            self.set_life(sp, deg, x, r)
        if s.end == INF:
            return
        self.begin("page", sp.name, deg, x)
        sp.end(deg, x)
        sp.life(deg, x)
        left = [
            r for r in range(s.life, s.end + 1) if not self.zero(sp, deg, x, r)
        ]
        if not left:
            self.dispute(sp, deg, x, "no differential is left, yet it dies")
        elif len(left) == 1 and sp.dim(target(deg, left[0])):
            self.set_cell(sp, deg, x, left[0], ~1)

    def target_rule(self, sp: Spectrum, deg: Deg, x: int) -> None:
        """The value of a known differential is hit."""
        s = sp.state(deg, x)
        for r, (mask, _) in list(s.cells.items()):
            to = target(deg, r)
            if s.life < r or s.end < r or not sp.dim(to):
                continue
            self.begin("target", sp.name, deg, x)
            sp.life(deg, x)
            sp.cell(deg, x, r)
            v = mask.bit_length() - 1
            low = sp.low(to, r)
            if v in low:
                continue
            for u in members(mask):
                why = low.why(u ^ v)
                if why is None:
                    break
                self.reads |= why
            else:
                self.set_hit(sp, to, v, r + 1)

    def cycles(self, sp: Spectrum, deg: Deg, y: int) -> None:
        """What is hit is a permanent cycle."""
        if sp.state(deg, y).life < INF and deg in sp.hits:
            self.begin("target", sp.name, deg, y)
            why = sp.low(deg, INF).why(y)
            if why is not None:
                self.reads |= why
                self.set_life(sp, deg, y, INF)

    def axiom(self, sp: Spectrum, deg: Deg, x: int) -> None:
        life, end = self.given(sp.name, deg, x)
        self.begin("axiom", sp.name, deg, x)
        self.set_life(sp, deg, x, life)
        self.begin("axiom", sp.name, deg, x)
        self.set_end(sp, deg, x, end)

    def exact(
        self, f: Map, deg: Deg, x: int
    ) -> Iterator[tuple[int, int, Deg, int]]:
        """d_r(x) = y in E_2 itself: x = f^k(x0), and on x0 this is a fact or there is one possible value and nothing that may hit it.

        r, y, and x0 with its degree.
        """
        sp = f.source
        assert isinstance(sp, Spectrum)
        k, now = 0, [x]
        at = deg
        while now:
            for x0 in now:
                s = sp.state(at, x0)
                found = {
                    r: y for r, (y, _) in sp.exact.get((at, x0), {}).items()
                }
                for r, (mask, _) in s.cells.items():
                    if (
                        mask.bit_count() == 1
                        and mask > 1
                        and s.life == r
                        and sp.high(target(at, r), r) == 1
                    ):
                        found.setdefault(r, mask.bit_length() - 1)
                for r, y in found.items():
                    there = target(at, r)
                    for _ in range(k):
                        table = f.table(there)
                        if table is None:
                            break
                        y, there = table[y], plus(there, f.shift)
                    else:
                        yield r, y, at, x0
            k += 1
            before = f.over(at)
            now = [z for x0 in now for z in before.get(x0, ())]
            at = plus(at, f.shift, -1)

    def triangle(self, t: Triangle, deg: Deg, x: int) -> None:
        """x in the source of f with d_r(x) = y, f(y) = 0: a differential on f(x)."""
        sp, up = t.f.source, plus(deg, t.f.shift)
        third = t.p.source
        assert isinstance(sp, Spectrum) and isinstance(third, Table)
        table = t.f.table(deg)
        if table is None or not table[x] or sp.state(up, table[x]).life == INF:
            return
        self.begin("triangle", t.f.name, deg, x)
        for r, y, at, x0 in list(self.exact(t.f, deg, x)):
            to = target(deg, r)
            there = t.f.table(to)
            if not y or there is None or there[y]:
                continue
            zdeg = plus(to, t.p.shift, -1)
            for z in t.p.over(to).get(y, ()):
                found = third.first(zdeg, z)
                if found is None or not found[0]:
                    continue
                s, value, _ = found
                self.begin("triangle", t.f.name, deg, x)
                known = sp.exact.get((at, x0), {}).get(r)
                if known:
                    self.note(known[1])
                else:
                    sp.life(at, x0)
                    sp.cell(at, x0, r)
                    sp.high(target(at, r), r)
                w = self.no_crossing(t, zdeg, s, value)
                if w is None:
                    continue
                page = r + s - 1
                self.set_life(sp, up, table[x], page)
                top = target(up, page)
                self.set_exact(sp, up, table[x], page, w)
                if sp.dim(top):
                    self.set_cell(
                        sp,
                        up,
                        table[x],
                        page,
                        added(1 << w, sp.high(top, page)),
                    )

    def origins(
        self, sp: Spectrum | Table, deg: Deg, x: int, last: int
    ) -> Iterator[tuple[int, list[list[int]] | None, bool]]:
        """For each page r the possible d_r(x) that are not 0, as cosets of what is known to be hit, None if nothing is known; and whether x
        may survive to E_(r+1)."""
        if isinstance(sp, Table):
            found = sp.first(deg, x)
            if found is None or (not found[0] and found[2] < INF):
                yield sp.life(deg, x), None, True
            elif found[0]:
                yield found[0], [[found[1]]], False
            return
        end = sp.end(deg, x)
        for r in range(sp.life(deg, x), min(end, last) + 1):
            to = target(deg, r)
            d = sp.dim(to)
            if d is None:
                yield r, None, True
                return
            if not d:
                yield r, [], r < end
                continue
            mask, low = sp.cell(deg, x, r), sp.low(to, r)
            cosets: list[list[int]] = []
            hit = 1
            for row, ids in low.rows.values():
                hit |= moved(hit, row)
                self.reads |= ids
            goes_on = r < end and bool(mask & hit)
            mask &= ~hit
            while mask:
                one = moved(hit, mask.bit_length() - 1)
                cosets.append(list(bits(one & mask)))
                mask &= ~one
            yield r, cosets, goes_on
            if not goes_on:
                return

    def over_value(
        self, t: Triangle, to: Deg, v: int
    ) -> tuple[Deg, list[int]] | None:
        """All z with p(z) = v, for f(v) = 0; None if they are not known. That there is none would contradict exactness, and is not used."""
        zdeg = plus(to, t.p.shift, -1)
        third = t.p.source
        if zdeg[1] < 0:
            return None if v else (zdeg, [0])
        if third.dim(zdeg) is None or t.p.table(zdeg) is None:
            return None
        zs = [*([] if v else [0]), *t.p.over(to).get(v, ())]
        return (zdeg, zs) if zs else None

    def next_value(
        self, t: Triangle, deg: Deg, o: Origin, v: int, j: int
    ) -> int | None:
        """v represents d_r(x). Every b such that b may represent d_(r+j)(f x) for this reason, if nothing but 0 was seen before.

        Let a in the homotopy of A, filtered, have v as leading term, and lambda^j b = f(a). For j = 0 this is b = f(v). For j > 0 the pair a, b
        is an element of C modulo lambda^j: it is seen as some z over v that survives to E_(j+1), and g(b) represents d_(j+1)(z).
        """
        to = target(deg, o.r)
        bdeg = target(plus(deg, t.f.shift), o.r + j)
        if t.f.to.dim(bdeg) is None:
            return None
        if not j:
            table = t.f.table(to)
            return None if table is None else 1 << table[v]
        if v not in o.over:
            o.over[v] = self.over_value(t, to, v)
        found, there = o.over[v], t.g.table(bdeg)
        if found is None or there is None:
            return None
        zdeg, zs = found
        third = t.p.source
        if third.dim(target(zdeg, j + 1)) is None:
            return None
        values = 0
        for z in zs:
            values |= third.cell(zdeg, z, j + 1)
        return sum(1 << b for b, c in enumerate(there) if values >> c & 1)

    def leibniz(self, t: Triangle, deg: Deg, x: int) -> None:  # noqa: C901
        """What d(x) = v, the differentials on the z over v and those on f(x) say about each other."""
        sp, to = t.f.source, t.f.to
        table, up = t.f.table(deg), plus(deg, t.f.shift)
        if table is None:
            return
        y = table[x]
        self.begin("leibniz", t.f.name, deg, x)
        if not self.holds(t.f) or not self.holds(t.g) or not self.holds(t.p):
            return
        last = self.pages(up)[-1]
        found: dict[int, list[Origin]] = {}
        lives = last  # x may survive to the page after this one
        for r, cosets, goes_on in self.origins(sp, deg, x, last):
            if cosets is None:
                last = r - 1
                break
            found[r] = [Origin(r, c, set(c)) for c in cosets]
            if not goes_on:
                lives = r - 1
        if not any(found.values()):
            return
        begun: list[Origin] = []
        first = next(r for r in found if found[r])
        for p in range(first, last + 1):
            begun += found.get(p, [])
            top = target(up, p)
            if to.dim(top) is None:
                last = p - 1
                break
            high, now = to.high_set(top, p), to.cell(up, y, p)
            out = high if p <= lives else 0
            for o in begun:
                out |= self.follow(t, deg, o, p, high, now, to.full(top))
            if y and isinstance(to, Spectrum):
                s = to.state(up, y)
                if s.life <= p <= s.end and out != to.full(top):
                    self.set_cell(to, up, y, p, out)
            settled = all(o.waits <= o.free for o in begun) and p >= max(found)
            if settled and (p >= lives or any(o.free for o in begun)):
                break  # nothing more is said on longer differentials
        if isinstance(sp, Spectrum):
            for r, origins in found.items():
                for o in origins:
                    if any(v not in o.possible | o.waits for v in o.coset):
                        mask = sum(1 << v for v in o.coset)
                        old = sp.cell(deg, x, r)
                        self.set_cell(sp, deg, x, r, old & ~mask)
        certain = lives < first and len(found[first]) == 1
        if certain and isinstance(t.p.source, Spectrum):
            self.back(t, deg, found[first][0])

    def follow(
        self,
        t: Triangle,
        deg: Deg,
        o: Origin,
        p: int,
        high: int,
        now: int,
        full: int,
    ) -> int:
        """The possible d_p(f x) if d_r(x) is in this coset. Every v in it is the leading term of some a, so what all of them allow counts."""
        both = full
        for v in o.coset:
            if v in o.free:
                continue
            if v not in o.waits:
                both = 0
                continue
            out = self.next_value(t, deg, o, v, p - o.r)
            if out is None:
                o.free.add(v)
                continue
            out &= now
            o.seen[v, p - o.r] = out
            if out & ~1:
                o.possible.add(v)
            if out & high & ~1:  # f(x) goes on, and v says no more
                o.free.add(v)
            if not out & 1:
                o.waits.discard(v)
            both &= added(out, high) if out else 0
        return both

    def back(self, t: Triangle, deg: Deg, o: Origin) -> None:
        """d_r(x) = v is certain. If f(x) shows nothing before d_(r+j), some z over v survives to E_(j+1), and g(b) represents d_(j+1)(z)."""
        third = t.p.source
        assert isinstance(third, Spectrum)
        for v in o.coset:
            found = self.over_value(t, target(deg, o.r), v)
            if found is None:
                continue
            zdeg, zs = found
            j = 1
            while o.seen.get((v, j)) == 1 and (v, j + 1) in o.seen:
                j += 1
            values = o.seen.get((v, j))
            there = t.g.table(target(plus(deg, t.f.shift), o.r + j))
            if values and there is not None:
                images = {1 << there[b] for b in bits(values)}
                self.lift(third, zdeg, zs, j + 1, sum(images))

    def lift(
        self, third: Spectrum, zdeg: Deg, zs: list[int], r: int, values: int
    ) -> None:
        """One of the zs survives to E_r, and one of the values represents its d_r."""
        top = target(zdeg, r)
        for z in zs:
            s = third.state(zdeg, z)
            if not z or s.life > r:
                continue
            reads = set(self.reads)
            lives = min(third.life(zdeg, z ^ a) for a in zs)
            self.set_life(third, zdeg, z, min(r, lives))
            if lives >= r and third.dim(top):
                out = 0
                for a in zs:
                    one = third.cell(zdeg, a, r) & values
                    if one:
                        out |= added(one, third.cell(zdeg, z ^ a, r))
                self.set_cell(third, zdeg, z, r, out)
            self.reads = reads

    def no_crossing(
        self, t: Triangle, zdeg: Deg, s: int, value: int
    ) -> int | None:
        """The only w with g(w) = value up to shorter differentials, if before E_s only 0 goes to 0."""
        third = t.p.source
        assert isinstance(third, Table)
        for q in range(2, s + 1):
            at = target(zdeg, q)
            high = third.high(at, q)
            table = t.g.table(plus(at, t.g.shift, -1))
            if high is None or table is None:
                return None
            want = value if q == s else 0
            found = [w for w, v in enumerate(table) if v ^ want in high]
            if len(found) != 1:
                return None
        return found[0]

    def pairing(self, k: int, name: str, deg: Deg, a: int, swap: bool) -> None:
        """x = f a for a factor f and a in `deg`; y = f and z over a, or the other way if `swap`."""
        m = self.pairings[k]
        f, df, vf = self.factors[name]
        sp, cone = f.to, m.q.source
        assert isinstance(sp, Spectrum) and isinstance(cone, Spectrum)
        table, up = f.table(deg), plus(deg, f.shift)
        if table is None or not table[a]:
            return
        x = table[a]
        (dy, y), (da, b) = (
            ((deg, a), (df, vf)) if swap else ((df, vf), (deg, a))
        )
        bottom = m.j.table(dy)
        if bottom is None:
            return
        du, dz = plus(dy, m.j.shift), plus(da, m.q.shift, -1)
        for z in m.q.over(da).get(b, ()):
            if sp.state(up, x).life == INF:
                return
            args = "pairing", k, name, deg, a, swap
            self.begin(*args)
            lu, lz = cone.life(du, bottom[y]), cone.life(dz, z)
            self.set_life(sp, up, x, min(lu, lz))
            if swap:
                continue  # y W is in no table
            for r in range(sp.state(up, x).life, min(lz, lu - 1) + 1):
                to, at = target(up, r), target(dz, r)
                if r not in self.pages(up):
                    break
                q = m.q.table(at)
                over = f.table(plus(at, m.q.shift))
                if not sp.dim(to) or not cone.dim(at) or not q or not over:
                    continue
                self.begin(*args)
                cone.life(du, bottom[y]), cone.life(dz, z)
                out = 0
                for v in members(cone.cell(dz, z, r)):
                    out |= 1 << over[q[v]]
                self.set_cell(sp, up, x, r, added(out, sp.high(to, r)))

    def pair(self, sp: Spectrum, deg: Deg) -> None:
        """Every pairing that says something about a class here."""
        for x in range(1, 1 << (sp.dim(deg) or 0)):
            for name, (f, _, _) in self.factors.items():
                for a in f.over(deg).get(x, ()):
                    for k in range(len(self.pairings)):
                        for swap in (False, True):
                            if not self.finished(sp, deg, x):
                                self.pairing(
                                    k, name, plus(deg, f.shift, -1), a, swap
                                )

    def product(self, dy: Deg, y: int, deg: Deg, x: int) -> None:
        """d_r(y x) = d_r(y) x + y d_r(x) on E_r, for r up to the page to which both y and x survive. Read for y x, and for x."""
        f = self.multiple(dy, y)
        if f is None or not isinstance(f.source, Spectrum):
            return
        sp, up, table = f.source, plus(deg, f.shift), f.table(deg)
        args = "product", dy, y, deg, x
        if table is None or sp.state(dy, y).life == INF:
            return
        z = table[x]
        self.begin(*args)
        ly = sp.life(dy, y)
        if z:
            self.set_life(sp, up, z, min(ly, sp.life(deg, x)))
        there = set(self.places(sp, up))
        for r in self.pages(up):
            self.begin(*args)
            if r > min(sp.life(dy, y), sp.life(deg, x)):
                break
            if r not in there:
                continue
            s, top = sp.state(up, z), target(up, r)
            if z and (r < s.life or r > s.end):
                continue
            first, second = self.first_term(f, r, deg, x), 0
            if first is None:
                continue
            if r < sp.state(deg, x).life:
                sp.life(deg, x)
                second = 1  # 0 represents d_r(x)
            else:
                over = f.table(target(deg, r))
                if over is None:
                    continue
                for v in members(sp.cell(deg, x, r)):
                    second |= 1 << over[v]
            out = added(first, second)
            if z:
                self.set_cell(sp, up, z, r, added(out, sp.high(top, r)))
            elif out.bit_count() == 1 and out != 1:
                self.set_hit(sp, top, out.bit_length() - 1, r)
        self.factor(f, deg, x, z)

    def first_term(self, f: Map, r: int, deg: Deg, x: int) -> int | None:
        """The set of u x for one representative u of d_r(y) if it is 0, and for all possible ones if not. None if a product is not known."""
        assert f.by is not None
        sp, dy, y = f.by
        if r < sp.state(dy, y).life:
            sp.life(dy, y)
            return 1
        out, du = 0, target(dy, r)
        for u in members(sp.cell(dy, y, r)):
            by = self.multiple(du, u) if u else None
            table = by.table(deg) if by else None
            if u and table is None:
                return None
            out |= 1 << (table[x] if table else 0)
        return out

    def factor(self, f: Map, deg: Deg, x: int, z: int) -> None:
        """If x survives to E_r, then so does z = y x, and u x + y v represents d_r(z) for all representatives u of d_r(y) and v of d_r(x)."""
        assert f.by is not None
        sp, dy, y = f.by
        up = plus(deg, f.shift)
        for r in self.pages(deg):
            self.begin("product", dy, y, deg, x)
            s = sp.state(deg, x)
            if r > sp.life(dy, y) or r > s.end:
                break
            to, top = target(deg, r), target(up, r)
            if r < s.life or sp.dim(to) is None or sp.dim(top) is None:
                continue
            goal = sp.cell(up, z, r)
            if goal == sp.full(top):
                continue
            first, over = self.first_term(f, r, deg, x), f.table(to)
            if first is None or over is None:
                continue
            old = sp.cell(deg, x, r)
            out = sum(
                1 << v for v in members(old) if moved(first, over[v]) & goal
            )
            if out != old:
                self.set_cell(sp, deg, x, r, out)

    def choose(self) -> None:
        """The classes y for the rule `product`: those that are no sum of products of others that live as long. A choice, no premise."""
        begun = self.rule, self.reads
        for deg in self.candidates:
            sp = self.spectra["S"]
            lives = {
                y: sp.state(deg, y).life
                for y in range(1, 1 << (sp.dim(deg) or 0))
                if self.multiple(deg, y) is not None
            }
            known = Span()
            for page in sorted({v for v in lives.values() if v > 2})[::-1]:
                for f in (*self.maps, *self.active.values()):
                    if f.source is not sp or f.to is not sp:
                        continue
                    if f.by and f.by[0].state(f.by[1], f.by[2]).life < page:
                        continue
                    at = plus(deg, f.shift, -1)
                    if at[1] < 0:
                        continue
                    table = f.table(at)
                    for a, y in enumerate(table or ()):
                        if (
                            y
                            and at != (0, 0, 0)
                            and sp.state(at, a).life >= page
                            and self.multiple(at, a) is not None
                        ):
                            known.add(y, frozenset())
                for name, (_, d, v) in self.factors.items():
                    if d == deg and lives.get(v, 0) >= page and name:
                        known.add(v, frozenset())
                for y, life in lives.items():
                    if life == page and known.add(y, frozenset()):
                        if (deg, y) in self.active:
                            continue
                        g = self.multiple(deg, y)
                        assert g is not None
                        self.active[deg, y] = g
                        self.out_of[sp.name].append(g)
                        self.into[sp.name].append(g)
        self.rule, self.reads = begun

    def products(self, sp: Spectrum, deg: Deg) -> None:
        """The rule `product` for every x here."""
        here = self.version
        for (dy, y), f in self.active.items():
            if sp.state(dy, y).life < INF and self.news(
                "product",
                f.name,
                deg,
                *(here(sp, deg), here(sp, plus(deg, f.shift)), here(sp, dy)),
            ):
                for x in range(1, 1 << (sp.dim(deg) or 0)):
                    self.product(dy, y, deg, x)

    # The order in which the rules are tried

    def finished(self, sp: Spectrum, deg: Deg, x: int) -> bool:
        """Nothing more can be said about x."""
        s = sp.state(deg, x)
        if s.life == INF:
            return True
        if s.life != s.end or s.life not in s.cells:
            return False
        return s.cells[s.life][0].bit_count() == 1

    def version(self, sp: Spectrum | Table, deg: Deg) -> int:
        return sp.version[deg[0], deg[2]] if isinstance(sp, Spectrum) else 0

    def news(self, rule: str, name: str, deg: Deg, *read: int) -> bool:
        """Has anything changed that this rule reads here?"""
        key = rule, name, deg
        if self.stamps.get(key) == read:
            return False
        self.stamps[key] = read
        return True

    def study(self, sp: Spectrum, deg: Deg) -> None:  # noqa: C901
        d = sp.dim(deg)
        if not d:
            return
        vectors = range(1, 1 << d)
        here = self.version

        def left() -> list[int]:
            return [x for x in vectors if not self.finished(sp, deg, x)]

        if self.news("start", sp.name, deg, here(sp, deg)):
            for x in left():
                self.cycles(sp, deg, x)
                self.axiom(sp, deg, x)
        for f in self.out_of[sp.name]:
            up = plus(deg, f.shift)
            by = 0 if f.by is None else f.by[0].state(f.by[1], f.by[2]).life
            if self.news(
                "pull", f.name, deg, here(sp, deg), here(f.to, up), by
            ):
                for x in left():
                    self.pull(f, deg, x)
                table = f.table(deg)
                if table and isinstance(f.to, Spectrum):
                    for x in vectors:
                        if not table[x]:
                            self.push(f, deg, x)
        for f in self.into[sp.name]:
            src = plus(deg, f.shift, -1)
            by = 0 if f.by is None else f.by[0].state(f.by[1], f.by[2]).life
            if self.news(
                "push", f.name, deg, here(sp, deg), here(f.source, src), by
            ):
                over = f.over(deg)
                for x in left():
                    for z in over.get(x, ()):
                        self.push(f, src, z)
        for t in self.triangles:
            if t.f.source is sp:
                over, src = t.f.over(deg), plus(deg, t.f.shift, -1)
                for x in left():
                    for z in over.get(x, ()):
                        self.triangle(t, src, z)
        self.sequences(sp, deg)
        if sp.name == "S":
            self.products(sp, deg)
        below = deg[0] - 1, 0, deg[2]
        if self.news("own", sp.name, deg, here(sp, deg), here(sp, below)):
            for x in left():
                self.square(sp, deg, x)
                self.page(sp, deg, x)
            for x in left():
                for a in vectors:
                    if a < a ^ x:
                        self.sum(sp, deg, a, a ^ x)
            for x in vectors:
                if not self.finished(sp, deg, x):
                    self.page(sp, deg, x)
                self.target_rule(sp, deg, x)

    def idle(self, t: Triangle, deg: Deg, x: int) -> bool:
        """The rule `leibniz` cannot say anything new: x, f(x) and every z over d(x) are finished."""

        def done(sp: Spectrum | Table, at: Deg, v: int) -> bool:
            return isinstance(sp, Table) or not v or self.finished(sp, at, v)

        sp, to, table = t.f.source, t.f.to, t.f.table(deg)
        if table is None:
            return True
        if isinstance(sp, Table):
            found = sp.first(deg, x)
            if not found or not found[0]:
                return True
            r, values = found[0], 1 << found[1]
        else:
            s = sp.state(deg, x)
            if s.life == INF:
                return True
            if not self.finished(sp, deg, x):
                return False
            r, values = s.life, s.cells[s.life][0]
            for row, _ in sp.low(target(deg, r), r).rows.values():
                values |= moved(values, row)
        if not done(to, plus(deg, t.f.shift), table[x]):
            return False
        third = t.p.source
        if isinstance(third, Table):
            return True
        for v in bits(values):
            over = self.over_value(t, target(deg, r), v)
            if over and not all(done(third, over[0], z) for z in over[1]):
                return False
        return True

    def sequences(self, sp: Spectrum | Table, deg: Deg) -> None:
        """The rule `leibniz` for every x here."""
        here = self.version
        for t in self.cofibres:
            if t.f.source is not sp:
                continue
            up, z = plus(deg, t.f.shift), plus(target(deg, 0), t.p.shift, -1)
            if self.news(
                "leibniz",
                t.f.name,
                deg,
                *(here(sp, deg), here(sp, target(deg, 0))),
                *(here(t.f.to, up), here(t.p.source, z)),
                *(
                    0 if f.by is None else f.by[0].state(f.by[1], f.by[2]).life
                    for f in (t.f, t.g, t.p)
                ),
            ):
                for x in range(1, 1 << (sp.dim(deg) or 0)):
                    if not self.idle(t, deg, x):
                        self.leibniz(t, deg, x)

    def from_tables(self, last: int) -> None:
        """The classes of a table that go to 0, though their differential does not: once, as a table does not change."""
        for f in self.maps:
            if not isinstance(f.source, Table):
                continue
            for deg in sorted(f.source.rows):
                table = f.table(deg) if deg[0] + f.shift[0] <= last else None
                for z, y in enumerate(table or ()):
                    found = None if y else f.source.first(deg, z)
                    if found and found[0]:
                        there = f.table(target(deg, found[0]))
                        if there and there[found[1]]:
                            self.push(f, deg, z)

    def run(self, lines: dict[tuple[str, int, int], list[Deg]]) -> int:
        """Until nothing is new; the number of rounds. `lines`: the degrees to be studied, by spectrum, stem and weight."""
        stems = max((n for _, n, _ in lines), default=0) + 1
        tables = {
            t.f.source.name: t.f.source
            for t in self.cofibres
            if isinstance(t.f.source, Table)
        }
        lines = dict(lines)
        for name, table in tables.items():
            for deg, rows in sorted(table.rows.items()):
                if deg[0] <= stems and any(r[1] for r in rows):
                    lines.setdefault((name, deg[0], deg[2]), []).append(deg)
        self.dirty = set(lines)
        rounds = 0
        self.from_tables(max((n for _, n, _ in lines), default=0))
        self.dirty |= set(lines)
        while self.dirty:
            rounds += 1
            now, self.dirty = sorted(self.dirty & lines.keys()), set()
            for line in now:
                for deg in lines[line]:
                    if line[0] in tables:
                        self.sequences(tables[line[0]], deg)
                    else:
                        self.study(self.spectra[line[0]], deg)
            if not self.dirty & lines.keys():
                for line in sorted(lines):
                    sp = self.spectra.get(line[0])
                    if sp and self.pairings and sp is self.pairings[0].q.to:
                        for deg in lines[line]:
                            self.pair(sp, deg)
                if self.candidates and not self.dirty:
                    self.choose()
                    sp = self.spectra["S"]
                    now_seen = {
                        k: sp.version[k[0][0], k[0][2]] for k in self.active
                    }
                    if now_seen != self.seen:
                        self.seen = now_seen
                        self.dirty |= {k for k in lines if k[0] == "S"}
                for argument in () if self.dirty else self.outside:
                    argument()
            self.dirty &= lines.keys()
        return rounds
