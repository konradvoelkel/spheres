"""Rule P: differentials of the sphere from products by permanent cycles.

It is used by `complex_transport.py --products DIR`; DIR has the tables of `cmot_tables` with products by all factors: factors.csv,
sphere.csv.gz and products-sphere.csv.gz. They are of the resolution of `cmot`, complete to stem + filtration 232, on the
same classes as `data/ext/motivic-c-large.csv.gz`, which now ends at 267. Nothing is concluded from a degree beyond 231.

Let a be a permanent cycle, so d_r(a x) = a d_r(x) on E_r for each x that survives to E_r.

P1. A product of permanent cycles is a permanent cycle, and so is a sum of permanent cycles.
P2. If e survives to E_r, and a e has a known d_r(a e) = v, then a d_r(e) = v on E_r: so d_r(e) is a class t with a t in v + B_r, B_r the
    targets of shorter differentials. If v is not zero on E_r, then e does not survive to E_(r+1).
P3. If e = a y + c with c a permanent cycle, and y survives to E_r, then d_r(e) = a d_r(y) on E_r.

What must be proved, and what may only be possible:
- a is a permanent cycle: the ledger says so. A factor that is open or that dies is not used.
- a product is known. `?` in the table is not zero.
- "v is not zero on E_r": v is outside every class that shorter differentials *may* hit (`Sphere.targets`).
- "d_r(e) is zero on E_r": *proved* to be hit (`Sphere.proved`), or zero in Ext. `RuleM.decide` asks for that.
- the B_r in P2 is replaced by what *may* be hit: that leaves more values possible, never fewer.
"""

from __future__ import annotations

import csv
import gzip
from collections import defaultdict
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import TYPE_CHECKING

import cofibre_transport as ct
from cofibre_transport import Elt, Gen, Trideg, Verdict
from proof_trace import Span, begin, end, ids_of, note, note_ids

if TYPE_CHECKING:
    from complex_transport import Sphere, Values

NAME = "products"
# tau times the unit is a permanent cycle like the others: P2 and P3 for it say d_r(tau x) = tau d_r(x)
TAU = "tau"
UNIT_TIMES_TAU: Elt = ((0, 0, 0), 1)
COMPLETE = 231  # the last stem + filtration used of the tables to 232
CAP = 10  # no group of more than 2^10 elements is listed


class Products:
    """What products by permanent cycles say about one class, in the form `RuleM` asks of a small complex."""

    name, letter = NAME, "P"

    def __init__(
        self,
        folder: Path,
        sphere: Sphere,
        last_stem: int,
        limit: int = COMPLETE,
    ) -> None:
        """`last_stem`: the stems to which `sphere.ext` is loaded; `limit`: the last stem + filtration that is complete."""
        self.s, self.last_stem, self.limit = sphere, last_stem, limit
        self.factors: dict[str, tuple[Elt, Trideg]] = {}
        self.factors[TAU] = UNIT_TIMES_TAU, (0, 0, -1)
        # degrees in which tau-multiples are looked at, besides those of the ledger at hand: a choice of range, no premise
        self.listed: set[Trideg] = set()
        self.table: dict[tuple[str, Gen], str] = {}
        ext = sphere.ext
        with (folder / "factors.csv").open() as fh:
            for r in csv.DictReader(fh):
                g = int(r["stem"]), int(r["filtration"]), int(r["class"])
                w = int(r["weight"])
                if r["ring"] == "S" and ext.weight.get(g) == w:
                    self.factors[r["factor"]] = (g, 0), (g[0], g[1], w)
        with gzip.open(folder / "sphere.csv.gz", "rt") as fh:
            for r in csv.DictReader(fh):
                g = int(r["stem"]), int(r["filtration"]), int(r["index"])
                free = r["tau_torsion"] == "free"
                if g in ext.weight and (
                    ext.weight[g] != int(r["weight"])
                    or ext.torsion[g]
                    != (None if free else int(r["tau_torsion"]))
                ):
                    raise ArithmeticError(f"{g} is another class in {folder}")
        with gzip.open(folder / "products-sphere.csv.gz", "rt") as fh:
            for r in csv.DictReader(fh):
                g = int(r["stem"]), int(r["filtration"]), int(r["index"])
                if g in ext.weight:
                    for a in self.factors.keys() - {TAU}:
                        self.table[a, g] = r[a]
        self.out: dict[Elt, Verdict] = {}
        self.use: list[str] = []
        self.cycles: dict[Trideg, Span] = {}
        self.multiples: dict[Trideg, list[tuple[int, str, Elt]]] = {}

    def degree(self, e: Elt) -> Trideg:
        return e[0][0], e[0][1], self.s.ext.weight[e[0]] - e[1]

    def complete(self, deg: Trideg) -> bool:
        """Are all classes at `deg`, and all that may hit it, in the tables that are loaded?"""
        return deg[0] + deg[1] <= self.limit and deg[0] < self.last_stem

    def times(self, a: str, e: Elt) -> tuple[Trideg, int] | None:
        """a e, None if it is not known."""
        if a == TAU:
            d = self.degree(e)
            self.s.basis(d)
            return self.s.hidden.tau(d, 1 << self.s.ext.index[e][1], 1)
        cell = self.table.get((a, e[0]), "?")
        d, f = self.degree(e), self.factors[a][1]
        to = d[0] + f[0], d[1] + f[1], d[2] + f[2]
        if not self.complete(to) or "?" in cell:
            return None
        if cell == "-":
            return to, 0
        self.s.basis(to)
        ext, v = self.s.ext, 0
        for term in cell.split("+"):
            power, _, index = term.rpartition("*")
            k = e[1]
            if power:
                k += 1 if power == "tau" else int(power.removeprefix("tau^"))
            g = to[0], to[1], int(index)
            if g not in ext.torsion:
                return None
            order = ext.torsion[g]
            if order is None or k < order:
                v ^= 1 << ext.index[g, k][1]
        return to, v

    def times_vector(self, a: str, deg: Trideg, v: int) -> int | None:
        out, basis = 0, self.s.basis(deg)
        for b in ct.bits(v):
            got = self.times(a, basis[b])
            if got is None:
                return None
            out ^= got[1]
        return out

    def learn(self, out: dict[Elt, Verdict], max_stem: int) -> None:
        """Take the verdicts: which factors are permanent cycles, and the span of all permanent cycles that follow."""
        self.out = out
        self.use = [
            a
            for a, (e, _) in self.factors.items()
            if e[0] in ((0, 1, 0), (0, 0, 0))  # h_0 detects 2; tau
            or (e in out and out[e].status == "survives")
        ]
        spans: dict[Trideg, Span] = defaultdict(Span)
        todo = []
        of = {a: ids_of(out, self.factors[a][0]) for a in self.use}
        for e, v in out.items():
            deg = self.degree(e)
            self.s.basis(deg)
            x = 1 << self.s.ext.index[e][1]
            if v.status == "survives" and spans[deg].add(x, ids_of(out, e)):
                todo.append((deg, x, ids_of(out, e)))
        listed = self.listed | {self.degree(e) for e in out}
        while todo:
            deg, x, why = todo.pop()
            for a in self.use:
                f = self.factors[a][1]
                to = deg[0] + f[0], deg[1] + f[1], deg[2] + f[2]
                if to[0] > max_stem or (a == TAU and to not in listed):
                    continue  # a free tower has no end
                y = self.times_vector(a, deg, x)
                if y and spans[to].add(y, why | of[a]):
                    todo.append((to, y, why | of[a]))
        self.cycles = dict(spans)
        self.multiples = defaultdict(list)
        for e, v in out.items():
            if v.status == "survives":
                continue
            for a in self.use:
                got = self.times(a, e)
                if got is not None and got[1] and got[0][0] <= max_stem:
                    self.multiples[got[0]].append((got[1], a, e))

    def permanent(self, deg: Trideg, v: int) -> bool:
        why = self.cycles[deg].why(v) if deg in self.cycles else None
        note_ids(self.out, why or ())
        return not v or why is not None

    def differential(self, deg: Trideg, v: int, page: int) -> int | None:
        """d_page of v if v is known to survive to E_page and the value is known."""
        if self.permanent(deg, v):
            return 0
        out, basis = 0, self.s.basis(deg)
        for b in ct.bits(v):
            got = self.s.hidden.before(basis[b], page + 1)
            if got is None or 0 < got[0] < page:
                return None
            out ^= got[1]
        return out

    def study(self, e: Elt, pages: Sequence[int]) -> Values | None:
        """The possible values of d_r(e) for the pages about which there is something to say.

        They are those possible if e survives to E_r; none at all means that it does not.
        """
        deg = self.degree(e)
        self.s.basis(deg)
        x = 1 << self.s.ext.index[e][1]
        was_open = e not in self.out or self.out[e].status == "open"
        if was_open and self.permanent(deg, x):
            return {r: {0} for r in pages}
        out: Values = {}
        for a in self.use:
            got = self.times(a, e)
            if got is not None:
                outer, old = begin(self.out), dict(out)
                note(self.out, self.factors[a][0])
                self.from_multiple(a, deg, got, pages, out)
                end(self.out, outer, out != old)
        for v, a, y in self.multiples.get(deg, ()):
            outer, old = begin(self.out), dict(out)
            if y != e and self.permanent(deg, v ^ x):
                note(self.out, self.factors[a][0])
                self.from_factor(a, y, deg, pages, out)
            end(self.out, outer, out != old)
        return out or None

    def from_multiple(
        self,
        a: str,
        deg: Trideg,
        product: tuple[Trideg, int],
        pages: Sequence[int],
        out: Values,
    ) -> None:
        """P2."""
        up, v = product
        for r in range(2, max(pages, default=1) + 1):
            value = self.differential(up, v, r)
            if value is None:
                return
            here = deg[0] - 1, deg[1] + r, deg[2]
            to = up[0] - 1, up[1] + r, up[2]
            basis = self.s.basis(here) if r in pages else []
            if not (value or basis) or not self.complete(to):
                continue
            hit = self.s.targets(to, r)
            if 0 < len(basis) <= CAP:
                images = [self.times(a, b) for b in basis]
                if all(i is not None for i in images):
                    values = {
                        t
                        for t in range(1 << len(basis))
                        if value
                        ^ sum_of(
                            i[1]
                            for k, i in enumerate(images)
                            if i and t >> k & 1
                        )
                        in hit
                    }
                    if len(values) < 1 << len(basis):
                        narrow(out, r, values)
            if value and value not in hit:
                for later in pages:
                    if later > r:
                        out[later] = set()
                return

    def from_factor(
        self, a: str, y: Elt, deg: Trideg, pages: Sequence[int], out: Values
    ) -> None:
        """P3."""
        low = self.degree(y)
        for r in range(2, max(pages, default=1) + 1):
            got = self.s.hidden.before(y, r + 1)
            if got is None or 0 < got[0] < r:
                return
            value = 0
            to = deg[0] - 1, deg[1] + r, deg[2]
            if got[0]:
                known = self.times_vector(
                    a, (low[0] - 1, low[1] + r, low[2]), got[1]
                )
                if known is None:
                    return
                value = known
            if r not in pages or not self.complete(to):
                continue
            if value in self.s.proved(to, r):
                narrow(out, r, {0})
            else:
                rows = list(self.s.targets(to, r).rows.values())
                if len(rows) <= CAP:
                    values = {value}
                    for t in rows:
                        values |= {u ^ t for u in values}
                    narrow(out, r, values)


def sum_of(values: Iterable[int]) -> int:
    out = 0
    for v in values:
        out ^= v
    return out


def narrow(out: Values, page: int, values: set[int]) -> None:
    out[page] = out[page] & values if page in out else values
