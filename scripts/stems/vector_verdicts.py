"""Verdicts on sums of basis elements, in the ledger of `complex_transport.py`.

    uv run python scripts/stems/vector_verdicts.py [the options of complex_transport.py]

The ledger has one verdict for each element of a basis. If d_r(x) and d_r(y) are the same on E_r, then x + y survives to E_(r+1), and no
verdict on x or y says what happens then. Here such sums get verdicts of their own, from the same rules, and the other rules read them.

WHICH SUMS. In one degree let x_1, ..., x_k (basis elements, or sums found before) support a known d_r. A relation between the values, modulo
what is *proved* to be hit by shorter differentials, gives a sum s with d_2(s) = ... = d_r(s) = 0. One s is taken for each independent relation.

WHAT IS SAID ABOUT THEM. Rules B, T, C, M, P, F, K are statements about a class of Ext, not about a basis element; they are applied to s as
they stand. Where the image of s in the cofibre of tau supports a d_p, s supports some d_r with r <= p.

WHO READS THEM. Rule P (a sum that is a permanent cycle is a factor and a summand like any other), and what may be hit: the old ledger gives
up where two classes of the source degree die early, since their sum may live longer; here the sums that do are known by name.

The facts on sums stand in facts.csv with the kind `sum:...`, and in sums.csv. `replay_vectors.py` derives them again from their premises.
The arguments are ours and nobody has refereed them: `research/several-spectra-plan.md`, section 8.
"""

from __future__ import annotations

import csv
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import cofibre_transport as ct
from cofibre_transport import Cofibre, Elt, Ext, Maps, Space, Trideg, Verdict
from complex_transport import (
    COMPLEXES,
    LIST,
    Complex,
    RuleM,
    Sphere,
    Unknown,
    Values,
    apply,
    elements,
    solve,
    span,
)
from duality_transport import ORDERS, Duality
from product_transport import TAU, Products
from proof_trace import (
    Ids,
    Ledger,
    Span,
    begin,
    end,
    fresh,
    ids_of,
    name,
    note,
    note_ids,
    reads,
)

FOREVER = 10**6
MANY = 6  # at most 2^6 ways to write a vector with the sums of its degree


@dataclass
class Sum:
    """What is known about one sum. `must`: why it is not a permanent cycle, also where the page is open."""

    deg: Trideg
    v: int
    verdict: Verdict
    page: int  # d_2, ..., d_page vanish because the values cancel
    must: str = ""
    ids: Ids = frozenset()
    known: tuple[int, int] | None = None  # page and value


class VectorSphere(Sphere):
    """`Sphere`, with the sums that live longer than their summands."""

    def __init__(self, ext: Ext, co: Cofibre, maps: Maps) -> None:
        super().__init__(ext, co, maps)
        self.sums: dict[Trideg, list[Sum]] = {}

    def before_sum(self, s: Sum, page: int) -> tuple[int, int] | None:
        """As `HiddenTau.before`: the differential of s on a page < `page`, (0, 0) if there is none, None if not known."""
        note_ids(self.hidden.out, s.ids)
        if s.verdict.status == "survives":
            return 0, 0
        if s.known:
            return s.known if s.known[0] < page else (0, 0)
        first = min(map(int, s.verdict.pages.split(",")))
        return (0, 0) if first >= page else None

    def writings(self, deg: Trideg, v: int) -> Iterable[tuple[list[Sum], int]]:
        """v as some of the sums and a rest in the basis, the plain basis first."""
        yield [], v
        here = [s for s in self.sums.get(deg, []) if s.v & v][:MANY]
        for mask in range(1, 1 << len(here)):
            used = [s for k, s in enumerate(here) if mask >> k & 1]
            rest = v
            for s in used:
                rest ^= s.v
            yield used, rest

    def value_on(self, deg: Trideg, v: int, page: int) -> int | None:
        """d_page(v), None unless v is known to survive to E_page and the value is known."""
        basis, out = self.basis(deg), self.hidden.out
        for used, rest in self.writings(deg, v):
            outer, total = begin(out), 0
            parts = [self.before_sum(s, page + 1) for s in used]
            parts += [
                self.hidden.before(basis[b], page + 1) for b in ct.bits(rest)
            ]
            for got in parts:
                if got is None or 0 < got[0] < page:
                    break
                total ^= got[1]
            else:
                end(out, outer, True)
                return total
            end(out, outer, False)
        return None

    def _targets(self, deg: Trideg, page: int) -> Space:
        """As in `Sphere`, but where several classes die early it asks which of their sums live on."""
        whole = span(1 << b for b in range(len(self.basis(deg))))
        if not len(whole):
            return whole
        out: list[int] = []
        for r in range(2, page):
            src = (deg[0] + 1, deg[1] - r, deg[2])
            if src[1] < 0 or not self.ext.nonzero(src):
                continue
            got = self.images(src, r)
            if got is None:
                return whole
            out += got
        return span(out)

    def images(self, src: Trideg, r: int) -> list[int] | None:
        """Classes that span every value of d_r on `src`, None if that is not known."""
        pool: dict[int, list[tuple[int, int]]] = {}
        for b, e in enumerate(self.basis(src)):
            got = self.hidden.before(e, r + 1)
            if got is None:
                return None
            if got[0]:
                pool.setdefault(got[0], []).append((got[1], 1 << b))
        for q in range(2, r):
            if len(pool.get(q, ())) < 2:
                continue
            shorter = self.targets((src[0] - 1, src[1] + q, src[2]), q)
            for v in relations(pool[q], shorter):
                for s in range(q + 1, r + 1):
                    value = self.value_on(src, v, s)
                    if value is None:
                        return None
                    if value:
                        pool.setdefault(s, []).append((value, v))
                        break
        return [value for value, _ in pool.get(r, ())]

    def _proved(self, deg: Trideg, page: int) -> Space:
        out = super()._proved(deg, page)
        for r in range(2, page):
            for s in self.sums.get((deg[0] + 1, deg[1] - r, deg[2]), ()):
                if s.known and s.known[0] == r and out.add(s.known[1]):
                    note_ids(self.hidden.out, s.ids)
        return out

    def vector_candidates(
        self, v: int, deg: Trideg, page: int, given: set[int] | None
    ) -> set[int] | None:
        """`Sphere.candidates` for a vector."""
        to = (deg[0] - 1, deg[1] + page, deg[2])
        size = len(self.basis(to))
        if given is None and size > LIST:
            return None
        found = set(range(1 << size)) if given is None else given
        proved = self.proved(to, page)
        found = {
            t for t in found if t in proved or self.may_be_permanent(to, t)
        }
        try:
            image = apply(self.i(deg), v)
            if image and ct.proved_permanent(self.co, deg, image):
                columns, zero = self.i(to), self.co.may_be_hit(to, page)
                found = {t for t in found if apply(columns, t) in zero}
        except Unknown:
            pass
        return found


def relations(rows: Iterable[tuple[int, int]], modulo: Space) -> list[int]:
    """The sums of the second entries over the independent relations between the first ones."""
    pivots: dict[int, tuple[int, int]] = {}
    out = []
    # the leading bits of `modulo` are cleared first, so what is left is reduced
    clean = reduced(modulo)
    for given, v in rows:
        x = clear(clean, given)
        while x and x.bit_length() in pivots:
            a = pivots[x.bit_length()]
            x, v = x ^ a[0], v ^ a[1]
        if x:
            pivots[x.bit_length()] = x, v
        else:
            out.append(v)
    return out


def reduced(space: Space) -> dict[int, int]:
    """The rows of a space, none with the leading bit of another."""
    rows: dict[int, int] = {}
    for lead in sorted(space.rows):
        rows[lead] = clear(rows, space.rows[lead])
    return rows


def clear(rows: dict[int, int], v: int) -> int:
    for lead in sorted(rows, reverse=True):
        if v >> lead & 1:
            v ^= rows[lead]
    return v


class VectorProducts(Products):
    """Rule P, for vectors and with the sums as factors."""

    s: VectorSphere

    def learn(self, out: dict[Elt, Verdict], max_stem: int) -> None:
        super().learn(out, max_stem)
        of = {a: ids_of(out, self.factors[a][0]) for a in self.use}
        todo = []
        for deg, here in self.s.sums.items():
            for s in here:
                if s.verdict.status == "survives":
                    span_ = self.cycles.setdefault(deg, Span())
                    if span_.add(s.v, s.ids):
                        todo.append((deg, s.v, s.ids))
        listed = self.listed | {self.degree(e) for e in out}
        while todo:
            deg, x, why = todo.pop()
            for a in self.use:
                f = self.factors[a][1]
                to = deg[0] + f[0], deg[1] + f[1], deg[2] + f[2]
                if to[0] > max_stem or (a == TAU and to not in listed):
                    continue
                y = self.times_vector(a, deg, x)
                if y and self.cycles.setdefault(to, Span()).add(y, why | of[a]):
                    todo.append((to, y, why | of[a]))
        self.of_sums: dict[Trideg, list[tuple[int, str, Sum]]] = {}
        for deg, here in self.s.sums.items():
            for s in here:
                if s.verdict.status == "survives":
                    continue
                for a in self.use:
                    f = self.factors[a][1]
                    y = self.times_vector(a, deg, s.v)
                    to = deg[0] + f[0], deg[1] + f[1], deg[2] + f[2]
                    if y and to[0] <= max_stem:
                        self.of_sums.setdefault(to, []).append((y, a, s))

    def differential(self, deg: Trideg, v: int, page: int) -> int | None:
        if self.permanent(deg, v):
            return 0
        return self.s.value_on(deg, v, page)

    def study(self, e: Elt, pages: Sequence[int]) -> Values | None:
        """The rule for a basis element, and what the sums add."""
        out = super().study(e, pages) or {}
        deg = self.degree(e)
        if all(out.get(r) == {0} for r in pages) and out:
            return out
        self.by_sums(deg, 1 << self.s.ext.index[e][1], pages, out)
        return out or None

    def by_sums(
        self,
        deg: Trideg,
        x: int,
        pages: Sequence[int],
        out: Values,
        but: Sum | None = None,
    ) -> None:
        """P3 with a sum y: x = a y + c, c a permanent cycle."""
        for v, a, y in self.of_sums.get(deg, ()):
            outer, old = begin(self.out), dict(out)
            if y is not but and self.permanent(deg, v ^ x):
                note(self.out, self.factors[a][0])
                self.from_sum(a, y, deg, pages, out)
            end(self.out, outer, out != old)

    def from_sum(
        self, a: str, y: Sum, deg: Trideg, pages: Sequence[int], out: Values
    ) -> None:
        low = y.deg
        for r in range(2, max(pages, default=1) + 1):
            got = self.s.before_sum(y, r + 1)
            if got is None or 0 < got[0] < r:
                return
            to = deg[0] - 1, deg[1] + r, deg[2]
            value: int | None = 0
            if got[0]:
                value = self.times_vector(
                    a, (low[0] - 1, low[1] + r, low[2]), got[1]
                )
            if value is None:
                return
            if r not in pages or not self.complete(to):
                continue
            narrow(out, r, self.up_to(value, to, r))

    def up_to(self, value: int, to: Trideg, r: int) -> set[int]:
        """The classes of Ext that may represent `value` on E_r."""
        if value in self.s.proved(to, r):
            return {0}
        return {
            value ^ t for t in elements(self.s.targets(to, r).rows.values())
        }

    def study_vector(self, s: Sum, pages: Sequence[int]) -> Values | None:
        """`study` for a sum."""
        deg, x = s.deg, s.v
        if self.permanent(deg, x):
            return {r: {0} for r in pages}
        out: Values = {}
        for a in self.use:
            f = self.factors[a][1]
            y = self.times_vector(a, deg, x)
            if y is None:
                continue
            up = deg[0] + f[0], deg[1] + f[1], deg[2] + f[2]
            outer, old = begin(self.out), dict(out)
            note(self.out, self.factors[a][0])
            self.from_multiple(a, deg, (up, y), pages, out)
            end(self.out, outer, out != old)
        for v, a, e in self.multiples.get(deg, ()):
            outer, old = begin(self.out), dict(out)
            if self.permanent(deg, v ^ x):
                note(self.out, self.factors[a][0])
                self.from_factor(a, e, deg, pages, out)
            end(self.out, outer, out != old)
        self.by_sums(deg, x, pages, out, but=s)
        return out or None


class VectorComplex(Complex):
    """Rule M for a vector."""

    def study_vector(self, x: Sum, pages: Sequence[int]) -> Values | None:
        s, deg, v = self.s, x.deg, x.v
        basis = s.basis(deg)
        up = (deg[0] + self.stem, deg[1], deg[2] + self.weight)
        if up[0] > self.last or apply(s.h(self.h, deg), v):
            return None
        same = elements(apply(self.bottom_columns(up), u) for u in s.i(up))
        cases = []
        for start in self.vector_lifts(v, basis, deg, up):
            case = self.one_coset({start ^ u for u in same}, deg, up, pages)
            if case is not None:
                cases.append(case)
        if not cases:
            raise ArithmeticError(f"{self.name}: no lift of {v} at {deg}")
        return {
            r: set().union(*(c[r] for c in cases))
            for r in pages
            if all(r in c for c in cases)
        }

    def vector_lifts(
        self, v: int, basis: list[Elt], deg: Trideg, up: Trideg
    ) -> list[int]:
        """`lifts` for a vector: a multiple of tau if i(v) = 0."""
        s, j = self.s, self.bottom_columns(up)
        if all(basis[b][1] for b in ct.bits(v)):
            over = (deg[0], deg[1], deg[2] + 1)
            s.basis(over)
            below = 0
            for b in ct.bits(v):
                g, k = basis[b]
                below |= 1 << s.ext.index[g, k - 1][1]
            ys = solve(s.p(up), apply(s.h(self.h, over), below))
            if not ys:
                raise Unknown("a preimage under p")
            return [apply(j, ys[0])]
        found = solve(self.top_columns(up), apply(s.i(deg), v))
        if not found:
            raise Unknown("a lift to the complex")
        seen = span(apply(j, u) for u in s.i(up))
        more = [u for u in j if u and seen.add(u)]
        return [found[0] ^ u for u in elements(more)]


class VectorDuality(Duality):
    def study_vector(self, s: Sum, pages: Sequence[int]) -> Values | None:
        out: Values = {}
        ledger = self.s.hidden.out
        for v, stop, (last, then), factor, ids in self.pairs.get(s.deg, ()):
            outer, old = begin(ledger), dict(out)
            if self.products.permanent(s.deg, v ^ s.v):
                note_ids(ledger, ids)
                for r in pages:
                    if r <= min(stop, last):
                        narrow(out, r, {0})
                if then and then[0] in pages and then[0] <= stop and factor:
                    self.next(s.deg, then, factor, out)
            end(ledger, outer, out != old)
        return out or None


def narrow(out: Values, page: int, values: set[int]) -> None:
    out[page] = out[page] & values if page in out else values


class VectorRule(RuleM):
    """The rules of `RuleM`, with verdicts on sums."""

    sphere: VectorSphere

    def __init__(
        self,
        folder: Path | None,
        ext: Ext,
        co: Cofibre,
        maps: Maps,
        products: Path | None = None,
        last_stem: int = 0,
        groups: tuple[Path, Path] | None = None,
        duality: str | None = None,
        *,
        gone: ct.Gone | None = None,
    ) -> None:
        super().__init__(None, ext, co, maps, groups=groups)
        self.sphere = VectorSphere(ext, co, maps)
        self.gone = gone or {}
        small = [
            VectorComplex(folder, n, self.sphere)
            for n in COMPLEXES
            if folder is not None
        ]
        self.speakers: list[VectorComplex | VectorProducts | VectorDuality] = [
            *small
        ]
        if products:
            table = VectorProducts(products, self.sphere, last_stem)
            self.speakers.append(table)
            if folder and duality:
                orders = ORDERS if duality == "orders" else None
                self.speakers.append(VectorDuality(small, table, orders))
        self.complexes = [*self.speakers]
        self.now: Sum | None = None
        self.names_at = ct.cofibre_names(co)
        self.over: dict[Trideg, list[Trideg]] = {}
        for cdeg in self.names_at:
            got = ct.delta_columns(self.names_at, maps, cdeg)
            if got is not None:
                self.over.setdefault(got[0], []).append(cdeg)

    # ------------------------------------------------------------ the sums

    def apply(self, out: dict[Elt, Verdict], max_stem: int) -> int:
        count = super().apply(out, max_stem)
        return count or self.study_sums(out, max_stem)

    def study_sums(self, out: dict[Elt, Verdict], max_stem: int) -> int:
        """New sums, and new verdicts on old ones; how many facts that gives."""
        self.know(out, max_stem)
        count = 0
        for deg in sorted({self.degree(e) for e in out}):
            if 1 <= deg[0] <= max_stem:
                count += self.find(out, deg)
        self.know(out, max_stem)
        new = []
        for here in self.sphere.sums.values():
            for s in here:
                if s.verdict.status == "survives" or s.known:
                    continue
                fresh(out)
                note_ids(out, s.ids)
                try:
                    found = self.decide_sum(s)
                except ArithmeticError as why:
                    self.contradiction(
                        out, self.lead(s), f"{self.kind(s)}: {why}"
                    )
                    continue
                if found is not None:
                    new.append((s, found, reads(out)))
        for s, found, ids in new:
            fresh(out)
            note_ids(out, ids)
            self.record(out, s, found)
        self.tally["facts on sums"] += count + len(new)
        return count + len(new)

    def degree(self, e: Elt) -> Trideg:
        return e[0][0], e[0][1], self.sphere.ext.weight[e[0]] - e[1]

    def lead(self, s: Sum) -> Elt:
        return self.sphere.basis(s.deg)[next(ct.bits(s.v))]

    def kind(self, s: Sum) -> str:
        basis = self.sphere.basis(s.deg)
        return "sum:" + "+".join(name(basis[b]) for b in ct.bits(s.v))

    def record(self, out: dict[Elt, Verdict], s: Sum, found: Sum) -> None:
        s.verdict, s.must, s.known = found.verdict, found.must, found.known
        if isinstance(out, Ledger):
            out.by = s.verdict.rule
            s.ids = frozenset({out._add(self.lead(s), s.verdict, self.kind(s))})

    def find(self, out: dict[Elt, Verdict], deg: Trideg) -> int:
        """The independent relations at `deg` that are not sums yet."""
        sphere = self.sphere
        pool: dict[int, list[tuple[int, int]]] = {}
        premises: dict[int, Ids] = {}
        for b, e in enumerate(sphere.basis(deg)):
            d = sphere.hidden.known.get(e)
            if d is not None:
                pool.setdefault(d[0], []).append((d[2], 1 << b))
                premises[1 << b] = ids_of(out, e)
        here = sphere.sums.setdefault(deg, [])
        for s in here:
            if s.known:
                pool.setdefault(s.known[0], []).append((s.known[1], s.v))
                premises[s.v] = s.ids
        count = 0
        for q, rows in sorted(pool.items()):
            if len(rows) < 2:
                continue
            fresh(out)
            zero = sphere.proved((deg[0] - 1, deg[1] + q, deg[2]), q)
            why = reads(out)
            old = span(s.v for s in here)
            # each relation is wanted with the rows that enter it
            tags = [(value, 1 << k) for k, (value, _) in enumerate(rows)]
            for tag in relations(tags, zero):
                v, ids = 0, why
                for k in ct.bits(tag):
                    v ^= rows[k][1]
                    ids |= premises[rows[k][1]]
                if not old.add(v):
                    continue
                pages = [
                    r
                    for r in range(q + 1, deg[0] + 2)
                    if sphere.ext.nonzero((deg[0] - 1, deg[1] + r, deg[2]))
                ]
                text = f"d_2, ..., d_{q} vanish: the values cancel"
                verdict = (
                    Verdict("open", "S", text, ",".join(map(str, pages)))
                    if pages
                    else Verdict("survives", "S", text)
                )
                s = Sum(deg, v, verdict, q)
                fresh(out)
                note_ids(out, ids)
                self.record(out, s, s)
                here.append(s)
                count += 1
        return count

    # --------------------------------------------------------- the verdicts

    def values(self, e: Elt, pages: Sequence[int]) -> Values:
        s = self.now
        if s is None:
            return super().values(e, pages)
        out: Values = {}
        self.spoke = set()
        ledger = self.sphere.hidden.out
        for m in self.speakers:
            outer, old = begin(ledger), dict(out)
            try:
                got = m.study_vector(s, pages)
            except Unknown:
                end(ledger, outer, False)
                continue
            if got:
                self.spoke.add(m.letter)
            for r, values in (got or {}).items():
                narrow(out, r, values)
            end(ledger, outer, bool(got) and out != old)
        for r in pages:
            to = (s.deg[0] - 1, s.deg[1] + r, s.deg[2])
            if self.sphere.ext.nonzero(to):
                outer = begin(ledger)
                left = self.sphere.vector_candidates(s.v, s.deg, r, out.get(r))
                end(ledger, outer, left != out.get(r))
                if left is not None:
                    out[r] = left
        return out

    def decide_sum(self, s: Sum) -> Sum | None:
        """A verdict on s that says more than the one it has."""
        old = s.verdict
        pages = [int(p) for p in old.pages.split(",")]
        rule, must = "S", s.must
        try:
            image = apply(self.sphere.i(s.deg), s.v)
        except Unknown:
            image = None
        pages, why = self.by_cells(s, image, pages)
        if why and not must:
            must, rule = why, why[:1]
        if not pages:
            if must:
                raise ArithmeticError(f"no differential is left, yet {must}")
            return self.new(
                s, Verdict("survives", "B2", "no target is left"), must
            )
        verdict = self.by_lift(s, pages)
        if verdict is None:
            verdict = self.by_values(s, pages, must)
        if verdict is None and (
            must != s.must or len(pages) < len(old.pages.split(","))
        ):
            verdict = Verdict(
                "open", rule, old.detail, ",".join(map(str, pages))
            )
        if verdict is None or (verdict == old and must == s.must):
            return None
        if verdict.status == "survives" and must:
            raise ArithmeticError(f"{verdict.detail}, yet {must}")
        return self.new(s, verdict, must)

    def new(self, s: Sum, verdict: Verdict, must: str) -> Sum | None:
        known = None
        if verdict.status == "dies":
            found = ct.parse_differential(self.sphere.ext, verdict)
            if found is not None:
                known = found[0], found[2]
            else:  # the page is known, the value is not
                page = verdict.detail.partition("_")[2].partition("(")[0]
                must = must or f"{verdict.rule}: {verdict.detail}"
                verdict = Verdict("open", verdict.rule, verdict.detail, page)
                if s.must and s.verdict.pages == page:
                    return None
        return Sum(s.deg, s.v, verdict, s.page, must, known=known)

    def by_cells(
        self, s: Sum, image: int | None, pages: list[int]
    ) -> tuple[list[int], str]:
        """The pages that the bottom cell and the classical data leave, and why s dies if they say so."""
        rules, co, deg = self.sphere.rules, self.sphere.co, s.deg
        why = ""
        dies = ct.source_page(co, deg, image) if image else None
        cycle = image is not None and (
            not image or ct.proved_permanent(co, deg, image)
        )
        left = []
        for r in pages:
            to = deg[0] - 1, deg[1] + r, deg[2]
            if dies and r > dies[0]:
                continue
            if (cycle or (dies and r < dies[0])) and not rules.target_in_ker_i(
                to, r
            ):
                continue
            left.append(r)
        if dies:
            why = f"B1: its image supports d_{dies[0]} of the cofibre"
        last = self.gone.get((deg[0], deg[1]))
        basis = self.sphere.basis(deg)
        if last is not None and any(
            self.sphere.ext.torsion[basis[b][0]] is None for b in ct.bits(s.v)
        ):
            left = [r for r in left if r <= last]
            why = why or f"C: it dies classically by page {last}"
        return left, why

    def by_lift(self, s: Sum, pages: list[int]) -> Verdict | None:
        """Rules T1 and T3."""
        sp = self.sphere
        found = ct._decide_by_lift(
            sp.ext,
            sp.co,
            sp.maps,
            self.names_at,
            self.over.get(s.deg, []),
            s.deg,
            s.v,
        )
        if found is None or found.status != "open":
            return found
        low = int(found.detail.partition("r < ")[2].partition(";")[0])
        left = [r for r in pages if r >= low]
        if not left:
            return Verdict("survives", "T1", "no page is left")
        if left == pages:
            return None
        return Verdict("open", "T1-", found.detail, ",".join(map(str, left)))

    def by_values(self, s: Sum, pages: list[int], must: str) -> Verdict | None:
        """Rules M, P, F, K, by `RuleM.decide`."""
        e, mortal = self.lead(s), self.mortal
        self.now, self.mortal = s, ({e: must} if must else {})
        try:
            found = self.decide(
                e,
                Verdict(
                    "open", "S", s.verdict.detail, ",".join(map(str, pages))
                ),
            )
        finally:
            self.now, self.mortal = None, mortal
        if found is None:
            return None
        rule = "".join(sorted(self.spoke)) or "K"
        return Verdict(found.status, rule, found.detail, found.pages)


def write_sums(path: Path, rule: VectorRule) -> None:
    with path.open("w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(
            [
                *("stem", "filtration", "weight", "sum", "status", "rule"),
                *("detail", "open_pages", "not_permanent", "fact"),
            ]
        )
        for deg, here in sorted(rule.sphere.sums.items()):
            for s in here:
                v = s.verdict
                w.writerow(
                    [
                        *(*deg, rule.kind(s).removeprefix("sum:")),
                        *(v.status, v.rule, v.detail, v.pages, s.must),
                        " ".join(map(str, sorted(s.ids))),
                    ]
                )


def main() -> None:
    args = ct.arguments(RuleM).parse_args()
    gone = ct.read_gone(args.classical) if args.classical else None
    made: list[VectorRule] = []

    def rule(*inputs: Any) -> VectorRule:
        made.append(VectorRule(*inputs, gone=gone))
        return made[0]

    try:
        ct.main(rule)
    finally:
        if made and args.out:
            write_sums(args.out / "sums.csv", made[0])


if __name__ == "__main__":
    main()
