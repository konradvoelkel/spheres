"""Exact sequences between cells (SPEC §3.12): what three neighbouring groups say about each other.

An item of `sequences` names three groups A → B → C that follow one another, each a cell of an atlas whose indices are
expressions in the sequence's parameters; from C the sequence goes on to A with the parameters moved by `shift` (a
boundary map: one degree lower). Where `where` holds for the parameters, it is exact at B, at C and at the next A.

`Sequences` reads the groups off a resolved table and gives
- the values the sequence forces (`derived`): 0 between two zeros, and an isomorphism between two zeros;
- what it says about a cell without a value (`says`): quotient of, subgroup of, a bound for the order, or the order;
- what is wrong (`violations`).
Extensions are never derived.
"""

from __future__ import annotations

import math
from collections.abc import Iterator
from dataclasses import dataclass, field
from typing import Any

from . import terms as T
from .candidates import (
    STATUS_ORDER,
    VERIF_ORDER,
    Candidate,
    Table,
    incomplete,
    passed,
    ranked,
    valueless,
    weaker,
)
from .domain import ExactSequence
from .expr import MAX_TRIES, ExprError, compile_expr
from .kinds import KINDS, Idx, cell_key

# a run of known groups between two zeros is followed at most this far
MAX_RUN = 60

# a position in a sequence: the values of the parameters and which of the three groups
Pos = tuple[tuple[int, ...], int]


@dataclass(frozen=True)
class Group:
    """A group of a sequence over a base: its normal form at the sequence's localization, and where the value is from."""

    nf: T.NF
    plain: str
    cand: Candidate | None  # None: a vanishing rule, outside the window
    status: str
    verification: str
    gv: dict[str, Any] | None = None

    @property
    def zero(self) -> bool:
        return self.nf.zero

    @property
    def rank(self) -> int:
        n = self.nf
        return n.rank + n.lrank + len(n.padic) + n.qrank

    @property
    def torsion(self) -> tuple[int, ...]:
        return (*self.nf.torsion, *self.nf.ltorsion)

    @property
    def order(self) -> int | None:
        """The order of a finite group."""
        return None if self.rank else math.prod(self.torsion)

    def generators(self) -> dict[int, int]:
        """dim A/p for every prime p with p-torsion; 0 stands for the other primes (the rank)."""
        out: dict[int, int] = {0: self.rank}
        for q in self.torsion:
            p = _prime(q)
            out[p] = out.get(p, self.rank) + 1
        return out


def _prime(q: int) -> int:
    return next(p for p in range(2, q + 1) if q % p == 0)


@dataclass
class Sequence:
    """One sequence of the data, its expressions compiled and its cells laid out."""

    item: ExactSequence
    atlases: tuple[str, ...]
    shift: tuple[int, ...]
    cells: dict[Pos, tuple[Idx, Idx]] = field(default_factory=dict)
    exact: set[Pos] = field(default_factory=set)

    @property
    def id(self) -> str:
        return self.item.id

    @property
    def localization(self) -> dict[str, Any] | None:
        loc = self.item.localization
        return dict(loc) if loc else None

    def after(self, p: Pos) -> Pos:
        env, k = p
        if k < 2:
            return env, k + 1
        return tuple(a + b for a, b in zip(env, self.shift, strict=True)), 0

    def before(self, p: Pos) -> Pos:
        env, k = p
        if k > 0:
            return env, k - 1
        return tuple(a - b for a, b in zip(env, self.shift, strict=True)), 2

    def arrow(self, p: Pos) -> str:
        """The name of the map that leaves the group, as TeX."""
        return self.item.terms[p[1]].map


def lay_out(A: Any, item: ExactSequence) -> Sequence:
    """The positions of a sequence that meet a window (`A` is the `engine.Engine`), with their cells. The parameters run
    through the box that the windows' bounds give, as a family's do."""
    params = list(item.params)
    names = set(params)
    where = compile_expr(item.where, names)
    terms = item.terms
    fns = [
        (
            {k: compile_expr(v, names) for k, v in t.target.items()},
            {k: compile_expr(v, names) for k, v in t.source.items()},
        )
        for t in terms
    ]
    seq = Sequence(
        item,
        tuple(t.atlas for t in terms),
        tuple(int(item.shift.get(p, 0)) for p in params),
    )
    bound = 1
    for a in seq.atlases:
        disp = A.display(a)
        bound = max(
            [bound, *(abs(v) for v in disp.values() if isinstance(v, int))]
        )
    box = range(-1, 2 * bound + 3)
    if len(box) ** len(params) > MAX_TRIES:
        raise ExprError(
            f"sequence {item.id!r}: more than {MAX_TRIES} combinations of the parameters"
        )

    def place(p: Pos) -> None:
        if p in seq.cells:
            return
        env = dict(zip(params, p[0], strict=True))
        t, s = fns[p[1]]
        seq.cells[p] = (
            {k: int(f(env)) for k, f in t.items()},
            {k: int(f(env)) for k, f in s.items()},
        )

    def rec(env: tuple[int, ...]) -> None:
        if len(env) < len(params):
            for v in box:
                rec((*env, v))
            return
        if not where(dict(zip(params, env, strict=True))):
            return
        ps: list[Pos] = [(env, 0), (env, 1), (env, 2), seq.after((env, 2))]
        for p in ps:
            place(p)
        if not any(A.in_window(seq.atlases[p[1]], *seq.cells[p]) for p in ps):
            return
        place(seq.after(ps[3]))
        seq.exact.update(ps[1:])

    rec(())
    return seq


class Sequences:
    """The sequences of an atlas, read against a resolved table."""

    def __init__(self, A: Any):
        self.A = A
        self.all = [lay_out(A, it) for it in A.dom.sequences.values()]
        self._zero = [
            (
                r.atlas,
                compile_expr(r.where, KINDS[A.kind(r.atlas)].vanishing_names),
                r,
            )
            for r in A.dom.rules.values()
            if r.kind == "vanishing"
            and r.status == "proved"
            and not A.localization(r)
        ]

    # ---- reading the groups

    def bases(self, seq: Sequence) -> list[str]:
        return sorted(self.A.applicable_bases(seq.item.base, seq.atlases[0]))

    def group(
        self, table: Table, seq: Sequence, p: Pos, base: str
    ) -> Group | None:
        """The group at a position over a base, at the sequence's localization: the best value of the cell that is
        concrete and can be brought there; outside the window only what a vanishing rule says. None: not known."""
        if p not in seq.cells:
            return None
        atlas = seq.atlases[p[1]]
        t, s = seq.cells[p]
        kind = KINDS[self.A.kind(atlas)]
        if not kind.valid(t, s):
            return None
        if not self.A.in_window(atlas, t, s):
            return self._vanishes(atlas, kind.coords(t, s), base)
        slot = table.get((atlas, cell_key(t, s), "sections"))
        if not slot:
            return None
        char = self.A.characteristic(base)
        for i in ranked(slot["cands"], base):
            c = slot["cands"][i]
            if c.status not in ("proved", "announced") or valueless(c):
                continue
            if incomplete(c) or c.sheaf:
                continue
            g = self._read(c, seq.localization, char)
            if g is not None:
                return g
        return None

    def _read(
        self, c: Candidate, loc: dict[str, Any] | None, char: Any
    ) -> Group | None:
        gv = self.A.localized_value(
            {
                "cand": c,
                "latex": c.latex,
                "plain": c.plain,
                "verification": c.verification,
            },
            loc,
            char,
        )
        term = self.A.plain_term(str(gv["plain"])) if gv else None
        if gv is None or term is None:
            return None
        try:
            nf = T.normalize(term, self.A.voc)
        except (T.TermError, ExprError):
            return None
        if not nf.concrete:
            return None
        return Group(nf, str(gv["plain"]), c, c.status, c.verification, gv)

    def _vanishes(self, atlas: str, coords: Idx, base: str) -> Group | None:
        for a, where, r in self._zero:
            if (
                a == atlas
                and base in self.A.applicable_bases(r.base, a)
                and where(coords)
            ):
                return Group(T.NF(), "0", None, "proved", r.verification.level)
        return None

    # ---- the values a sequence forces

    def derived(self, table: Table) -> list[Candidate]:
        """One pass: 0 at a place whose two neighbours are 0, and, where A → B has a 0 before A and a 0 after B and is
        exact at both, the value of one of the two in the other. Only into slots without a value at this localization
        or an integral one; from proved or announced values, the result no stronger than any input."""
        out: list[Candidate] = []
        for seq in self.all:
            for base in self.bases(seq):
                for p in sorted(seq.exact):
                    out += self._forced(table, seq, p, base)
        return out

    def _forced(
        self, table: Table, seq: Sequence, p: Pos, base: str
    ) -> Iterator[Candidate]:
        before = self.group(table, seq, seq.before(p), base)
        if before is None or not before.zero:
            return
        here = self.group(table, seq, p, base)
        q = seq.after(p)
        there = self.group(table, seq, q, base)
        if here is None and there is not None and there.zero:
            yield from self._put(
                seq, p, base, there, [before], "0 between two zero groups in"
            )
            return
        if q not in seq.exact or (here is None) == (there is None):
            return
        last = self.group(table, seq, seq.after(q), base)
        if last is None or not last.zero:
            return
        frm, to = (here, q) if here is not None else (there, p)
        assert frm is not None
        yield from self._put(
            seq, to, base, frm, [before, last], "isomorphic by exactness in"
        )

    def _put(
        self,
        seq: Sequence,
        p: Pos,
        base: str,
        frm: Group,
        zeros: list[Group],
        how: str,
    ) -> Iterator[Candidate]:
        atlas = seq.atlases[p[1]]
        t, s = seq.cells[p]
        if not self.A.in_window(atlas, t, s) or frm.cand is None:
            frm = next((z for z in zeros if z.cand and frm.zero), frm)
        if not self.A.in_window(atlas, t, s) or frm.cand is None:
            return
        if (atlas, cell_key(t, s), base) in passed(frm.cand):
            return
        it = seq.item
        prop = {
            "by": seq.id,
            "status": weaker(
                STATUS_ORDER, it.status, *(z.status for z in zeros)
            ),
            "verification": weaker(
                VERIF_ORDER,
                it.verification.level,
                *(z.verification for z in zeros),
            ),
            "localization": seq.localization,
        }
        assert frm.gv is not None
        c: Candidate = self.A.carry(
            frm.gv, atlas, t, s, [base], seq.id, prop, base, how
        )
        # with what the values read require and the base does not meet, the zeros' too
        c.hypotheses = sorted(
            set(c.hypotheses).union(
                it.base.requires,
                *(
                    self.A.unmet(z.cand.hypotheses, base)
                    for z in zeros
                    if z.cand
                ),
            )
        )
        yield c

    # ---- what it says about a cell without a value

    def says(
        self, table: Table
    ) -> Iterator[tuple[str, tuple[Any, ...], dict[str, Any]]]:
        """(atlas, cell key, {rule, text, status, base}) for every place whose group is not known at the sequence's
        localization, where its neighbours bound it."""
        for seq in self.all:
            for base in self.bases(seq):
                for p in sorted(seq.exact):
                    atlas = seq.atlases[p[1]]
                    t, s = seq.cells[p]
                    if not self.A.in_window(atlas, t, s):
                        continue
                    if self.group(table, seq, p, base) is not None:
                        continue
                    said = self._bound(table, seq, p, base)
                    if said:
                        text, status = said
                        yield (
                            atlas,
                            cell_key(t, s),
                            {
                                "rule": seq.id,
                                "kind": "sequence",
                                "text": text,
                                "status": weaker(
                                    STATUS_ORDER, seq.item.status, status
                                ),
                                "base": base,
                            },
                        )

    def _bound(
        self, table: Table, seq: Sequence, p: Pos, base: str
    ) -> tuple[str, str] | None:
        a = self.group(table, seq, seq.before(p), base)
        c = self.group(table, seq, seq.after(p), base)
        loc = seq.localization
        part = f"{loc['at']}-primary " if loc and "at" in loc else ""
        if a is None and c is None:
            return None
        order = self._order_by_run(table, seq, p, base)
        if order is not None:
            n, status = order
            return f"the {part}order is {n}", status
        if a is not None and a.zero:
            if c is None:
                return None
            return f"a subgroup of {c.plain}", weaker(
                STATUS_ORDER, a.status, c.status
            )
        if c is not None and c.zero:
            if a is None:
                return None
            return f"a quotient of {a.plain}", weaker(
                STATUS_ORDER, a.status, c.status
            )
        if a is None or c is None:
            return None
        st = weaker(STATUS_ORDER, a.status, c.status)
        if a.order is not None and c.order is not None:
            return f"the {part}order divides {a.order * c.order}", st
        return f"the rank is at most {a.rank + c.rank}", st

    def _order_by_run(
        self, table: Table, seq: Sequence, p: Pos, base: str
    ) -> tuple[int, str] | None:
        """The order of the one unknown group in an exact run between two zeros whose other groups are finite."""
        num = den = 1
        status = "proved"
        for step in (seq.before, seq.after):
            q, sign = p, 1
            for _ in range(MAX_RUN):
                q, sign = step(q), -sign
                g = self.group(table, seq, q, base)
                if g is None or g.order is None:
                    return None
                status = weaker(STATUS_ORDER, status, g.status)
                if g.zero:
                    break
                if q not in seq.exact:
                    return None
                if sign < 0:
                    num *= g.order
                else:
                    den *= g.order
            else:
                return None
        return (num // den, status) if num % den == 0 else None

    # ---- what is wrong

    def violations(self, table: Table) -> Iterator[tuple[Sequence, str]]:
        """Places whose three groups no exact sequence can have, and runs between two zeros whose ranks or orders do
        not cancel."""
        for seq in self.all:
            for base in self.bases(seq):
                for p in sorted(seq.exact):
                    ps = (seq.before(p), p, seq.after(p))
                    a, b, c = (self.group(table, seq, q, base) for q in ps)
                    if a and b and c:
                        why = impossible(a, b, c)
                        if why:
                            yield (
                                seq,
                                f"{why} in {self.show(seq, ps, (a, b, c))}",
                            )
                    if a and a.zero:
                        yield from self._run(table, seq, p, base)

    def _run(
        self, table: Table, seq: Sequence, p: Pos, base: str
    ) -> Iterator[tuple[Sequence, str]]:
        """The run that starts after a zero at the place `p`, up to the next zero."""
        ps, gs = [], []
        for _ in range(MAX_RUN):
            g = self.group(table, seq, p, base)
            if g is None:
                return
            if g.zero:
                break
            if p not in seq.exact:
                return
            ps.append(p)
            gs.append(g)
            p = seq.after(p)
        else:
            return
        if sum((-1) ** i * g.rank for i, g in enumerate(gs)):
            yield (
                seq,
                f"the ranks do not cancel in 0 → {self.show(seq, ps, gs)} → 0",
            )
        orders = [g.order for g in gs]
        if None not in orders:
            even = math.prod(o or 1 for o in orders[::2])
            odd = math.prod(o or 1 for o in orders[1::2])
            if even != odd:
                yield (
                    seq,
                    f"the orders do not cancel in 0 → {self.show(seq, ps, gs)} → 0",
                )

    def show(self, seq: Sequence, ps: Any, gs: Any) -> str:
        return " → ".join(
            f"{self.tex(seq, p)} = {g.plain}"
            for p, g in zip(ps, gs, strict=True)
        )

    def tex(self, seq: Sequence, p: Pos) -> str:
        return KINDS[self.A.kind(seq.atlases[p[1]])].group_tex(*seq.cells[p])


def impossible(a: Group, b: Group, c: Group) -> str | None:
    """Why no exact sequence A → B → C of finitely generated groups has these groups, or None: B has a subgroup that is
    a quotient of A, and its quotient is a subgroup of C. Necessary conditions only: rank, order, exponent, and the
    number of generators at every prime."""
    if b.rank > a.rank + c.rank:
        return f"rank {b.rank} > {a.rank} + {c.rank}"
    if a.order is not None and c.order is not None and b.order is not None:
        if a.order * c.order % b.order:
            return f"the order {b.order} does not divide {a.order} · {c.order}"
        ea, eb, ec = (math.lcm(1, *g.torsion) for g in (a, b, c))
        if ea * ec % eb:
            return f"the exponent {eb} does not divide {ea} · {ec}"
    ga, gb, gc = a.generators(), b.generators(), c.generators()
    for p, n in gb.items():
        if n > ga.get(p, ga[0]) + gc.get(p, gc[0]):
            return f"{n} generators at {p or 'every prime'}, more than in its neighbours together"
    return None
