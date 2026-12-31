"""The engine (SPEC §4): from the records of the atlas (`domain.py`) to the value of every cell.

A cell position is (atlas, cell key, level). Candidates come from entries and tables (explicit),
families, isomorphism rules, vanishing rules, direct-sum rules (SPEC §4.3), and transport along a
proved isomorphism of a map. For every base the winning candidate is recorded (explicit on that base
> explicit on a more general base > family > isomorphism rule > direct sum > transport > vanishing).
A localized candidate (its item or its item's base completed at a prime, rationalized or with the
characteristic inverted, SPEC §4.9) ranks below every integral one: it is shown only where no
integral value is known.

`Engine` reads typed records only: a validated `Domain`, or `Records` while the validator is still at work. `model.Atlas` is
the engine of an atlas given as plain data.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping
from typing import Any

import deal

from . import terms as T
from .candidates import (
    ORIGIN_RANK,
    STATUS_ORDER,
    VERIF_ORDER,
    Candidate,
    Table,
    carried_as,
    covers,
    incomplete,
    loc_rank,
    order_width,
    passed,
    rank_on,
    ranked,
    resolved,
    same_localization,
    unique,
    valueless,
    weaker,
)
from .coefficients import char_of, loc_key, localize_nf
from .domain import (
    BaseUse,
    Citation,
    Domain,
    Entry,
    ExactSequence,
    Family,
    Item,
    Known,
    MapDef,
    MapRule,
    Records,
    Rule,
    TechniqueUse,
    Template,
    Value,
    sheaf_at,
)
from .domain import (
    Table as TableItem,
)
from .expr import MAX_TRIES, ExprError, compile_expr, early_tests, possible
from .kinds import (
    EXCEPTIONAL,
    INFTY,
    KINDS,
    MOTIVIC_SPECTRA,
    SPECTRA,
    WITH_STABLE_ROW,
    Idx,
    cell_key,
    transform,
)
from .sequences import Sequences
from .values import BOUND_KEYS, MOTIVIC_KINDS, fill_template, levels_of

# The requirement on a base under which the completion at ℓ and η is the ℓ-completion (SPEC §4.13;
# Hu–Kriz–Ormsby 2011, Theorem 1: characteristic 0 and cd₂(k[i]) < ∞ for ℓ = 2; characteristic 0,
# cd_ℓ(k) < ∞ and -1 a sum of squares for ℓ odd). The model uses it in one place only: a base rule
# at the (ℓ,η)-complete level reads the ℓ-complete values of its source base as (ℓ,η)-complete ones
# where that base meets it. Elsewhere the two localizations are never identified.
HKO_REQUIREMENT = {2: "hko_eta_2"}
HKO_REQUIREMENT_ODD = "hko_eta_odd"
# Where a base rule may carry integral values (SPEC §4.13), by atlas kind: the properties that the base it
# reads and every base it writes to must have, and the cells. Gant–Williams (arXiv 2510.10033v3): over an
# algebraically closed field of characteristic 0 the comparison of π_{s,w}(1) with the product of its
# p-completions is an isomorphism there (Corollary 3.2), and the completions do not depend on the field (p. 8).
INTEGRAL_BASE_CHANGE = {
    "motivic_stable": (
        frozenset({"alg_closed", "char_0"}),
        "s >= 1 and w >= -1",
    ),
}
# transport goes along chains of at most this many maps (a guard: the passes stop when nothing new comes)
MAX_PASSES = 16


def fill_bounds(
    known: Known | None, env: dict[str, int]
) -> dict[str, Any] | None:
    """What is known of an open value at one cell: every @{expr} evaluated (SPEC §3.4)."""
    if known is None:
        return None
    out: dict[str, Any] = {
        k: [fill_template(x, env) for x in getattr(known, k)]
        for k in BOUND_KEYS
        if getattr(known, k)
    }
    if known.nonzero:
        out["nonzero"] = True
    if known.order:
        named = zip(("p", "log_min", "log_max"), known.order, strict=True)
        out["order"] = {k: v for k, v in named if v is not None}
    if known.note:
        out["note"] = fill_template(known.note, env)
    return out


def plain_dict(d: Mapping[str, Any] | None) -> dict[str, Any] | None:
    """A record's mapping as the plain dict a candidate or an edge carries; None where there is none."""
    return dict(d) if d else None


def cited(cites: Iterable[Citation]) -> list[dict[str, Any]]:
    """Citations as the plain dicts the site reads: what is not said is left out."""
    return [
        {
            k: v
            for k, v in (
                ("ref", c.ref),
                ("locator", c.locator),
                ("role", c.role),
                ("note", c.note),
                ("second_hand", c.second_hand),
            )
            if v
        }
        for c in cites
    ]


def used(techniques: Iterable[TechniqueUse]) -> list[dict[str, Any]]:
    return [{"id": t.id, "role": t.role} for t in techniques]


def proved_props(ed: dict[str, Any], prop: str) -> list[dict[str, Any]]:
    """The recorded properties `prop` of an edge that may carry a value: proved, unqualified;
    those without a localization first (a property after completion carries values completed,
    SPEC §4.10)."""
    return sorted(
        (
            p
            for p in ed["props"]
            if p["property"] == prop
            and not p.get("qualifier")
            and p["status"] == "proved"
        ),
        key=lambda p: 1 if p.get("localization") else 0,
    )


def _level(it: Item) -> str:
    """The level an entry, a table or a family states its values at."""
    return str(it.level)


def _rational(gv: dict[str, Any]) -> bool:
    """Whether a picked group value is rationalized (SPEC §4.11)."""
    return (gv["cand"].localization or {}).get("kind") == "rationalization"


def _gives_more(gv: dict[str, Any], there: dict[str, Any] | None) -> bool:
    """Whether a value carried along an isomorphism says more than the one the cell holds: there is
    none, or a rationalized one and this is not (SPEC §4.11), or a localized one and this is the
    whole group (π_50(S^26) had only the 2-primary part of a table, although stem 24 is known)."""
    if there is None:
        return True
    if not there["cand"].localization:
        return False
    return not gv["cand"].localization or (
        _rational(there) and not _rational(gv)
    )


class Engine:
    def __init__(self, dom: Domain | Records):
        self.dom = dom
        self.voc = dom.voc
        self._anc: dict[str, list[str]] = {}
        self._win: dict[str, set[tuple[Any, ...]]] = {}
        self._fam: dict[str, list[Candidate]] = {}
        self._seq: Sequences | None = None
        self._table: Table | None = None
        self._base_table: Table | None = None
        # what plain_term() and _localized() have worked out: a few thousand values stand in all cells
        self._terms: dict[str, T.Term | None] = {}
        self._local: dict[tuple[Any, ...], tuple[str, str, bool] | None] = {}

    def kind(self, atlas_id: str) -> str:
        a = self.dom.atlases.get(atlas_id)
        return a.kind if a else ""

    def display(self, atlas_id: str) -> Mapping[str, int]:
        a = self.dom.atlases.get(atlas_id)
        return a.display if a else {}

    def properties(self, bid: str) -> tuple[str, ...]:
        b = self.dom.bases.get(bid)
        return b.properties if b else ()

    def characteristic(self, bid: str) -> Any:
        """What the base fixes of its characteristic (`coefficients.Char`), or None."""
        b = self.dom.bases.get(bid)
        return char_of(b.characteristic) if b else None

    # ---- bases -------------------------------------------------------------------------
    def ancestors(self, bid: str) -> list[str]:
        if bid in self._anc:
            return self._anc[bid]
        order, frontier, seen = [bid], [bid], {bid}
        while frontier:
            nxt = []
            for x in frontier:
                b = self.dom.bases.get(x)
                for parent in b.specializes if b else ():
                    if parent not in seen:
                        seen.add(parent)
                        order.append(parent)
                        nxt.append(parent)
            frontier = nxt
        self._anc[bid] = order
        return order

    def satisfies(self, bid: str, requires: Iterable[str]) -> bool:
        props = set(self.properties(bid))
        for r in requires:
            req = self.dom.requirements.get(r)
            if req is None or not set(req.satisfied_by) & props:
                return False
        return True

    def unmet(self, requires: Iterable[str], base: str) -> list[str]:
        """Those of `requires` that the base does not meet by itself."""
        return [r for r in requires if not self.satisfies(base, [r])]

    def _requires_of(self, by: str) -> tuple[str, ...]:
        """What the map rule or entry `by` requires of the base."""
        item = self.dom.map_rules.get(by) or self.dom.entries.get(by)
        return item.base.requires if item else ()

    def impossible(self, requires: Iterable[str], base: str) -> bool:
        """Whether the base, or a field of this kind, can never meet one of `requires` (ℝ contains
        no algebraically closed field): what needs it says nothing there."""
        return any(
            base in req.excluded_on
            for r in requires
            if (req := self.dom.requirements.get(r)) is not None
        )

    def usable(
        self, props: list[dict[str, Any]], base: str
    ) -> list[dict[str, Any]]:
        """The properties of an edge (`proved_props`) that may carry a value read on `base`: stated
        over it or over a base it specializes, under no condition it cannot meet; of those, the ones
        without a localization first, then the ones that ask the least."""
        over = self.ancestors(base)
        return sorted(
            (
                p
                for p in props
                if p["base"] in over
                and not self.impossible(self._requires_of(p["by"]), base)
            ),
            key=lambda p: (
                bool(p.get("localization")),
                len(self.unmet(self._requires_of(p["by"]), base)),
            ),
        )

    def atlas_bases(self, atlas_id: str) -> list[str]:
        a = self.dom.atlases.get(atlas_id)
        return list(a.bases) if a else []

    def applicable_bases(
        self, use: BaseUse, atlas_id: str | None = None
    ) -> dict[str, int]:
        """The bases an item holds on, each with its distance from the item's own."""
        own, req = use.id, use.requires
        allowed = (
            self.atlas_bases(atlas_id) if atlas_id else list(self.dom.bases)
        )
        out: dict[str, int] = {}
        for bid in allowed:
            anc = self.ancestors(bid)
            if own not in anc:
                continue
            if bid != own and not self.satisfies(bid, req):
                continue
            out[bid] = anc.index(own)
        return out

    def eta_is_plain(self, bid: str, ell: Any) -> bool:
        """Whether over the base `bid` the completion at ℓ and η is the ℓ-completion (Hu–Kriz–Ormsby,
        through the requirement HKO_REQUIREMENT; SPEC §4.13)."""
        if not isinstance(ell, int):
            return False
        req = HKO_REQUIREMENT.get(ell, HKO_REQUIREMENT_ODD)
        return req in self.dom.requirements and self.satisfies(bid, [req])

    def localization(
        self, item: Item | MapRule | ExactSequence
    ) -> dict[str, Any] | None:
        """The item's own localization, else its base's (SPEC §4.9); None if integral."""
        if item.localization:
            return dict(item.localization)
        b = self.dom.bases.get(item.base.id)
        return plain_dict(b.localization) if b else None

    # ---- values ------------------------------------------------------------------------
    def render_value(
        self, value: Value, env: dict[str, int] | None = None
    ) -> dict[str, Any]:
        env = env or {}
        if value.sheaf is not None:
            return sheaf_at(self.dom.sheaves, value.sheaf, value.index, env)
        latex, plain, term = value.latex, value.plain, value.term
        if env:
            latex, plain = fill_template(latex, env), fill_template(plain, env)
        return {
            "latex": latex,
            "plain": plain,
            "zero": value.latex.strip() == "0"
            if value.zero is None
            else value.zero,
            "sheaf": None,
            "n": None,
            "term": T.instantiate(term, env) if term is not None else None,
            "bounds": fill_bounds(value.known, env),
        }

    def localized_value(
        self,
        gv: dict[str, Any],
        to: dict[str, Any] | None,
        char: Any = None,
    ) -> dict[str, Any] | None:
        """A value (`group_value`'s dict: cand, latex, plain, ...) brought to the localization `to`
        (SPEC §4.10): itself where its candidate has that localization already; else its normal
        form localized (`localize_nf`) and rendered again. None for free text, opaque summands,
        `?`, or a value at another localization."""
        c = gv["cand"]
        if same_localization(c.localization, to):
            return {"zero": str(gv["latex"]).strip() == "0", **gv}
        plain = str(gv["plain"])
        key = (plain, loc_key(c.localization), loc_key(to), char)
        if key not in self._local:
            self._local[key] = self._localized(plain, c.localization, to, char)
        done = self._local[key]
        if done is None:
            return None
        return {**gv, "latex": done[0], "plain": done[1], "zero": done[2]}

    def _localized(
        self,
        plain: str,
        frm: dict[str, Any] | None,
        to: dict[str, Any] | None,
        char: Any,
    ) -> tuple[str, str, bool] | None:
        """(latex, plain, zero) of a value written at `frm`, brought to `to`; None as in `localized_value`."""
        t = self.plain_term(plain)
        if t is None:
            return None
        try:
            done = localize_nf(T.normalize(t, self.voc), to, frm, char)
        except (T.TermError, ExprError):
            return None
        if done is None or done.unknown:
            return None
        term = T.parse(T.nf_plain(done), self.voc)
        return (
            T.render_latex(term, self.voc),
            T.render_plain(term, self.voc),
            done.zero,
        )

    def plain_term(self, plain: str) -> T.Term | None:
        """A concrete value written in plain notation, as a term; None if it is not one."""
        if plain not in self._terms:
            self._terms[plain] = self._plain_term(plain)
        return self._terms[plain]

    def _plain_term(self, plain: str) -> T.Term | None:
        try:
            t = T.parse(plain, self.voc)
        except T.TermError:
            return None
        return t if T.is_concrete(t) else None

    def zero_mod(self, sheaf: str, n: int, base_id: str) -> bool:
        """Whether the sheaf's group over the base is 0 modulo every m >= 1, by an evaluation with
        `mod` (K^M_n of an algebraically closed field, n >= 1, is divisible)."""
        sh = self.dom.sheaves.get(sheaf)
        return any(
            ev.mod
            and ev.base == base_id
            and ev.plain == "0"
            and (not ev.when or compile_expr(ev.when, {"n"})({"n": n}))
            for ev in (sh.evaluations if sh else ())
        )

    def sections_value(
        self, cand: Candidate, base_id: str
    ) -> dict[str, Any] | None:
        if cand.zero:
            return {
                "latex": "0",
                "plain": "0",
                "origin": "zero",
                "citations": [],
                "verification": cand.verification,
            }
        if not cand.sheaf:
            return None
        sh = self.dom.sheaves.get(cand.sheaf)
        if sh and sh.constant:
            return {
                "latex": cand.latex,
                "plain": cand.plain,
                "origin": "constant",
                "citations": [],
                "verification": cand.verification,
            }
        for ev in sh.evaluations if sh else ():
            if ev.base != base_id or ev.mod:
                continue
            if ev.when and not compile_expr(ev.when, {"n"})(
                {"n": cand.n if cand.n is not None else 0}
            ):
                continue
            return {
                "latex": ev.latex,
                "plain": ev.plain,
                "origin": "evaluation",
                "note": ev.note,
                "citations": cited(ev.citations),
                "verification": weaker(
                    VERIF_ORDER, cand.verification, ev.verification.level
                ),
            }
        base = self.dom.bases.get(base_id)
        sym = base.symbol if base else "k"
        return {
            "latex": f"{cand.latex}({sym})",
            "plain": f"{cand.plain}({base_id})",
            "origin": "formal",
            "citations": [],
            "verification": cand.verification,
        }

    # ---- window ------------------------------------------------------------------------
    def window(self, atlas_id: str) -> list[tuple[Idx, Idx]]:
        """All (target, source) cells shown for an atlas, from its `display`."""
        d = self.display(atlas_id)

        def span(axis: str, start: int | None = None) -> range:
            if start is None:
                start = d.get(f"{axis}_min", 0)
            return range(start, d.get(f"{axis}_max", 0) + 1)

        match self.kind(atlas_id):
            case "motivic_unstable" | "c2_unstable":
                return [
                    ({"p": p, "q": q}, {"a": p + m + t, "b": q + t})
                    for p in span("p", 1)
                    for q in range(min(p, d.get("q_max", 0)) + 1)
                    for t in span("t", -q)
                    for m in span("m", -1)
                    if p + m >= q
                ]
            case "motivic_stable" | "c2_stable":
                return [
                    ({}, {"s": m + w, "w": w})
                    for w in span("w")
                    for m in span("m")
                ]
            case "motivic_spectra":
                return [
                    ({"e": e}, {"s": m + w, "w": w})
                    for e in MOTIVIC_SPECTRA
                    for w in span("w")
                    for m in span("m")
                ]
            case "classical_unstable" | "etale":
                return [
                    ({"n": n}, {"i": n + k})
                    for n in span("n", 1)
                    for k in span("k")
                    if n + k >= 0
                ]
            case "classical_su" | "classical_so" | "classical_sp":
                return [
                    ({"n": n}, {"i": i})
                    for n in (*span("n", d.get("n_min", 1)), INFTY)
                    for i in span("i")
                ]
            case (
                "motivic_sl"
                | "motivic_sp"
                | "motivic_spin"
                | "motivic_exceptional"
                | "c2_su"
                | "c2_spin"
                | "c2_sp"
                | "c2_exceptional"
            ) as kind:
                sizes = [*span("n", d.get("n_min", 1))]
                if kind in WITH_STABLE_ROW:
                    sizes.append(INFTY)
                return [
                    ({"n": n}, {"a": i + b, "b": b})
                    for n in sizes
                    for b in span("b")
                    for i in span("i")
                    if KINDS[kind].valid({"n": n}, {"a": i + b, "b": b})
                ]
            case "classical_exceptional":
                return [
                    ({"n": n}, {"i": i})
                    for n in span("n")
                    if n in EXCEPTIONAL
                    for i in span("i")
                ]
            case "classical_stable":
                return [({}, {"k": k}) for k in span("k")]
            case "classical_spectra":
                return [
                    ({"e": e}, {"k": k}) for e in SPECTRA for k in span("k")
                ]
            case "eta_periodic":
                return [({}, {"m": m}) for m in span("m")]
        return []

    def in_window(self, atlas_id: str, t: Idx, s: Idx) -> bool:
        if atlas_id not in self._win:
            self._win[atlas_id] = {
                cell_key(a, b) for a, b in self.window(atlas_id)
            }
        return cell_key(t, s) in self._win[atlas_id]

    def coords(self, atlas_id: str, t: Idx, s: Idx) -> Idx:
        return KINDS[self.kind(atlas_id)].coords(t, s)

    # ---- expansion ---------------------------------------------------------------------
    def _cand(
        self,
        atlas_id: str,
        t: Idx,
        s: Idx,
        level: str,
        origin: str,
        oid: str,
        item: Item,
        rv: dict[str, Any],
        app: dict[str, int],
        via: str | None = None,
        note: str | None = None,
        citations: list[dict[str, Any]] | None = None,
    ) -> Candidate:
        return Candidate(
            atlas=atlas_id,
            target=dict(t),
            source=dict(s),
            level=level,
            origin=origin,
            origin_id=oid,
            via=via,
            status=item.status,
            verification=item.verification.level,
            latex=rv["latex"],
            plain=rv["plain"],
            zero=rv["zero"],
            sheaf=rv["sheaf"],
            n=rv["n"],
            term=rv.get("term"),
            group_kind=item.group_kind,
            bases=sorted(app),
            specificity=app,
            techniques=used(item.techniques),
            hypotheses=list(item.base.requires),
            note=note,
            localization=self.localization(item),
            bounds=rv.get("bounds"),
            citations=citations,
        )

    def entry_candidate(self, e: Entry) -> Candidate:
        rv = self.render_value(e.value)
        app = self.applicable_bases(e.base, e.atlas)
        for new in self.dom.entries.values():
            # a superseded entry stays where the one that replaces it needs more than the base gives
            if new.supersedes == e.id:
                there = self.applicable_bases(new.base, new.atlas)
                app = {
                    b: d
                    for b, d in app.items()
                    if b not in there
                    and set(self.unmet(new.base.requires, b))
                    - set(e.base.requires)
                }
        return self._cand(
            e.atlas,
            dict(e.target),
            dict(e.source),
            _level(e),
            "entry",
            e.id,
            e,
            rv,
            app,
        )

    def table_candidates(self, tb: TableItem) -> list[Candidate]:
        app = self.applicable_bases(tb.base, tb.atlas)
        return [
            self._cand(
                tb.atlas,
                dict(c.target),
                dict(c.source),
                _level(tb),
                "table",
                tb.id,
                tb,
                self.render_value(c.value),
                app,
                note=c.note,
                citations=cited(c.citations) or None,
            )
            for c in tb.cells
        ]

    def family_candidates(self, f: Family) -> list[Candidate]:
        if f.id not in self._fam:
            self._fam[f.id] = self._family_candidates(f)
        return self._fam[f.id]

    def _family_candidates(self, f: Family) -> list[Candidate]:
        params = f.params
        names = set(params)
        where = compile_expr(f.where, names)
        early = early_tests(f.where, list(params))
        tgt = {k: compile_expr(v, names) for k, v in f.target.items()}
        src = {k: compile_expr(v, names) for k, v in f.source.items()}
        app = self.applicable_bases(f.base, f.atlas)
        disp = self.display(f.atlas)
        bound = max([abs(v) for v in disp.values()] + [1]) * 2 + 2
        box = [*range(-bound, bound + 1)]
        if self.kind(f.atlas) in WITH_STABLE_ROW:
            box.append(INFTY)  # the row of the stable group
        out: list[Candidate] = []
        seen: set[Any] = set()
        tries = 0

        def rec(i: int, env: dict[str, int]) -> None:
            if i == len(params):
                if not where(env):
                    return
                t = {k: int(fn(env)) for k, fn in tgt.items()}
                s = {k: int(fn(env)) for k, fn in src.items()}
                key = cell_key(t, s)
                if key in seen or not self.in_window(f.atlas, t, s):
                    return
                seen.add(key)
                rv = self.render_value(f.value, env)
                out.append(
                    self._cand(
                        f.atlas,
                        t,
                        s,
                        _level(f),
                        "family",
                        f.id,
                        f,
                        rv,
                        app,
                    )
                )
                return
            nonlocal tries
            tries += len(box)
            if tries > MAX_TRIES:
                raise ExprError(
                    f"family {f.id!r}: more than {MAX_TRIES} combinations of the parameters; "
                    "a condition on the first ones would narrow the search"
                )
            for v in box:
                env[params[i]] = v
                if possible(early[i], env):
                    rec(i + 1, env)
            env.pop(params[i], None)

        rec(0, {})
        return out

    def rule_where(self, r: Rule) -> Any:
        """A rule's `where` as a function of the cell's coordinates; a base rule without one holds
        at every cell (SPEC §4.13)."""
        kind = KINDS[self.kind(r.atlas)]
        if r.kind == "base_change" and not r.where:
            return lambda c: True
        return compile_expr(r.where, kind.vanishing_names)

    def region(self, r: Rule) -> list[tuple[Idx, Idx]]:
        """The window cells where a rule's `where` holds."""
        kind = KINDS[self.kind(r.atlas)]
        where = self.rule_where(r)
        return [
            (t, s) for t, s in self.window(r.atlas) if where(kind.coords(t, s))
        ]

    def exponent_of(
        self, r: Rule, t: Idx, s: Idx
    ) -> tuple[list[int] | str, int | None]:
        """An exponent rule at a cell: the primes it names (a list, or 'odd' / 'all') and e;
        e is None for an unnamed bound (some N kills the group, SPEC §4.2)."""
        kind = KINDS[self.kind(r.atlas)]
        ex = r.exponent or {}
        p = ex.get("prime", "all")
        primes = [int(p)] if isinstance(p, int) else str(p)
        if ex.get("bound") == "unnamed":
            return primes, None
        e = int(
            compile_expr(ex["power"], kind.vanishing_names)(kind.coords(t, s))
        )
        return primes, e

    def vanishing_candidates(self, r: Rule) -> list[Candidate]:
        kind = KINDS[self.kind(r.atlas)]
        where = compile_expr(r.where, kind.vanishing_names)
        app = self.applicable_bases(r.base, r.atlas)
        rv = {
            "latex": "0",
            "plain": "0",
            "zero": True,
            "sheaf": None,
            "n": None,
        }
        out = []
        for t, s in self.window(r.atlas):
            if where(kind.coords(t, s)):
                level = levels_of(self.kind(r.atlas))[0]
                out.append(
                    self._cand(
                        r.atlas,
                        t,
                        s,
                        level,
                        "rule_vanishing",
                        r.id,
                        r,
                        rv,
                        app,
                    )
                )
        return out

    def iso_candidates(
        self, r: Rule, existing: list[Candidate]
    ) -> list[Candidate]:
        where = compile_expr(r.where, set(KINDS[self.kind(r.atlas)].source))
        s1, s2 = [dict(x) for x in r.between]
        app = self.applicable_bases(r.base, r.atlas)
        rloc = self.localization(r)
        out = []
        for c in existing:
            if (
                c.atlas != r.atlas
                or c.origin not in ("entry", "table", "family")
                or not where(c.source)
            ):
                continue
            # a localized rule carries the value localized, never as written (SPEC §4.10)
            lv = self.localized_value(
                {"cand": c, "latex": c.latex, "plain": c.plain}, rloc
            )
            if lv is None:
                continue
            for src, dst in ((s1, s2), (s2, s1)):
                if c.target != src or not self.in_window(
                    r.atlas, dst, c.source
                ):
                    continue
                bases = sorted(set(c.bases) & set(app))
                if bases:
                    out.append(
                        Candidate(
                            atlas=c.atlas,
                            target=dict(dst),
                            source=dict(c.source),
                            level=c.level,
                            origin="rule_iso",
                            origin_id=r.id,
                            via=c.origin_id,
                            status=weaker(STATUS_ORDER, c.status, r.status),
                            verification=weaker(
                                VERIF_ORDER,
                                c.verification,
                                r.verification.level,
                            ),
                            latex=lv["latex"],
                            plain=lv["plain"],
                            zero=c.zero
                            if lv["plain"] == c.plain
                            else lv["zero"],
                            sheaf=c.sheaf if lv["plain"] == c.plain else None,
                            n=c.n,
                            group_kind=c.group_kind,
                            bases=bases,
                            specificity={
                                b: c.specificity.get(b, 0) for b in bases
                            },
                            techniques=list(c.techniques) + used(r.techniques),
                            hypotheses=sorted(
                                set(c.hypotheses) | set(r.base.requires)
                            ),
                            localization=rloc or c.localization,
                            # an open "?" with bounds keeps them across the isomorphism ("nonzero" from
                            # Ivanov–Mikhailov–Wu at π₄(S²) carries over to π₄(S³)); a localized copy does not
                            bounds=c.bounds
                            if valueless(c) and not rloc
                            else None,
                        )
                    )
        return out

    def _active(self) -> list[Entry]:
        """The entries that no other supersedes."""
        gone = {e.supersedes for e in self.dom.entries.values()}
        return [e for e in self.dom.entries.values() if e.id not in gone]

    def base_candidates(self) -> list[Candidate]:
        cands = [
            c
            for e in self.dom.entries.values()
            if (c := self.entry_candidate(e)).bases
        ]
        for tb in self.dom.tables.values():
            cands += self.table_candidates(tb)
        for f in self.dom.families.values():
            cands += self.family_candidates(f)
        for r in self.dom.rules.values():
            if r.kind == "isomorphism":
                cands += self.iso_candidates(r, list(cands))
        for r in self.dom.rules.values():
            if r.kind == "vanishing":
                cands += self.vanishing_candidates(r)
        return cands

    @staticmethod
    @deal.ensure(lambda cands, result: resolved(cands, result))
    def resolve(
        cands: list[Candidate],
    ) -> Table:
        """Per cell position and base, the winning candidate (SPEC §4.1: most specific first)."""
        table: Table = {}
        for c in cands:
            table.setdefault(c.pos, {"cands": [], "pick": {}})["cands"].append(
                c
            )
        for slot in table.values():
            cs = slot["cands"]
            cs.sort(
                key=lambda c: (
                    loc_rank(c.localization),
                    1 if valueless(c) else 0,
                    ORIGIN_RANK[c.origin],
                    1 if c.status == "announced" else 0,
                    min(c.specificity.values(), default=99),
                    order_width(c),  # the narrower of two orders is shown
                    c.origin_id,
                )
            )
            for i, c in enumerate(cs):
                for b in c.bases:
                    cur = slot["pick"].get(b)
                    if cur is None or rank_on(c, b) < rank_on(cs[cur], b):
                        slot["pick"][b] = i
        return table

    # ---- maps between atlases ------------------------------------------------------------
    def map_bases(self, m: MapDef) -> list[str]:
        """Bases of the source atlas on which the map exists."""
        need, only = m.requires_property, m.bases
        return [
            b
            for b in self.atlas_bases(m.from_)
            if (not need or need in self.properties(b))
            and (only is None or b in only)
        ]

    @staticmethod
    def _multiple(r: MapRule, kind: str, c: dict[str, int]) -> dict[str, int]:
        """{multiple: n} for a map rule `image_in` at a cell (the image lies in n · target, SPEC
        §4.8), 0 where n cannot be evaluated (the validator reports it); {} for the others."""
        if r.multiple is None:
            return {}
        try:
            n = compile_expr(r.multiple, KINDS[kind].vanishing_names)(c)
        except ExprError:
            return {"multiple": 0}
        return {"multiple": int(n)}

    def edges(self) -> list[dict[str, Any]]:
        """Every map edge between two windowed cells, with the properties recorded for it."""
        out = []
        entries: dict[tuple[Any, ...], list[Entry]] = {}
        for e in self._active():
            at = (e.atlas, cell_key(dict(e.target), dict(e.source)))
            entries.setdefault(at, []).append(e)
        for mid, m in self.dom.maps.items():
            fk, tk = self.kind(m.from_), self.kind(m.to)
            rules = [r for r in self.dom.map_rules.values() if r.map == mid]
            for t, s in self.window(m.from_):
                img = transform(m.kind, fk, tk, t, s)
                if img is None or not self.in_window(m.to, *img):
                    continue
                c = KINDS[fk].coords(t, s)
                props = [
                    {
                        "property": r.property,
                        "qualifier": r.qualifier,
                        "localization": plain_dict(r.localization),
                        "by": r.id,
                        "kind": "map_rule",
                        "status": r.status,
                        "base": r.base.id,
                        "verification": r.verification.level,
                        **self._multiple(r, fk, c),
                        # sheaf: a map of homotopy sheaves, so it carries sheaf values
                        **({"level": r.level} if r.level else {}),
                    }
                    for r in rules
                    if compile_expr(r.where, KINDS[fk].vanishing_names)(c)
                ]
                for e in entries.get((m.from_, cell_key(t, s)), []):
                    props += [
                        {
                            "property": im.property,
                            "qualifier": im.qualifier,
                            "localization": plain_dict(im.localization),
                            "by": e.id,
                            "kind": "entry",
                            "status": e.status,
                            "base": im.at_base or e.base.id,
                            "verification": e.verification.level,
                        }
                        for im in e.implications
                        if im.via == mid
                    ]
                out.append(
                    {
                        "map": mid,
                        "from": m.from_,
                        "to": m.to,
                        "source_cell": (t, s),
                        "target_cell": img,
                        "to_base": m.to_base,
                        "bases": self.map_bases(m),
                        "props": props,
                    }
                )
        return out

    def group_value(
        self,
        table: Table,
        atlas_id: str,
        key: tuple[Any, ...],
        base: str,
    ) -> dict[str, Any] | None:
        """The group a cell has over a base: a sections pick, or for motivic atlases the sheaf pick
        evaluated on the base (only when that evaluation is concrete: zero, constant, cited)."""
        slot = table.get((atlas_id, key, "sections"))
        if slot and base in slot["pick"]:
            c = slot["cands"][slot["pick"][base]]
            if c.status == "open_unknown":
                return None
            if c.sheaf and self.kind(atlas_id) in MOTIVIC_KINDS:
                sv = self.sections_value(c, base)
                if sv and sv["origin"] != "formal":
                    return {
                        "cand": c,
                        "latex": sv["latex"],
                        "plain": sv["plain"],
                        "verification": sv["verification"],
                    }
                return None
            return {
                "cand": c,
                "latex": c.latex,
                "plain": c.plain,
                "verification": c.verification,
            }
        slot = table.get((atlas_id, key, "sheaf"))
        if slot and base in slot["pick"]:
            c = slot["cands"][slot["pick"][base]]
            if c.status == "open_unknown":
                return None
            sv = self.sections_value(c, base)
            if sv and sv["origin"] != "formal":
                return {
                    "cand": c,
                    "latex": sv["latex"],
                    "plain": sv["plain"],
                    "verification": sv["verification"],
                }
        return None

    def sheaf_value(
        self,
        table: Table,
        atlas_id: str,
        key: tuple[Any, ...],
        base: str,
    ) -> dict[str, Any] | None:
        """The homotopy sheaf a cell of a motivic atlas has over a base (its sheaf pick), as
        `group_value` gives groups; None for a cell without one or with an open value."""
        if self.kind(atlas_id) not in MOTIVIC_KINDS:
            return None
        slot = table.get((atlas_id, key, "sheaf"))
        if not slot or base not in slot["pick"]:
            return None
        c = slot["cands"][slot["pick"][base]]
        if c.status == "open_unknown":
            return None
        return {
            "cand": c,
            "latex": c.latex,
            "plain": c.plain,
            "verification": c.verification,
        }

    def cell_ref(self, s: T.Sym) -> tuple[str, tuple[Any, ...]] | None:
        """The cell a cell symbol names (`pi^s_k` is the cell k of the classical stable atlas):
        (atlas, cell key); None for any other symbol, or one whose indices are not numbers."""
        cell = self.dom.cell_symbols.get(s.id)
        if not cell:
            return None

        def fill(idx: Template) -> dict[str, int] | None:
            out: dict[str, int] = {}
            for k, v in idx.items():
                m = re.fullmatch(r"#(\d+)", str(v))
                if not m:
                    out[k] = int(v)
                    continue
                i = int(m.group(1))
                if i >= len(s.idx) or not isinstance(s.idx[i], int):
                    return None
                out[k] = int(s.idx[i])
            return out

        t, src = fill(cell.target), fill(cell.source)
        if t is None or src is None:
            return None
        return cell.atlas, cell_key(t, src)

    def names_cell(
        self, plain: str, atlas_id: str, key: tuple[Any, ...]
    ) -> bool:
        """Whether a value written in plain notation names the cell itself (`pi^s_127` at the stem
        127): carried there, it would only say that the group is itself (a placeholder)."""
        t = self.plain_term(plain)
        if t is None:
            return False
        stack: list[T.Term] = [t]
        while stack:
            x = stack.pop()
            if isinstance(x, T.Sym):
                if self.cell_ref(x) == (atlas_id, key):
                    return True
            elif isinstance(x, T.Sum):
                stack += list(x.parts)
            elif isinstance(x, T.Ext):
                stack += [x.sub, x.quot]
            elif isinstance(x, T.Quot | T.Pow | T.Compl):
                stack.append(x.base)
        return False

    def candidates(self) -> list[Candidate]:
        """Base candidates plus values of direct-sum rules (one pass, from the base candidates),
        then, until nothing new comes, values transported along proved, unqualified isomorphisms
        (along an isomorphism after localization, localized first, SPEC §4.10; along one of
        homotopy sheaves, sheaf values too) and values completed along proved, unqualified
        ℓ-completions (forward only), and values carried from one base to another by base rules
        (SPEC §4.13), and the values exact sequences force (SPEC §3.12). Each pass reads the values of the passes before it, so a
        value goes along a chain of maps (motivic → classical → stable); it fills only a slot that
        holds no value, never one it already passed through, and at most MAX_PASSES maps far."""
        cands = self.base_candidates()
        table = self.resolve(cands)
        edges = self.edges()
        sums: list[Candidate] = []
        for r in self.dom.rules.values():
            if r.kind == "direct_sum":
                sums += self.sum_candidates(r, table)
        out = cands + unique(sums)
        seen = {carried_as(c) for c in out}
        for _ in range(MAX_PASSES):
            table = self.resolve(out)
            new = [
                c
                for c in unique(self._isomorphisms(table, edges))
                + unique(self._completions(table, edges))
                + unique(self._base_changes(table))
                if carried_as(c) not in seen
            ] or [  # what the maps give comes first
                c
                for c in unique(self.exact_sequences().derived(table))
                if carried_as(c) not in seen
            ]
            if not new:
                break
            seen.update(carried_as(c) for c in new)
            out += new
        return out

    def table(self) -> Table:
        """The resolved table of all candidates, made once: for readers that change neither it nor the atlas."""
        if self._table is None:
            self._table = self.resolve(self.candidates())
        return self._table

    def base_table(self) -> Table:
        """The same of the base candidates, before anything is carried."""
        if self._base_table is None:
            self._base_table = self.resolve(self.base_candidates())
        return self._base_table

    def exact_sequences(self) -> Sequences:
        """The exact sequences of the data (SPEC §3.12), laid out once."""
        if self._seq is None:
            self._seq = Sequences(self)
        return self._seq

    def _isomorphisms(
        self,
        table: Table,
        edges: list[dict[str, Any]],
    ) -> list[Candidate]:
        """One pass of transport along proved, unqualified isomorphisms, both ways, into slots
        that hold no value (or only a part of the group, `_gives_more`, SPEC §4.11). Groups always (a sheaf
        value only where its evaluation on the base is concrete, `group_value`); along an
        isomorphism of homotopy sheaves between motivic atlases (a map rule with `level: sheaf`,
        no localization) the sheaf values too, at sheaf level."""
        extra: list[Candidate] = []
        for ed in edges:
            iso = proved_props(ed, "iso")
            if not iso:
                continue
            (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
            k0, k1 = cell_key(t0, s0), cell_key(t1, s1)
            for base in ed["bases"]:
                hits = self.usable(iso, base)
                if not hits:
                    continue
                tb = base if ed["to_base"] == "same" else ed["to_base"]
                levels: list[tuple[str, Any, dict[str, Any]]] = [
                    ("sections", self.group_value, hits[0])
                ]
                sheafy = [
                    p
                    for p in hits
                    if p.get("level") == "sheaf" and not p.get("localization")
                ]
                if sheafy:
                    levels.append(("sheaf", self.sheaf_value, sheafy[0]))
                for level, value, prop in levels:
                    src = value(table, ed["from"], k0, base)
                    dst = value(table, ed["to"], k1, tb)
                    # a part of a group does not stand in the way of more of it (SPEC §4.11)
                    if src and _gives_more(src, dst):
                        gv, fb, to, t, s, b = src, base, ed["to"], t1, s1, tb
                    elif dst and _gives_more(dst, src):
                        gv, fb, to, t, s, b = dst, tb, ed["from"], t0, s0, base
                    else:
                        continue
                    if (to, cell_key(t, s), b) in passed(gv["cand"]):
                        continue  # the cycle guard: never back where it has been
                    if self.names_cell(str(gv["plain"]), to, cell_key(t, s)):
                        continue  # a placeholder there (`pi^s_k` at the stem k)
                    loc = prop.get("localization")
                    lv = self.localized_value(gv, loc) if loc else gv
                    if lv is None:
                        continue  # free text or opaque: not localized, not carried
                    extra.append(
                        self.carry(
                            lv, to, t, s, [b], ed["map"], prop, fb, level=level
                        )
                    )
        return extra

    # ---- base rules (SPEC §4.13) ---------------------------------------------------------
    def base_rule_ok(self, r: Rule) -> bool:
        """A base rule the model can apply: a completion, or integral values where a source gives them
        (`integral_rule_faults`), sections level, a source base of its atlas other than its target base
        (E095, E024 otherwise)."""
        carries = (
            not self.integral_rule_faults(r)
            if r.integral is not None
            else (r.localization or {}).get("kind") == "completion"
        )
        return (
            carries
            and (r.level or "sections") == "sections"
            and r.from_base in self.atlas_bases(r.atlas)
            and r.base.id != r.from_base
        )

    def integral_rule_faults(self, r: Rule) -> list[tuple[str, str]]:
        """What keeps a base rule with `integral` from carrying integral values, as (field, reason);
        empty where it may: no localization beside it, a source at a locator, bases with the
        properties and a region within the cells that INTEGRAL_BASE_CHANGE names for its atlas."""
        allowed = INTEGRAL_BASE_CHANGE.get(self.kind(r.atlas))
        if r.integral is not True or allowed is None:
            return [("integral", "no integral values are carried here")]
        props, cells = allowed
        out: list[tuple[str, str]] = []
        if r.localization:
            out.append(("localization", "integral values have no localization"))
        if not any(c.locator and not c.second_hand for c in r.citations):
            out.append(
                ("citations", "a source that was read, at a locator, is needed")
            )
        for field, bid, requires in (
            ("from_base", r.from_base, ()),
            ("base", r.base.id, r.base.requires),
        ):
            have = set(self.properties(str(bid)))
            # `char_0` is required as the property of that name; other requirements say less than a property
            for q in requires:
                req = self.dom.requirements.get(q)
                if req and req.satisfied_by == (q,):
                    have.add(q)
            if props - have:
                lacks = ", ".join(sorted(props - have))
                out.append((field, f"base {bid!r} is not known to be {lacks}"))
        if not r.where:
            out.append(("where", f"the range is needed, within {cells}"))
            return out
        coords = KINDS[self.kind(r.atlas)].coords
        inside = compile_expr(cells, KINDS[self.kind(r.atlas)].vanishing_names)
        for t, s in self.region(r):
            if not inside(coords(t, s)):
                at = ", ".join(f"{k}={v}" for k, v in {**t, **s}.items())
                out.append(("where", f"{at} is outside {cells}"))
                break
        return out

    def _same_on_every_base(self, plain: str) -> bool:
        """Whether a value written in plain notation means the same group over every base: its
        symbols, if any, name classical groups (`pi^s_9`), never one of the field (`K^M_1`)."""
        stack: list[T.Term | None] = [self.plain_term(plain)]
        while stack:
            x = stack.pop()
            if x is None or isinstance(x, T.Unknown):
                return False
            if isinstance(x, T.Sym):
                ref = self.cell_ref(x)
                if ref is None or self.kind(ref[0]) in MOTIVIC_KINDS:
                    return False
            elif isinstance(x, T.Sum):
                stack += list(x.parts)
            elif isinstance(x, T.Ext):
                stack += [x.sub, x.quot]
            elif isinstance(x, T.Quot | T.Pow | T.Compl):
                stack.append(x.base)
        return True

    def base_rule_targets(self, r: Rule) -> list[str]:
        """The bases a base rule carries values to: those of its `base` (with its `requires`), but
        not the base it reads from."""
        app = self.applicable_bases(r.base, r.atlas)
        return [b for b in sorted(app) if b != r.from_base]

    def base_rule_source(
        self,
        table: Table,
        r: Rule,
        key: tuple[Any, ...],
    ) -> dict[str, Any] | None:
        """The value a base rule reads on its source base at a cell, brought to the rule's
        localization (`group_value`'s dict), or None. The best value (`ranked`) that can be brought
        there: one at the rule's localization; an integral concrete value, completed (`localize_nf`;
        never to an (ℓ,η)-completion); and, for a rule at the (ℓ,η)-complete level on a source base
        where that is the ℓ-completion (`eta_is_plain`, Hu–Kriz–Ormsby), an ℓ-complete value or an
        integral one completed at ℓ. A rule with `integral` reads integral values only, and of these
        the ones that name no group of the field (`_same_on_every_base`). Groups only: a sections value,
        or a sheaf value whose evaluation on the source base is concrete. Open values are not read."""
        atlas, frm, loc = r.atlas, r.from_base or "", plain_dict(r.localization)
        plain_loc = None
        if loc and loc.get("eta") and self.eta_is_plain(frm, loc.get("at")):
            plain_loc = {"kind": "completion", "at": loc["at"]}
        levels = ["sections"]
        if self.kind(atlas) in MOTIVIC_KINDS:
            levels.append("sheaf")
        for level in levels:
            slot = table.get((atlas, key, level))
            if not slot:
                continue
            for i in ranked(slot["cands"], frm):
                c = slot["cands"][i]
                if c.status == "open_unknown" or valueless(c) or incomplete(c):
                    continue
                if level == "sheaf" or (
                    c.sheaf and self.kind(atlas) in MOTIVIC_KINDS
                ):
                    sv = self.sections_value(c, frm)
                    if not sv or sv["origin"] == "formal":
                        continue
                    gv = {
                        "cand": c,
                        "latex": sv["latex"],
                        "plain": sv["plain"],
                        "verification": sv["verification"],
                    }
                else:
                    gv = {
                        "cand": c,
                        "latex": c.latex,
                        "plain": c.plain,
                        "verification": c.verification,
                    }
                if loc is None and (
                    c.localization
                    or not self._same_on_every_base(str(gv["plain"]))
                ):
                    continue
                lv = self.localized_value(gv, loc)
                if lv is None and plain_loc is not None:
                    lv = self.localized_value(gv, plain_loc)
                if lv is not None:
                    return lv
        return None

    def _holds_there(
        self,
        table: Table,
        atlas: str,
        key: tuple[Any, ...],
        base: str,
        loc: dict[str, Any] | None,
        requires: list[str],
    ) -> bool:
        """Whether a value at the localization `loc` already holds on `base` at the cell (sections
        level) under at most the hypotheses `requires`: a base rule does not add a second one (W065
        compares them, `check_base_rules`)."""
        slot = table.get((atlas, key, "sections"))
        if not slot:
            return False
        return any(
            covers(c, base, requires) and same_localization(c.localization, loc)
            for c in slot["cands"]
        )

    def _base_changes(self, table: Table) -> list[Candidate]:
        """One pass of the base rules (SPEC §4.13): at each cell of its region, the value its source
        base holds (`base_rule_source`) goes to every target base that holds no value at the rule's
        localization yet, at sections level: origin `transport`, the rule as `via`, status and
        verification the weaker of the value's and the rule's, the rule's localization, and the
        rule's `requires` as hypotheses."""
        out: list[Candidate] = []
        for r in self.dom.rules.values():
            if r.kind != "base_change" or not self.base_rule_ok(r):
                continue
            atlas = r.atlas
            kind = KINDS[self.kind(atlas)]
            where = self.rule_where(r)
            targets = self.base_rule_targets(r)
            loc = plain_dict(r.localization)
            prop = {
                "by": r.id,
                "status": r.status,
                "verification": r.verification.level,
                "localization": loc,
            }
            for t, s in self.window(atlas):
                if not where(kind.coords(t, s)):
                    continue
                key = cell_key(t, s)
                gv = self.base_rule_source(table, r, key)
                if gv is None:
                    continue
                req = list(r.base.requires)
                bs = [
                    b
                    for b in targets
                    if not self._holds_there(table, atlas, key, b, loc, req)
                    and not covers(gv["cand"], b, req)
                    and (atlas, key, b) not in passed(gv["cand"])
                ]
                if not bs:
                    continue
                c = self.carry(
                    gv,
                    atlas,
                    t,
                    s,
                    bs,
                    r.id,
                    prop,
                    r.from_base or "",
                    "carried to another base",
                )
                c.hypotheses = sorted(set(c.hypotheses) | set(r.base.requires))
                out.append(c)
        return out

    # ---- direct sums (SPEC §4.3) ------------------------------------------------------
    def summand_cells(
        self, r: Rule, t: Idx, s: Idx
    ) -> list[tuple[str, Idx, Idx]]:
        """The cells a direct-sum rule sums at the cell (t, s), its `summands` evaluated over the
        cell's coordinates: (atlas, target, source), the rule's own atlas unless a summand names another."""
        K = KINDS[self.kind(r.atlas)]
        env = K.coords(t, s)
        out = []
        for atlas, target, source in r.summands:
            tt = {
                k: int(compile_expr(v, K.vanishing_names)(env))
                for k, v in target.items()
            }
            ss = {
                k: int(compile_expr(v, K.vanishing_names)(env))
                for k, v in source.items()
            }
            out.append((atlas, tt, ss))
        return out

    def direct_sum(
        self,
        r: Rule,
        cells: list[tuple[str, Idx, Idx]],
        base: str,
        table: Table,
    ) -> dict[str, Any] | None:
        """The sum of the values the base table holds in `cells` over `base`: {latex, plain, term,
        zero, status, verification, localization, parts}. None unless every summand is in the
        window and holds a concrete value (no `?`, no opaque summand, no free text); localized
        summands must share one localization, to which the integral ones are brought."""
        parts: list[tuple[dict[str, Any], T.NF]] = []
        for atlas, tt, ss in cells:
            K = KINDS[self.kind(atlas)]
            if not (K.valid(tt, ss) and self.in_window(atlas, tt, ss)):
                return None
            # a group with an involution can be a sum of classical groups, which have a base of their own
            at_base = base
            if base == "C2" and base not in self.atlas_bases(atlas):
                at_base = "integral"
            gv = self.group_value(table, atlas, cell_key(tt, ss), at_base)
            if gv is None or gv["cand"].origin == "transport":
                return None
            t = self.plain_term(str(gv["plain"]))
            if t is None:
                return None
            try:
                nf = T.normalize(t, self.voc)
            except (T.TermError, ExprError):
                return None
            if not nf.concrete:
                return None
            parts.append((gv, nf))
        locs = [gv["cand"].localization for gv, _ in parts]
        loc = next((x for x in locs if x), None)
        if any(x and not same_localization(x, loc) for x in locs):
            return None
        char = self.characteristic(base)
        terms: list[T.Term] = []
        for gv, _ in parts:
            lv = self.localized_value(gv, loc, char)
            if lv is None:
                return None
            t = self.plain_term(str(lv["plain"]))
            if t is None:
                return None
            if not T.normalize(t, self.voc).zero:
                terms.append(t)
        value: T.Term = (
            T.Zero()
            if not terms
            else terms[0]
            if len(terms) == 1
            else T.canon(T.Sum(tuple(terms)))
        )
        return {
            "latex": T.render_latex(value, self.voc),
            "plain": T.render_plain(value, self.voc),
            "term": value,
            "zero": not terms,
            "status": weaker(
                STATUS_ORDER,
                r.status,
                *(gv["cand"].status for gv, _ in parts),
            ),
            "verification": weaker(
                VERIF_ORDER,
                r.verification.level,
                *(gv["verification"] for gv, _ in parts),
            ),
            "localization": dict(loc) if loc else None,
            "parts": [gv for gv, _ in parts],
        }

    def sum_candidates(self, r: Rule, table: Table) -> list[Candidate]:
        """A direct-sum rule's values on the cells of its region that hold no value over a base
        (`check_direct_sums` compares the others): one pass over the base table, never from
        transported or derived values, no summand inferred by cancellation (SPEC §4.3)."""
        app = self.applicable_bases(r.base, r.atlas)
        level = "sections"  # a sum of groups (group_value reads sections)
        out: list[Candidate] = []
        for t, s in self.region(r):
            cells = self.summand_cells(r, t, s)
            for b in sorted(app):
                there = self.group_value(table, r.atlas, cell_key(t, s), b)
                if there and not _rational(there):
                    continue
                d = self.direct_sum(r, cells, b, table)
                if d is None:
                    continue
                c0 = d["parts"][0]["cand"]
                out.append(
                    Candidate(
                        atlas=r.atlas,
                        target=dict(t),
                        source=dict(s),
                        level=level,
                        origin="rule_sum",
                        origin_id=r.id,
                        via=None,
                        status=d["status"],
                        verification=d["verification"],
                        latex=d["latex"],
                        plain=d["plain"],
                        zero=d["zero"],
                        sheaf=None,
                        n=None,
                        group_kind=r.group_kind or c0.group_kind,
                        bases=[b],
                        specificity={b: app[b]},
                        techniques=used(r.techniques),
                        hypotheses=sorted(
                            set(r.base.requires).union(
                                *(
                                    self.unmet(gv["cand"].hypotheses, b)
                                    for gv in d["parts"]
                                )
                            )
                        ),
                        note="the direct sum of the cells "
                        + " and ".join(
                            "("
                            + ("" if a == r.atlas else f"{a}: ")
                            + ", ".join(
                                f"{k} = {v}" for k, v in {**tt, **ss}.items()
                            )
                            + ")"
                            for a, tt, ss in cells
                        ),
                        term=d["term"],
                        localization=d["localization"],
                    )
                )
        return out

    def _completions(
        self,
        table: Table,
        edges: list[dict[str, Any]],
    ) -> list[Candidate]:
        """Along a map rule with property `completion` (the target is the source ⊗ ℤ_ℓ), a
        source value A becomes `T.complete(A)` in an empty target cell. Never backwards: the
        completion does not determine the group it completes."""
        out: list[Candidate] = []
        for ed in edges:
            comp = proved_props(ed, "completion")
            if not comp:
                continue
            (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
            for base in ed["bases"]:
                hits = self.usable(comp, base)
                if not hits:
                    continue
                tb = base if ed["to_base"] == "same" else ed["to_base"]
                src = self.group_value(
                    table, ed["from"], cell_key(t0, s0), base
                )
                if not src or src["cand"].localization:
                    continue  # an ℓ-completion of a localized value: not done here
                there = self.group_value(table, ed["to"], cell_key(t1, s1), tb)
                if there and not _rational(there):
                    continue
                if (ed["to"], cell_key(t1, s1), tb) in passed(src["cand"]):
                    continue  # the cycle guard
                term = self.plain_term(str(src["plain"]))
                if term is None:
                    continue  # free text (W067) is not completed
                done = T.complete(term)
                out.append(
                    self.carry(
                        {
                            **src,
                            "latex": T.render_latex(done, self.voc),
                            "plain": T.render_plain(done, self.voc),
                        },
                        ed["to"],
                        t1,
                        s1,
                        [tb],
                        ed["map"],
                        hits[0],
                        base,
                        "ℓ-completed",
                    )
                )
        return out

    def carry(
        self,
        gv: dict[str, Any],
        atlas_id: str,
        t: Idx,
        s: Idx,
        bases: list[str],
        mid: str,
        prop: dict[str, Any],
        from_base: str,
        how: str = "transported",
        level: str = "sections",
    ) -> Candidate:
        """The value `gv` (read over `from_base`) carried along the map `mid` by `prop` into the
        cell (t, s) of `atlas_id` over `bases`: status and verification the weaker of the value's
        and the map's, marked `transport` with the map as `via` (the maps of the whole chain, for a
        value carried more than once). At sheaf level a sheaf value keeps its sheaf, so that its
        evaluations on a base still apply; a sections value is a group, never a sheaf."""
        c = gv["cand"]
        root = c.root or c.origin_id
        chain = (*c.chain, mid)
        start = c.trail or ((c.atlas, c.key, from_base),)
        # What a value and what carries it require stays with it (SPEC §4.13): of a value read on its
        # own base, what that base does not meet; of the map rule or entry, the same.
        kept = (
            list(c.hypotheses)
            if c.origin == "transport"
            else self.unmet(c.hypotheses, from_base)
        )
        kept += self.unmet(self._requires_of(prop["by"]), from_base)
        same = level == "sheaf" and gv["plain"] == c.plain
        return Candidate(
            atlas=atlas_id,
            target=dict(t),
            source=dict(s),
            level=level,
            origin="transport",
            origin_id=prop["by"],
            via=" → ".join(chain),
            status=weaker(STATUS_ORDER, c.status, prop["status"]),
            verification=weaker(
                VERIF_ORDER, gv["verification"], prop["verification"]
            ),
            latex=gv["latex"],
            plain=gv["plain"],
            zero=c.zero if same else gv["latex"].strip() == "0",
            sheaf=c.sheaf if same else None,
            n=c.n if same else None,
            group_kind=c.group_kind,
            bases=bases,
            specificity=dict.fromkeys(bases, 0),
            techniques=list(c.techniques),
            hypotheses=sorted(set(kept)),
            note=f"{how} from {root} along {', then '.join(chain)}",
            term=self.plain_term(str(gv["plain"])),
            # along an isomorphism after completion the value arrives completed (SPEC §4.10)
            localization=prop.get("localization") or c.localization,
            root=root,
            chain=chain,
            trail=(*start, *((atlas_id, cell_key(t, s), b) for b in bases)),
        )
