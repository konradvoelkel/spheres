"""The family of atlases as data (SPEC §13): vocabularies, bases, values, cells, maps between cells.

A cell position is (atlas, cell key, level). Candidates come from entries and tables (explicit),
families, isomorphism rules, vanishing rules, direct-sum rules (SPEC §2.4.2), and transport along a
proved isomorphism of a map. For every base the winning candidate is recorded (explicit on that base
> explicit on a more general base > family > isomorphism rule > direct sum > transport > vanishing).
A localized candidate (its item or its item's base completed at a prime, rationalized or with the
characteristic inverted, SPEC §13.11) ranks below every integral one: it is shown only where no
integral value is known.
"""

from __future__ import annotations

import re
from collections.abc import Iterable
from dataclasses import asdict, dataclass, field
from typing import Any

import deal

from . import terms as T
from .coefficients import characteristic, loc_key, localize_nf
from .expr import ExprError, compile_expr
from .kinds import KINDS, Idx, cell_key, transform

# announced: stated without proof (SPEC §2.2.1); weaker than proved, stronger than conditional
STATUS_ORDER = [
    "proved",
    "announced",
    "conditional",
    "conjecture",
    "open_unknown",
]
VERIF_ORDER = ["citation_checked", "unverified"]
ORIGIN_RANK = {
    "entry": 0,
    "table": 0,
    "family": 1,
    "rule_iso": 2,
    "rule_sum": 3,
    "transport": 4,
    "rule_vanishing": 5,
}
# map-rule and implication properties that may hold only after localization (SPEC §13.19)
LOCALIZABLE_PROPS = ("iso", "injective", "surjective", "split_surjective")
MOTIVIC_KINDS = {"motivic_unstable", "motivic_stable", "eta_periodic"}
# The requirement on a base under which the completion at ℓ and η is the ℓ-completion (SPEC §13.29;
# Hu–Kriz–Ormsby 2011, Theorem 1: characteristic 0 and cd₂(k[i]) < ∞ for ℓ = 2; characteristic 0,
# cd_ℓ(k) < ∞ and -1 a sum of squares for ℓ odd). The model uses it in one place only: a base rule
# at the (ℓ,η)-complete level reads the ℓ-complete values of its source base as (ℓ,η)-complete ones
# where that base meets it. Elsewhere the two localizations are never identified.
HKO_REQUIREMENT = {2: "hko_eta_2"}
HKO_REQUIREMENT_ODD = "hko_eta_odd"
# transport goes along chains of at most this many maps (a guard: the passes stop when nothing new comes)
MAX_PASSES = 16

TEMPLATE = re.compile(r"@\{([^{}]*)\}")


def localization_label(loc: dict[str, Any] | None) -> str | None:
    """'2-complete', '(2,η)-complete', 'rational', 'characteristic inverted', or None for an
    integral value."""
    if not loc:
        return None
    if loc.get("kind") == "completion" and loc.get("eta"):
        return f"({loc.get('at')},η)-complete"
    if loc.get("kind") == "completion":
        return f"{loc.get('at')}-complete"
    if loc.get("kind") == "rationalization":
        return "rational"
    return "characteristic inverted"


def same_localization(
    a: dict[str, Any] | None, b: dict[str, Any] | None
) -> bool:
    """Equal kind and place, and η completed in both or in neither (SPEC §13.29; the note does
    not count): a (2,η)-complete value is never silently a 2-complete one."""
    return loc_key(a) == loc_key(b)


def loc_rank(loc: dict[str, Any] | None) -> int:
    """0 integral, 1 localized, 2 completed at ℓ and η (SPEC §13.29: it says less than the
    ℓ-completion, so it ranks below it)."""
    if not loc:
        return 0
    return 2 if loc.get("eta") else 1


def fill_template(text: str, env: dict[str, int]) -> str:
    """Replace @{expr} by the integer value of expr over env (family parameters)."""
    return TEMPLATE.sub(
        lambda m: str(compile_expr(m.group(1), set(env))(env)), text
    )


def template_exprs(text: str) -> list[str]:
    return TEMPLATE.findall(text or "")


BOUND_KEYS = ("contains", "surjects_onto")


def bounds_texts(
    value: dict[str, Any],
) -> list[tuple[tuple[str | int, ...], str]]:
    """The texts of a value's bounds with their paths inside `value` (templates may be among them)."""
    b = value.get("bounds") or {}
    out: list[tuple[tuple[str | int, ...], str]] = [
        (("bounds", k, i), str(x))
        for k in BOUND_KEYS
        for i, x in enumerate(b.get(k) or [])
    ]
    if b.get("note"):
        out.append((("bounds", "note"), str(b["note"])))
    return out


def fill_bounds(
    bounds: dict[str, Any] | None, env: dict[str, int]
) -> dict[str, Any] | None:
    """A family's bounds at one cell: every @{expr} evaluated (SPEC §2.3.1)."""
    if not bounds:
        return None
    out: dict[str, Any] = {
        k: [fill_template(str(x), env) for x in bounds.get(k) or []]
        for k in BOUND_KEYS
        if bounds.get(k)
    }
    if bounds.get("nonzero"):
        out["nonzero"] = True
    if bounds.get("note"):
        out["note"] = fill_template(str(bounds["note"]), env)
    return out


@deal.pre(lambda order, *vals: bool(vals) and all(v in order for v in vals))
@deal.ensure(
    lambda order, *vals, result: all(
        order.index(result) >= order.index(v) for v in vals
    )
)
def weaker(order: list[str], *vals: str) -> str:
    """The weakest of the values: a derived status or verification is never stronger."""
    return max(vals, key=order.index)


def proved_props(ed: dict[str, Any], prop: str) -> list[dict[str, Any]]:
    """The recorded properties `prop` of an edge that may carry a value: proved, unqualified;
    those without a localization first (a property after completion carries values completed,
    SPEC §13.19)."""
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


def _unique(cands: list[Candidate]) -> list[Candidate]:
    """One candidate per cell position, set of bases, localization and hypotheses (the first one):
    a value carried after completion never hides an integral one carried along another map, nor a
    value a base rule carries under one hypothesis one it carries under another (SPEC §13.29)."""
    seen, out = set(), []
    for c in cands:
        k = (
            c.pos,
            tuple(c.bases),
            loc_key(c.localization),
            tuple(sorted(c.hypotheses)),
        )
        if k not in seen:
            seen.add(k)
            out.append(c)
    return out


def by_id(items: Iterable[dict[str, Any]] | None) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for it in items or []:
        if isinstance(it, dict) and "id" in it:
            out.setdefault(it["id"], it)
    return out


def levels_of(kind: str) -> tuple[str, ...]:
    return ("sheaf", "sections") if kind in MOTIVIC_KINDS else ("sections",)


def vocabulary(
    sheaves: dict[str, dict[str, Any]], symbols: dict[str, dict[str, Any]]
) -> T.Vocabulary:
    """Term symbols: the sheaves (with their normalize rules) and `vocabularies.symbols`.

    A symbol whose patterns are broken is left out here; the validator reports it (E053).
    """
    syms: dict[str, T.Symbol] = {}
    rules: dict[str, tuple[tuple[str, str], ...]] = {}
    for sid, sh in sheaves.items():
        if sh.get("constant"):
            continue  # the constant sheaf Z is the built-in Z
        try:
            syms[sid] = T.make_symbol(sid, sh["plain"], sh["latex"], "sheaf")
        except (T.TermError, KeyError):
            continue
        rules[sid] = tuple(
            (str(r["when"]), str(r["to"]))
            for r in sh.get("normalize", []) or []
        )
    for sid, sy in symbols.items():
        try:
            syms[sid] = T.make_symbol(
                sid, sy["plain"], sy["latex"], sy.get("role", "group")
            )
        except (T.TermError, KeyError):
            continue
    return T.Vocabulary(syms, rules)


@dataclass
class Candidate:
    atlas: str
    target: Idx
    source: Idx
    level: str
    origin: str
    origin_id: str
    via: str | None
    status: str
    verification: str
    latex: str
    plain: str
    zero: bool
    sheaf: str | None
    n: int | None
    group_kind: str | None
    bases: list[str]
    specificity: dict[str, int] = field(default_factory=dict)
    techniques: list[dict[str, Any]] = field(default_factory=list[Any])
    hypotheses: list[str] = field(default_factory=list)
    note: str | None = None
    # the value as a concrete term (SPEC §15.2); None for a value kept as free text
    term: T.Term | None = field(default=None, compare=False)
    # None for an integral value; else {kind: completion|inversion, at: p|char} (SPEC §13.11)
    localization: dict[str, Any] | None = None
    # what is known of an open value (contains, surjects_onto, nonzero, note), templates filled (SPEC §2.3.1)
    bounds: dict[str, Any] | None = None
    # a table cell's own sources, where they differ from the table's (SPEC §13.10)
    citations: list[dict[str, Any]] | None = None
    # a transported value: the item it was first carried from, the maps it went along, and the
    # (atlas, cell key, level, base) slots it passed through, its first one included (the cycle guard)
    root: str | None = field(default=None, compare=False)
    chain: tuple[str, ...] = field(default=(), compare=False)
    trail: tuple[tuple[Any, ...], ...] = field(default=(), compare=False)

    @property
    def key(self) -> tuple[Any, ...]:
        return cell_key(self.target, self.source)

    @property
    def pos(self) -> tuple[Any, ...]:
        return (self.atlas, self.key, self.level)

    def to_json(self) -> dict[str, Any]:
        d = asdict(self)
        for k in ("specificity", "term", "root", "chain", "trail"):
            d.pop(k, None)
        for k in ("bounds", "citations"):
            if d.get(k) is None:
                d.pop(k, None)
        # a transported value names the item it was first carried from and the maps it went along
        # (the cells export, scripts/export_cells.py)
        if self.root:
            d["root"], d["chain"] = self.root, list(self.chain)
        return d


def _rational(gv: dict[str, Any]) -> bool:
    """Whether a picked group value is rationalized (SPEC §13.20)."""
    return (gv["cand"].localization or {}).get("kind") == "rationalization"


def _valueless(c: Candidate) -> bool:
    """An open item that gives no value, only "?" (perhaps with bounds)."""
    return c.plain.strip() == "?"


def _partial(c: Candidate) -> bool:
    """A value with an unknown part, such as an extension with an unknown quotient (π^s_n.?)."""
    return not _valueless(c) and "?" in c.plain


def _rank(c: Candidate, b: str) -> tuple[int, int, int, int, int]:
    """Integral before localized, then a complete value before one with an unknown part (π^s_n.? over
    char 0 hid the classical stem over ℂ and GW(k), UX review 2026-12-06) before a "?" (a bound does
    not hide a value derived elsewhere, SPEC §13.11), then by origin, then a proved (or
    conjectured...) value before an announced one of the same origin (SPEC §2.2.1), then the most
    specific base first."""
    return (
        loc_rank(c.localization),
        2 if _valueless(c) else 1 if _partial(c) else 0,
        ORIGIN_RANK[c.origin],
        1 if c.status == "announced" else 0,
        c.specificity.get(b, 99),
    )


@deal.ensure(
    lambda cands, b, result: (
        sorted(result) == [i for i, c in enumerate(cands) if b in c.bases]
    )
)
def ranked(cands: list[Candidate], b: str) -> list[int]:
    """Indices of the candidates of one slot that hold on base b, best first (the resolver's
    order, SPEC §13.11). The first is the pick; the others are shown beside it, never dropped."""
    return sorted(
        (i for i, c in enumerate(cands) if b in c.bases),
        key=lambda i: (_rank(cands[i], b), i),
    )


def _resolved(
    cands: list[Candidate], table: dict[tuple[Any, ...], dict[str, Any]]
) -> bool:
    """Every pick is a candidate of its slot on that base, and none there ranks higher."""
    if sum(len(slot["cands"]) for slot in table.values()) != len(cands):
        return False
    for pos, slot in table.items():
        cs: list[Candidate] = slot["cands"]
        if any(c.pos != pos for c in cs):
            return False
        bases = {b for c in cs for b in c.bases}
        if set(slot["pick"]) != bases:
            return False
        for b, i in slot["pick"].items():
            if b not in cs[i].bases:
                return False
            if any(_rank(c, b) < _rank(cs[i], b) for c in cs if b in c.bases):
                return False
    return True


class Atlas:
    def __init__(self, plain: dict[str, Any]):
        self.d = plain
        v = plain.get("vocabularies") or {}
        self.atlases = by_id(plain.get("atlases"))
        self.bases = by_id(v.get("bases"))
        self.requirements = by_id(v.get("requirements"))
        self.techniques = by_id(v.get("techniques"))
        self.categories = by_id(v.get("technique_categories"))
        self.maps = by_id(v.get("maps"))
        self.sheaves = by_id(v.get("sheaves"))
        self.symbols = by_id(v.get("symbols"))
        self.voc = vocabulary(self.sheaves, self.symbols)
        self.references = by_id(plain.get("references"))
        self.entries = by_id(plain.get("entries"))
        self.tables = by_id(plain.get("tables"))
        self.families = by_id(plain.get("families"))
        self.rules = by_id(plain.get("rules"))
        self.map_rules = by_id(plain.get("map_rules"))
        self._anc: dict[str, list[str]] = {}
        self._win: dict[str, set[tuple[Any, ...]]] = {}

    def kind(self, atlas_id: str) -> str:
        return str((self.atlases.get(atlas_id) or {}).get("kind", ""))

    # ---- bases -------------------------------------------------------------------------
    def ancestors(self, bid: str) -> list[str]:
        if bid in self._anc:
            return self._anc[bid]
        order, frontier, seen = [bid], [bid], {bid}
        while frontier:
            nxt = []
            for x in frontier:
                for parent in (self.bases.get(x) or {}).get(
                    "specializes", []
                ) or []:
                    if parent not in seen:
                        seen.add(parent)
                        order.append(parent)
                        nxt.append(parent)
            frontier = nxt
        self._anc[bid] = order
        return order

    def satisfies(self, bid: str, requires: Iterable[str]) -> bool:
        props = set((self.bases.get(bid) or {}).get("properties", []))
        for r in requires:
            req = self.requirements.get(r)
            if req is None or not (set(req.get("satisfied_by", [])) & props):
                return False
        return True

    def atlas_bases(self, atlas_id: str) -> list[str]:
        return list((self.atlases.get(atlas_id) or {}).get("bases", []) or [])

    def applicable_bases(
        self, base_use: dict[str, Any], atlas_id: str | None = None
    ) -> dict[str, int]:
        own = base_use.get("id")
        req = base_use.get("requires", []) or []
        allowed = self.atlas_bases(atlas_id) if atlas_id else list(self.bases)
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
        through the requirement HKO_REQUIREMENT; SPEC §13.29)."""
        if not isinstance(ell, int):
            return False
        req = HKO_REQUIREMENT.get(ell, HKO_REQUIREMENT_ODD)
        return req in self.requirements and self.satisfies(bid, [req])

    def localization(self, item: dict[str, Any]) -> dict[str, Any] | None:
        """The item's own localization, else its base's (SPEC §13.11); None if integral."""
        loc = item.get("localization")
        if not loc:
            bid = (item.get("base") or {}).get("id")
            loc = (self.bases.get(str(bid)) or {}).get("localization")
        return dict(loc) if loc else None

    # ---- values ------------------------------------------------------------------------
    def render_value(
        self, value: dict[str, Any], env: dict[str, int] | None = None
    ) -> dict[str, Any]:
        env = env or {}
        if "sheaf" in value:
            sid = value["sheaf"]
            sh = self.sheaves[sid]
            n = None
            if sh.get("indexed"):
                n = int(compile_expr(value.get("index", 0), set(env))(env))
                for rule in sh.get("normalize", []) or []:
                    if compile_expr(rule["when"], {"n"})({"n": n}):
                        out = self.render_value({"sheaf": rule["to"]})
                        out["normalized_from"] = (sid, n)
                        return out
                latex = sh["latex"].replace("#", str(n))
                plain = sh["plain"].replace("#", str(n))
            else:
                latex, plain = sh["latex"], sh["plain"]
            term: T.Term = (
                T.Int()
                if sh.get("constant")
                else T.Sym(sid, (n,) if n is not None else ())
            )
            return {
                "latex": latex,
                "plain": plain,
                "zero": False,
                "sheaf": sid,
                "n": n,
                "term": term,
            }
        latex, plain = value["latex"], value["plain"]
        parsed = self.value_term(value)
        if env:
            latex, plain = fill_template(latex, env), fill_template(plain, env)
        concrete = T.instantiate(parsed, env) if parsed is not None else None
        return {
            "latex": latex,
            "plain": plain,
            "zero": bool(value.get("zero", latex.strip() == "0")),
            "sheaf": None,
            "n": None,
            "term": concrete,
            "bounds": fill_bounds(value.get("bounds"), env),
        }

    def localized_value(
        self,
        gv: dict[str, Any],
        to: dict[str, Any] | None,
        char: Any = None,
    ) -> dict[str, Any] | None:
        """A value (`group_value`'s dict: cand, latex, plain, ...) brought to the localization `to`
        (SPEC §13.19): itself where its candidate has that localization already; else its normal
        form localized (`localize_nf`) and rendered again. None for free text, opaque summands,
        `?`, or a value at another localization."""
        c = gv["cand"]
        if same_localization(c.localization, to):
            return {"zero": str(gv["latex"]).strip() == "0", **gv}
        t = self.plain_term(str(gv["plain"]))
        if t is None:
            return None
        try:
            done = localize_nf(
                T.normalize(t, self.voc), to, c.localization, char
            )
        except (T.TermError, ExprError):
            return None
        if done is None or done.unknown:
            return None
        term = T.parse(T.nf_plain(done), self.voc)
        return {
            **gv,
            "latex": T.render_latex(term, self.voc),
            "plain": T.render_plain(term, self.voc),
            "zero": done.zero,
        }

    def plain_term(self, plain: str) -> T.Term | None:
        """A concrete value written in plain notation, as a term; None if it is not one."""
        try:
            t = T.parse(plain, self.voc)
        except T.TermError:
            return None
        return t if T.is_concrete(t) else None

    def value_term(self, value: dict[str, Any]) -> T.Term | None:
        """The value's term as written (templates unevaluated); None for free text (W067)."""
        if "sheaf" in value:
            sh = self.sheaves.get(value["sheaf"]) or {}
            if sh.get("constant"):
                return T.Int()
            idx = value.get("index", 0) if sh.get("indexed") else None
            if idx is None:
                return T.Sym(value["sheaf"])
            return T.Sym(
                value["sheaf"], (idx if isinstance(idx, int) else str(idx),)
            )
        try:
            return T.parse(str(value.get("plain", "")), self.voc)
        except T.TermError:
            return None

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
        sh = self.sheaves.get(cand.sheaf) or {}
        if sh.get("constant"):
            return {
                "latex": cand.latex,
                "plain": cand.plain,
                "origin": "constant",
                "citations": [],
                "verification": cand.verification,
            }
        for ev in sh.get("evaluations", []) or []:
            if ev.get("base") != base_id:
                continue
            if ev.get("when") and not compile_expr(ev["when"], {"n"})(
                {"n": cand.n if cand.n is not None else 0}
            ):
                continue
            return {
                "latex": ev["latex"],
                "plain": ev["plain"],
                "origin": "evaluation",
                "note": ev.get("note"),
                "citations": ev.get("citations", []),
                "verification": weaker(
                    VERIF_ORDER, cand.verification, ev["verification"]["level"]
                ),
            }
        sym = (self.bases.get(base_id) or {}).get("symbol", "k")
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
        a = self.atlases.get(atlas_id) or {}
        d = a.get("display") or {}
        k = self.kind(atlas_id)
        out: list[tuple[Idx, Idx]] = []
        if k in ("motivic_unstable", "c2_unstable"):
            for p in range(1, d.get("p_max", 0) + 1):
                for q in range(0, min(p, d.get("q_max", 0)) + 1):
                    for t in range(-q, d.get("t_max", 0) + 1):
                        for m in range(-1, d.get("m_max", 0) + 1):
                            b, a_ = q + t, p + m + t
                            if a_ >= b >= 0:
                                out.append(
                                    ({"p": p, "q": q}, {"a": a_, "b": b})
                                )
        elif k in ("motivic_stable", "c2_stable"):
            for w in range(d.get("w_min", 0), d.get("w_max", 0) + 1):
                for m in range(d.get("m_min", 0), d.get("m_max", 0) + 1):
                    out.append(({}, {"s": m + w, "w": w}))
        elif k in ("classical_unstable", "etale"):
            for n in range(1, d.get("n_max", 0) + 1):
                for kk in range(d.get("k_min", 0), d.get("k_max", 0) + 1):
                    if n + kk >= 0:
                        out.append(({"n": n}, {"i": n + kk}))
        elif k == "classical_stable":
            for kk in range(d.get("k_min", 0), d.get("k_max", 0) + 1):
                out.append(({}, {"k": kk}))
        elif k == "eta_periodic":
            for m in range(d.get("m_min", 0), d.get("m_max", 0) + 1):
                out.append(({}, {"m": m}))
        return out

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
        item: dict[str, Any],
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
            status=item["status"],
            verification=item["verification"]["level"],
            latex=rv["latex"],
            plain=rv["plain"],
            zero=rv["zero"],
            sheaf=rv["sheaf"],
            n=rv["n"],
            term=rv.get("term"),
            group_kind=item.get("group_kind"),
            bases=sorted(app),
            specificity=app,
            techniques=item.get("techniques", []),
            hypotheses=item["base"].get("requires", []) or [],
            note=note,
            localization=self.localization(item),
            bounds=rv.get("bounds"),
            citations=citations,
        )

    def entry_candidate(self, e: dict[str, Any]) -> Candidate:
        rv = self.render_value(e["value"])
        app = self.applicable_bases(e["base"], e["atlas"])
        return self._cand(
            e["atlas"],
            e.get("target") or {},
            e["source"],
            e["level"],
            "entry",
            e["id"],
            e,
            rv,
            app,
        )

    def table_candidates(self, tb: dict[str, Any]) -> list[Candidate]:
        app = self.applicable_bases(tb["base"], tb["atlas"])
        out = []
        for c in tb.get("cells", []) or []:
            rv = self.render_value(c["value"])
            out.append(
                self._cand(
                    tb["atlas"],
                    c.get("target") or {},
                    c["source"],
                    tb["level"],
                    "table",
                    tb["id"],
                    tb,
                    rv,
                    app,
                    note=c.get("note"),
                    citations=c.get("citations"),
                )
            )
        return out

    def family_candidates(self, f: dict[str, Any]) -> list[Candidate]:
        cache: dict[str, list[Candidate]] = self.__dict__.setdefault(
            "_fam_cache", {}
        )
        if f["id"] not in cache:
            cache[f["id"]] = self._family_candidates(f)
        return cache[f["id"]]

    def _family_candidates(self, f: dict[str, Any]) -> list[Candidate]:
        params = f["params"]
        names = set(params)
        where = compile_expr(f["where"], names)
        tgt = {
            k: compile_expr(v, names)
            for k, v in (f.get("target") or {}).items()
        }
        src = {k: compile_expr(v, names) for k, v in f["source"].items()}
        app = self.applicable_bases(f["base"], f["atlas"])
        disp = (self.atlases.get(f["atlas"]) or {}).get("display") or {}
        bound = max([abs(v) for v in disp.values()] + [1]) * 2 + 2
        out: list[Candidate] = []
        seen: set[Any] = set()

        def rec(i: int, env: dict[str, int]) -> None:
            if i == len(params):
                if not where(env):
                    return
                t = {k: int(fn(env)) for k, fn in tgt.items()}
                s = {k: int(fn(env)) for k, fn in src.items()}
                key = cell_key(t, s)
                if key in seen or not self.in_window(f["atlas"], t, s):
                    return
                seen.add(key)
                rv = self.render_value(f["value"], env)
                out.append(
                    self._cand(
                        f["atlas"],
                        t,
                        s,
                        f["level"],
                        "family",
                        f["id"],
                        f,
                        rv,
                        app,
                    )
                )
                return
            for v in range(-bound, bound + 1):
                env[params[i]] = v
                rec(i + 1, env)
            env.pop(params[i], None)

        rec(0, {})
        return out

    def rule_where(self, r: dict[str, Any]) -> Any:
        """A rule's `where` as a function of the cell's coordinates; a base rule without one holds
        at every cell (SPEC §13.29)."""
        kind = KINDS[self.kind(r["atlas"])]
        if r.get("kind") == "base_change" and not r.get("where"):
            return lambda c: True
        return compile_expr(r["where"], kind.vanishing_names)

    def region(self, r: dict[str, Any]) -> list[tuple[Idx, Idx]]:
        """The window cells where a rule's `where` holds."""
        kind = KINDS[self.kind(r["atlas"])]
        where = self.rule_where(r)
        return [
            (t, s)
            for t, s in self.window(r["atlas"])
            if where(kind.coords(t, s))
        ]

    def exponent_of(
        self, r: dict[str, Any], t: Idx, s: Idx
    ) -> tuple[list[int] | str, int | None]:
        """An exponent rule at a cell: the primes it names (a list, or 'odd' / 'all') and e;
        e is None for an unnamed bound (some N kills the group, SPEC §2.4.1)."""
        kind = KINDS[self.kind(r["atlas"])]
        ex = r["exponent"]
        p = ex.get("prime", "all")
        primes = [int(p)] if isinstance(p, int) else str(p)
        if ex.get("bound") == "unnamed":
            return primes, None
        e = int(
            compile_expr(ex["power"], kind.vanishing_names)(kind.coords(t, s))
        )
        return primes, e

    def vanishing_candidates(self, r: dict[str, Any]) -> list[Candidate]:
        kind = KINDS[self.kind(r["atlas"])]
        where = compile_expr(r["where"], kind.vanishing_names)
        app = self.applicable_bases(r["base"], r["atlas"])
        rv = {
            "latex": "0",
            "plain": "0",
            "zero": True,
            "sheaf": None,
            "n": None,
        }
        out = []
        for t, s in self.window(r["atlas"]):
            if where(kind.coords(t, s)):
                level = levels_of(self.kind(r["atlas"]))[0]
                out.append(
                    self._cand(
                        r["atlas"],
                        t,
                        s,
                        level,
                        "rule_vanishing",
                        r["id"],
                        r,
                        rv,
                        app,
                    )
                )
        return out

    def iso_candidates(
        self, r: dict[str, Any], existing: list[Candidate]
    ) -> list[Candidate]:
        where = compile_expr(
            r["where"], set(KINDS[self.kind(r["atlas"])].source)
        )
        s1, s2 = [dict(x) for x in r["between"]]
        app = self.applicable_bases(r["base"], r["atlas"])
        rloc = self.localization(r)
        out = []
        for c in existing:
            if (
                c.atlas != r["atlas"]
                or c.origin not in ("entry", "table", "family")
                or not where(c.source)
            ):
                continue
            # a localized rule carries the value localized, never as written (SPEC §13.19)
            lv = self.localized_value(
                {"cand": c, "latex": c.latex, "plain": c.plain}, rloc
            )
            if lv is None:
                continue
            for src, dst in ((s1, s2), (s2, s1)):
                if c.target != src or not self.in_window(
                    r["atlas"], dst, c.source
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
                            origin_id=r["id"],
                            via=c.origin_id,
                            status=weaker(STATUS_ORDER, c.status, r["status"]),
                            verification=weaker(
                                VERIF_ORDER,
                                c.verification,
                                r["verification"]["level"],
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
                            techniques=list(c.techniques)
                            + list(r.get("techniques", [])),
                            hypotheses=sorted(
                                set(c.hypotheses)
                                | set(r["base"].get("requires", []) or [])
                            ),
                            localization=rloc or c.localization,
                            # an open "?" with bounds keeps them across the isomorphism ("nonzero" from
                            # Ivanov–Mikhailov–Wu at π₄(S²) carries over to π₄(S³)); a localized copy does not
                            bounds=c.bounds
                            if _valueless(c) and not rloc
                            else None,
                        )
                    )
        return out

    def active_entries(self) -> list[dict[str, Any]]:
        superseded = {
            e.get("supersedes")
            for e in self.entries.values()
            if e.get("supersedes")
        }
        return [e for e in self.entries.values() if e["id"] not in superseded]

    def base_candidates(self) -> list[Candidate]:
        cands = [self.entry_candidate(e) for e in self.active_entries()]
        for tb in self.tables.values():
            cands += self.table_candidates(tb)
        for f in self.families.values():
            cands += self.family_candidates(f)
        for r in self.rules.values():
            if r.get("kind") == "isomorphism":
                cands += self.iso_candidates(r, list(cands))
        for r in self.rules.values():
            if r.get("kind") == "vanishing":
                cands += self.vanishing_candidates(r)
        return cands

    @staticmethod
    @deal.ensure(lambda cands, result: _resolved(cands, result))
    def resolve(
        cands: list[Candidate],
    ) -> dict[tuple[Any, ...], dict[str, Any]]:
        """Per cell position and base, the winning candidate (SPEC §13: most specific first)."""
        table: dict[tuple[Any, ...], dict[str, Any]] = {}
        for c in cands:
            table.setdefault(c.pos, {"cands": [], "pick": {}})["cands"].append(
                c
            )
        for slot in table.values():
            cs = slot["cands"]
            cs.sort(
                key=lambda c: (
                    loc_rank(c.localization),
                    1 if _valueless(c) else 0,
                    ORIGIN_RANK[c.origin],
                    1 if c.status == "announced" else 0,
                    min(c.specificity.values(), default=99),
                    c.origin_id,
                )
            )
            for i, c in enumerate(cs):
                for b in c.bases:
                    cur = slot["pick"].get(b)
                    if cur is None or _rank(c, b) < _rank(cs[cur], b):
                        slot["pick"][b] = i
        return table

    # ---- maps between atlases ------------------------------------------------------------
    def map_bases(self, m: dict[str, Any]) -> list[str]:
        """Bases of the source atlas on which the map exists."""
        need = m.get("requires_property")
        only = m.get("bases")
        return [
            b
            for b in self.atlas_bases(m["from"])
            if (
                not need
                or need in (self.bases.get(b) or {}).get("properties", [])
            )
            and (only is None or b in only)
        ]

    def map_level(self, m: dict[str, Any]) -> tuple[str, str]:
        """Level used on each side: realizations compare groups, i.e. sections."""
        return "sections", "sections"

    @staticmethod
    def _multiple(
        r: dict[str, Any], kind: str, c: dict[str, int]
    ) -> dict[str, int]:
        """{multiple: n} for a map rule `image_in` at a cell (the image lies in n · target, SPEC
        §13.12), 0 where n cannot be evaluated (the validator reports it); {} for the others."""
        if r["property"] != "image_in":
            return {}
        try:
            n = compile_expr(
                r["image_in"]["multiple"], KINDS[kind].vanishing_names
            )(c)
        except ExprError:
            return {"multiple": 0}
        return {"multiple": int(n)}

    def edges(self) -> list[dict[str, Any]]:
        """Every map edge between two windowed cells, with the properties recorded for it."""
        out = []
        for mid, m in self.maps.items():
            fk, tk = self.kind(m["from"]), self.kind(m["to"])
            for t, s in self.window(m["from"]):
                img = transform(m["kind"], fk, tk, t, s)
                if img is None or not self.in_window(m["to"], *img):
                    continue
                props = []
                c = KINDS[fk].coords(t, s)
                for r in self.map_rules.values():
                    if r["map"] != mid:
                        continue
                    if compile_expr(r["where"], KINDS[fk].vanishing_names)(c):
                        props.append(
                            {
                                "property": r["property"],
                                "qualifier": r.get("qualifier"),
                                "localization": r.get("localization"),
                                "by": r["id"],
                                "kind": "map_rule",
                                "status": r["status"],
                                "base": r["base"]["id"],
                                "verification": r["verification"]["level"],
                                **self._multiple(r, fk, c),
                                # sheaf: a map of homotopy sheaves, so it carries sheaf values
                                **(
                                    {"level": r["level"]}
                                    if r.get("level")
                                    else {}
                                ),
                            }
                        )
                for e in self.active_entries():
                    if (
                        e["atlas"] != m["from"]
                        or (e.get("target") or {}) != t
                        or e["source"] != s
                    ):
                        continue
                    for im in e.get("implications", []) or []:
                        if im.get("via") == mid:
                            props.append(
                                {
                                    "property": im["property"],
                                    "qualifier": im.get("qualifier"),
                                    "localization": im.get("localization"),
                                    "by": e["id"],
                                    "kind": "entry",
                                    "status": e["status"],
                                    "base": im.get("at_base")
                                    or e["base"]["id"],
                                    "verification": e["verification"]["level"],
                                }
                            )
                out.append(
                    {
                        "map": mid,
                        "from": m["from"],
                        "to": m["to"],
                        "source_cell": (t, s),
                        "target_cell": img,
                        "to_base": m["to_base"],
                        "bases": self.map_bases(m),
                        "props": props,
                    }
                )
        return out

    def group_value(
        self,
        table: dict[tuple[Any, ...], dict[str, Any]],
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
        table: dict[tuple[Any, ...], dict[str, Any]],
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
        cell = (self.symbols.get(s.id) or {}).get("cell")
        if not cell:
            return None

        def fill(idx: dict[str, Any]) -> dict[str, int] | None:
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

        t, src = fill(cell.get("target") or {}), fill(cell.get("source") or {})
        if t is None or src is None:
            return None
        return str(cell.get("atlas")), cell_key(t, src)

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
        (along an isomorphism after localization, localized first, SPEC §13.19; along one of
        homotopy sheaves, sheaf values too) and values completed along proved, unqualified
        ℓ-completions (forward only), and values carried from one base to another by base rules
        (SPEC §13.29). Each pass reads the values of the passes before it, so a
        value goes along a chain of maps (motivic → classical → stable); it fills only a slot that
        holds no value, never one it already passed through, and at most MAX_PASSES maps far."""
        cands = self.base_candidates()
        table = self.resolve(cands)
        edges = self.edges()
        sums: list[Candidate] = []
        for r in self.rules.values():
            if r.get("kind") == "direct_sum":
                sums += self.sum_candidates(r, table)
        out = cands + _unique(sums)
        seen = {_carried(c) for c in out}
        for _ in range(MAX_PASSES):
            table = self.resolve(out)
            new = [
                c
                for c in _unique(self._isomorphisms(table, edges))
                + _unique(self._completions(table, edges))
                + _unique(self._base_changes(table))
                if _carried(c) not in seen
            ]
            if not new:
                break
            seen.update(_carried(c) for c in new)
            out += new
        return out

    def _isomorphisms(
        self,
        table: dict[tuple[Any, ...], dict[str, Any]],
        edges: list[dict[str, Any]],
    ) -> list[Candidate]:
        """One pass of transport along proved, unqualified isomorphisms, both ways, into slots
        that hold no value (or only a rationalized one, SPEC §13.20). Groups always (a sheaf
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
                hits = [p for p in iso if p["base"] in self.ancestors(base)]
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
                    # a rationalized value does not stand in the way of one that is not (SPEC §13.20)
                    if src and (
                        not dst or (_rational(dst) and not _rational(src))
                    ):
                        gv, fb, to, t, s, b = src, base, ed["to"], t1, s1, tb
                    elif dst and (
                        not src or (_rational(src) and not _rational(dst))
                    ):
                        gv, fb, to, t, s, b = dst, tb, ed["from"], t0, s0, base
                    else:
                        continue
                    if (to, cell_key(t, s), b) in _passed(gv["cand"]):
                        continue  # the cycle guard: never back where it has been
                    if self.names_cell(str(gv["plain"]), to, cell_key(t, s)):
                        continue  # a placeholder there (`pi^s_k` at the stem k)
                    loc = prop.get("localization")
                    lv = self.localized_value(gv, loc) if loc else gv
                    if lv is None:
                        continue  # free text or opaque: not localized, not carried
                    extra.append(
                        self._transport(
                            lv, to, t, s, [b], ed["map"], prop, fb, level=level
                        )
                    )
        return extra

    # ---- base rules (SPEC §13.29) ---------------------------------------------------------
    def base_rule_ok(self, r: dict[str, Any]) -> bool:
        """A base rule the model can apply: a completion, sections level, a source base of its atlas
        other than its target base (E095, E024 otherwise)."""
        return (
            (r.get("localization") or {}).get("kind") == "completion"
            and (r.get("level") or "sections") == "sections"
            and r.get("from_base") in self.atlas_bases(r["atlas"])
            and r["base"].get("id") != r.get("from_base")
        )

    def base_rule_targets(self, r: dict[str, Any]) -> list[str]:
        """The bases a base rule carries values to: those of its `base` (with its `requires`), but
        not the base it reads from."""
        app = self.applicable_bases(r["base"], r["atlas"])
        return [b for b in sorted(app) if b != r.get("from_base")]

    def base_rule_source(
        self,
        table: dict[tuple[Any, ...], dict[str, Any]],
        r: dict[str, Any],
        key: tuple[Any, ...],
    ) -> dict[str, Any] | None:
        """The value a base rule reads on its source base at a cell, brought to the rule's
        localization (`group_value`'s dict), or None. The best value (`ranked`) that can be brought
        there: one at the rule's localization; an integral concrete value, completed (`localize_nf`;
        never to an (ℓ,η)-completion); and, for a rule at the (ℓ,η)-complete level on a source base
        where that is the ℓ-completion (`eta_is_plain`, Hu–Kriz–Ormsby), an ℓ-complete value or an
        integral one completed at ℓ. Groups only: a sections value, or a sheaf value whose evaluation
        on the source base is concrete. Open values are not read."""
        atlas, frm, loc = r["atlas"], r["from_base"], r["localization"]
        plain_loc = None
        if loc.get("eta") and self.eta_is_plain(frm, loc.get("at")):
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
                if c.status == "open_unknown" or _valueless(c) or _partial(c):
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
                lv = self.localized_value(gv, loc)
                if lv is None and plain_loc is not None:
                    lv = self.localized_value(gv, plain_loc)
                if lv is not None:
                    return lv
        return None

    def _holds_there(
        self,
        table: dict[tuple[Any, ...], dict[str, Any]],
        atlas: str,
        key: tuple[Any, ...],
        base: str,
        loc: dict[str, Any],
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

    def _base_changes(
        self, table: dict[tuple[Any, ...], dict[str, Any]]
    ) -> list[Candidate]:
        """One pass of the base rules (SPEC §13.29): at each cell of its region, the value its source
        base holds (`base_rule_source`) goes to every target base that holds no value at the rule's
        localization yet, at sections level: origin `transport`, the rule as `via`, status and
        verification the weaker of the value's and the rule's, the rule's localization, and the
        rule's `requires` as hypotheses."""
        out: list[Candidate] = []
        for r in self.rules.values():
            if r.get("kind") != "base_change" or not self.base_rule_ok(r):
                continue
            atlas = r["atlas"]
            kind = KINDS[self.kind(atlas)]
            where = self.rule_where(r)
            targets = self.base_rule_targets(r)
            loc = dict(r["localization"])
            prop = {
                "by": r["id"],
                "status": r["status"],
                "verification": r["verification"]["level"],
                "localization": loc,
            }
            for t, s in self.window(atlas):
                if not where(kind.coords(t, s)):
                    continue
                key = cell_key(t, s)
                gv = self.base_rule_source(table, r, key)
                if gv is None:
                    continue
                req = list(r["base"].get("requires") or [])
                bs = [
                    b
                    for b in targets
                    if not self._holds_there(table, atlas, key, b, loc, req)
                    and not covers(gv["cand"], b, req)
                    and (atlas, key, b) not in _passed(gv["cand"])
                ]
                if not bs:
                    continue
                c = self._transport(
                    gv,
                    atlas,
                    t,
                    s,
                    bs,
                    r["id"],
                    prop,
                    r["from_base"],
                    "carried to another base",
                )
                c.hypotheses = list(r["base"].get("requires") or [])
                out.append(c)
        return out

    # ---- direct sums (SPEC §2.4.2) ------------------------------------------------------
    def summand_cells(
        self, r: dict[str, Any], t: Idx, s: Idx
    ) -> list[tuple[Idx, Idx]]:
        """The cells a direct-sum rule sums at the cell (t, s), its `summands` evaluated over the
        cell's coordinates."""
        K = KINDS[self.kind(r["atlas"])]
        env = K.coords(t, s)
        out = []
        for sm in r.get("summands") or []:
            tt = {
                k: int(compile_expr(v, K.vanishing_names)(env))
                for k, v in (sm.get("target") or {}).items()
            }
            ss = {
                k: int(compile_expr(v, K.vanishing_names)(env))
                for k, v in (sm.get("source") or {}).items()
            }
            out.append((tt, ss))
        return out

    def direct_sum(
        self,
        r: dict[str, Any],
        cells: list[tuple[Idx, Idx]],
        base: str,
        table: dict[tuple[Any, ...], dict[str, Any]],
    ) -> dict[str, Any] | None:
        """The sum of the values the base table holds in `cells` over `base`: {latex, plain, term,
        zero, status, verification, localization, parts}. None unless every summand is in the
        window and holds a concrete value (no `?`, no opaque summand, no free text); localized
        summands must share one localization, to which the integral ones are brought."""
        K = KINDS[self.kind(r["atlas"])]
        parts: list[tuple[dict[str, Any], T.NF]] = []
        for tt, ss in cells:
            if not (K.valid(tt, ss) and self.in_window(r["atlas"], tt, ss)):
                return None
            gv = self.group_value(table, r["atlas"], cell_key(tt, ss), base)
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
        char = characteristic(self.bases.get(base) or {})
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
                r["status"],
                *(gv["cand"].status for gv, _ in parts),
            ),
            "verification": weaker(
                VERIF_ORDER,
                r["verification"]["level"],
                *(gv["verification"] for gv, _ in parts),
            ),
            "localization": dict(loc) if loc else None,
            "parts": [gv for gv, _ in parts],
        }

    def sum_candidates(
        self, r: dict[str, Any], table: dict[tuple[Any, ...], dict[str, Any]]
    ) -> list[Candidate]:
        """A direct-sum rule's values on the cells of its region that hold no value over a base
        (`check_direct_sums` compares the others): one pass over the base table, never from
        transported or derived values, no summand inferred by cancellation (SPEC §2.4.2)."""
        app = self.applicable_bases(r["base"], r["atlas"])
        level = "sections"  # a sum of groups (group_value reads sections)
        out: list[Candidate] = []
        for t, s in self.region(r):
            cells = self.summand_cells(r, t, s)
            for b in sorted(app):
                there = self.group_value(table, r["atlas"], cell_key(t, s), b)
                if there and not _rational(there):
                    continue
                d = self.direct_sum(r, cells, b, table)
                if d is None:
                    continue
                c0 = d["parts"][0]["cand"]
                out.append(
                    Candidate(
                        atlas=r["atlas"],
                        target=dict(t),
                        source=dict(s),
                        level=level,
                        origin="rule_sum",
                        origin_id=r["id"],
                        via=None,
                        status=d["status"],
                        verification=d["verification"],
                        latex=d["latex"],
                        plain=d["plain"],
                        zero=d["zero"],
                        sheaf=None,
                        n=None,
                        group_kind=r.get("group_kind") or c0.group_kind,
                        bases=[b],
                        specificity={b: app[b]},
                        techniques=list(r.get("techniques", [])),
                        hypotheses=list(r["base"].get("requires", []) or []),
                        note="the direct sum of the cells "
                        + " and ".join(
                            "("
                            + ", ".join(
                                f"{k} = {v}" for k, v in {**tt, **ss}.items()
                            )
                            + ")"
                            for tt, ss in cells
                        ),
                        term=d["term"],
                        localization=d["localization"],
                    )
                )
        return out

    def _completions(
        self,
        table: dict[tuple[Any, ...], dict[str, Any]],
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
                hits = [p for p in comp if p["base"] in self.ancestors(base)]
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
                if (ed["to"], cell_key(t1, s1), tb) in _passed(src["cand"]):
                    continue  # the cycle guard
                term = self.plain_term(str(src["plain"]))
                if term is None:
                    continue  # free text (W067) is not completed
                done = T.complete(term)
                out.append(
                    self._transport(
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

    def _transport(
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
            specificity={b: 0 for b in bases},
            techniques=list(c.techniques),
            # a value a base rule carried keeps the hypotheses of the rule's target base (SPEC §13.29)
            hypotheses=list(c.hypotheses) if c.origin == "transport" else [],
            note=f"{how} from {root} along {', then '.join(chain)}",
            term=self.plain_term(str(gv["plain"])),
            # along an isomorphism after completion the value arrives completed (SPEC §13.19)
            localization=prop.get("localization") or c.localization,
            root=root,
            chain=chain,
            trail=(*start, *((atlas_id, cell_key(t, s), b) for b in bases)),
        )


def covers(c: Candidate, base: str, requires: Iterable[str]) -> bool:
    """Whether the candidate holds on `base` wherever a value under the hypotheses `requires` does:
    on a base more special than its own (whose `requires` that base meets), or on its own base
    under no hypothesis beyond `requires` (SPEC §13.29: a value over algebraically closed fields of
    characteristic 0 says nothing about those of characteristic p)."""
    if base not in c.bases:
        return False
    if c.specificity.get(base, 0) > 0:
        return True
    return set(c.hypotheses) <= set(requires)


def _carried(c: Candidate) -> tuple[Any, ...]:
    """What makes a derived candidate new: its slot, bases, localization, hypotheses and value."""
    return (
        c.pos,
        tuple(c.bases),
        loc_key(c.localization),
        tuple(sorted(c.hypotheses)),
        c.plain,
    )


def _passed(c: Candidate) -> set[tuple[Any, ...]]:
    """The (atlas, cell key, base) a value has been at: a transported one its trail, any other the
    cell it is written in, over each of its bases."""
    if c.trail:
        return set(c.trail)
    return {(c.atlas, c.key, b) for b in c.bases}
