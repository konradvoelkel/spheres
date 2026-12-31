"""The typed domain (SPEC §7.6): the atlas after a clean validation, as frozen dataclasses.

`build(plain)` is called once the validator has found no error. Constructing the objects checks
the invariants that the validator has already established (ids unique, references resolved,
indices named as the kind requires, values well-formed terms); a failure there is a bug in the
validator, raised as `deal.InvContractError`, never a finding.

`Records(plain)` holds the same records, each list read when it is first asked for. The validator
itself needs the engine (`engine.py`), for example to see that two items give one cell different
values, so the engine reads records whose invariants nobody has established yet: `Records` does not
check them. `build` reads with the checks on.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from contextvars import ContextVar
from dataclasses import dataclass
from functools import cached_property
from types import MappingProxyType
from typing import Any

import deal

from . import terms as T
from .expr import compile_expr
from .kinds import KINDS
from .values import LOCALIZABLE_PROPS, levels_of, vocabulary

STATUSES = (
    "proved",
    "announced",
    "conditional",
    "conjecture",
    "open_unknown",
)
LEVELS = ("citation_checked", "unverified")
ERRATUM_KINDS = (
    "misprint",
    "error",
    "gap",
    "superseded",
    "disagreement",
    "citation",
    "unclear",
)
ERRATUM_BASES = ("authors", "other", "source", "atlas")
ERRATUM_STATES = ("open", "resolved")

Idx = Mapping[str, int]
Template = Mapping[
    str, int | str
]  # a family's index: an integer or an expression


ROLES = ("transcribed_from", "original", "exposition", "confirmation")


# whether the invariants are checked: not while `Records` reads data that the validator has yet to judge
_checking: ContextVar[bool] = ContextVar("checking", default=True)


def _inv(ok: bool, what: str) -> None:
    if not ok and _checking.get():
        raise deal.InvContractError(what)


def _frozen(d: Mapping[str, Any] | None) -> Mapping[str, Any]:
    return MappingProxyType(dict(d or {}))


def _frozen_or_none(d: Mapping[str, Any] | None) -> Mapping[str, Any] | None:
    return _frozen(d) if d else None


# ---- leaves --------------------------------------------------------------------------------


@dataclass(frozen=True)
class Verification:
    level: str
    by: str | None = None
    date: str | None = None
    note: str | None = None

    def __post_init__(self) -> None:
        _inv(self.level in LEVELS, f"verification level {self.level!r}")
        _inv(
            self.level == "unverified" or bool(self.by and self.date),
            "a checked level names who and when",
        )


def _loc_ok(loc: Mapping[str, Any] | None) -> bool:
    if loc is None:
        return True
    if "eta" in loc and (
        loc.get("kind") != "completion" or loc["eta"] is not True
    ):
        return False  # completed at η as well: a completion only (SPEC §4.13)
    if loc.get("kind") == "completion":
        return isinstance(loc.get("at"), int) and T.is_prime(int(loc["at"]))
    if loc.get("kind") == "rationalization":
        return "at" not in loc
    return loc.get("kind") == "inversion" and (
        loc.get("at") == "char" or T.inverted_primes(loc) is not None
    )


@dataclass(frozen=True)
class Citation:
    ref: str
    locator: str | None = None
    note: str | None = None
    # SPEC §3.10: transcribed_from | original | exposition | confirmation; None: not said
    role: str | None = None
    second_hand: bool = False

    def __post_init__(self) -> None:
        _inv(
            self.role in (None, *ROLES),
            f"{self.ref}: unknown citation role {self.role}",
        )
        _inv(
            not (self.second_hand and self.role == "transcribed_from"),
            f"{self.ref}: the source transcribed from is read, not second hand",
        )


@dataclass(frozen=True)
class TechniqueUse:
    id: str
    role: str


@dataclass(frozen=True)
class BaseUse:
    id: str
    requires: tuple[str, ...] = ()


@dataclass(frozen=True)
class Known:
    """What is known of an open value, as written (SPEC §3.4, §3.5); a family's texts are templates."""

    contains: tuple[str, ...] = ()
    surjects_onto: tuple[str, ...] = ()
    nonzero: bool = False
    # (p, log_min, log_max), a bound that is not given being None
    order: tuple[int, int | None, int | None] | None = None
    note: str | None = None


@dataclass(frozen=True)
class Value:
    """A value: its display forms and its term (None for free text, W067)."""

    latex: str
    plain: str
    term: T.Term | None
    sheaf: str | None = None
    index: int | str | None = None
    # an open value's bounds (SPEC §3.4): (kind, LaTeX) with kind `contains` or `surjects_onto`, and
    # ("nonzero", "") for `nonzero: true`
    bounds: tuple[tuple[str, str], ...] = ()
    # the order of the p-primary torsion (SPEC §3.5) as (p, log_min, log_max); None: no upper bound
    order: tuple[int, int, int | None] | None = None
    # `bounds` and `order` as written, with the note
    known: Known | None = None
    # whether the value is said to be 0; None: read off the LaTeX
    zero: bool | None = None


@dataclass(frozen=True)
class Item:
    """What every entry, table, family and rule carries."""

    id: str
    atlas: str
    title: str
    base: BaseUse
    status: str
    verification: Verification
    citations: tuple[Citation, ...]
    techniques: tuple[TechniqueUse, ...]
    statement: str
    level: str | None
    group_kind: str | None
    # None (integral) or {kind: completion, at: p} / {kind: inversion, at: char} /
    # {kind: inversion, at: [2, 3]} / {kind: rationalization} (SPEC §4.9, §4.11, §2.6)
    localization: Mapping[str, Any] | None

    def __post_init__(self) -> None:
        _inv(self.status in STATUSES, f"{self.id}: status {self.status!r}")
        _inv(_loc_ok(self.localization), f"{self.id}: localization")


@dataclass(frozen=True)
class Implication:
    """What an entry says of a map at its cell (SPEC §3.2)."""

    via: str
    property: str
    at_base: str | None = None
    qualifier: str | None = None
    localization: Mapping[str, Any] | None = None


@dataclass(frozen=True)
class Entry(Item):
    target: Idx
    source: Idx
    value: Value
    supersedes: str | None
    lean: Mapping[str, Any]
    implications: tuple[Implication, ...] = ()


@dataclass(frozen=True)
class TableCell:
    target: Idx
    source: Idx
    value: Value
    note: str | None
    citations: tuple[Citation, ...] = ()


@dataclass(frozen=True)
class Table(Item):
    cells: tuple[TableCell, ...]


@dataclass(frozen=True)
class Family(Item):
    params: tuple[str, ...]
    where: str
    target: Template
    source: Template
    value: Value


@dataclass(frozen=True)
class Rule(Item):
    kind: str  # vanishing | isomorphism | exponent | direct_sum | base_change
    where: str
    between: tuple[Idx, ...]
    # kind exponent: {prime: p | odd | all, power: e} or {bound: unnamed, depends_on: [...]}
    # (SPEC §4.2)
    exponent: Mapping[str, Any] | None = None
    # kind direct_sum: the summed cells, (atlas, target, source) with templated indices (SPEC §4.3)
    summands: tuple[tuple[str, Template, Template], ...] = ()
    # kind base_change: the base whose values the rule carries to `base` (SPEC §4.13)
    from_base: str | None = None
    # kind base_change: the values are carried as integral ones, not completed (SPEC §4.13)
    # None: the rule does not say
    integral: bool | None = None

    def __post_init__(self) -> None:
        super().__post_init__()
        _inv(
            (self.kind == "base_change") == (self.from_base is not None),
            f"{self.id}: from_base iff kind base_change",
        )
        _inv(
            self.kind != "base_change"
            or (
                self.level == "sections"
                and (self.localization or {}).get("kind")
                == (None if self.integral else "completion")
            ),
            f"{self.id}: a base rule carries completed groups, or integral ones with `integral`, at sections level (E095)",
        )
        _inv(
            not self.integral or self.kind == "base_change",
            f"{self.id}: integral belongs to kind base_change",
        )
        _inv(
            (self.kind == "exponent") == (self.exponent is not None),
            f"{self.id}: exponent iff kind exponent",
        )
        _inv(
            (self.kind == "direct_sum") == (len(self.summands) >= 1),
            f"{self.id}: summands iff kind direct_sum",
        )
        _inv(
            self.exponent is None
            or (self.exponent.get("bound") == "unnamed")
            != ("power" in self.exponent),
            f"{self.id}: an exponent is a power or an unnamed bound",
        )


@dataclass(frozen=True)
class MapRule:
    id: str
    map: str
    where: str
    property: str
    base: BaseUse
    status: str
    verification: Verification
    citations: tuple[Citation, ...]
    title: str = ""
    # property image_in: the image lies in multiple · target (an int or an expression, SPEC §4.8)
    multiple: int | str | None = None
    # the property holds after this completion or rationalization (SPEC §4.10)
    localization: Mapping[str, Any] | None = None
    # sheaf: a map of homotopy sheaves, so it carries sheaf values
    level: str | None = None
    # a property that holds with a restriction carries no value
    qualifier: str | None = None

    def __post_init__(self) -> None:
        _inv(
            (self.property == "image_in") == (self.multiple is not None),
            f"{self.id}: image_in iff a multiple",
        )
        _inv(_loc_ok(self.localization), f"{self.id}: localization")
        _inv(
            self.localization is None
            or (
                self.property in LOCALIZABLE_PROPS
                and self.localization.get("kind") != "inversion"
            ),
            f"{self.id}: a localization on {self.property} (E081)",
        )


@dataclass(frozen=True)
class SequenceTerm:
    """One of the three groups of an exact sequence, and the map that leaves it (as TeX)."""

    atlas: str
    target: Template
    source: Template
    map: str


@dataclass(frozen=True)
class ExactSequence:
    """An item of `sequences` (SPEC §3.12)."""

    id: str
    params: tuple[str, ...]
    where: str
    terms: tuple[SequenceTerm, ...]
    shift: Mapping[str, int]
    base: BaseUse
    status: str
    verification: Verification
    localization: Mapping[str, Any] | None = None


@dataclass(frozen=True)
class Note:
    id: str
    kind: str
    title: str
    text: str
    about: tuple[Mapping[str, Any], ...]
    citations: tuple[Citation, ...]
    verification: Verification


@dataclass(frozen=True)
class Erratum:
    """A mistake in the literature (SPEC §5.8). `sources` and `by` are citations whose `note` holds what the
    source says there (`says` in the data)."""

    id: str
    kind: str
    title: str
    statement: str
    sources: tuple[Citation, ...]
    about: tuple[Mapping[str, Any], ...]
    state: str
    resolution: str
    basis: str | None
    by: tuple[Citation, ...]
    atlas_choice: str
    verification: Verification

    def __post_init__(self) -> None:
        _inv(
            self.kind in ERRATUM_KINDS, f"erratum {self.id}: kind {self.kind!r}"
        )
        _inv(
            self.state in ERRATUM_STATES,
            f"erratum {self.id}: state {self.state!r}",
        )
        _inv(
            self.kind != "disagreement" or len(self.sources) >= 2,
            f"erratum {self.id}: a disagreement with one source",
        )
        _inv(
            self.state != "resolved" or bool(self.by),
            f"erratum {self.id}: resolved without `by`",
        )
        _inv(
            (self.basis in ERRATUM_BASES)
            if self.state == "resolved"
            else self.basis is None,
            f"erratum {self.id}: basis {self.basis!r} while {self.state}",
        )


@dataclass(frozen=True)
class Base:
    id: str
    label: str
    symbol: str
    properties: tuple[str, ...]
    specializes: tuple[str, ...]
    localization: Mapping[str, Any] | None = None
    # 0, a prime, or {at_least: n}; None where the base does not fix it
    characteristic: int | Mapping[str, Any] | None = None

    def __post_init__(self) -> None:
        _inv(_loc_ok(self.localization), f"base {self.id}: localization")


@dataclass(frozen=True)
class Requirement:
    id: str
    satisfied_by: tuple[str, ...]
    # bases no field of which can meet it
    excluded_on: tuple[str, ...] = ()


@dataclass(frozen=True)
class Evaluation:
    """What a sheaf's group over a base is, or (`mod`) that group modulo every m >= 1."""

    base: str
    when: str | None
    mod: bool
    latex: str
    plain: str
    note: str | None
    citations: tuple[Citation, ...]
    verification: Verification


@dataclass(frozen=True)
class Sheaf:
    id: str
    latex: str
    plain: str
    indexed: bool
    constant: bool
    normalize: tuple[tuple[str, str], ...] = ()  # (when, the sheaf it is then)
    evaluations: tuple[Evaluation, ...] = ()


@dataclass(frozen=True)
class CellRef:
    """The cell a symbol names, its indices numbers or slots (`#0`)."""

    atlas: str
    target: Template
    source: Template


@dataclass(frozen=True)
class MapDef:
    id: str
    kind: str
    from_: str
    to: str
    requires_property: str | None
    to_base: str | None
    bases: tuple[str, ...] | None = None  # only on these


@dataclass(frozen=True)
class AtlasDef:
    id: str
    kind: str
    path: str
    bases: tuple[str, ...]
    display: Mapping[str, int]

    def __post_init__(self) -> None:
        _inv(self.kind in KINDS, f"atlas {self.id}: kind {self.kind!r}")


# ---- the whole ------------------------------------------------------------------------------


@dataclass(frozen=True)
class Domain:
    atlases: Mapping[str, AtlasDef]
    bases: Mapping[str, Base]
    maps: Mapping[str, MapDef]
    references: frozenset[str]
    techniques: frozenset[str]
    entries: Mapping[str, Entry]
    tables: Mapping[str, Table]
    families: Mapping[str, Family]
    rules: Mapping[str, Rule]
    map_rules: Mapping[str, MapRule]
    notes: Mapping[str, Note]
    voc: T.Vocabulary
    errata: Mapping[str, Erratum] = MappingProxyType({})
    sequences: Mapping[str, ExactSequence] = MappingProxyType({})
    requirements: Mapping[str, Requirement] = MappingProxyType({})
    sheaves: Mapping[str, Sheaf] = MappingProxyType({})
    cell_symbols: Mapping[str, CellRef] = MappingProxyType({})

    def __post_init__(self) -> None:
        for b in self.bases.values():
            for parent in b.specializes:
                _inv(parent in self.bases, f"base {b.id}: unknown {parent}")
        for a in self.atlases.values():
            for bid in a.bases:
                _inv(bid in self.bases, f"atlas {a.id}: unknown base {bid}")
        for m in self.maps.values():
            _inv(
                m.from_ in self.atlases and m.to in self.atlases,
                f"map {m.id}: unknown atlas",
            )
        self._check_items()
        for mr in self.map_rules.values():
            _inv(mr.map in self.maps, f"{mr.id}: unknown map {mr.map}")
            self._check_use(mr.base, mr.citations, mr.id)
        for q in self.sequences.values():
            self._check_use(q.base, (), q.id)
            for x in q.terms:
                _inv(x.atlas in self.atlases, f"{q.id}: unknown {x.atlas}")
        for n in self.notes.values():
            self._check_refs(n.citations, n.id)
        for er in self.errata.values():
            self._check_refs((*er.sources, *er.by), er.id)
            for cell in er.about:
                _inv(cell["atlas"] in self.atlases, f"{er.id}: unknown atlas")

    def _check_items(self) -> None:
        items: list[Item] = [
            *self.entries.values(),
            *self.tables.values(),
            *self.families.values(),
            *self.rules.values(),
        ]
        for it in items:
            self._check_item(it)
        for r in self.rules.values():
            _inv(
                r.from_base is None or r.from_base in self.bases,
                f"{r.id}: unknown base {r.from_base}",
            )
        for e in self.entries.values():
            self._check_cell(e.atlas, e.target, e.source, e.id)
            self._check_value(e.value, e.id)
            _inv(
                e.supersedes is None or e.supersedes in self.entries,
                f"{e.id}: supersedes an unknown entry",
            )
        for tb in self.tables.values():
            for c in tb.cells:
                self._check_cell(tb.atlas, c.target, c.source, tb.id)
                self._check_value(c.value, tb.id)
                self._check_refs(c.citations, tb.id)
        for f in self.families.values():
            k = KINDS[self.atlases[f.atlas].kind]
            _inv(
                set(f.target) == set(k.target)
                and set(f.source) == set(k.source),
                f"{f.id}: indices not those of {self.atlases[f.atlas].kind}",
            )
            self._check_value(f.value, f.id)

    def _check_refs(self, cites: Iterable[Citation], iid: str) -> None:
        for c in cites:
            _inv(c.ref in self.references, f"{iid}: unknown {c.ref}")

    def _check_use(
        self, base: BaseUse, cites: Iterable[Citation], iid: str
    ) -> None:
        _inv(base.id in self.bases, f"{iid}: unknown base {base.id}")
        for c in cites:
            _inv(c.ref in self.references, f"{iid}: unknown ref {c.ref}")

    def _check_item(self, it: Item) -> None:
        _inv(it.atlas in self.atlases, f"{it.id}: unknown atlas {it.atlas}")
        self._check_use(it.base, it.citations, it.id)
        for t in it.techniques:
            _inv(t.id in self.techniques, f"{it.id}: unknown technique {t.id}")
        kind = self.atlases[it.atlas].kind
        _inv(
            it.level is None or it.level in levels_of(kind),
            f"{it.id}: level {it.level} in a {kind} atlas",
        )

    def _check_cell(self, atlas: str, t: Idx, s: Idx, iid: str) -> None:
        k = KINDS[self.atlases[atlas].kind]
        _inv(
            set(t) == set(k.target) and set(s) == set(k.source),
            f"{iid}: indices not those of {self.atlases[atlas].kind}",
        )
        _inv(k.valid(dict(t), dict(s)), f"{iid}: cell outside the kind")

    def _check_value(self, v: Value, iid: str) -> None:
        _inv(
            v.term is None or T.well_formed(v.term, self.voc),
            f"{iid}: value term not well-formed",
        )


# ---- building -------------------------------------------------------------------------------


def _verification(d: Mapping[str, Any]) -> Verification:
    return Verification(d["level"], d.get("by"), d.get("date"), d.get("note"))


def _cites(xs: Iterable[Mapping[str, Any]] | None) -> tuple[Citation, ...]:
    return tuple(
        Citation(
            c["ref"],
            c.get("locator"),
            c.get("note"),
            c.get("role"),
            bool(c.get("second_hand")),
        )
        for c in xs or []
    )


def _base_use(d: Mapping[str, Any]) -> BaseUse:
    return BaseUse(d["id"], tuple(d.get("requires") or ()))


def sheaf_term(sh: Sheaf, index: int | str | None) -> T.Term:
    """A sheaf as a term; the index of a family's value is an expression and stays one."""
    if sh.constant:
        return T.Int()
    if not sh.indexed:
        return T.Sym(sh.id)
    idx = 0 if index is None else index
    return T.Sym(sh.id, (idx if isinstance(idx, int) else str(idx),))


def sheaf_at(
    sheaves: Mapping[str, Sheaf],
    sid: str,
    index: int | str | None,
    env: Mapping[str, int],
) -> dict[str, Any]:
    """A sheaf with its index evaluated over `env` and its `normalize` rules applied: {latex, plain, zero, sheaf, n, term}."""
    sh = sheaves[sid]
    n = None
    latex, plain = sh.latex, sh.plain
    if sh.indexed:
        n = int(
            compile_expr(0 if index is None else index, set(env))(dict(env))
        )
        for when, to in sh.normalize:
            if compile_expr(when, {"n"})({"n": n}):
                out = sheaf_at(sheaves, to, None, {})
                out["normalized_from"] = (sid, n)
                return out
        latex, plain = latex.replace("#", str(n)), plain.replace("#", str(n))
    return {
        "latex": latex,
        "plain": plain,
        "zero": False,
        "sheaf": sid,
        "n": n,
        "term": sheaf_term(sh, n),
    }


def _known(b: Mapping[str, Any]) -> Known | None:
    if not b:
        return None
    o = b.get("order")
    return Known(
        tuple(str(x) for x in b.get("contains") or []),
        tuple(str(x) for x in b.get("surjects_onto") or []),
        bool(b.get("nonzero")),
        (int(o["p"]), o.get("log_min"), o.get("log_max")) if o else None,
        str(b["note"]) if b.get("note") else None,
    )


def _value(R: Records, v: Mapping[str, Any]) -> Value:
    if "sheaf" in v:
        idx = v.get("index")
        sh = R.sheaves[v["sheaf"]]
        term = sheaf_term(sh, idx)
        if isinstance(idx, str):  # a family's template: keep the patterns
            return Value(sh.latex, sh.plain, term, v["sheaf"], idx)
        rv = sheaf_at(R.sheaves, v["sheaf"], idx, {})
        return Value(str(rv["latex"]), str(rv["plain"]), term, v["sheaf"], idx)
    known = _known(v.get("bounds") or {})
    bounds: tuple[tuple[str, str], ...] = ()
    order = None
    if known:
        bounds = (
            *(("contains", x) for x in known.contains),
            *(("surjects_onto", x) for x in known.surjects_onto),
            *((("nonzero", ""),) if known.nonzero else ()),
        )
        if known.order:
            p, low, high = known.order
            order = (p, int(low or 0), high)
    zero = v.get("zero")
    return Value(
        str(v["latex"]),
        str(v["plain"]),
        R.term(str(v["plain"])),
        bounds=bounds,
        order=order,
        known=known,
        zero=None if zero is None else bool(zero),
    )


def _item_fields(it: Mapping[str, Any]) -> dict[str, Any]:
    return {
        "id": it["id"],
        "atlas": it["atlas"],
        "title": it["title"],
        "base": _base_use(it["base"]),
        "status": it["status"],
        "verification": _verification(it["verification"]),
        "citations": _cites(it.get("citations")),
        "techniques": tuple(
            TechniqueUse(t["id"], t["role"]) for t in it.get("techniques") or []
        ),
        "statement": it["statement"],
        "level": it.get("level"),
        "group_kind": it.get("group_kind"),
        "localization": _frozen_or_none(it.get("localization")),
    }


def _ids(xs: Iterable[Any]) -> Mapping[str, Any]:
    """The records by id; of two with one id (an error) the first."""
    out: dict[str, Any] = {}
    for x in xs:
        _inv(x.id not in out, f"duplicate id {x.id}")
        out.setdefault(x.id, x)
    return MappingProxyType(out)


def _entry(R: Records, e: Mapping[str, Any]) -> Entry:
    return Entry(
        **_item_fields(e),
        target=_frozen(e.get("target")),
        source=_frozen(e["source"]),
        value=_value(R, e["value"]),
        supersedes=e.get("supersedes"),
        lean=_frozen(e.get("lean")),
        implications=tuple(
            Implication(
                im["via"],
                im["property"],
                im.get("at_base"),
                im.get("qualifier"),
                _frozen_or_none(im.get("localization")),
            )
            for im in e.get("implications") or []
        ),
    )


def _table(R: Records, tb: Mapping[str, Any]) -> Table:
    return Table(
        **_item_fields(tb),
        cells=tuple(
            TableCell(
                _frozen(c.get("target")),
                _frozen(c["source"]),
                _value(R, c["value"]),
                c.get("note"),
                _cites(c.get("citations")),
            )
            for c in tb.get("cells") or []
        ),
    )


def _family(R: Records, f: Mapping[str, Any]) -> Family:
    return Family(
        **_item_fields(f),
        params=tuple(f["params"]),
        where=str(f["where"]),
        target=_frozen(f.get("target")),
        source=_frozen(f["source"]),
        value=_value(R, f["value"]),
    )


def _rule(r: Mapping[str, Any]) -> Rule:
    return Rule(
        **_item_fields(r),
        kind=r["kind"],
        where=str(r.get("where", "")),
        between=tuple(_frozen(x) for x in r.get("between") or []),
        exponent=_frozen_or_none(r.get("exponent")),
        summands=tuple(
            (
                x.get("atlas") or r["atlas"],
                _frozen(x.get("target")),
                _frozen(x.get("source")),
            )
            for x in r.get("summands") or []
        ),
        from_base=r.get("from_base"),
        integral=r.get("integral"),
    )


def _map_rule(m: Mapping[str, Any]) -> MapRule:
    return MapRule(
        m["id"],
        m["map"],
        str(m["where"]),
        m["property"],
        _base_use(m["base"]),
        m["status"],
        _verification(m["verification"]),
        _cites(m.get("citations")),
        str(m.get("title") or ""),
        (m.get("image_in") or {}).get("multiple"),
        _frozen_or_none(m.get("localization")),
        m.get("level"),
        m.get("qualifier"),
    )


def _sequence(q: Mapping[str, Any]) -> ExactSequence:
    return ExactSequence(
        q["id"],
        tuple(q["params"]),
        str(q["where"]),
        tuple(
            SequenceTerm(
                str(t["atlas"]),
                _frozen(t.get("target")),
                _frozen(t["source"]),
                str(t["map"]),
            )
            for t in q["terms"]
        ),
        _frozen(q.get("shift")),
        _base_use(q["base"]),
        q["status"],
        _verification(q["verification"]),
        _frozen_or_none(q.get("localization")),
    )


def _note(n: Mapping[str, Any]) -> Note:
    return Note(
        n["id"],
        n["kind"],
        n["title"],
        n["text"],
        tuple(_frozen(a) for a in n["about"]),
        _cites(n.get("citations")),
        _verification(n["verification"]),
    )


def _erratum(e: Mapping[str, Any]) -> Erratum:
    resolution = e["resolution"]
    return Erratum(
        e["id"],
        e["kind"],
        e["title"],
        e["statement"],
        tuple(
            Citation(s["ref"], s["locator"], s.get("says"))
            for s in e["sources"]
        ),
        tuple(_frozen(a) for a in e.get("about") or []),
        resolution["state"],
        resolution["text"],
        resolution.get("basis"),
        tuple(
            Citation(b["ref"], b["locator"]) for b in resolution.get("by") or []
        ),
        e["atlas_choice"],
        _verification(e["verification"]),
    )


def _atlas(a: Mapping[str, Any]) -> AtlasDef:
    return AtlasDef(
        a["id"], a["kind"], a["path"], tuple(a["bases"]), _frozen(a["display"])
    )


def _base(b: Mapping[str, Any]) -> Base:
    return Base(
        b["id"],
        b["label"],
        b["symbol"],
        tuple(b["properties"]),
        tuple(b.get("specializes") or ()),
        _frozen_or_none(b.get("localization")),
        b.get("characteristic"),
    )


def _requirement(r: Mapping[str, Any]) -> Requirement:
    return Requirement(
        r["id"],
        tuple(r.get("satisfied_by") or ()),
        tuple(r.get("excluded_on") or ()),
    )


def _sheaf(s: Mapping[str, Any]) -> Sheaf:
    return Sheaf(
        s["id"],
        str(s["latex"]),
        str(s["plain"]),
        bool(s.get("indexed")),
        bool(s.get("constant")),
        tuple((str(r["when"]), str(r["to"])) for r in s.get("normalize") or []),
        tuple(
            Evaluation(
                e["base"],
                e.get("when"),
                bool(e.get("mod")),
                str(e["latex"]),
                str(e["plain"]),
                e.get("note"),
                _cites(e.get("citations")),
                _verification(e["verification"]),
            )
            for e in s.get("evaluations") or []
        ),
    )


def _cell_ref(c: Mapping[str, Any]) -> CellRef:
    return CellRef(
        str(c.get("atlas")), _frozen(c.get("target")), _frozen(c.get("source"))
    )


def _map(m: Mapping[str, Any]) -> MapDef:
    return MapDef(
        m["id"],
        m["kind"],
        m["from"],
        m["to"],
        m.get("requires_property"),
        m.get("to_base"),
        None if m.get("bases") is None else tuple(m["bases"]),
    )


class Records:
    """The records of an atlas's plain data, each list read when it is first asked for. The invariants are checked only
    with `check`; without it a list with a broken record still reads, and of two records with one id the first counts."""

    def __init__(self, plain: Mapping[str, Any], check: bool = False):
        self._plain = plain
        self._names = plain.get("vocabularies") or {}
        self._check = check
        self._terms: dict[str, T.Term | None] = {}

    def read[X](self, make: Callable[[], X]) -> X:
        """`make()`, with the invariants checked or not, as these records are."""
        token = _checking.set(self._check)
        try:
            return make()
        finally:
            _checking.reset(token)

    def _all(
        self,
        xs: Iterable[Mapping[str, Any]] | None,
        make: Callable[[Mapping[str, Any]], Any],
    ) -> Mapping[str, Any]:
        return self.read(lambda: _ids(make(x) for x in xs or []))

    def term(self, plain: str) -> T.Term | None:
        """A value in plain notation as a term, templates unevaluated; None for free text (W067)."""
        if plain not in self._terms:
            try:
                self._terms[plain] = T.parse(plain, self.voc)
            except T.TermError:
                self._terms[plain] = None
        return self._terms[plain]

    # one value, item or rule of plain data, read like the others
    def value(self, v: Mapping[str, Any]) -> Value:
        return self.read(lambda: _value(self, v))

    def entry(self, e: Mapping[str, Any]) -> Entry:
        return self.read(lambda: _entry(self, e))

    def table(self, tb: Mapping[str, Any]) -> Table:
        return self.read(lambda: _table(self, tb))

    def family(self, f: Mapping[str, Any]) -> Family:
        return self.read(lambda: _family(self, f))

    def rule(self, r: Mapping[str, Any]) -> Rule:
        return self.read(lambda: _rule(r))

    def map(self, m: Mapping[str, Any]) -> MapDef:
        return self.read(lambda: _map(m))

    @cached_property
    def voc(self) -> T.Vocabulary:
        def by_id(xs: Any) -> dict[str, dict[str, Any]]:
            out: dict[str, dict[str, Any]] = {}
            for x in xs or []:
                out.setdefault(x["id"], x)
            return out

        return vocabulary(
            by_id(self._names.get("sheaves")), by_id(self._names.get("symbols"))
        )

    @cached_property
    def atlases(self) -> Mapping[str, AtlasDef]:
        return self._all(self._plain.get("atlases"), _atlas)

    @cached_property
    def bases(self) -> Mapping[str, Base]:
        return self._all(self._names.get("bases"), _base)

    @cached_property
    def requirements(self) -> Mapping[str, Requirement]:
        return self._all(self._names.get("requirements"), _requirement)

    @cached_property
    def maps(self) -> Mapping[str, MapDef]:
        return self._all(self._names.get("maps"), _map)

    @cached_property
    def sheaves(self) -> Mapping[str, Sheaf]:
        return self._all(self._names.get("sheaves"), _sheaf)

    @cached_property
    def cell_symbols(self) -> Mapping[str, CellRef]:
        out: dict[str, CellRef] = {}
        for s in self._names.get("symbols") or []:
            if s.get("cell"):
                out.setdefault(s["id"], _cell_ref(s["cell"]))
        return MappingProxyType(out)

    @cached_property
    def entries(self) -> Mapping[str, Entry]:
        return self._all(self._plain.get("entries"), lambda e: _entry(self, e))

    @cached_property
    def tables(self) -> Mapping[str, Table]:
        return self._all(self._plain.get("tables"), lambda t: _table(self, t))

    @cached_property
    def families(self) -> Mapping[str, Family]:
        return self._all(
            self._plain.get("families"), lambda f: _family(self, f)
        )

    @cached_property
    def rules(self) -> Mapping[str, Rule]:
        return self._all(self._plain.get("rules"), _rule)

    @cached_property
    def map_rules(self) -> Mapping[str, MapRule]:
        return self._all(self._plain.get("map_rules"), _map_rule)

    @cached_property
    def sequences(self) -> Mapping[str, ExactSequence]:
        return self._all(self._plain.get("sequences"), _sequence)

    @cached_property
    def notes(self) -> Mapping[str, Note]:
        return self._all(self._plain.get("notes"), _note)

    @cached_property
    def errata(self) -> Mapping[str, Erratum]:
        return self._all(self._plain.get("errata"), _erratum)


@deal.ensure(lambda plain, result: len(result.entries) == len(plain["entries"]))
def build(plain: Mapping[str, Any]) -> Domain:
    """The domain of a validated atlas (validate first: this checks, it does not report)."""
    R = Records(plain, check=True)
    return Domain(
        entries=R.entries,
        tables=R.tables,
        families=R.families,
        rules=R.rules,
        map_rules=R.map_rules,
        notes=R.notes,
        errata=R.errata,
        sequences=R.sequences,
        atlases=R.atlases,
        bases=R.bases,
        requirements=R.requirements,
        maps=R.maps,
        sheaves=R.sheaves,
        cell_symbols=R.cell_symbols,
        references=frozenset(r["id"] for r in plain.get("references") or []),
        techniques=frozenset(
            t["id"] for t in plain["vocabularies"].get("techniques") or []
        ),
        voc=R.voc,
    )
