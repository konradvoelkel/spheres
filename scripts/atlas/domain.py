"""The typed domain (SPEC §15.3): the atlas after a clean validation, as frozen dataclasses.

`build(plain)` is called once the validator has found no error. Constructing the objects checks
the invariants that the validator has already established (ids unique, references resolved,
indices named as the kind requires, values well-formed terms); a failure there is a bug in the
validator, raised as `deal.InvContractError`, never a finding.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any

import deal

from . import terms as T
from .kinds import KINDS
from .model import LOCALIZABLE_PROPS, Atlas, levels_of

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


def _inv(ok: bool, what: str) -> None:
    if not ok:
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
        return False  # completed at η as well: a completion only (SPEC §13.29)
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
    # SPEC §13.10: transcribed_from | original | exposition | confirmation; None: not said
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
class BaseUse:
    id: str
    requires: tuple[str, ...] = ()


@dataclass(frozen=True)
class Value:
    """A value: its display forms and its term (None for free text, W067)."""

    latex: str
    plain: str
    term: T.Term | None
    sheaf: str | None = None
    index: int | str | None = None
    # an open value's bounds (SPEC §2.3.1): (kind, LaTeX) with kind `contains` or `surjects_onto`, and
    # ("nonzero", "") for `nonzero: true`
    bounds: tuple[tuple[str, str], ...] = ()
    # the order of the p-primary torsion (SPEC §2.3.2) as (p, log_min, log_max); None: no upper bound
    order: tuple[int, int, int | None] | None = None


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
    techniques: tuple[str, ...]
    statement: str
    level: str | None
    # None (integral) or {kind: completion, at: p} / {kind: inversion, at: char} /
    # {kind: inversion, at: [2, 3]} / {kind: rationalization} (SPEC §13.11, §13.20, §13.41)
    localization: Mapping[str, Any] | None

    def __post_init__(self) -> None:
        _inv(self.status in STATUSES, f"{self.id}: status {self.status!r}")
        _inv(_loc_ok(self.localization), f"{self.id}: localization")


@dataclass(frozen=True)
class Entry(Item):
    target: Idx
    source: Idx
    value: Value
    supersedes: str | None
    lean: Mapping[str, Any]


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
    # (SPEC §2.4.1)
    exponent: Mapping[str, Any] | None = None
    # kind direct_sum: the summed cells, (atlas, target, source) with templated indices (SPEC §2.4.2)
    summands: tuple[tuple[str, Template, Template], ...] = ()
    # kind base_change: the base whose values the rule carries to `base` (SPEC §13.29)
    from_base: str | None = None
    # kind base_change: the values are carried as integral ones, not completed (SPEC §13.29)
    integral: bool = False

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
    # property image_in: the image lies in multiple · target (an int or an expression, SPEC §13.12)
    multiple: int | str | None = None
    # the property holds after this completion or rationalization (SPEC §13.19)
    localization: Mapping[str, Any] | None = None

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
    """A mistake in the literature (SPEC §13.14). `sources` and `by` are citations whose `note` holds what the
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

    def __post_init__(self) -> None:
        _inv(_loc_ok(self.localization), f"base {self.id}: localization")


@dataclass(frozen=True)
class MapDef:
    id: str
    kind: str
    from_: str
    to: str
    requires_property: str | None
    to_base: str | None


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
            _inv(t in self.techniques, f"{it.id}: unknown technique {t}")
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


def _value(A: Atlas, v: Mapping[str, Any]) -> Value:
    term = A.value_term(dict(v))
    if "sheaf" in v:
        idx = v.get("index")
        if isinstance(idx, str):  # a family's template: keep the patterns
            sh = A.sheaves[v["sheaf"]]
            latex, plain = str(sh["latex"]), str(sh["plain"])
        else:
            rv = A.render_value(dict(v))
            latex, plain = str(rv["latex"]), str(rv["plain"])
        return Value(latex, plain, term, v["sheaf"], idx)
    b = v.get("bounds") or {}
    bounds = tuple(
        (k, str(x))
        for k in ("contains", "surjects_onto")
        for x in b.get(k) or []
    ) + ((("nonzero", ""),) if b.get("nonzero") else ())
    o = b.get("order")
    order = (
        (int(o["p"]), int(o.get("log_min", 0)), o.get("log_max")) if o else None
    )
    return Value(
        str(v["latex"]), str(v["plain"]), term, bounds=bounds, order=order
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
        "techniques": tuple(t["id"] for t in it.get("techniques") or []),
        "statement": it["statement"],
        "level": it.get("level"),
        "localization": _frozen_or_none(it.get("localization")),
    }


def _ids(xs: Iterable[Any]) -> Mapping[str, Any]:
    out: dict[str, Any] = {}
    for x in xs:
        _inv(x.id not in out, f"duplicate id {x.id}")
        out[x.id] = x
    return MappingProxyType(out)


def _entry(A: Atlas, e: Mapping[str, Any]) -> Entry:
    return Entry(
        **_item_fields(e),
        target=_frozen(e.get("target")),
        source=_frozen(e["source"]),
        value=_value(A, e["value"]),
        supersedes=e.get("supersedes"),
        lean=_frozen(e.get("lean")),
    )


def _table(A: Atlas, tb: Mapping[str, Any]) -> Table:
    return Table(
        **_item_fields(tb),
        cells=tuple(
            TableCell(
                _frozen(c.get("target")),
                _frozen(c["source"]),
                _value(A, c["value"]),
                c.get("note"),
                _cites(c.get("citations")),
            )
            for c in tb.get("cells") or []
        ),
    )


def _family(A: Atlas, f: Mapping[str, Any]) -> Family:
    return Family(
        **_item_fields(f),
        params=tuple(f["params"]),
        where=str(f["where"]),
        target=_frozen(f.get("target")),
        source=_frozen(f["source"]),
        value=_value(A, f["value"]),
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
        integral=bool(r.get("integral")),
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
    )


def _map(m: Mapping[str, Any]) -> MapDef:
    return MapDef(
        m["id"],
        m["kind"],
        m["from"],
        m["to"],
        m.get("requires_property"),
        m.get("to_base"),
    )


@deal.ensure(lambda plain, result: len(result.entries) == len(plain["entries"]))
def build(plain: Mapping[str, Any]) -> Domain:
    """The domain of a validated atlas (validate first: this checks, it does not report)."""
    A = Atlas(dict(plain))
    vocabularies = plain["vocabularies"]

    def listed(key: str) -> list[dict[str, Any]]:
        return plain.get(key) or []

    return Domain(
        entries=_ids(_entry(A, e) for e in listed("entries")),
        tables=_ids(_table(A, t) for t in listed("tables")),
        families=_ids(_family(A, f) for f in listed("families")),
        rules=_ids(map(_rule, listed("rules"))),
        map_rules=_ids(map(_map_rule, listed("map_rules"))),
        notes=_ids(map(_note, listed("notes"))),
        errata=_ids(map(_erratum, listed("errata"))),
        atlases=_ids(map(_atlas, plain["atlases"])),
        bases=_ids(map(_base, vocabularies["bases"])),
        maps=_ids(map(_map, vocabularies.get("maps") or [])),
        references=frozenset(r["id"] for r in listed("references")),
        techniques=frozenset(
            t["id"] for t in vocabularies.get("techniques") or []
        ),
        voc=A.voc,
    )
