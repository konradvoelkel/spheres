"""The atlas as plain data, with its engine (SPEC §1.2).

`Atlas(plain)` keeps the vocabularies and items by id, as the validator, the site build and the tests read them, and is
the `engine.Engine` of the same data: the engine works on the typed records of `domain.py`, and the methods here that take
an item take it as plain data too.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from typing import Any

from . import terms as T
from .candidates import Candidate, Table
from .domain import (
    BaseUse,
    Entry,
    ExactSequence,
    Family,
    Item,
    MapDef,
    MapRule,
    Records,
    Rule,
    Value,
    sheaf_term,
)
from .domain import Table as TableItem
from .engine import Engine, _gives_more
from .kinds import Idx

__all__ = ["Atlas", "_gives_more", "by_id"]

Plain = Mapping[str, Any]


def by_id(items: Iterable[dict[str, Any]] | None) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for it in items or []:
        if isinstance(it, dict) and "id" in it:
            out.setdefault(it["id"], it)
    return out


class Atlas(Engine):
    def __init__(self, plain: dict[str, Any]):
        self.records = Records(plain)
        super().__init__(self.records)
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
        self.references = by_id(plain.get("references"))
        self.entries = by_id(plain.get("entries"))
        self.tables = by_id(plain.get("tables"))
        self.families = by_id(plain.get("families"))
        self.rules = by_id(plain.get("rules"))
        self.map_rules = by_id(plain.get("map_rules"))
        self.sequences = by_id(plain.get("sequences"))

    def active_entries(self) -> list[dict[str, Any]]:
        superseded = {
            e.get("supersedes")
            for e in self.entries.values()
            if e.get("supersedes")
        }
        return [e for e in self.entries.values() if e["id"] not in superseded]

    def value_term(self, value: Plain) -> T.Term | None:
        """The value's term as written (templates unevaluated); None for free text (W067)."""
        if "sheaf" not in value:
            return self.records.term(str(value.get("plain", "")))
        sh = self.dom.sheaves.get(value["sheaf"])
        if sh is None:
            return T.Sym(value["sheaf"])
        return sheaf_term(sh, value.get("index"))

    # ---- the engine's methods that take an item, for plain data too -------------------------
    def _rule(self, r: Rule | Plain) -> Rule:
        if isinstance(r, Rule):
            return r
        if self.rules.get(r["id"]) is r:
            return self.dom.rules[r["id"]]
        return self.records.rule(r)

    def applicable_bases(
        self, use: BaseUse | Plain, atlas_id: str | None = None
    ) -> dict[str, int]:
        if not isinstance(use, BaseUse):
            use = BaseUse(str(use.get("id")), tuple(use.get("requires") or ()))
        return super().applicable_bases(use, atlas_id)

    def localization(
        self, item: Item | MapRule | ExactSequence | Plain
    ) -> dict[str, Any] | None:
        if not isinstance(item, Mapping):
            return super().localization(item)
        loc = item.get("localization")
        if not loc:
            b = self.bases.get(str((item.get("base") or {}).get("id"))) or {}
            loc = b.get("localization")
        return dict(loc) if loc else None

    def render_value(
        self, value: Value | Plain, env: dict[str, int] | None = None
    ) -> dict[str, Any]:
        if not isinstance(value, Value):
            value = self.records.value(value)
        return super().render_value(value, env)

    def entry_candidate(self, e: Entry | Plain) -> Candidate:
        if not isinstance(e, Entry):
            e = self.records.entry(e)
        return super().entry_candidate(e)

    def table_candidates(self, tb: TableItem | Plain) -> list[Candidate]:
        if not isinstance(tb, TableItem):
            known = self.tables.get(tb["id"]) is tb
            tb = self.dom.tables[tb["id"]] if known else self.records.table(tb)
        return super().table_candidates(tb)

    def family_candidates(self, f: Family | Plain) -> list[Candidate]:
        if not isinstance(f, Family):
            known = self.families.get(f["id"]) is f
            f = self.dom.families[f["id"]] if known else self.records.family(f)
        return super().family_candidates(f)

    def region(self, r: Rule | Plain) -> list[tuple[Idx, Idx]]:
        return super().region(self._rule(r))

    def exponent_of(
        self, r: Rule | Plain, t: Idx, s: Idx
    ) -> tuple[list[int] | str, int | None]:
        return super().exponent_of(self._rule(r), t, s)

    def vanishing_candidates(self, r: Rule | Plain) -> list[Candidate]:
        return super().vanishing_candidates(self._rule(r))

    def map_bases(self, m: MapDef | Plain) -> list[str]:
        if not isinstance(m, MapDef):
            m = self.records.map(m)
        return super().map_bases(m)

    def base_rule_ok(self, r: Rule | Plain) -> bool:
        return super().base_rule_ok(self._rule(r))

    def integral_rule_faults(self, r: Rule | Plain) -> list[tuple[str, str]]:
        return super().integral_rule_faults(self._rule(r))

    def base_rule_targets(self, r: Rule | Plain) -> list[str]:
        return super().base_rule_targets(self._rule(r))

    def base_rule_source(
        self, table: Table, r: Rule | Plain, key: tuple[Any, ...]
    ) -> dict[str, Any] | None:
        return super().base_rule_source(table, self._rule(r), key)

    def summand_cells(
        self, r: Rule | Plain, t: Idx, s: Idx
    ) -> list[tuple[str, Idx, Idx]]:
        return super().summand_cells(self._rule(r), t, s)

    def direct_sum(
        self,
        r: Rule | Plain,
        cells: list[tuple[str, Idx, Idx]],
        base: str,
        table: Table,
    ) -> dict[str, Any] | None:
        return super().direct_sum(self._rule(r), cells, base, table)
