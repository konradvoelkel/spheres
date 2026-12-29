"""Checks across cells: what maps, direct sums and base rules say against the values of the cells they join
(SPEC §2.4.2, §13.12, §13.19 and §13.29)."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import Any

from . import terms as T
from .candidates import Table, covers, localization_label, same_localization
from .coefficients import characteristic
from .compare import cell_resolver, compare_loc_terms, compare_values
from .engine import proved_props
from .expr import ExprError
from .findings import Finding, Findings, Path, items
from .kinds import KINDS, cell_key
from .model import Atlas
from .sequences import Group, impossible

# The resolved cells, `Atlas.resolve`.
# The finding for two values that should agree, by how they compare.
DISAGREE = {"different": "W065", "incomparable": "W066"}


def check_implications(A: Atlas, d: dict[str, Any]) -> Findings:
    """E083, E080: an implication follows a map that starts at its entry's atlas and applies at its base."""
    for i, e in items(d, "entries"):
        for j, im in enumerate(e.get("implications") or []):
            P = ("entries", i, "implications", j)
            m = A.maps.get(im.get("via"))
            if not m:
                continue
            if m["from"] != e["atlas"]:
                yield Finding(
                    "E083",
                    f"map {m['id']!r} starts at {m['from']!r}, entry is in {e['atlas']!r}",
                    (*P, "via"),
                )
                continue
            at = im.get("at_base") or e["base"]["id"]
            need = m.get("requires_property")
            has = (A.bases.get(at) or {}).get("properties", [])
            if need and need not in has:
                yield Finding(
                    "E080",
                    f"{m['id']} needs a base with {need!r}; {at!r} has none (set at_base)",
                    P,
                )


def _target_base(edge: dict[str, Any], base: str) -> str:
    to_base: str = edge["to_base"]
    return base if to_base == "same" else to_base


def _ends(A: Atlas, edge: dict[str, Any]) -> tuple[str, str]:
    """The groups an edge joins, as TeX."""
    source, target = edge["source_cell"], edge["target_cell"]
    return (
        KINDS[A.kind(edge["from"])].group_tex(*source),
        KINDS[A.kind(edge["to"])].group_tex(*target),
    )


def _end_values(
    A: Atlas, table: Table, edge: dict[str, Any], base: str
) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
    """The values (`group_value`) an edge joins over a base of its source."""
    source, target = edge["source_cell"], edge["target_cell"]
    return (
        A.group_value(table, edge["from"], cell_key(*source), base),
        A.group_value(
            table, edge["to"], cell_key(*target), _target_base(edge, base)
        ),
    )


# ---- map rules that say `nonzero`, `image_in`, `injective` or `surjective`

CONSTRAINTS = frozenset(
    {"nonzero", "image_in", "injective", "surjective", "split_surjective"}
)


def check_map_constraints(A: Atlas, d: dict[str, Any]) -> Findings:
    """Map rules that say `nonzero`, `image_in` (SPEC §13.12), `injective` or `surjective`, against the cells they join.

    E050 a multiple that is not positive on a cell of the region; E085 a nonzero map with a zero
    source or target, or with an entry saying the map is zero there, and an image in n·B (n > 1)
    of a map that is also an isomorphism or surjective onto a nonzero B, and a one-to-one or
    surjective map between two known groups that have none; W086 an image_in whose
    target is known and is not ℤ. One finding per map rule (the first cell). Localized values are
    not used: a group that vanishes after completion need not vanish."""
    index = {r.get("id"): i for i, r in items(d, "map_rules")}
    rules = {
        rid
        for rid, r in A.map_rules.items()
        if r.get("property") in CONSTRAINTS
    }
    if not rules:
        return
    try:
        table = A.base_table()
        edges = A.edges()
    except (ExprError, KeyError, ValueError) as ex:
        yield Finding("E050", f"map rule evaluation failed: {ex}")
        return
    reported = set()
    for edge in edges:
        for rid, f in _edge_constraints(A, table, edge, rules):
            if rid not in reported:
                reported.add(rid)
                yield Finding(
                    f.code, f.message, ("map_rules", index[rid], *f.path)
                )


def _edge_constraints(
    A: Atlas, table: Table, edge: dict[str, Any], rules: set[str]
) -> Iterator[tuple[str, Finding]]:
    """(map rule id, finding with its path inside the rule) for one edge."""
    # what holds only after completion, or with a qualifier, says nothing about the integral groups
    props = [
        p
        for p in edge["props"]
        if not p.get("qualifier") and not p.get("localization")
    ]
    mine = [p for p in props if p["by"] in rules]
    if not mine:
        return
    where = " → ".join(_ends(A, edge))
    for p in mine:
        if p["property"] == "image_in" and p["multiple"] < 1:
            yield (
                p["by"],
                Finding(
                    "E050",
                    f"multiple {p['multiple']} < 1 at {where}",
                    ("image_in", "multiple"),
                ),
            )
    for base in edge["bases"]:
        a, b = (_concrete_nf(A, gv) for gv in _end_values(A, table, edge, base))
        holds = [p for p in props if p["base"] in A.ancestors(base)]
        for p in holds:
            if p["by"] not in rules:
                continue
            if p["property"] == "nonzero":
                found = _nonzero_map(a, b, holds)
            elif p["property"] != "image_in":
                found = _no_such_map(p["property"] == "injective", a, b)
            else:
                found = _image_in(p["multiple"], b, holds)
            for code, message in found:
                yield p["by"], Finding(code, f"{message} at {where}")


def _concrete_nf(A: Atlas, gv: dict[str, Any] | None) -> T.NF | None:
    """The normal form of an integral, concrete group value; None otherwise."""
    if not gv or gv["cand"].localization:
        return None
    t = A.plain_term(str(gv["plain"]))
    if t is None:
        return None
    try:
        nf = T.normalize(t, A.voc)
    except (T.TermError, ExprError):
        return None
    return nf if nf.concrete else None


def _nonzero_map(
    a: T.NF | None, b: T.NF | None, holds: list[dict[str, Any]]
) -> Iterator[tuple[str, str]]:
    """What speaks against a nonzero map a → b, as (code, message)."""
    if (a and a.zero) or (b and b.zero):
        yield "E085", "the map is nonzero, but a group is 0"
    for o in holds:
        if o["property"] == "zero":
            yield (
                "E085",
                f"the map is nonzero, but {o['by']!r} says it is zero",
            )


def _no_such_map(
    injective: bool, a: T.NF | None, b: T.NF | None
) -> Iterator[tuple[str, str]]:
    """What speaks against a one-to-one map a → b, or against a surjective one, as (code, message): 0 → a → b or
    a → b → 0 is no exact sequence of these groups (`sequences.impossible`)."""
    if a is None or b is None or any(g.padic or g.qrank for g in (a, b)):
        return
    if injective and not (a.rank or a.lrank):
        # a finite group goes into the torsion of b
        b = replace(b, rank=0, lrank=0)
    ga, gb, zero = (
        Group(g, T.nf_plain(g), None, "proved", "unverified")
        for g in (a, b, T.NF())
    )
    why = impossible(zero, ga, gb) if injective else impossible(ga, gb, zero)
    if why:
        yield (
            "E085",
            f"no {'one-to-one' if injective else 'surjective'} map: {why},",
        )


def _image_in(
    n: int, b: T.NF | None, holds: list[dict[str, Any]]
) -> Iterator[tuple[str, str]]:
    """What speaks against a map with image in n·b, as (code, message)."""
    if b is None:
        return
    if b != T.NF(rank=1):
        yield "W086", f"image in {n}·B for B = {T.nf_plain(b)}, not ℤ,"
    if n > 1 and not b.zero:
        for o in holds:
            if o["property"] in ("iso", "surjective", "split_surjective"):
                yield (
                    "E085",
                    (
                        f"the image lies in {n}·B, but {o['by']!r} says the map is onto "
                        f"B = {T.nf_plain(b)}"
                    ),
                )


# ---- values that should agree


def check_maps_agree(A: Atlas) -> Findings:
    """W065: two cells joined by a proved, unqualified isomorphism carry different values, or
    an ℓ-completion's target cell does not hold the completion of its source cell's value. An
    isomorphism after localization compares both values brought to that localization (SPEC
    §13.19); an integral one is preferred where both hold."""
    try:
        table = A.base_table()
    except (ExprError, KeyError):
        return
    try:
        edges = A.edges()
    except (ExprError, KeyError, ValueError) as ex:
        yield Finding("E050", f"map rule evaluation failed: {ex}")
        return
    for edge in edges:
        for prop in ("iso", "completion"):
            yield from _edge_agrees(A, table, edge, prop)


def _edge_agrees(
    A: Atlas, table: Table, edge: dict[str, Any], prop: str
) -> Findings:
    props = proved_props(edge, prop)
    if not props:
        return
    for base in edge["bases"]:
        here = next((p for p in props if p["base"] in A.ancestors(base)), None)
        if here is None:
            continue
        a, b = _end_values(A, table, edge, base)
        if not (a and b):
            continue
        loc = a["cand"].localization
        term = A.plain_term(a["plain"])
        if prop == "completion":
            if loc:
                continue  # no ℓ-completion of a localized value
            if term is not None:
                term = T.complete(term)
        at = here.get("localization")
        how = compare_loc_terms(
            A,
            term,
            a["plain"],
            loc,
            A.plain_term(b["plain"]),
            b["plain"],
            b["cand"].localization,
            cell_resolver(A, table, base),
            cell_resolver(A, table, _target_base(edge, base)),
            at=at,
        )
        if how in DISAGREE:
            source, target = _ends(A, edge)
            label = "ℓ-completion" if prop == "completion" else prop
            after = f" after {localization_label(at)}" if at else ""
            yield Finding(
                DISAGREE[how],
                f"{edge['map']}: {source} = {a['plain']} but {target} = {b['plain']} "
                f"({label}{after} by {here['by']})",
            )


def check_direct_sums(A: Atlas) -> Findings:
    """W065 (SPEC §2.4.2): a cell in the region of a direct-sum rule holds a value other than the
    sum of its summands' values; W066 where the two cannot be compared. Both come from the base
    candidates (entries, tables, families, isomorphism and vanishing rules), never from transport."""
    rules = [
        (i, r)
        for i, r in enumerate(A.rules.values())
        if r.get("kind") == "direct_sum"
    ]
    if not rules:
        return
    try:
        table = A.base_table()
    except (ExprError, KeyError):
        return
    for i, r in rules:
        yield from _sum_agrees(A, table, r, ("rules", i))


def _sum_agrees(A: Atlas, table: Table, r: dict[str, Any], P: Path) -> Findings:
    k = KINDS[A.kind(r["atlas"])]
    bases = sorted(A.applicable_bases(r["base"], r["atlas"]))
    try:
        region = [(t, s, A.summand_cells(r, t, s)) for t, s in A.region(r)]
    except (ExprError, KeyError):
        return  # check_expressions reports it
    for t, s, cells in region:
        for b in bases:
            have = A.group_value(table, r["atlas"], cell_key(t, s), b)
            total = A.direct_sum(r, cells, b, table) if have else None
            if not have or total is None:
                continue
            plain = str(have["plain"])
            resolve = cell_resolver(A, table, b)
            how = compare_loc_terms(
                A,
                A.plain_term(plain),
                plain,
                have["cand"].localization,
                total["term"],
                total["plain"],
                total["localization"],
                resolve,
                resolve,
                char=characteristic(A.bases.get(b) or {}),
            )
            if how in DISAGREE:
                yield Finding(
                    DISAGREE[how],
                    f"{k.group_tex(t, s)} = {plain} ({have['cand'].origin_id}), "
                    f"but the direct sum {r['id']!r} gives {total['plain']}",
                    P,
                )


def check_base_rules(A: Atlas) -> Findings:
    """W065 for base rules (SPEC §13.29): where a target base holds its own value at the rule's
    localization (from an entry, table, family or rule, not carried), it agrees with the value the
    rule reads on its source base."""
    rules = [
        (i, r)
        for i, r in enumerate(A.rules.values())
        if r.get("kind") == "base_change" and A.base_rule_ok(r)
    ]
    if not rules:
        return
    try:
        table = A.base_table()
    except (ExprError, KeyError):
        return
    for i, r in rules:
        yield from _carried_agrees(A, table, r, ("rules", i))


def _carried_agrees(
    A: Atlas, table: Table, r: dict[str, Any], P: Path
) -> Findings:
    atlas, loc = r["atlas"], r.get("localization") or {}
    k = KINDS[A.kind(atlas)]
    targets = A.base_rule_targets(r)
    requires = list(r["base"].get("requires") or [])
    try:
        region = A.region(r)
    except ExprError:
        return  # check_expressions reports it
    for t, s in region:
        key = cell_key(t, s)
        source = A.base_rule_source(table, r, key)
        slot = table.get((atlas, key, "sections"))
        if source is None or not slot:
            continue
        plain = str(source["plain"])
        for c in slot["cands"]:
            if (
                c is source["cand"]
                or c.status == "open_unknown"
                or not same_localization(c.localization, loc)
            ):
                continue
            over = next((b for b in targets if covers(c, b, requires)), None)
            if over is None:
                continue
            term, there = c.term, c.plain
            if r.get("integral") and c.sheaf:
                # a sheaf value of the target counts by its group there; where the atlas does not know
                # that group (`W(k)`), there is nothing to compare
                sv = A.sections_value(c, over)
                if not sv or sv["origin"] == "formal":
                    continue
                term, there = A.plain_term(str(sv["plain"])), str(sv["plain"])
            how = compare_values(A, A.plain_term(plain), plain, term, there)
            if how in DISAGREE:
                yield Finding(
                    DISAGREE[how],
                    f"{r['id']}: {k.group_tex(t, s)} = {plain} over {r['from_base']} "
                    f"but {there} from {c.origin_id} over {over}",
                    P,
                )


# ---- exact sequences (SPEC §13.33)


def check_sequences(A: Atlas, d: dict[str, Any]) -> Findings:
    """E096: three neighbouring groups that no exact sequence has, or a run between two zeros whose ranks or orders do
    not cancel. One finding per sequence (the first place)."""
    index = {q.get("id"): i for i, q in items(d, "sequences")}
    if not index:
        return
    try:
        table = A.table()
        reported: set[str] = set()
        for seq, message in A.exact_sequences().violations(table):
            if seq.id not in reported:
                reported.add(seq.id)
                yield Finding("E096", message, ("sequences", index[seq.id]))
    except (ExprError, KeyError) as ex:
        yield Finding("E050", f"sequence evaluation failed: {ex}")
