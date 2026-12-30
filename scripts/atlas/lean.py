"""Lean 4 statements for every item and atlas (SPEC §8, §8.4), rendered from the typed domain.

Every entry, table cell, family, rule and map rule whose value is a term (and not open) becomes
one theorem in a marker block. The generator owns each block's docstring and statement; everything
after the `-- ATLAS-PROOF` line belongs to humans and is never rewritten.

How cells and values read is in `lean_terms`, the maps are in `lean_maps`. Families and rules are
quantified over integers, and the `where` condition becomes a hypothesis over `ℤ`. A localized rule and a
map rule that holds only after a completion or rationalization (SPEC §4.10) have no statement.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Any

import deal

from . import terms as T
from .domain import (
    Domain,
    Entry,
    Family,
    Item,
    MapRule,
    Rule,
    Table,
    TableCell,
    Template,
    Value,
)
from .kinds import KINDS
from .lean_maps import (
    DIVISIBLE_KERNEL,
    completed_map,
    completed_realization,
    completed_realization_statement,
    eta_completion_statement,
    eta_on_completion,
    map_rule_atlas,
    map_statement,
)
from .lean_terms import (
    ADICALLY_COMPLETED,
    BASE_ELL,
    BASE_FIELD,
    FOLDER,
    REQUIRE,
    SPHERE_KINDS,
    TENSOR_KINDS,
    TWO_NOT_INVERTIBLE,
    Ctx,
    Indices,
    Ix,
    Unexpressible,
    Z,
    bound_plain,
    cell,
    degree_floor,
    indices,
    iso,
    lean_expr,
    localization,
    localize,
    mot_sub,
    nexpr,
    paren_arg,
    quantify,
)
from .model import Atlas
from .values import levels_of

BEGIN = "-- ATLAS-STUB-BEGIN: "
PROOF = "-- ATLAS-PROOF (human-owned below this line)"
END = "-- ATLAS-STUB-END: "
SITE = "https://spheres.konradvoelkel.com"


@dataclass(frozen=True)
class Block:
    key: str  # marker id: the declaration's name inside its namespace
    file: str  # repository-relative path
    namespace: str
    title: str  # what the file is about (its header)
    doc: str
    binders: str
    statement: str
    entry: str | None = None  # the entry id, for entries
    # the item the statement belongs to: its id, kind (entry, table, family, rule, map_rule) and
    # atlas (a map rule's source atlas); a table cell also names its cell
    item: str = ""
    item_kind: str = ""
    atlas: str = ""
    cell: Mapping[str, Mapping[str, int]] | None = field(
        default=None, compare=False, hash=False
    )


@dataclass(frozen=True)
class Skip:
    """An item, or a table cell, without a statement, and why."""

    key: str  # the item id, or `table.cell` for a table cell
    item: str
    item_kind: str
    atlas: str
    reason: str
    category: str


# The category of an open value that has no bound either: nothing is known that a statement could say. Such an
# item is counted as open, not as an item whose statement is missing (Konrad, 2026-12-18).
OPEN = "open"


def missing(skipped: Sequence[Skip]) -> list[Skip]:
    """The items without a statement that could have one: all but the open values."""
    return [s for s in skipped if s.category != OPEN]


def open_values(skipped: Sequence[Skip]) -> list[Skip]:
    """The items whose value is open and has no bound: there is nothing to state."""
    return [s for s in skipped if s.category == OPEN]


# ---- the parts of a block --------------------------------------------------------------------

Symbols = Mapping[str, Mapping[str, Any]]  # vocabularies.symbols by id


def _ctx(dom: Domain, base: str, symbols: Symbols) -> tuple[Ctx, str]:
    b = dom.bases.get(base)
    if base not in BASE_FIELD and not (
        b is not None and T.inverted_primes(b.localization) is not None
    ):
        raise Unexpressible(
            f"the placeholders know no ring for the base {base}", "base"
        )
    # a base with fixed primes inverted has no field, like the topological ones (SPEC §2.6)
    fld, binder = BASE_FIELD.get(base, (None, ""))
    kinds = {a.id: a.kind for a in dom.atlases.values()}
    half = base not in TWO_NOT_INVERTIBLE
    return (
        Ctx(
            fld,
            dom.voc,
            symbols,
            kinds,
            base,
            ell=BASE_ELL.get(base),
            half=half,
        ),
        binder,
    )


_LOWER = (
    (re.compile(r"^(-?\d+) ≤ ([\w.']+)$"), 1, 2, 0),
    (re.compile(r"^([\w.']+) ≥ (-?\d+)$"), 2, 1, 0),
    (re.compile(r"^(-?\d+) < ([\w.']+)$"), 1, 2, 1),
    (re.compile(r"^([\w.']+) > (-?\d+)$"), 2, 1, 1),
)


def _lower_bound(h: str) -> tuple[str, int] | None:
    """(x, c) for a hypothesis saying c ≤ x of a variable x and an integer c (all are ℤ)."""
    for rx, c, x, plus in _LOWER:
        m = rx.match(h)
        if m:
            return m.group(x), int(m.group(c)) + plus
    return None


def _dedupe_hyps(hyps: list[str]) -> list[str]:
    """Hypotheses without repeats: `n ≥ 1` and `1 ≤ n` are one, and of two lower bounds of a
    variable only the stronger stays (in the place and spelling of its first occurrence)."""
    best: dict[str, int] = {}
    for h in hyps:
        lb = _lower_bound(h)
        if lb:
            best[lb[0]] = max(best.get(lb[0], lb[1]), lb[1])
    out: list[str] = []
    done: set[str] = set()
    for h in hyps:
        lb = _lower_bound(h)
        if lb is None:
            if h not in out:
                out.append(h)
        elif lb[1] == best[lb[0]] and lb[0] not in done:
            done.add(lb[0])
            out.append(h)
    return out


def _binders(
    base: str, requires: tuple[str, ...], variables: Sequence[str], ctx: Ctx
) -> str:
    """The theorem's arguments: the base, what it requires, the variables over ℤ, the hypotheses, the instances."""
    out = [base] if base else []
    for r in requires:
        if r not in REQUIRE:
            raise Unexpressible(
                f"the requirement {r} of the base has no Lean rendering",
                "requirement",
            )
    out += [REQUIRE[r] for r in requires if REQUIRE[r] not in base]
    if variables:
        out.append(f"({' '.join(variables)} : ℤ)")
    hyps = _dedupe_hyps([*ctx.facts, *ctx.hyps])
    out += [f"(h{i or ''} : {h})" for i, h in enumerate(hyps)]
    return " ".join([*out, *ctx.insts])


_VERSO_KEEP = re.compile(r"(\$[^$`]+\$|`[^`]+`)")
_VERSO_SPECIAL = re.compile(r"[\\*_\[\]{}`]")


def _doc_text(text: str) -> str:
    """Text from the data, made safe inside a Lean doc comment, which is written in Verso: `$x$` becomes Verso's
    math, a code span stays, and in the prose around them the characters that open an inline element are escaped.
    Lean's block comments
    nest, so neither `/-` (opens a nested comment) nor `-/` (closes the doc comment) may stay intact. The text stays on one line:
    a block of Verso, such as the metadata block `%%%`, which is evaluated, opens only at the start of a line."""
    out = ""
    for i, part in enumerate(_VERSO_KEEP.split(" ".join(text.split()))):
        if i % 2 == 0:
            out += _VERSO_SPECIAL.sub(lambda m: "\\" + m.group(0), part)
        else:
            out += f"$`{part[1:-1]}`" if part[0] == "$" else part
    return out.replace("-/", "- /").replace("/-", "/ -")


def _code(text: str) -> str:
    """Plain text of a value as a code span, if it holds characters that Verso reads as markup (`pi^s_0`)."""
    plain = "`" in text or not _VERSO_SPECIAL.search(text)
    return text if plain else f"`{text}`"


def _doc(
    dom: Domain,
    it: Item | MapRule,
    kind: str,
    value: str,
    page: str,
    key: str = "",
) -> str:
    return (
        f"/-- Atlas {kind} `{key or it.id}`: {_doc_text(it.title)}.\n"
        f"Status `{it.status}`; verification `{it.verification.level}`; "
        f"base {_doc_text(_base_label(dom, it))}.\n"
        f"Value: {_doc_text(value)}. See [the atlas]({SITE}/{page}). -/"
    )


def _value_text(value: Value, ctx: Ctx) -> str:
    """The value for the doc comment, with an open value's bounds and the item's localization."""
    out = _code(value.plain)
    if value.bounds:
        bounds = (
            f"{k.replace('_', ' ')} {_code(bound_plain(x, ctx.voc))}".strip()
            for k, x in value.bounds
        )
        out += f" ({'; '.join(bounds)})"
    if value.order:
        p, low, high = value.order
        power = f"of order {p}^{low}"
        if low != high:
            power += " or more" if high is None else f" to {p}^{high}"
        out += f" ({p}-primary torsion {power})"
    if ctx.loc:
        kind, p = ctx.loc
        if kind == "inversion" and p:
            out += f"; primes inverted: cell and value are tensored with `ℤ[1/{p}]`"
        elif kind == "inversion":
            out += "; the characteristic inverted: cell and value are tensored with `ℤ[1/e]`, `e` the exponential characteristic"
        elif ctx.completed_spectrum:
            out += (
                f"; completed at {p}: the cell is the homotopy of a {p}-completion of"
                f" `{ctx.completed_spectrum}`, and the statement holds for every one"
            )
        elif ctx.sphere:
            what = (
                f"completion of the sphere at {p} and η"
                if ctx.eta
                else f"{p}-completion of the sphere"
            )
            out += f"; completed at {p}{' and η' if ctx.eta else ''}: the cell is the homotopy of a {what}, and the statement holds for every one"
            if (
                isinstance(value.term, T.Sym)
                and value.term.id in ADICALLY_COMPLETED
            ):
                out += f"; the group of the value is completed {p}-adically"
        elif kind == "completion" and ctx.tensor:
            out += (
                f"; completed at {p}, in the narrow reading: cell and value are tensored with `ℤ_[{p}]`, stated only for a"
                f" value that is a finite {p}-group, so the statement is the {p}-primary part, not a completion of the"
                " sheaf (decision 32 (a))"
            )
        elif kind == "completion":
            out += f"; completed at {p}: the cell is `G ⊗ ℤ_[{p}]`"
        elif ctx.tensor:
            out += "; rationalized: cell and value are tensored with ℚ"
        else:
            out += "; rationalized: the cell is `G ⊗ ℚ`"
    return out


def _base_label(dom: Domain, it: Item | MapRule) -> str:
    bid = it.base.id
    label = dom.bases[bid].label if bid in dom.bases else bid
    requires = ", ".join(map(_code, it.base.requires)) or "none"
    return f"{label} (requires: {requires})"


def _cell_is_value(
    kind: str, level: str, t: Indices, s: Indices, value: Value, ctx: Ctx
) -> str:
    """The statement that a cell, localized as its item is, has a value."""
    lhs, comm = cell(kind, level, t, s, ctx)
    lhs = localize(lhs, comm, kind, s, ctx, level)
    return iso(lhs, value, level, comm or ctx.loc is not None, ctx)


def _localized(dom: Domain, it: Item, ctx: Ctx) -> None:
    """The item's localization, for the cell and the value (`Ctx.loc`, `Ctx.tensor`)."""
    ctx.loc = localization(dom, it)
    kind = dom.atlases[it.atlas].kind
    ctx.sphere = (
        ctx.loc is not None
        and ctx.loc[0] == "completion"
        and kind in SPHERE_KINDS
    )
    ctx.tensor = ctx.loc is not None and kind in TENSOR_KINDS and not ctx.sphere
    loc = it.localization or dom.bases[it.base.id].localization or {}
    ctx.eta = ctx.sphere and bool(loc.get("eta"))


# ---- items -----------------------------------------------------------------------------------


def entry_file(e: Entry, kind: str) -> str:
    if e.lean.get("file"):
        return str(e.lean["file"])
    if kind == "motivic_unstable":
        return f"lean/AtlasOfSpheres/Unstable/S_{e.target['p']}_{e.target['q']}.lean"
    return f"lean/AtlasOfSpheres/{FOLDER[kind]}/Entries.lean"


def namespace(kind: str) -> str:
    return f"AtlasOfSpheres.{FOLDER[kind]}"


def entry_block(dom: Domain, e: Entry, symbols: Symbols) -> Block:
    atlas = dom.atlases[e.atlas]
    kind = atlas.kind
    ctx, binder = _ctx(dom, e.base.id, symbols)
    _localized(dom, e, ctx)
    level = e.level or levels_of(kind)[0]
    given = str(e.lean.get("statement") or "").strip()
    statement = given or _cell_is_value(
        kind, level, e.target, e.source, e.value, ctx
    )
    title = f"entries of the `{kind}` atlas"
    if kind == "motivic_unstable":
        title = f"`S^{{{e.target['p']},{e.target['q']}}}`"
    # the notions named by hand in the data; without them the sentence is left out (it said "none" above a statement
    # full of placeholders, UX review 2026-12-06)
    missing = ", ".join(_code(n) for n in e.lean.get("mathlib_targets") or [])
    if missing:
        missing = f" Missing mathlib notions: {_doc_text(missing)}."
    doc = (
        f"/-- Atlas `{e.id}`: {_doc_text(e.title)}.\n"
        f"Status `{e.status}`; verification `{e.verification.level}`; "
        f"base {_doc_text(_base_label(dom, e))}.\n"
        f"Value: {_doc_text(_value_text(e.value, ctx))}.{missing}\n"
        f"See [the atlas]({SITE}/{atlas.path}/e/{e.id}/). -/"
    )
    return Block(
        key=e.id,
        file=entry_file(e, kind),
        namespace=namespace(kind),
        title=title,
        doc=doc,
        binders=_binders(binder, e.base.requires, [], ctx),
        statement=statement,
        entry=e.id,
        item=e.id,
        item_kind="entry",
        atlas=e.atlas,
    )


def cell_name(t: Mapping[str, int], s: Mapping[str, int]) -> str:
    return "_".join(
        f"{n}{v}" if v >= 0 else f"{n}m{-v}"
        for n, v in [*t.items(), *s.items()]
    )


def table_blocks(
    dom: Domain, tb: Table, symbols: Symbols
) -> list[Block | Skip]:
    out: list[Block | Skip] = []
    for c in tb.cells:
        key = f"{tb.id}.{cell_name(c.target, c.source)}"
        try:
            out.append(_table_cell(dom, tb, c, key, symbols))
        except Unexpressible as ex:
            out.append(
                Skip(key, tb.id, "table", tb.atlas, str(ex), ex.category)
            )
    return out


def _table_cell(
    dom: Domain, tb: Table, c: TableCell, key: str, symbols: Symbols
) -> Block:
    atlas = dom.atlases[tb.atlas]
    kind = atlas.kind
    ctx, binder = _ctx(dom, tb.base.id, symbols)
    _localized(dom, tb, ctx)
    level = tb.level or levels_of(kind)[0]
    statement = _cell_is_value(kind, level, c.target, c.source, c.value, ctx)
    value, page = _value_text(c.value, ctx), f"{atlas.path}/t/{tb.id}/"
    return Block(
        key=key,
        file=f"lean/AtlasOfSpheres/{FOLDER[kind]}/Tables.lean",
        namespace=namespace(kind),
        title=f"tables of the `{kind}` atlas",
        doc=_doc(dom, tb, "table cell", value, page, key),
        binders=_binders(binder, tb.base.requires, [], ctx),
        statement=statement,
        item=tb.id,
        item_kind="table",
        atlas=tb.atlas,
        cell={"target": dict(c.target), "source": dict(c.source)},
    )


def family_block(dom: Domain, f: Family, symbols: Symbols) -> Block:
    atlas = dom.atlases[f.atlas]
    kind = atlas.kind
    ctx, binder = _ctx(dom, f.base.id, symbols)
    if ctx.fld in f.params:
        raise Unexpressible(
            f"parameter {ctx.fld} clashes with the base field", "name"
        )
    ctx.env = {p: p for p in f.params}
    ctx.facts = [lean_expr(f.where, ctx.env)]
    t, s = indices(f.target, ctx), indices(f.source, ctx)
    _localized(dom, f, ctx)
    level = f.level or levels_of(kind)[0]
    statement = _cell_is_value(kind, level, t, s, f.value, ctx)
    value, page = _value_text(f.value, ctx), f"{atlas.path}/f/{f.id}/"
    return Block(
        key=f.id,
        file=f"lean/AtlasOfSpheres/{FOLDER[kind]}/Families.lean",
        namespace=namespace(kind),
        title=f"families of the `{kind}` atlas",
        doc=_doc(dom, f, "family", value, page),
        binders=_binders(binder, f.base.requires, f.params, ctx),
        statement=statement,
        item=f.id,
        item_kind="family",
        atlas=f.atlas,
    )


def uniform_bound_statement(lhs: str, level: str, base: str) -> str:
    """SPEC §4.2, `bound: unnamed`: one positive number, the same for every base, kills the cell. The
    base is quantified after the number; the indices the number may depend on stay outside. A sheaf is
    killed when the multiple of its identity is zero."""
    kills = (
        f"N • CategoryTheory.CategoryStruct.id ({lhs}) = 0"
        if level == "sheaf"
        else f"∀ x : {lhs}, N • x = 0"
    )
    return f"∃ N : ℕ, 0 < N ∧ ∀ {base}, {kills}"


def exponent_statement(lhs: str, ex: Mapping[str, Any], ctx: Ctx) -> str:
    """SPEC §4.2: p^e kills the p-primary torsion of the cell, for the primes `prime` names
    (a prime, `odd` or `all`). An unnamed bound (`bound: unnamed`) is `uniform_bound_statement`."""
    if ex.get("bound") == "unnamed" or "power" not in ex:
        raise Unexpressible(
            "an exponent bound that names no number has no rendering yet",
            "exponent",
        )
    e = ex["power"]
    e_ = (
        str(e)
        if isinstance(e, int)
        else f"Int.toNat {paren_arg(lean_expr(e, ctx.env))}"
    )
    kills = f"∀ x : {lhs}, (∃ m : ℕ, p ^ m • x = 0) → p ^ {e_} • x = 0"
    prime = ex.get("prime", "all")
    if isinstance(prime, int):
        return kills.replace("p ^", f"{prime} ^")
    odd = " → p ≠ 2" if prime == "odd" else ""
    return f"∀ p : ℕ, p.Prime{odd} → {kills}"


# the levels of a motivic unstable cell: the least degree a - b, the cell's name, the sheaves, the product
SUM_LEVELS = (
    (0, "UnstablePiSet", "SetSheaf", "prod"),
    (1, "UnstablePiGrp", "GrpSheaf", "prod"),
    (2, "UnstablePi", "AbSheaf", "sum"),
)
UNSTABLE_NAME = re.compile(r"^UnstablePi(?:Set|Grp)? ")


def _sheaf_sum(
    kinds: Mapping[str, str],
    lhs: str,
    summands: tuple[tuple[str, Template, Template], ...],
    ctx: Ctx,
) -> str:
    """A direct sum of motivic unstable cells, as sheaves. The cells are sheaves of sets, of groups or of abelian
    groups according to their degrees, so there is one isomorphism for each level that all of them can have: the
    lowest for every instance of the statement, the higher ones where the degrees allow them."""
    cells, degrees = [lhs], []
    for a, t, s in summands:
        source = indices(s, ctx)
        cells.append(cell(kinds[a], "sheaf", indices(t, ctx), source, ctx)[0])
        d = degree_floor(source["a"], source["b"], [*ctx.facts, *ctx.hyps])
        if d is None or d < 0:
            raise Unexpressible(
                "the degrees of a summand cannot be read off", "direct_sum"
            )
        degrees.append((d, nexpr(source["a"], ctx), nexpr(source["b"], ctx)))
    if not all(UNSTABLE_NAME.match(c) for c in cells):
        raise Unexpressible(
            "a direct sum of sheaves that are not unstable cells", "direct_sum"
        )
    least, a_, b_ = min(degrees)
    parts = []
    for degree, name, sheaves, product in SUM_LEVELS:
        if degree < min(least, 2):
            continue
        first, *rest = (UNSTABLE_NAME.sub(f"{name} ", c) for c in cells)
        total = rest[-1]
        for x in reversed(rest[:-1]):
            total = f"{sheaves}.{product} ({x}) ({total})"
        iso_ = f"{sheaves}.Iso ({first}) ({total})"
        if degree > least:
            iso_ = f"∀ _ : {b_} + {degree} ≤ {a_}, {iso_}"
        parts.append(iso_)
    return " ∧ ".join(f"({x})" for x in parts) if len(parts) > 1 else parts[0]


def direct_sum_statement(
    kinds: Mapping[str, str],
    level: str,
    lhs: str,
    summands: tuple[tuple[str, Template, Template], ...],
    ctx: Ctx,
) -> str:
    """SPEC §4.3: the cell is the product of the summed cells."""
    if not summands:
        raise Unexpressible("a direct sum without summands", "direct_sum")
    if level == "sheaf":
        return _sheaf_sum(kinds, lhs, summands, ctx)
    parts = [
        cell(kinds[a], level, indices(t, ctx), indices(s, ctx), ctx)[0]
        for a, t, s in summands
    ]
    return f"Nonempty ({lhs} ≃+ {' × '.join(f'({x})' for x in parts)})"


def isomorphism_statement(kind: str, level: str, r: Rule, ctx: Ctx) -> str:
    """The cells of the two spheres `between` names, at the same source indices, are isomorphic."""
    source: dict[str, Ix] = {n: Z(n) for n in KINDS[kind].source}
    c1, c2 = (cell(kind, level, t, source, ctx)[0] for t in r.between)
    sub = mot_sub(c1)
    if level == "sheaf":
        return f"{sub or 'Ab'}Sheaf.Iso ({c1}) ({c2})"
    return f"Nonempty ({c1} {'≃' if sub == 'Set' else '≃+'} {c2})"


def base_change_statement(
    kind: str, level: str, r: Rule, t: Indices, s: Indices, ctx: Ctx
) -> str:
    """A rule of kind base_change: the cell over the rule's base is the cell over the base it carries values
    from, at the same indices. That base is one field (ℂ), with no binders of its own."""
    fld, binder = BASE_FIELD.get(r.from_base or "", (None, ""))
    if fld is None or binder or level == "sheaf":
        raise Unexpressible(
            "a base change from this base has no rendering yet", "base"
        )
    c1 = cell(kind, level, t, s, ctx)[0]
    c2 = cell(kind, level, t, s, replace(ctx, fld=fld))[0]
    return f"Nonempty ({c1} ≃+ {c2})"


# what the doc comment of a rule about one cell says as its value; the other rules compare two cells
RULE_VALUE = {
    "vanishing": "0",
    "exponent": "an exponent bound",
    "direct_sum": "a direct sum of cells",
}


# a condition on the cells of the spectra with the numbers 1, …, n
SEVERAL_SPECTRA = re.compile(r"e <= (\d+) and (.+)")


def connective_statement(
    where: re.Match[str], r: Rule, ctx: Ctx
) -> tuple[list[str], str]:
    """A vanishing rule about ko, ku and tmf together: the statements about ko and ku. tmf has no Lean definition, so
    such a rule needs its `lean_weaker` line."""
    if r.kind != "vanishing" or int(where[1]) != 3:
        raise Unexpressible(
            "a statement about several spectra together", "spectrum"
        )
    names, _, s = quantify("classical_spectra", f"e == 1 and {where[2]}", ctx)
    cells = [
        cell("classical_spectra", "group", {"e": e}, s, ctx) for e in (1, 2)
    ]
    return names, " ∧ ".join(
        iso(lhs, Value("0", "0", T.Zero()), "group", comm, ctx)
        for lhs, comm in cells
    )


def rule_block(dom: Domain, r: Rule, symbols: Symbols) -> Block:
    atlas = dom.atlases[r.atlas]
    kind = atlas.kind
    level = r.level or levels_of(kind)[0]
    ctx, binder = _ctx(dom, r.base.id, symbols)
    # a bound that names no number but holds for every base at once (`bound: unnamed`)
    uniform = (
        r.kind == "exponent"
        and (r.exponent or {}).get("bound") == "unnamed"
        and bool(binder)
    )
    if level == "sheaf" and r.kind == "exponent" and not uniform:
        raise Unexpressible(
            f"an {r.kind} rule at sheaf level has no rendering yet", r.kind
        )
    _localized(dom, r, ctx)
    plain = (r.kind == "vanishing" and (ctx.tensor or ctx.sphere)) or (
        r.kind == "base_change" and ctx.sphere
    )
    if ctx.loc and not (plain or (ctx.tensor and uniform)):
        raise Unexpressible(
            "a localized rule has no rendering yet", "localized"
        )
    requires = r.base.requires
    if kind == "classical_spectra" and (
        several := SEVERAL_SPECTRA.fullmatch(r.where)
    ):
        names, statement = connective_statement(several, r, ctx)
    elif r.kind in RULE_VALUE:
        names, t, s = quantify(kind, r.where, ctx)
        lhs, comm = cell(kind, level, t, s, ctx)
        lhs = localize(lhs, comm, kind, s, ctx, level)
        if uniform:
            # the base and what it requires move behind the number
            inner = _binders(
                binder, requires, (), replace(ctx, facts=[], hyps=[], insts=[])
            )
            statement = uniform_bound_statement(lhs, level, inner)
            binder, requires = "", ()
        elif r.kind == "exponent":
            statement = exponent_statement(lhs, r.exponent or {}, ctx)
        elif r.kind == "direct_sum":
            statement = direct_sum_statement(
                ctx.kinds, level, lhs, r.summands, ctx
            )
        else:
            statement = iso(lhs, Value("0", "0", T.Zero()), level, True, ctx)
    elif r.kind == "base_change":
        names, t, s = quantify(kind, r.where, ctx)
        statement = base_change_statement(kind, level, r, t, s, ctx)
    else:
        names = list(KINDS[kind].source)
        ctx.env = {n: n for n in names}
        ctx.facts = [lean_expr(r.where, ctx.env)]
        statement = isomorphism_statement(kind, level, r, ctx)
    if ctx.fld in names:
        raise Unexpressible(
            f"index {ctx.fld} clashes with the base field", "name"
        )
    what, page = f"{r.kind.replace('_', ' ')} rule", f"{atlas.path}/r/{r.id}/"
    value = RULE_VALUE.get(r.kind, "isomorphic cells")
    if statement.startswith("GrpSheaf.IsLocallyTorsion "):
        value += (
            "; rationalized, on sheaves of groups: rationally 0 is read as locally torsion, every section locally of"
            " finite order (decision 36)"
        )
    return Block(
        key=r.id,
        file=f"lean/AtlasOfSpheres/{FOLDER[kind]}/Rules.lean",
        namespace=namespace(kind),
        title=f"rules of the `{kind}` atlas",
        doc=_doc(dom, r, what, value, page),
        binders=_binders(binder, requires, names, ctx),
        statement=statement,
        item=r.id,
        item_kind="rule",
        atlas=r.atlas,
    )


def map_rule_block(
    dom: Domain, mr: MapRule, qualifier: str | None, symbols: Symbols
) -> Block:
    completed = completed_realization(mr, qualifier)
    if qualifier and not completed:
        raise Unexpressible(
            f"qualifier {qualifier!r} has no Lean rendering", "qualifier"
        )
    ctx, binder = _ctx(dom, mr.base.id, symbols)
    value: str = _code(mr.property)
    if mr.id in DIVISIBLE_KERNEL:
        value += ", with a uniquely divisible kernel"
    if eta_on_completion(dom, mr):
        statement, binder, names = eta_completion_statement(
            dom, mr, ctx, binder
        )
        p = (mr.localization or {})["at"]
        value += (
            f"; completed at {p}, on a completion of the sphere: η is an isomorphism on the region, which is"
            " closed under (s, w) ↦ (s+1, w+1), so the η-periodization is one there"
        )
    else:
        statement, binder, names = (
            completed_realization_statement(dom, mr, qualifier, ctx, binder)
            if completed
            else map_statement(dom, mr, ctx, binder)
        )
        if completed_map(dom, mr):
            value += f"; completed at {(mr.localization or {})['at']}"
        elif completed:
            value += f"; {qualifier or 'completed at ' + str((mr.localization or {})['at'])}"
    if not mr.title:
        mr = replace(mr, title=f"{mr.property} along the map {mr.map}")
    return Block(
        key=mr.id,
        file="lean/AtlasOfSpheres/Maps.lean",
        namespace="AtlasOfSpheres.Maps",
        title="map rules",
        doc=_doc(dom, mr, "map rule", value, "maps/"),
        binders=_binders(binder, mr.base.requires, names, ctx),
        statement=statement,
        item=mr.id,
        item_kind="map_rule",
        atlas=map_rule_atlas(dom, mr),
    )


def _integral(mr: MapRule) -> None:
    """A map rule that holds only on localized groups, and is not one of `eta_on_completion` or
    `completed_map`, has no statement (SPEC §4.10)."""
    loc = mr.localization
    if not loc:
        return
    how = "rationalization"
    if loc["kind"] == "completion":
        how = f"completion at {loc['at']}{' and η' if loc.get('eta') else ''}"
    raise Unexpressible(
        f"holds after {how}, not on the integral groups", "localized"
    )


def _item_blocks(
    dom: Domain, it: Item | MapRule, qualifier: str | None, symbols: Symbols
) -> Sequence[Block | Skip]:
    """The statement of an item, or one per cell of a table. Its localization is the first reason to have none."""
    if isinstance(it, MapRule):
        if not (
            eta_on_completion(dom, it)
            or completed_map(dom, it)
            or completed_realization(it, qualifier)
        ):
            _integral(it)
        return [map_rule_block(dom, it, qualifier, symbols)]
    localization(dom, it)
    match it:
        case Entry():
            return [entry_block(dom, it, symbols)]
        case Table():
            return table_blocks(dom, it, symbols)
        case Family():
            return [family_block(dom, it, symbols)]
        case Rule():
            return [rule_block(dom, it, symbols)]
    raise TypeError(f"no item of the atlas: {it!r}")


ITEM_KIND: dict[type, str] = {
    Entry: "entry",
    Table: "table",
    Family: "family",
    Rule: "rule",
    MapRule: "map_rule",
}


def inventory(
    dom: Domain, plain: Mapping[str, Any]
) -> tuple[list[Block], list[Skip]]:
    """Every item's block, and the items (or table cells) without a statement, with the reason."""
    vocabularies = plain.get("vocabularies") or {}
    symbols = {s["id"]: s for s in vocabularies.get("symbols") or []}
    qualifiers = {
        m["id"]: m.get("qualifier") for m in plain.get("map_rules") or []
    }
    found: list[Block | Skip] = []
    items: list[Item | MapRule] = [
        *dom.entries.values(),
        *dom.tables.values(),
        *dom.families.values(),
        *dom.rules.values(),
        *dom.map_rules.values(),
    ]
    for it in items:
        try:
            found += _item_blocks(dom, it, qualifiers.get(it.id), symbols)
        except Unexpressible as ex:
            kind = ITEM_KIND[type(it)]
            atlas = (
                map_rule_atlas(dom, it) if isinstance(it, MapRule) else it.atlas
            )
            found.append(Skip(it.id, it.id, kind, atlas, str(ex), ex.category))
    return (
        [x for x in found if isinstance(x, Block)],
        [x for x in found if isinstance(x, Skip)],
    )


def blocks(
    dom: Domain, plain: Mapping[str, Any]
) -> tuple[list[Block], list[str]]:
    """Every item's block, and the items without a statement as `id: reason`."""
    out, skipped = inventory(dom, plain)
    return out, [f"{s.key}: {s.reason}" for s in skipped]


# ---- marker blocks -------------------------------------------------------------------------


def header_hash(head: str) -> str:
    """Hash of everything the generator owns in a block (docstring and statement)."""
    return hashlib.sha256(head.encode("utf-8")).hexdigest()[:16]


# one generated block in a file: the generator's own markers, not Lean syntax
MARKER_BLOCK = re.compile(
    re.escape(BEGIN)
    + r"(?P<id>[A-Za-z0-9_.]+)  sha256:(?P<hash>[0-9a-f]+)\n(?P<head>.*?)"
    + re.escape(PROOF)
    + r"\n(?P<proof>.*?)"
    + re.escape(END)
    + r"(?P=id)\n",
    re.S,
)


def proofs_in(text: str) -> dict[str, str]:
    """The human-owned proof of every generated block in a file's text, by block key."""
    return {
        m.group("id"): m.group("proof").rstrip("\n")
        for m in MARKER_BLOCK.finditer(text)
    }


def proof_of(block: str) -> str:
    """The human-owned region of a block: the lines between ATLAS-PROOF and the end marker."""
    tail = block.split(PROOF + "\n", 1)[1]
    return tail.rsplit("\n" + END, 1)[0]


@deal.ensure(
    lambda b, proof="  sorry", result="": proof_of(result) == proof.rstrip()
)
def render(b: Block, proof: str = "  sorry") -> str:
    """A generated block; the proof passed in comes back unchanged below ATLAS-PROOF."""
    bind = f" {b.binders}" if b.binders else ""
    head = f"{b.doc}\ntheorem {b.key}{bind} :\n    {b.statement} := by\n"
    return (
        f"{BEGIN}{b.key}  sha256:{header_hash(head)}\n{head}"
        f"{PROOF}\n{proof.rstrip()}\n"
        f"{END}{b.key}\n"
    )


def decl(b: Block) -> str:
    return f"{b.namespace}.{b.key}"


# ---- entries, for the validator and the bundle ----------------------------------------------


def lean_entries(A: Atlas) -> list[dict[str, Any]]:
    """Entries whose Lean status is tracked in the data (stub, partial, proved)."""
    return [
        e
        for e in A.entries.values()
        if (e.get("lean") or {}).get("status", "none") != "none"
    ]


def entry_blocks(dom: Domain, plain: Mapping[str, Any]) -> dict[str, Block]:
    bs, _ = blocks(dom, plain)
    return {b.entry: b for b in bs if b.entry}
