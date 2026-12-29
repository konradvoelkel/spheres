"""Checks of one item by itself: its expressions, its value as a term, its status, its localization, its Lean fields
(SPEC §3.1, §13 and §15)."""

from __future__ import annotations

import re
from typing import Any

from . import domain
from . import lean as L
from . import lean_terms as LT
from . import terms as T
from .candidates import same_localization
from .checks_names import outside, unknown
from .expr import ExprError, compile_expr
from .findings import ITEM_LISTS, Finding, Findings, Path, items
from .kinds import KINDS, Kind, complete_at
from .model import Atlas
from .values import (
    LOCALIZABLE_PROPS,
    MOTIVIC_KINDS,
    bounds_texts,
    template_exprs,
)

# ---- expressions


def check_expressions(A: Atlas, d: dict[str, Any]) -> Findings:
    """E050: every expression compiles with the names of its place, and a rule has the fields of its kind."""
    for i, f in items(d, "families"):
        yield from _family_expressions(f, ("families", i))
    for i, r in items(d, "rules"):
        if r.get("atlas") in A.atlases:
            yield from _rule_expressions(
                A, r, KINDS[A.kind(r["atlas"])], ("rules", i)
            )
    for i, r in items(d, "map_rules"):
        m = A.maps.get(r.get("map") or "")
        if m and m.get("from") in A.atlases:
            yield from _map_rule_expressions(
                r, KINDS[A.kind(m["from"])], ("map_rules", i)
            )
    for i, q in items(d, "sequences"):
        yield from _sequence_expressions(A, q, ("sequences", i))
    for i, sh in items(d.get("vocabularies") or {}, "sheaves"):
        P: Path = ("vocabularies", "sheaves", i)
        for j, n in enumerate(sh.get("normalize") or []):
            yield from _compiles(
                n.get("when"), {"n"}, (*P, "normalize", j, "when")
            )
        for j, ev in enumerate(sh.get("evaluations") or []):
            if ev.get("when"):
                yield from _compiles(
                    ev["when"], {"n"}, (*P, "evaluations", j, "when")
                )


def _compiles(src: Any, names: set[str] | frozenset[str], P: Path) -> Findings:
    try:
        compile_expr(src, names)
    except ExprError as e:
        yield Finding("E050", str(e), P)


def _family_expressions(f: dict[str, Any], P: Path) -> Findings:
    names = set(f.get("params", []))
    value = f.get("value") or {}
    yield from _compiles(f.get("where"), names, (*P, "where"))
    for side in ("target", "source"):
        for k, src in (f.get(side) or {}).items():
            yield from _compiles(src, names, (*P, side, k))
    if "index" in value:
        yield from _compiles(value["index"], names, (*P, "value", "index"))
    texts = [((key,), value.get(key, "")) for key in ("latex", "plain")]
    for where, text in [*texts, *bounds_texts(value)]:
        for src in template_exprs(text):
            yield from _compiles(src, names, (*P, "value", *where))


def _sequence_expressions(A: Atlas, q: dict[str, Any], P: Path) -> Findings:
    """E050 for the expressions, E025 for the index names of the three groups, E097 for the shift."""
    names = set(q.get("params", []))
    yield from _compiles(q.get("where"), names, (*P, "where"))
    for j, t in enumerate(q.get("terms") or []):
        for side in ("target", "source"):
            for k, src in (t.get(side) or {}).items():
                yield from _compiles(src, names, (*P, "terms", j, side, k))
        if t.get("atlas") in A.atlases:
            kind = KINDS[A.kind(t["atlas"])]
            if set(t.get("target") or {}) != set(kind.target) or set(
                t.get("source") or {}
            ) != set(kind.source):
                yield Finding(
                    "E025",
                    f"the group needs target {list(kind.target)} and source {list(kind.source)}",
                    (*P, "terms", j),
                )
    for k in set(q.get("shift") or {}) - names:
        yield Finding(
            "E097", f"shift of an unknown parameter {k!r}", (*P, "shift", k)
        )


def _rule_expressions(
    A: Atlas, r: dict[str, Any], k: Kind, P: Path
) -> Findings:
    kind = r.get("kind")
    if r.get("where") or kind != "base_change":
        names = k.source if kind == "isomorphism" else k.vanishing_names
        yield from _compiles(r.get("where", "True"), set(names), (*P, "where"))
    if (kind == "exponent") != ("exponent" in r):
        yield Finding(
            "E050",
            "`exponent` belongs to a rule of kind exponent, and it needs one",
            P,
        )
    elif kind == "exponent":
        yield from _exponent(r["exponent"], k, (*P, "exponent"))
    if (kind == "direct_sum") != ("summands" in r):
        yield Finding(
            "E050",
            "`summands` belong to a rule of kind direct_sum, and it needs them",
            P,
        )
    elif kind == "direct_sum":
        for j, summand in enumerate(r["summands"]):
            at = summand.get("atlas") or r["atlas"]
            if A.kind(at) not in KINDS:
                yield Finding(
                    "E023", f"unknown atlas {at!r}", (*P, "summands", j)
                )
                continue
            yield from _summand(
                summand, KINDS[A.kind(at)], k, (*P, "summands", j)
            )
    if kind == "isomorphism" and len(r.get("between") or []) != 2:
        yield Finding(
            "E050", "isomorphism rule needs `between` with two spheres", P
        )


def _summand(x: dict[str, Any], k: Kind, own: Kind, P: Path) -> Findings:
    """A summand: the indices of its kind `k`, as expressions in the coordinates of the rule's `own` kind."""
    target, source = x.get("target") or {}, x.get("source") or {}
    if set(target) != set(k.target) or set(source) != set(k.source):
        yield Finding(
            "E050",
            f"a summand needs the indices {[*k.target, *k.source]} of the atlas kind",
            P,
        )
        return
    for side, indices in (("target", target), ("source", source)):
        for key, src in indices.items():
            yield from _compiles(src, own.vanishing_names, (*P, side, key))


def _exponent(ex: dict[str, Any], k: Kind, P: Path) -> Findings:
    """An exponent rule's `exponent` (SPEC §2.4.1): a power that compiles and a prime
    that is one; or, for an unnamed bound, no power, no single prime, and `depends_on` naming
    coordinates of the atlas kind."""
    if ex.get("bound") == "unnamed":
        if "power" in ex or ex.get("prime", "all") != "all":
            yield Finding(
                "E050",
                "an unnamed bound has no power and speaks of all primes",
                P,
            )
        bad = sorted(set(ex.get("depends_on") or []) - set(k.vanishing_names))
        if bad:
            yield Finding(
                "E050",
                f"depends_on names {bad}, not coordinates of the atlas kind "
                f"({', '.join(sorted(k.vanishing_names))})",
                (*P, "depends_on"),
            )
        return
    if "depends_on" in ex:
        yield Finding(
            "E050", "depends_on belongs to an unnamed bound", (*P, "depends_on")
        )
    yield from _compiles(ex.get("power"), k.vanishing_names, (*P, "power"))
    prime = ex.get("prime")
    if isinstance(prime, int) and not T.is_prime(prime):
        yield Finding(
            "E050",
            f"exponent at {prime}, which is not a prime",
            (*P, "prime"),
        )


def _map_rule_expressions(r: dict[str, Any], k: Kind, P: Path) -> Findings:
    yield from _compiles(r.get("where"), k.vanishing_names, (*P, "where"))
    if (r.get("property") == "image_in") != ("image_in" in r):
        yield Finding(
            "E050",
            "`image_in` belongs to a map rule with property image_in, and it needs one",
            P,
        )
    elif "image_in" in r:
        yield from _compiles(
            r["image_in"].get("multiple"),
            k.vanishing_names,
            (*P, "image_in", "multiple"),
        )


# ---- terms


def check_terms(A: Atlas, d: dict[str, Any]) -> Findings:
    """E053 broken symbol patterns; W067 values that are not terms (SPEC §15.2)."""
    v = d.get("vocabularies") or {}
    for key in ("sheaves", "symbols"):
        for i, sy in items(v, key):
            if key == "symbols" or not sy.get("constant"):
                yield from _symbol(A, sy, ("vocabularies", key, i))
    for key in ("entries", "families"):
        for i, it in items(d, key):
            yield from _is_term(A, it.get("value"), (key, i, "value"))
    for i, tb in items(d, "tables"):
        for j, c in items(tb, "cells"):
            yield from _is_term(
                A, c.get("value"), ("tables", i, "cells", j, "value")
            )
    for i, sh in items(v, "sheaves"):
        for j, ev in items(sh, "evaluations"):
            yield from _is_term(
                A, ev, ("vocabularies", "sheaves", i, "evaluations", j)
            )


def _symbol(A: Atlas, sy: dict[str, Any], P: Path) -> Findings:
    try:
        sym = T.make_symbol(str(sy.get("id")), sy["plain"], sy["latex"])
    except (T.TermError, KeyError) as e:
        yield Finding("E053", str(e), P)
        return
    used = {int(x) for x in re.findall(r"#(\d+)", sy.get("lean") or "")}
    if not used <= set(range(sym.arity)):
        yield Finding(
            "E053",
            f"lean uses slots {sorted(used)}, the symbol has {sym.arity}",
            (*P, "lean"),
        )
    cell = sy.get("cell")
    if cell:
        yield from unknown(A, "atlas", cell.get("atlas"), (*P, "cell", "atlas"))


def _is_term(A: Atlas, value: Any, P: Path) -> Findings:
    if not isinstance(value, dict) or "sheaf" in value:
        return
    try:
        T.parse(str(value.get("plain", "")), A.voc)
    except T.TermError as e:
        yield Finding("W067", f"value is not a term: {e}", P)


# ---- status, range, group kind

# the kinds whose groups are pi_{a,b} of a sphere or of a split group; a - b is the topological degree
BIGRADED_UNSTABLE = (
    "motivic_unstable",
    "c2_unstable",
    "motivic_sl",
    "motivic_sp",
    "motivic_spin",
    "motivic_exceptional",
    "c2_su",
    "c2_spin",
    "c2_sp",
    "c2_exceptional",
)


def check_items(A: Atlas, d: dict[str, Any]) -> Findings:
    for i, e in items(d, "entries"):
        P: Path = ("entries", i)
        if e.get("regime") != "stable" or (
            A.kind(e["atlas"]) not in BIGRADED_UNSTABLE
        ):
            yield from _cell(A, e["atlas"], e, e.get("group_kind"), P)
        yield from _status(e, P)
    for i, tb in items(d, "tables"):
        P = ("tables", i)
        for j, c in items(tb, "cells"):
            yield from _cell(
                A, tb["atlas"], c, tb.get("group_kind"), (*P, "cells", j)
            )
        yield from _status(tb, P)
    for key in ("families", "rules", "map_rules"):
        for i, it in items(d, key):
            yield from _status(it, (key, i))


def _cell(
    A: Atlas, atlas: str, c: dict[str, Any], group_kind: str | None, P: Path
) -> Findings:
    """E030, E032 for the place; E031: pi_0 is a pointed set, pi_1 a group, the higher ones abelian."""
    t, s = c.get("target") or {}, c["source"]
    kind = A.kind(atlas)
    if group_kind and kind in BIGRADED_UNSTABLE and KINDS[kind].valid(t, s):
        n = s["a"] - s["b"]
        ok = {0: ["pointed_set"], 1: ["abelian", "group"]}.get(n, ["abelian"])
        if group_kind not in ok:
            yield Finding(
                "E031",
                f"a - b = {n} allows group_kind {ok}, not {group_kind!r}",
                (*P, "group_kind"),
            )
    yield from outside(A, atlas, t, s, P)


def _status(it: dict[str, Any], P: Path) -> Findings:
    status = it.get("status")
    conditions = it.get("conditional_on") or []
    if (status == "conditional") != bool(conditions):
        yield Finding(
            "E040",
            f"status {status!r} with conditional_on={list(conditions)}",
            (*P, "status"),
        )
    if status in ("proved", "announced") and not any(
        (c.get("locator") or "").strip() for c in it.get("citations") or []
    ):
        yield Finding(
            "E041",
            f"{status} needs at least one citation with a locator",
            (*P, "citations"),
        )
    if status == "open_unknown":
        if any(
            im.get("property") == "iso" for im in it.get("implications") or []
        ):
            yield Finding(
                "E044",
                "open_unknown entry claims an isomorphism",
                (*P, "implications"),
            )
    elif any(
        ((x.get("value") or {}).get("latex") or "").strip() == "?"
        for x in (it, *(it.get("cells") or []))
    ):
        yield Finding(
            "E042",
            f"value '?' with status {status!r}",
            (*P, "value", "latex"),
        )


# ---- localization


def check_localization(A: Atlas, d: dict[str, Any]) -> Findings:
    """E034 a localization that is not well placed (completion at a number that is not a prime,
    given on an item and on its base, a base specializing one with another localization, a base
    characteristic that is neither 0 nor a prime); E038 and W039 a completion at η out of place;
    E035 a p-adic integer Z_p in a value of an item that is not completed at p (SPEC §13.11);
    E036 `Q` in a value of an item that is not rationalized, E037 a rationalized value with a
    summand Z, Z/n or Z_p (SPEC §13.20); E047 a value with primes inverted that has torsion at one of
    them (SPEC §13.41); E081 a map rule's or an implication's localization on a
    property that is not an isomorphism, injection or surjection, an inversion, or beside a
    qualifier (SPEC §13.19)."""
    for i, b in items(d.get("vocabularies") or {}, "bases"):
        yield from _base_localization(A, b, ("vocabularies", "bases", i))
    for key in ITEM_LISTS:
        for i, it in items(d, key):
            yield from _item_localization(
                A, it, (key, i, "localization"), key == "rules"
            )
            yield from _localized_values(A, key, it, (key, i))
    for i, r in items(d, "map_rules"):
        yield from _map_localization(r, ("map_rules", i))
    for i, e in items(d, "entries"):
        for j, im in items(e, "implications"):
            yield from _map_localization(im, ("entries", i, "implications", j))


NOT_AT_A_PRIME = "completion at a number that is not a prime, or primes inverted that are not distinct primes in increasing order"


def _not_at_a_prime(loc: Any) -> bool:
    """A completion at a number that is not a prime, or an inversion at a list that is not of distinct
    primes in increasing order (SPEC §13.41)."""
    if not isinstance(loc, dict):
        return False
    if loc.get("kind") == "inversion" and isinstance(loc.get("at"), list):
        return T.inverted_primes(loc) is None
    return loc.get("kind") == "completion" and not (
        isinstance(loc.get("at"), int) and T.is_prime(loc["at"])
    )


def _base_localization(A: Atlas, b: dict[str, Any], P: Path) -> Findings:
    ch, loc = b.get("characteristic"), b.get("localization")
    if isinstance(ch, int) and ch != 0 and not T.is_prime(ch):
        yield Finding(
            "E034",
            f"characteristic {ch} is neither 0 nor a prime",
            (*P, "characteristic"),
        )
    if _not_at_a_prime(loc):
        yield Finding("E034", NOT_AT_A_PRIME, (*P, "localization"))
    for parent in b.get("specializes") or []:
        theirs = (A.bases.get(parent) or {}).get("localization")
        if not same_localization(loc, theirs):
            yield Finding(
                "E034",
                f"base {b.get('id')!r} specializes {parent!r} with another localization",
                (*P, "localization"),
            )


def _item_localization(
    A: Atlas, it: dict[str, Any], P: Path, is_rule: bool
) -> Findings:
    loc = it.get("localization")
    if not loc:
        return
    if _not_at_a_prime(loc):
        yield Finding("E034", NOT_AT_A_PRIME, P)
    base = str((it.get("base") or {}).get("id"))
    if (A.bases.get(base) or {}).get("localization"):
        yield Finding("E034", f"base {base!r} is localized already", P)
    if not loc.get("eta"):
        return
    kind, at = A.kind(str(it.get("atlas"))), loc.get("at")
    if kind not in MOTIVIC_KINDS:
        yield Finding(
            "E038",
            f"completion at η in the {kind} atlas: η is a motivic class",
            P,
        )
    elif not (is_rule and it.get("kind") == "base_change") and A.eta_is_plain(
        base, at
    ):
        yield Finding(
            "W039",
            f"over {base!r} the completion at {at} and η is the "
            f"{at}-completion (Hu–Kriz–Ormsby): write "
            f"{{kind: completion, at: {at}}}",
            P,
        )


def _localized_values(
    A: Atlas, key: str, it: dict[str, Any], P: Path
) -> Findings:
    """E035, E036, E037, E047: the values of an item have the summands its localization allows."""
    loc = A.localization(it) or {}
    completed_at = {loc["at"]} if loc.get("kind") == "completion" else set()
    rational = loc.get("kind") == "rationalization"
    inverted = T.inverted_primes(loc)
    values: list[tuple[Any, Any, Path]] = []
    if key in ("entries", "families"):
        values.append((it.get("value"), it.get("target"), (*P, "value")))
    values += [
        (c.get("value"), c.get("target"), (*P, "cells", j, "value"))
        for j, c in items(it, "cells")
    ]
    kind = A.kind(it.get("atlas", ""))
    for value, target, VP in values:
        if not isinstance(value, dict) or "sheaf" in value:
            continue
        t = A.value_term(value)
        if t is None:
            continue
        parts = list(T.subterms(t))
        # a target that is complete at p by its definition (SPEC §13.40) allows ℤ_p like an item completed at p
        own = complete_at(kind, target or {})
        padic = {x.p for x in parts if isinstance(x, T.PAdic)} - completed_at
        padic.discard(own or 0)
        if padic:
            p = min(padic)
            yield Finding(
                "E035",
                f"Z_{p} in a value of an item not completed at {p}",
                VP,
            )
        if inverted:
            yield from _is_inverted(A, t, inverted, VP)
        if rational:
            yield from _is_rational(A, t, VP)
        elif any(isinstance(x, T.Rat) for x in parts):
            yield Finding(
                "E036", "Q in a value of an item not rationalized", VP
            )


def _is_rational(A: Atlas, t: T.Term, P: Path) -> Findings:
    try:
        nf = T.normalize(T.instantiate(t, _sample(t)), A.voc)
    except (T.TermError, ExprError, KeyError):
        return
    if nf.rank or nf.torsion or nf.padic or nf.lrank or nf.ltorsion:
        yield Finding(
            "E037",
            f"a rationalized value with an integral, finite or p-adic summand: {T.nf_plain(nf)}",
            P,
        )


def _is_inverted(
    A: Atlas, t: T.Term, primes: tuple[int, ...], P: Path
) -> Findings:
    """E047: a value with the primes inverted (SPEC §13.41) has no torsion of order divisible by one of them."""
    try:
        nf = T.normalize(T.instantiate(t, _sample(t)), A.voc)
    except (T.TermError, ExprError, KeyError):
        return
    bad = sorted({p for q in nf.torsion for p in primes if q % p == 0})
    if bad:
        yield Finding(
            "E047",
            f"{', '.join(map(str, primes))} inverted, but the value has {bad[0]}-torsion: {T.nf_plain(nf)}",
            P,
        )


def _sample(t: T.Term) -> dict[str, int]:
    """An environment giving 5 to every name of a family's templates in t, to read its shape (with 1 a `Z/@{n}` would
    be 0)."""
    indices: list[T.Index] = []
    for x in T.subterms(t):
        if isinstance(x, T.Sym):
            indices += x.idx
        elif isinstance(x, T.Quot):
            indices.append(x.n)
    templates = " ".join(i for i in indices if isinstance(i, str))
    return dict.fromkeys(re.findall(r"[A-Za-z_]\w*", templates), 5)


def _map_localization(it: dict[str, Any], P: Path) -> Findings:
    """E081 (SPEC §13.19) on a map rule or an entry's implication."""
    loc = it.get("localization")
    if not loc:
        return
    if loc.get("kind") == "inversion":
        why = "the characteristic of which base? an inversion is not carried along a map"
    elif it.get("property") not in LOCALIZABLE_PROPS:
        why = f"property {it.get('property')!r} carries no value"
    elif it.get("qualifier"):
        why = "a qualifier beside a localization"
    elif _not_at_a_prime(loc):
        why = NOT_AT_A_PRIME
    else:
        return
    yield Finding("E081", why, (*P, "localization"))


# ---- Lean


def check_lean(A: Atlas, d: dict[str, Any]) -> Findings:
    for i, e in items(d, "entries"):
        lean = e.get("lean") or {}
        P: Path = ("entries", i, "lean")
        if lean.get("status", "none") == "none":
            if any(lean.get(k) for k in ("declaration", "file", "statement")):
                yield Finding(
                    "E072",
                    "declaration/file/statement set while status is none",
                    P,
                )
            continue
        have = lean.get("declaration")
        want = f"{_namespace(A.kind(e.get('atlas', '')))}.{e['id']}"
        if have and have != want:
            yield Finding(
                "E070",
                f"declaration {have!r}, expected {want!r}",
                (*P, "declaration"),
            )


def _namespace(kind: str) -> str:
    return f"AtlasOfSpheres.{LT.FOLDER.get(kind, 'Unstable')}"


def check_lean_statements(dom: domain.Domain, d: dict[str, Any]) -> Findings:
    """E071: an entry whose Lean status is tracked has a statement (SPEC §15.5)."""
    blocks, skipped = L.blocks(dom, d)
    have = {b.entry for b in blocks if b.entry}
    why = dict(s.split(": ", 1) for s in skipped)
    for i, e in items(d, "entries"):
        status = (e.get("lean") or {}).get("status", "none")
        if status != "none" and e["id"] not in have:
            yield Finding(
                "E071",
                f"no Lean statement ({why.get(e['id'], 'unknown')}); give lean.statement or status none",
                ("entries", i, "lean"),
            )
