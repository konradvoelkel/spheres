"""Checks of the values on one cell: entries, table cells and families against each other and against the rules that
speak of the cell (SPEC §2.4, §13.11)."""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Iterable
from typing import Any

from . import terms as T
from .candidates import Candidate, same_localization, valueless
from .coefficients import fg_form, loc_key
from .compare import compare_loc_terms, compare_values, localized_differs
from .expr import ExprError, compile_expr
from .findings import Finding, Findings, Path, items
from .kinds import KINDS
from .model import Atlas

# A value as the data give it: the candidate, its path and the item it belongs to.
Value = tuple[Candidate, Path, dict[str, Any]]
# The candidates of every family or rule, by its id.
ById = dict[str, list[Candidate]]


def _explicit(A: Atlas, d: dict[str, Any]) -> list[Value]:
    """The values of the entries in force and of the table cells."""
    index = {e.get("id"): i for i, e in items(d, "entries")}
    entries = [
        (A.entry_candidate(e), ("entries", index[e["id"]]), e)
        for e in A.active_entries()
    ]
    cells = [
        (c, ("tables", i, "cells", j), tb)
        for i, tb in items(d, "tables")
        for j, c in enumerate(A.table_candidates(tb))
    ]
    return [*entries, *cells]


def check_cells(A: Atlas, d: dict[str, Any]) -> Findings:
    explicit = _explicit(A, d)
    yield from _same_cell_twice(explicit)
    yield from _against_each_other(A, explicit)
    yield from _localized_base_against_integral(A, explicit)
    yield from _implication_bases(A, d)
    try:
        families = {
            f["id"]: A.family_candidates(f) for f in A.families.values()
        }
        vanishing = {
            r["id"]: A.vanishing_candidates(r)
            for r in A.rules.values()
            if r.get("kind") == "vanishing"
        }
    except (ExprError, KeyError) as ex:
        yield Finding("E050", f"expansion failed: {ex}")
        return
    yield from _nonzero_against_zero(A, explicit, families, vanishing)
    yield from _orders(A, explicit, families, vanishing)
    yield from _without_cells(A, families, vanishing)
    yield from _families_against_zeros(A, families, vanishing)
    by_cell = _by_cell(c for cs in families.values() for c in cs)
    for value in explicit:
        yield from _against_vanishing(A, value)
        yield from _against_families(A, value, by_cell[value[0].pos])


def _by_cell(
    cands: Iterable[Candidate],
) -> defaultdict[tuple[Any, ...], list[Candidate]]:
    out = defaultdict(list)
    for c in cands:
        out[c.pos].append(c)
    return out


def _same_cell_twice(explicit: list[Value]) -> Findings:
    """E060. An announced value may stand beside a proved one (SPEC §2.2.1); W043 compares them. An order that the atlas
    concludes may stand beside the wider range it narrows (SPEC §2.3.2)."""
    seen: defaultdict[
        tuple[Any, ...], list[tuple[Candidate, dict[str, Any]]]
    ] = defaultdict(list)
    for c, P, it in explicit:
        key = (
            c.pos,
            it["base"]["id"],
            loc_key(c.localization),
            c.status == "announced",
        )
        for o, other in seen[key]:
            if _narrows(c, it, o, other) or _narrows(o, other, c, it):
                continue
            yield Finding(
                "E060",
                f"same cell, base and level as {o.origin_id!r}; use `supersedes`",
                P,
            )
            break
        seen[key].append((c, it))


def _narrows(
    c: Candidate, it: dict[str, Any], o: Candidate, other: dict[str, Any]
) -> bool:
    """Whether the first is the atlas's own conclusion of an order inside the wider range that the second, a source's, gives."""
    a, b = ((x.bounds or {}).get("order") for x in (c, o))
    if not (a and b and a["p"] == b["p"] and valueless(c) and valueless(o)):
        return False
    if it.get("conclusion") != "atlas" or other.get("conclusion"):
        return False
    lo, hi = a.get("log_min", 0), a.get("log_max", math.inf)
    least, most = b.get("log_min", 0), b.get("log_max", math.inf)
    return least <= lo and hi <= most and (lo, hi) != (least, most)


def _against_each_other(A: Atlas, explicit: list[Value]) -> Findings:
    """W043, W068: two values of one cell on a shared base."""
    by_cell: defaultdict[tuple[Any, ...], list[Value]] = defaultdict(list)
    for value in explicit:
        by_cell[value[0].pos].append(value)
    for group in by_cell.values():
        for i, (c, P, _) in enumerate(group):
            for other, _, _ in group[:i]:
                if not set(c.bases) & set(other.bases):
                    continue
                says = f"{other.origin_id!r} says {other.plain!r}, here {c.plain!r}; "
                if same_localization(c.localization, other.localization):
                    announced = (c.status == "announced") != (
                        other.status == "announced"
                    )
                    if (
                        announced
                        and compare_values(
                            A, c.term, c.plain, other.term, other.plain
                        )
                        == "different"
                    ):
                        yield Finding(
                            "W043",
                            says + "one of them is only announced",
                            (*P, "value"),
                        )
                elif localized_differs(A, c, other):
                    yield Finding(
                        "W068",
                        says + "they differ after localizing",
                        (*P, "value"),
                    )


def _localized_base_against_integral(
    A: Atlas, explicit: list[Value]
) -> Findings:
    """W049 (SPEC §13.41): a value on a localized base (`two_primary`, `three_primary`, `p_geq_5`, which specialize
    nothing, so W068 never meets them) against each explicit integral value of the same cell, the integral one localized
    first: `Z/720 + Z/6` agrees with a `Z/5` with 2 and 3 inverted."""
    integral: defaultdict[tuple[Any, ...], list[Candidate]] = defaultdict(list)
    for c, _, it in explicit:
        if not c.localization and it["base"]["id"] == "integral":
            integral[c.pos].append(c)
    for c, P, it in explicit:
        loc = (A.bases.get(it["base"]["id"]) or {}).get("localization")
        if not loc or not c.localization:
            continue
        for other in integral[c.pos]:
            how = compare_loc_terms(
                A,
                other.term,
                other.plain,
                None,
                c.term,
                c.plain,
                c.localization,
            )
            if how == "different":
                yield Finding(
                    "W049",
                    f"{other.origin_id!r} says {other.plain!r} integrally, here {c.plain!r} on the base "
                    f"{it['base']['id']!r}; they differ after localizing",
                    (*P, "value"),
                )


def _implication_bases(A: Atlas, d: dict[str, Any]) -> Findings:
    """E064: the base of an implication is one its entry holds over."""
    index = {e.get("id"): i for i, e in items(d, "entries")}
    for e in A.active_entries():
        base = e["base"]
        holds_over = A.applicable_bases(base, e["atlas"])
        for j, im in enumerate(e.get("implications") or []):
            at = im.get("at_base")
            if at and at in A.bases and at not in holds_over:
                yield Finding(
                    "E064",
                    f"at_base {at!r} is not a specialization of {base['id']!r} "
                    f"meeting {base.get('requires', [])}",
                    ("entries", index[e["id"]], "implications", j, "at_base"),
                )


def _nonzero_against_zero(
    A: Atlas, explicit: list[Value], families: ById, vanishing: ById
) -> Findings:
    """E094: an open value bounded `nonzero` (SPEC §2.3.1) on a cell where an entry, table cell,
    family or vanishing rule says 0, on a shared base and in the same localization."""
    family_index = {fid: i for i, fid in enumerate(A.families)}
    placed = [(c, (*P, "value")) for c, P, _ in explicit]
    placed += [
        (c, ("families", family_index[fid], "value"))
        for fid, cs in families.items()
        for c in cs
    ]
    vanish = [c for cs in vanishing.values() for c in cs]
    zeros = _by_cell(c for c in [*(c for c, _ in placed), *vanish] if c.zero)
    for c, P in placed:
        if not (c.bounds or {}).get("nonzero"):
            continue
        for z in zeros[c.pos]:
            if same_localization(z.localization, c.localization) and set(
                z.bases
            ) & set(c.bases):
                yield Finding(
                    "E094",
                    f"{c.origin_id!r} is bounded nonzero, but {z.origin_id!r} says 0 here",
                    (*P, "bounds", "nonzero"),
                )
                break


def _torsion_log(A: Atlas, c: Candidate, p: int) -> int | None:
    """log_p of the order of the p-primary torsion of a value, None where the value does not show it."""
    loc = c.localization
    if loc and (
        loc.get("kind") != "completion" or loc.get("at") != p or loc.get("eta")
    ):
        return None
    if c.term is None:
        return None
    try:
        fg = fg_form(T.normalize(c.term, A.voc))
    except T.TermError:
        return None
    if fg is None:
        return None
    n = 0
    for q in fg[1]:
        while q % p == 0:
            q //= p
            n += 1
    return n


def _same_torsion(A: Atlas, a: Candidate, b: Candidate, p: int) -> bool:
    """Whether two values speak of the same p-primary torsion: on a base in common, or one integral and
    the other on the base that is the p-primary part."""
    if set(a.bases) & set(b.bases):
        return True

    def at_p(c: Candidate) -> bool:
        return any(
            (loc := A.bases[x].get("localization") or {}).get("kind")
            == "completion"
            and loc.get("at") == p
            for x in c.bases
        )

    return ("integral" in a.bases and at_p(b)) or (
        "integral" in b.bases and at_p(a)
    )


def _power(p: int, order: dict[str, Any]) -> str:
    lo, hi = order.get("log_min", 0), order.get("log_max")
    if lo == hi:
        return f"{p}^{lo}"
    return f"at least {p}^{lo}" + ("" if hi is None else f", at most {p}^{hi}")


def _orders(
    A: Atlas, explicit: list[Value], families: ById, vanishing: ById
) -> Findings:
    """E104: the order of the p-primary torsion that an item states (`bounds.order`, SPEC §2.3.2), in itself and
    against every value and every other such order on the cell."""
    family_index = {fid: i for i, fid in enumerate(A.families)}
    placed = [(c, (*P, "value")) for c, P, _ in explicit]
    placed += [
        (c, ("families", family_index[fid], "value"))
        for fid, cs in families.items()
        for c in cs
    ]
    stated = [(c, P) for c, P in placed if (c.bounds or {}).get("order")]
    if not stated:
        return
    others = _by_cell(
        [*(c for c, _ in placed), *(c for cs in vanishing.values() for c in cs)]
    )
    for c, P in stated:
        assert c.bounds is not None
        order = c.bounds["order"]
        where = (*P, "bounds", "order")
        p, lo, hi = order["p"], order.get("log_min", 0), order.get("log_max")
        locs = [A.bases[b].get("localization") or {} for b in c.bases]
        if c.localization:
            locs.append(c.localization)
        if not T.is_prime(p):
            yield Finding("E104", f"{p} is not a prime", where)
            continue
        if hi is not None and lo > hi:
            yield Finding("E104", f"log_min {lo} is above log_max {hi}", where)
            continue
        if any(
            x and (x.get("kind"), x.get("at")) != ("completion", p)
            for x in locs
        ):
            yield Finding(
                "E104",
                f"an order at {p} on a base or a value that does not keep the {p}-primary torsion",
                where,
            )
            continue
        for o in others[c.pos]:
            if o is c or not _same_torsion(A, c, o, p):
                continue
            n = _torsion_log(A, o, p)
            if n is not None:
                if n < lo or (hi is not None and n > hi):
                    yield Finding(
                        "E104",
                        f"{c.origin_id!r} says the {p}-primary torsion has order {_power(p, order)}, "
                        f"but in {o.origin_id!r} it has order {p}^{n}",
                        where,
                    )
                continue
            other = (o.bounds or {}).get("order")
            if not other or other["p"] != p:
                continue
            top = other.get("log_max")
            if (hi is not None and other.get("log_min", 0) > hi) or (
                top is not None and lo > top
            ):
                yield Finding(
                    "E104",
                    f"{c.origin_id!r} says order {_power(p, order)}, {o.origin_id!r} says {_power(p, other)}",
                    where,
                )


def _without_cells(A: Atlas, families: ById, vanishing: ById) -> Findings:
    """W052: a family or rule that says nothing inside the display window."""
    for i, fid in enumerate(A.families):
        if not families[fid]:
            yield Finding(
                "W052",
                f"family {fid!r} has no cell in the display window",
                ("families", i),
            )
    rules = list(A.rules)
    regions = [
        r["id"]
        for r in A.rules.values()
        if r.get("kind") in ("exponent", "direct_sum", "base_change")
        and not A.region(r)
    ]
    for rid in [*regions, *(rid for rid, cs in vanishing.items() if not cs)]:
        yield Finding(
            "W052",
            f"rule {rid!r} has no cell in the display window",
            ("rules", rules.index(rid)),
        )


def _zero_speaks_of(
    zero: dict[str, Any] | None, value: dict[str, Any] | None
) -> bool:
    """Whether a rule's 0, localized as `zero`, says that a value localized as `value` is 0."""
    if zero:
        # a localized group may vanish where the integral one does not
        return same_localization(zero, value)
    # 0 is not assumed to complete at η to 0 (SPEC §13.29)
    return not (value or {}).get("eta")


def _against_vanishing(A: Atlas, value: Value) -> Findings:
    """E061: a nonzero value where a vanishing rule says 0."""
    c, P, it = value
    if c.zero:
        return
    k = KINDS[A.kind(c.atlas)]
    coords = k.coords(c.target, c.source)
    for r in A.rules.values():
        if r.get("kind") != "vanishing" or r["atlas"] != c.atlas:
            continue
        if not _zero_speaks_of(A.localization(r), c.localization):
            continue
        if it["base"]["id"] in A.applicable_bases(
            r["base"], r["atlas"]
        ) and compile_expr(r["where"], k.vanishing_names)(coords):
            yield Finding(
                "E061",
                f"nonzero value where rule {r['id']!r} says 0",
                (*P, "value"),
            )


def _certainly_nonzero(A: Atlas, c: Candidate) -> bool:
    """A value that cannot be 0: one with a summand Z, Z/n, Z_p or Q, or an integral sheaf K^MW_n, GW, W or K^M_n
    (n >= 0). Another named group may be 0 (K^(1)_2 of a field, rationally), and a rule that says so agrees with the
    name; over one field K^M_n and K^MW_n may be 0 too, and rationally W."""
    if c.zero:
        return False
    if not c.localization and (
        c.sheaf in ("GW", "W")
        or (c.level == "sheaf" and c.sheaf == "KMW")
        or (c.level == "sheaf" and c.sheaf == "KM" and (c.n or 0) >= 0)
    ):
        return True
    if c.term is None:
        return False
    try:
        nf = T.normalize(c.term, A.voc)
    except T.TermError:
        return False
    return bool(nf.rank or nf.torsion or nf.padic or nf.qrank)


def _families_against_zeros(
    A: Atlas, families: ById, vanishing: ById
) -> Findings:
    """E061, E062 for families: a nonzero value on a cell where a vanishing rule (E061), or another family at the same
    level (E062), says 0, on a shared base. One finding for each such pair, with its first cell. An open value (`?`)
    contradicts nothing (E094 has those bounded nonzero), and neither does a group that is only named
    (`_certainly_nonzero`)."""
    order = list(A.families)
    zeros: defaultdict[tuple[Any, ...], list[Candidate]] = defaultdict(list)
    for cs in [*vanishing.values(), *families.values()]:
        for z in cs:
            if z.zero:
                zeros[z.atlas, z.key].append(z)
    for fid, cs in families.items():
        clashes: defaultdict[tuple[str, str], list[Candidate]] = defaultdict(
            list
        )
        for c in cs:
            if c.status == "open_unknown" or not _certainly_nonzero(A, c):
                continue
            for z in zeros[c.atlas, c.key]:
                if z.origin == "family" and z.level != c.level:
                    continue
                if set(z.bases) & set(c.bases) and _zero_speaks_of(
                    z.localization, c.localization
                ):
                    clashes[z.origin, z.origin_id].append(c)
        for (origin, other), at in clashes.items():
            cell = ", ".join(
                f"{k}={v}" for k, v in {**at[0].target, **at[0].source}.items()
            )
            yield Finding(
                "E062" if origin == "family" else "E061",
                f"family {fid!r} says {at[0].plain!r} where {other!r} says 0, at {cell} "
                f"({len(at)} cell(s) in the window)",
                ("families", order.index(fid), "value"),
            )


def _against_families(
    A: Atlas, value: Value, families: list[Candidate]
) -> Findings:
    """E062, W063, W066, W068: a value beside the family values of its cell, on its own base."""
    c, P, it = value
    for fc in families:
        if it["base"]["id"] not in fc.bases:
            continue
        says = f"family {fc.origin_id!r} says {fc.plain!r}, here {c.plain!r}"
        code = None
        if not same_localization(fc.localization, c.localization):
            if localized_differs(A, fc, c):
                code = "W068"
                says += "; they differ after localizing"
        elif fc.zero != c.zero:
            code = "E062"
        else:
            how = compare_values(A, fc.term, fc.plain, c.term, c.plain)
            code = {"different": "W063", "incomparable": "W066"}.get(how)
        if code:
            yield Finding(code, says, (*P, "value"))


# ---- exponent rules


def check_exponents(A: Atlas, d: dict[str, Any]) -> Findings:
    """E069: a value whose p-primary part has a summand Z/p^f with f > e inside the region of an
    exponent rule `p^e` (SPEC §2.4.1). Checked against entries, table cells and family values on
    a base the rule applies to. A value completed at q has no p-part for p != q; a rule completed
    at q speaks only of q; an inverted characteristic is not checked (the prime is unknown).
    E056: a free, p-adic, ℓ-adic or rational summand inside the region of a rule with an unnamed
    bound (the groups there are torsion); checked whatever the localizations, since completing,
    rationalizing or inverting a prime keeps a torsion group torsion (or makes it 0)."""
    rules = [
        (i, r)
        for i, r in enumerate(A.rules.values())
        if r.get("kind") == "exponent"
    ]
    if not rules:
        return
    values = _explicit(A, d)
    for i, fam in items(d, "families"):
        try:
            values += [
                (c, ("families", i), fam) for c in A.family_candidates(fam)
            ]
        except (ExprError, KeyError):
            continue  # check_cells reports the expansion
    for i, r in rules:
        try:
            if (r.get("exponent") or {}).get("bound") == "unnamed":
                yield from _unnamed_bound(A, r, values)
            else:
                yield from _named_bound(A, r, values, ("rules", i))
        except ExprError:
            continue  # check_expressions reports it


def _in_region(
    A: Atlas, r: dict[str, Any], values: list[Value]
) -> list[tuple[Candidate, T.NF, Path]]:
    """The values that are terms, on a base of the rule and inside its region, in normal form."""
    k = KINDS[A.kind(r["atlas"])]
    where = compile_expr(r["where"], k.vanishing_names)
    bases = A.applicable_bases(r["base"], r["atlas"])
    out = []
    for c, P, it in values:
        if (
            c.atlas == r["atlas"]
            and it["base"]["id"] in bases
            and c.term is not None
            and where(k.coords(c.target, c.source))
        ):
            try:
                nf = T.normalize(c.term, A.voc)
            except (T.TermError, ExprError):
                continue
            out.append((c, nf, (*P, "value")))
    return out


def _at_a_prime(loc: dict[str, Any] | None) -> bool:
    """Integral, or completed at one prime; an η-completion may add η-adic summands (SPEC §13.29)."""
    return not loc or (loc.get("kind") == "completion" and not loc.get("eta"))


def _named_bound(
    A: Atlas, r: dict[str, Any], values: list[Value], RP: Path
) -> Findings:
    """E069 for one exponent rule, E050 where its exponent is negative."""
    rule_loc = A.localization(r)
    if not _at_a_prime(rule_loc):
        return
    k = KINDS[A.kind(r["atlas"])]
    negative = [
        k.group_tex(t, s)
        for t, s in A.region(r)
        if (A.exponent_of(r, t, s)[1] or 0) < 0
    ]
    if negative:
        yield Finding(
            "E050",
            f"exponent < 0 at {negative[0]}",
            (*RP, "exponent", "power"),
        )
        return
    for c, nf, P in _in_region(A, r, values):
        if not _at_a_prime(c.localization):
            continue
        try:
            primes, e = A.exponent_of(r, c.target, c.source)
        except ExprError:
            continue
        ps = primes if isinstance(primes, list) else _torsion_primes(nf, primes)
        for loc in (rule_loc, c.localization):
            if loc:
                ps = [p for p in ps if p == loc["at"]]
        for p in ps:
            f = T.p_exponent(nf, p)
            if e is not None and f > e:
                yield Finding(
                    "E069",
                    f"{c.plain!r} has the summand Z/{p**f}; rule {r['id']!r} "
                    f"says {p}^{e} kills its {p}-primary part",
                    P,
                )


def _torsion_primes(nf: T.NF, which: str) -> list[int]:
    """The primes of the known torsion of a normal form; without 2 for 'odd'."""
    top = max(nf.torsion, default=1)
    return [
        p
        for p in range(2 if which == "all" else 3, top + 1)
        if T.is_prime(p) and any(q % p == 0 for q in nf.torsion)
    ]


def _unnamed_bound(
    A: Atlas, r: dict[str, Any], values: list[Value]
) -> Findings:
    """E056 for one exponent rule with an unnamed bound (SPEC §2.4.1)."""
    for c, nf, P in _in_region(A, r, values):
        if nf.rank or nf.lrank or nf.padic or nf.qrank:
            yield Finding(
                "E056",
                f"{c.plain!r} has a summand that is not torsion; rule {r['id']!r} says "
                "some N kills every group there",
                P,
            )
