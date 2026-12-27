"""Elements and the relations between them (SPEC §13.39): element tables name the elements of a cell, relations say
how they compose. The checks here use the cells' values and the Ext tables in `data/ext/`, never the other way round:
an element table adds no value to a cell."""

from __future__ import annotations

import json
import re
from collections import defaultdict
from collections.abc import Generator
from dataclasses import replace
from functools import cache
from math import gcd
from pathlib import Path
from typing import Any

from . import terms as T
from .checks_maps import _concrete_nf
from .checks_names import _base_use, _citations, _keys, _verification, unknown
from .findings import Finding, Findings, items
from .kinds import cell_key
from .model import Atlas

# Per atlas, each element name with its cell key and degree, and its Adams filtration.
Index = dict[str, dict[str, tuple[tuple[Any, ...], int | None]]]

EXT_DIR = Path(__file__).resolve().parents[2] / "data" / "ext"

# The degree an element sits in, for the atlases where composition and Toda brackets add degrees: the stem
# (classical), or the stem and the weight (motivic and C2-equivariant stable). Elsewhere no degree is checked.
STEM: dict[str, Any] = {
    "classical_stable": lambda s, t: (s["k"],),
    "classical_unstable": lambda s, t: (s["i"] - t["n"],),
    "motivic_stable": lambda s, t: (s["s"], s["w"]),
    "c2_stable": lambda s, t: (s["s"], s["w"]),
}
# Ext tables speak about the stable stems only; a detecting class is looked up for these atlases.
EXT_KINDS = ("classical_stable", "motivic_stable")
# How many degrees a relation adds beyond the sum of its terms: a Toda bracket <a, b, c> lies one stem above.
SHIFT = {"product": 0, "hidden_extension": 0, "toda_bracket": 1}
ZERO = "0"
TERMS = re.compile(r"\+(?![^()]*\))")
# Multiplication by 2 in a hidden extension: degree 0, detected by h0 in filtration 1.
TWO = "2"


@cache
def ext_rows(name: str) -> dict[str, list[tuple[int, ...]]] | None:
    """The classes of `data/ext/<name>.json` by name: their (stem, f) or (stem, f, w); None if there is no such table."""
    path = EXT_DIR / f"{name}.json"
    if not path.is_file():
        return None
    d = json.loads(path.read_text(encoding="utf-8"))
    cols = d["columns"]
    out: dict[str, list[tuple[int, ...]]] = defaultdict(list)
    for row in d["rows"]:
        r = dict(zip(cols, row, strict=True))
        if r.get("name"):
            f = r["f"] if "f" in r else r["filtration"]
            deg = (r["stem"], f) + ((r["w"],) if "w" in r else ())
            out[str(r["name"])].append(deg)
    return dict(out)


def _degree(kind: str, el: dict[str, Any]) -> tuple[int, ...] | None:
    f = STEM.get(kind)
    try:
        return f(el.get("source") or {}, el.get("target") or {}) if f else None
    except KeyError:  # index names that do not fit the atlas: E025
        return None


def _names(el: dict[str, Any]) -> list[str]:
    return [str(el.get("name")), *(str(a) for a in el.get("aliases") or [])]


def check_elements(A: Atlas, d: dict[str, Any]) -> Findings:
    yield from _element_tables(A, d)
    index = yield from _index(A, d)
    yield from _suspensions(A, d, index)
    yield from _boundaries(A, d, index)
    yield from _realizations(A, d, index)
    yield from _bases_against_values(A, d)
    for i, r in items(d, "relations"):
        yield from _relation(A, r, index, ("relations", i))


def _element_tables(A: Atlas, d: dict[str, Any]) -> Findings:
    """References, bases, index names; E099 for a detecting class that is not where the element is."""
    for i, tb in items(d, "element_tables"):
        P = ("element_tables", i)
        atlas = tb.get("atlas")
        if atlas not in A.atlases:
            yield from unknown(A, "atlas", atlas, (*P, "atlas"))
            continue
        yield from _base_use(A, tb.get("base") or {}, atlas, P)
        yield from _citations(A, tb.get("citations"), P)
        yield from _verification(tb, P)
        kind = A.kind(atlas)
        out = {
            (n, n + row["k"]): (*P, "left_out", r)
            for r, row in enumerate(tb.get("left_out") or [])
            for n in row["n"]
        }
        for j, el in enumerate(tb.get("elements") or []):
            Q = (*P, "elements", j)
            cell = (
                (el.get("target") or {}).get("n"),
                (el.get("source") or {}).get("i"),
            )
            if cell in out:
                yield Finding(
                    "E106", f"{el.get('name')!r} is in a group left out", Q
                )
            yield from _keys(A, atlas, el, Q)
            yield from _citations(A, el.get("citations"), Q)
            yield from _detected(kind, tb, el, Q)


def _detected(
    kind: str, tb: dict[str, Any], el: dict[str, Any], P: tuple[Any, ...]
) -> Findings:
    det = el.get("detected_by")
    if not det:
        return
    name = det.get("ext") or tb.get("ext")
    if kind not in EXT_KINDS or not name:
        yield Finding(
            "E099",
            f"{el.get('name')!r}: a detecting class needs a stable atlas and an Ext table (`ext`)",
            (*P, "detected_by"),
        )
        return
    rows = ext_rows(str(name))
    if rows is None:
        yield Finding(
            "E099", f"no Ext table data/ext/{name}.json", (*P, "detected_by")
        )
        return
    cls = str(det.get("class"))
    deg = _degree(kind, el)
    if not deg:
        return
    places = rows.get(cls, [])
    want_f = el.get("filtration")
    ok = [
        p
        for p in places
        if p[0] == deg[0]
        and (want_f is None or p[1] == want_f)
        and (len(deg) < 2 or len(p) < 3 or p[2] == deg[1])
    ]
    if not ok:
        where = ", ".join(str(p) for p in places) or "nowhere"
        yield Finding(
            "E099",
            f"{el.get('name')!r} in degree {deg} (filtration {want_f}) is not detected by {cls!r} of {name}:"
            f" that class sits at {where}",
            (*P, "detected_by"),
        )


def _index(A: Atlas, d: dict[str, Any]) -> Generator[Finding, None, Index]:
    """Per atlas, each element name or alias with its degree; E102 for one name in two cells."""
    index: Index = defaultdict(dict)
    for i, tb in items(d, "element_tables"):
        atlas = tb.get("atlas")
        if atlas not in A.atlases:
            continue
        kind = A.kind(atlas)
        for j, el in enumerate(tb.get("elements") or []):
            key = (
                cell_key(el.get("target") or {}, el.get("source") or {}),
                _degree(kind, el),
            )
            for name in _names(el):
                # where degrees do not add (the Lie groups), a name is one per group: SU(3) and SU(4) share names
                n = name if kind in STEM else f"{name} {el.get('target')}"
                seen = index[atlas].get(n)
                if seen is not None and seen[0] != key:
                    yield Finding(
                        "E102",
                        f"element {n!r} of {atlas} names two cells",
                        ("element_tables", i, "elements", j, "name"),
                    )
                elif seen is None or seen[1] is None:
                    index[atlas][n] = (key, el.get("filtration"))
    return index


def combination(text: str, names: dict[str, Any]) -> list[tuple[int, str]]:
    """'2\\\\nu_5' as [(2, '\\\\nu_5')], a sum as its terms, '0' as []; a text that is itself a name counts once.
    A name that is a sum stands in parentheses."""
    if text == ZERO:
        return []
    out = []
    for term in [text] if text in names else TERMS.split(text):
        digits = (
            0 if term in names else len(term) - len(term.lstrip("0123456789"))
        )
        out.append((int(term[:digits] or 1), term[digits:].strip()))
    return out


def _suspensions(A: Atlas, d: dict[str, Any], index: Index) -> Findings:
    """The suspension of an element: E100 for a name no element table has, E101 when it does not lie one sphere up."""
    for i, tb in items(d, "element_tables"):
        names = index.get(str(tb.get("atlas")), {})
        for j, el in enumerate(tb.get("elements") or []):
            P = ("element_tables", i, "elements", j, "suspends_to")
            n = (el.get("target") or {}).get("n")
            k = (el.get("source") or {}).get("i")
            for _, name in combination(str(el.get("suspends_to", ZERO)), names):
                if name not in names:
                    yield Finding(
                        "E100", f"no element {name!r} in an element table", P
                    )
                elif (
                    n is None
                    or k is None
                    or names[name][0][0] != cell_key({"n": n + 1}, {"i": k + 1})
                ):
                    yield Finding(
                        "E101", f"{name!r} does not lie one suspension above", P
                    )


INDEX = re.compile(r"_(?:\{(\d+)\}|(\d))")


def shifted(name: str, by: int) -> str:
    """The name on another sphere: every index of '\\nu_5\\eta_8' plus 1 is '\\nu_6\\eta_9'."""

    def one(m: re.Match[str]) -> str:
        n = int(m[1] or m[2]) + by
        return f"_{n}" if 0 <= n < 10 else f"_{{{n}}}"

    return INDEX.sub(one, name)


def on_sphere(
    name: str, cells: dict[str, tuple[int, int, bool]]
) -> tuple[int, int] | None:
    """(n, i) of an element of pi_i(S^n): iota_n, a row of the tables, or the suspension of a row that is stable already, which the
    tables do not repeat. `cells` has for each row its n, its i and whether it is stable."""
    if m := re.fullmatch(r"\\iota_(?:\{(\d+)\}|(\d))", name):
        n = int(m[1] or m[2])
        return n, n
    if name in cells:
        return cells[name][:2]
    for by in range(1, 40):
        row = cells.get(shifted(name, -by))
        if row and row[2]:
            return row[0] + by, row[1] + by
    return None


def _boundaries(A: Atlas, d: dict[str, Any], index: Index) -> Findings:
    """The map Delta and the composites: E100 for an unknown element, E101 when the spheres do not fit."""
    for i, tb in items(d, "element_tables"):
        lists = [(f, tb.get(f) or []) for f in ("boundary", "composites")]
        if not any(rows for _, rows in lists):
            continue
        names = index.get(str(tb.get("atlas")), {})
        cells = {
            n: (
                e["target"]["n"],
                e["source"]["i"],
                not e.get("suspends_to")
                and e["target"]["n"] >= e["source"]["i"] - e["target"]["n"] + 2,
            )
            for t in d["element_tables"]
            if (t.get("atlas"), t.get("base"))
            == (tb.get("atlas"), tb.get("base"))
            for e in t.get("elements") or []
            for n in _names(e)
        }
        for field, rows in lists:
            for j, r in enumerate(rows):
                P = ("element_tables", i, field, j)
                yield from _keys(A, str(tb["atlas"]), r, P)
                n, k = r["target"].get("n"), r["source"].get("i")
                if n is None or k is None:  # E025
                    continue
                of = [r["of"]] if field == "boundary" else r["of"]
                at = [on_sphere(str(x), cells) for x in of]
                for x, place in zip(of, at, strict=True):
                    if place is None:
                        yield Finding("E100", f"no element {x!r}", P)
                if None not in at:
                    want = (
                        [(2 * n + 1, k + 2)]
                        if field == "boundary"
                        else [(n, at[1][0]), (at[0][1], k)]  # type: ignore[index]
                    )
                    if at != want:
                        yield Finding(
                            "E101", f"{of} lies in {at}, not in {want}", P
                        )
                for _, name in combination(str(r["equals"]), names):
                    if name not in names:
                        yield Finding("E100", f"no element {name!r}", P)
                    elif names[name][0][0] != cell_key({"n": n}, {"i": k}):
                        yield Finding(
                            "E101", f"{name!r} is not in pi_{k}(S^{n})", P
                        )


def _realized_in(A: Atlas, atlas: Any) -> str:
    """The atlas that complex realization maps this one to; '' for none."""
    return next(
        (
            str(m["to"])
            for m in A.maps.values()
            if m["kind"] == "complex_betti" and m["from"] == atlas
        ),
        "",
    )


def _realizations(A: Atlas, d: dict[str, Any], index: Index) -> Findings:
    """The complex realization of an element: E100 for a name the target atlas does not have, E101 for another stem."""
    for i, tb in items(d, "element_tables"):
        names = index.get(_realized_in(A, tb.get("atlas")), {})
        for j, el in enumerate(tb.get("elements") or []):
            P = ("element_tables", i, "elements", j, "realizes_to")
            for _, name in combination(str(el.get("realizes_to", ZERO)), names):
                if name not in names:
                    yield Finding(
                        "E100", f"no element {name!r} to realize to", P
                    )
                elif names[name][0][1] != ((el.get("source") or {}).get("s"),):
                    yield Finding("E101", f"{name!r} lies in another stem", P)
            if "tau_torsion" in el:
                yield from _tau_torsion(
                    _realized_in(A, tb.get("atlas")),
                    el,
                    (*P[:-1], "tau_torsion"),
                )


def _tau_torsion(to: str, el: dict[str, Any], P: tuple[Any, ...]) -> Findings:
    """E101 for a `tau_torsion` that cannot be: the element is in no basis, there is no realization, it realizes to
    something else than 0, or its last multiple that is not 0 lies where realization is injective, w <= s/2 + 1."""
    name = repr(el.get("name"))
    at = el.get("source") or {}
    if not el.get("basis"):
        yield Finding("E101", f"tau_torsion of {name}: no basis element", P)
    if not to or "s" not in at or "w" not in at:
        yield Finding(
            "E101", f"tau_torsion of {name}: the atlas has no realization", P
        )
        return
    if el.get("realizes_to") != ZERO:
        yield Finding(
            "E101", f"a power of tau kills {name}, so it realizes to 0", P
        )
    last = at["w"] - el["tau_torsion"] + 1
    if 2 * (last - 1) <= at["s"]:
        yield Finding(
            "E101",
            f"tau_torsion of {name}: the multiple in weight {last} is not 0, but realizes to 0 where realization is injective",
            P,
        )


def _tau_multiples(
    A: Atlas, d: dict[str, Any], tb: dict[str, Any], el: dict[str, Any]
) -> list[dict[str, Any]]:
    """The cells of the window below a basis element x in which tau^k x belongs to the basis too: all of them if x
    realizes to a basis element, none if it realizes to a multiple of one or to 0 (SPEC §13.39). An element that realizes
    to 0 may have a few such multiples, those by tau^k with k < `tau_torsion`."""
    if (tb.get("base") or {}).get("id") == "R":  # no tau in pi_{0,-1}
        return []
    to = _realized_in(A, tb["atlas"])
    at = el["source"]
    if to and "tau_torsion" in el:
        return [
            s
            for _, s in A.window(tb["atlas"])
            if s["s"] == at["s"] and 0 < at["w"] - s["w"] < el["tau_torsion"]
        ]
    if not to or not any(
        el.get("realizes_to") in _names(e) and e.get("basis")
        for t in d["element_tables"]
        if t.get("atlas") == to
        for e in t.get("elements") or []
    ):
        return []
    return [
        s
        for _, s in A.window(tb["atlas"])
        if s["s"] == at["s"] and s["w"] < at["w"]
    ]


def _below(
    A: Atlas, d: dict[str, Any], tb: dict[str, Any], el: dict[str, Any]
) -> dict[str, Any]:
    """The row for the multiples of x by tau in the window: with the order of the element that x realizes to, where that is
    a smaller one (4 for tau{tau g^2}, although {tau g^2} has order 8)."""
    order = el.get("order")
    for t in d["element_tables"]:
        if t.get("atlas") != _realized_in(A, tb["atlas"]):
            continue
        for e in t.get("elements") or []:
            if (
                el.get("realizes_to") in _names(e)
                and isinstance(order, int)
                and isinstance(e.get("order"), int)
            ):
                return {**el, "order": gcd(order, e["order"])}
    return el


def _values(
    A: Atlas, table: Any, atlas: str, ck: tuple[Any, ...], base: str, loc: Any
) -> list[T.NF]:
    """The concrete values an element table is checked against: the cell's integral value and, for a table completed at
    p, every value completed at the same p."""
    gvs = [A.group_value(table, atlas, ck, base)]
    out = [nf for gv in gvs if (nf := _concrete_nf(A, gv)) is not None]
    if not loc or loc.get("kind") != "completion":
        return out
    out = [x for nf in out if (x := T.localize(nf, int(loc["at"]))) is not None]
    slot = table.get((atlas, ck, "sections")) or {"cands": []}
    for c in slot["cands"]:
        at = c.localization or {}
        if base in c.bases and (at.get("kind"), at.get("at")) == (
            "completion",
            loc["at"],
        ):
            term = {"cand": replace(c, localization=None), "plain": c.plain}
            nf = _concrete_nf(A, term)
            if nf is not None:
                out.append(nf)
    return out


def _bases_against_values(A: Atlas, d: dict[str, Any]) -> Findings:
    """E098: where an element table says its rows of a cell are a basis (the cell is the direct sum of the cyclic
    groups they generate), their orders give the cell's value. Checked against an integral, concrete value over the
    table's base; for a table completed at p, against the p-completion of that value and the values completed at p."""
    bases: dict[
        tuple[Any, ...], list[tuple[dict[str, Any], tuple[Any, ...]]]
    ] = defaultdict(list)
    for i, tb in items(d, "element_tables"):
        if tb.get("atlas") not in A.atlases:
            continue
        for j, el in enumerate(tb.get("elements") or []):
            if not el.get("basis"):
                continue
            multiples = _tau_multiples(A, d, tb, el)
            below = _below(A, d, tb, el) if multiples else el
            for source, row in [
                (el.get("source") or {}, el),
                *((s, below) for s in multiples),
            ]:
                key = (
                    tb["atlas"],
                    cell_key(el.get("target") or {}, source),
                    (tb.get("base") or {}).get("id"),
                    json.dumps(tb.get("localization"), sort_keys=True),
                    i,
                )
                bases[key].append((row, ("element_tables", i, "elements", j)))
    if not bases:
        return
    table = A.table()
    for (atlas, ck, base, loc, _table), rows in bases.items():
        loc_d = json.loads(loc)
        want = _orders_nf(
            [el.get("order") for el, _ in rows],
            loc_d.get("at") if loc_d else None,
        )
        if want is None:
            continue
        for nf in _values(A, table, atlas, ck, str(base), loc_d):
            if (want.rank, want.torsion, want.padic) != (
                nf.rank,
                nf.torsion,
                nf.padic,
            ):
                names = ", ".join(str(el.get("name")) for el, _ in rows)
                yield Finding(
                    "E098",
                    f"the basis {names} has orders {T.nf_plain(want)}, the value of {ck} is {T.nf_plain(nf)}",
                    rows[0][1],
                )
                break


def _orders_nf(orders: list[Any], p: Any) -> T.NF | None:
    """The group generated freely by cyclic summands of these orders ('infinite' for Z), completed at p if given."""
    rank, torsion = 0, []
    for o in orders:
        if o == "infinite":
            rank += 1
        elif isinstance(o, int) and o >= 2:
            torsion += list(T.prime_powers(o))
        else:
            return None
    nf = T.NF(rank=rank, torsion=tuple(sorted(torsion)))
    return T.localize(nf, int(p)) if p else nf


def _relation(
    A: Atlas,
    r: dict[str, Any],
    index: Index,
    P: tuple[Any, ...],
) -> Findings:
    """References; E100 for a name no element table of the atlas has; E101 when the degrees do not add up, or a
    product has a lower Adams filtration than its factors together."""
    atlas = r.get("atlas")
    if atlas not in A.atlases:
        yield from unknown(A, "atlas", atlas, (*P, "atlas"))
        return
    yield from _base_use(A, r.get("base") or {}, atlas, P)
    yield from _citations(A, r.get("citations"), P)
    yield from _verification(r, P)
    known = index.get(atlas, {})
    terms = [str(x) for x in r.get("of") or []]
    equals = str(r.get("equals", ZERO))
    known = {**known, TWO: (((), None), 1)}
    missing = [n for n in [*terms, equals] if n != ZERO and n not in known]
    for n in missing:
        yield Finding(
            "E100", f"no element {n!r} in an element table of {atlas}", P
        )
    if missing or equals == ZERO:
        return
    target = known[equals][0][1]
    if target is None:
        return
    degs = [(0,) * len(target) if n == TWO else known[n][0][1] for n in terms]
    if any(x is None for x in degs):
        return
    total = tuple(sum(x[k] for x in degs) for k in range(len(target)))
    shift = SHIFT.get(str(r.get("kind")), 0)
    total = (total[0] + shift, *total[1:])
    if total != target:
        yield Finding(
            "E101",
            f"{r.get('kind')} of {', '.join(terms)} lies in degree {total}, {equals} in {target}",
            P,
        )
    fs = [known[n][1] for n in terms]
    f_eq = known[equals][1]
    if (
        r.get("kind") == "product"
        and f_eq is not None
        and None not in fs
        and f_eq < sum(fs)  # type: ignore[arg-type]
    ):
        yield Finding(
            "E101",
            f"the product of {', '.join(terms)} has filtration at least {sum(fs)}, {equals} has {f_eq}",  # type: ignore[arg-type]
            P,
        )
