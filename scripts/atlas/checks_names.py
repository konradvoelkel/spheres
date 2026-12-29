"""Checks of names: ids are unique, and whatever an item names (a base, a reference, a cell, another item) exists
and fits (SPEC §3.1 and §13). In all of them `A` is the atlas and `P` the path of the checked part in the data."""

from __future__ import annotations

import re
from collections.abc import Iterator
from itertools import pairwise
from typing import Any

from .expr import ExprError
from .findings import ITEM_LISTS, Finding, Findings, Path, items
from .kinds import KINDS, MAPS
from .model import Atlas
from .values import levels_of

# What an item can name: the code of a finding about an unknown one, and where `Atlas` has the known ones.
NAMED = {
    "base": ("E010", "bases"),
    "requirement": ("E011", "requirements"),
    "technique": ("E012", "techniques"),
    "technique category": ("E013", "categories"),
    "reference": ("E014", "references"),
    "map": ("E015", "maps"),
    "sheaf": ("E016", "sheaves"),
    "entry": ("E017", "entries"),
    "family": ("E018", "families"),
    "rule": ("E018", "rules"),
    "table": ("E018", "tables"),
    "atlas": ("E023", "atlases"),
}


def unknown(A: Atlas, what: str, name: Any, path: Path) -> Findings:
    """A finding if the atlas has no `what` of that name."""
    code, known = NAMED[what]
    if name not in getattr(A, known):
        yield Finding(code, f"unknown {what} {name!r}", path)


def _all_known(A: Atlas, what: str, names: Any, P: Path) -> Findings:
    """`unknown` for each name of a list."""
    for j, name in enumerate(names or []):
        yield from unknown(A, what, name, (*P, j))


def _all_refs_known(A: Atlas, cits: Any, P: Path) -> Findings:
    """`unknown` for the reference of each part of a list of citations."""
    for j, c in enumerate(cits or []):
        yield from unknown(A, "reference", c.get("ref"), (*P, j, "ref"))


# ---- ids and titles


def check_ids(d: dict[str, Any]) -> Findings:
    seen: dict[str, str] = {}
    for key in (
        *ITEM_LISTS,
        "map_rules",
        "sequences",
        "notes",
        "problems",
        "errata",
        "element_tables",
        "real_forms",
        "relations",
    ):
        for i, it in items(d, key):
            iid = str(it.get("id"))
            if iid in seen:
                yield Finding(
                    "E020",
                    f"id {iid!r} already used in {seen[iid]}",
                    (key, i, "id"),
                )
            else:
                seen[iid] = key
    for key in ("references", "atlases"):
        yield from _repeated_ids(d, key, (key,))
    vocabularies = d.get("vocabularies") or {}
    for key in vocabularies:
        yield from _repeated_ids(vocabularies, key, ("vocabularies", key))


def _repeated_ids(d: dict[str, Any], key: str, P: Path) -> Findings:
    seen = set()
    for i, it in items(d, key):
        iid = it.get("id")
        if iid in seen:
            yield Finding("E020", f"duplicate id {iid!r}", (*P, i, "id"))
        seen.add(iid)


_MATH = re.compile(r"\$[^$]*\$")
# Mathematics outside $…$ in a title: a symbol with a sub- or superscript (π_i, S^n, Z/3)^2, η_j) shows as raw TeX where
# titles are typeset (UX review 2026-12-07: "π_{n+3}(S^n) ≅ Z/24" in "Results used here"). Identifiers such as
# TOPALG_5 or min_res are not matched.
_RAW_TEX = re.compile(r"(?:(?<![A-Za-z_])[πSΩηαβ]|\)|\\[a-zA-Z]+)[_^]")


def check_titles(d: dict[str, Any]) -> Findings:
    """W092: a title with mathematics outside $…$."""
    for key, listed in d.items():
        if not isinstance(listed, list):
            continue
        for i, it in items(d, key):
            title = it.get("title")
            if isinstance(title, str) and _RAW_TEX.search(_MATH.sub("", title)):
                yield Finding(
                    "W092",
                    "mathematics outside $…$ in the title",
                    (key, i, "title"),
                )


# ---- sources: citations, verification, quotations


def _citations(A: Atlas, cits: Any, P: Path) -> Findings:
    yield from _all_refs_known(A, cits, (*P, "citations"))


def _verification(it: dict[str, Any], P: Path) -> Findings:
    v = it.get("verification") or {}
    if v.get("level") == "citation_checked" and not (
        v.get("by") and v.get("date")
    ):
        yield Finding(
            "E045",
            "verification level 'citation_checked' needs `by` and `date`",
            (*P, "verification"),
        )


def _sources(A: Atlas, it: dict[str, Any], P: Path) -> Findings:
    yield from _citations(A, it.get("citations"), P)
    yield from _verification(it, P)


SUMMARY_WORDS, NOTE_WORDS, QUOTE_WORDS, QUOTES = 90, 160, 15, 2
EXAMPLE_WORDS = 120
_QUOTE = re.compile(r"“([^”]*)”|\"([^\"]*)\"")


def _words(s: str) -> int:
    return len(_MATH.sub("M", s).split())


def _quotations(text: str) -> list[str]:
    return [a or b for a, b in _QUOTE.findall(text)]


def _quotes(text: str | None, P: Path) -> Findings:
    """E046 for a field that may quote: every quotation at most QUOTE_WORDS words."""
    for q in _quotations(text or ""):
        if _words(q) > QUOTE_WORDS:
            yield Finding(
                "E046",
                f"quotation of {_words(q)} words (at most {QUOTE_WORDS}): {q[:40]}…",
                P,
            )


def _brief(text: str, limit: int, P: Path) -> Findings:
    """E046: a technique summary, a note or a statement is brief and quotes its sources only in short passages."""
    if _words(text) > limit:
        yield Finding(
            "E046", f"text has {_words(text)} words (at most {limit})", P
        )
    quoted = len(_quotations(text))
    if quoted > QUOTES:
        yield Finding(
            "E046", f"text has {quoted} quotations (at most {QUOTES})", P
        )
    yield from _quotes(text, P)


def _located(cits: Any, P: Path) -> Findings:
    """E046: beside such a text, each citation says where."""
    for j, c in enumerate(cits or []):
        if not c.get("locator"):
            yield Finding("E046", "citation without a locator", (*P, j))


def _all_citations(
    d: dict[str, Any],
) -> Iterator[tuple[Path, dict[str, Any], list[Any]]]:
    """(path of the citations list, its item, the list) for every list of citations an item has:
    its own, its implications', its table cells'."""
    for key in (*ITEM_LISTS, "map_rules", "sequences", "notes"):
        for i, it in items(d, key):
            yield (key, i, "citations"), it, it.get("citations") or []
            for part in ("implications", "cells"):
                if part == "cells" and key != "tables":
                    continue
                for j, x in enumerate(it.get(part) or []):
                    yield (
                        (key, i, part, j, "citations"),
                        it,
                        x.get("citations") or [],
                    )


def check_citation_roles(d: dict[str, Any]) -> Findings:
    """SPEC §13.10. E088: a citation marked both `transcribed_from` and `second_hand` (the source
    the values were read off has been read). E089: an item at `citation_checked` whose own
    citations are all second hand (an attribution taken at second hand never raises the level).
    E091: a citation of a reference marked `not_seen` (no version of it was read) that is not
    `second_hand`."""
    unseen = {r["id"] for r in d.get("references") or [] if r.get("not_seen")}
    for P, it, cits in _all_citations(d):
        for j, c in enumerate(cits):
            if c.get("ref") in unseen and not c.get("second_hand"):
                yield Finding(
                    "E091",
                    f"{c.get('ref')!r} is marked not_seen, so this citation is second hand",
                    (*P, j),
                )
            if c.get("second_hand") and c.get("role") == "transcribed_from":
                yield Finding(
                    "E088",
                    f"{c.get('ref')!r} is what the values were transcribed from, "
                    "so it was read: not second hand",
                    (*P, j),
                )
        own = len(P) == 3
        level = (it.get("verification") or {}).get("level")
        if (
            own
            and level == "citation_checked"
            and cits
            and all(c.get("second_hand") for c in cits)
        ):
            yield Finding(
                "E089",
                "citation_checked, but every citation is second hand",
                (*P[:2], "verification", "level"),
            )


# ---- cells

SIDES = ("target", "source")


def _keys(
    A: Atlas,
    atlas: str,
    it: dict[str, Any],
    P: Path,
    sides: tuple[str, ...] = SIDES,
) -> Findings:
    """E025: the index names of a cell are those of the atlas kind."""
    kind = A.kind(atlas)
    for side in sides:
        have, want = it.get(side) or {}, getattr(KINDS[kind], side)
        if set(have) != set(want):
            yield Finding(
                "E025",
                f"{side} keys {sorted(have)} do not fit {kind} (want {list(want)})",
                (*P, side),
            )


def _sphere_keys(A: Atlas, atlas: str, it: dict[str, Any], P: Path) -> Findings:
    """A note about a sphere (no `source`): the atlas has one page per sphere, and the target names its indices."""
    kind = A.kind(atlas)
    if KINDS[kind].paged or kind == "classical_unstable":
        yield from _keys(A, atlas, it, P, sides=("target",))
    else:
        yield Finding(
            "E025",
            f"{atlas} has no sphere pages: a note about it needs a source",
            (*P, "source"),
        )


def outside(
    A: Atlas, atlas: str, t: dict[str, Any], s: dict[str, Any], P: Path
) -> Findings:
    """E030, E032: a cell is valid for its atlas kind and inside the display window."""
    k = KINDS[A.kind(atlas)]
    if not k.valid(t, s):
        yield Finding(
            "E030",
            f"{k.group_tex(t, s)} is outside the valid range of {A.kind(atlas)}",
            (*P, "source"),
        )
    elif not A.in_window(atlas, t, s):
        yield Finding(
            "E032",
            f"{k.group_tex(t, s)} is outside the display window of {atlas}",
            (*P, "source"),
        )


def _about_cell(A: Atlas, c: dict[str, Any], P: Path) -> Findings:
    """A cell named by an erratum: known atlas, its index names, a valid cell inside the display window. Without
    `target` in an atlas whose cells have one, it means every target, and some window cell must have that source."""
    atlas = c.get("atlas")
    if atlas not in A.atlases:
        yield from unknown(A, "atlas", atlas, (*P, "atlas"))
        return
    s = dict(c.get("source") or {})
    every_target = "target" not in c and KINDS[A.kind(atlas)].target
    misfits = list(
        _keys(A, atlas, c, P, ("source",) if every_target else SIDES)
    )
    if misfits:
        yield from misfits
    elif not every_target:
        yield from outside(A, atlas, dict(c.get("target") or {}), s, P)
    elif not any(src == s for _, src in A.window(atlas)):
        yield Finding(
            "E032",
            f"no cell with source {s} in the display window of {atlas}",
            (*P, "source"),
        )


# ---- vocabularies and atlases


def check_vocab(A: Atlas, d: dict[str, Any]) -> Findings:
    v = d.get("vocabularies") or {}
    for i, b in items(v, "bases"):
        yield from _base(A, b, ("vocabularies", "bases", i))
    for i, a in items(d, "atlases"):
        yield from _atlas(A, a, ("atlases", i))
    for i, t in items(v, "techniques"):
        yield from _technique(A, t, ("vocabularies", "techniques", i))
    for i, m in items(v, "maps"):
        yield from _map(A, m, ("vocabularies", "maps", i))
    for i, sh in items(v, "sheaves"):
        yield from _sheaf(A, sh, ("vocabularies", "sheaves", i))


def _cyclic(A: Atlas, bid: str) -> bool:
    """Whether a base specializes itself, through others or not."""
    seen, todo = {bid}, [bid]
    while todo:
        for parent in A.bases.get(todo.pop(), {}).get("specializes") or []:
            if parent == bid:
                return True
            if parent in A.bases and parent not in seen:
                seen.add(parent)
                todo.append(parent)
    return False


def _base(A: Atlas, b: dict[str, Any], P: Path) -> Findings:
    for j, parent in enumerate(b.get("specializes") or []):
        if parent not in A.bases:
            yield Finding(
                "E022",
                f"base {b['id']!r} specializes unknown base {parent!r}",
                (*P, "specializes", j),
            )
    if _cyclic(A, b["id"]):
        yield Finding(
            "E022", f"base {b['id']!r} is in a specialization cycle", P
        )


def _atlas(A: Atlas, a: dict[str, Any], P: Path) -> Findings:
    bases = a.get("bases") or []
    yield from _all_known(A, "base", bases, (*P, "bases"))
    base = a.get("default_base")
    if base is not None and base not in bases:
        yield Finding(
            "E024",
            f"default_base {base!r} is not a base of atlas {a.get('id')!r}",
            (*P, "default_base"),
        )
    target = a.get("default_target")
    if target is not None and set(target) != set(KINDS[a["kind"]].target):
        yield Finding(
            "E025",
            f"default_target keys {sorted(target)} do not fit kind {a['kind']}",
            (*P, "default_target"),
        )


def _technique(A: Atlas, t: dict[str, Any], P: Path) -> Findings:
    yield from unknown(
        A, "technique category", t.get("category"), (*P, "category")
    )
    yield from _all_known(
        A, "reference", t.get("references"), (*P, "references")
    )
    for key, limit in (("summary", SUMMARY_WORDS), ("example", EXAMPLE_WORDS)):
        part = t.get(key)
        if part:
            SP: Path = (*P, key)
            yield from _sources(A, part, SP)
            yield from _brief(part.get("text") or "", limit, (*SP, "text"))
            yield from _located(part.get("citations"), (*SP, "citations"))


def _map(A: Atlas, m: dict[str, Any], P: Path) -> Findings:
    for side in ("from", "to"):
        yield from unknown(A, "atlas", m.get(side), (*P, side))
    if m.get("from") in A.atlases and m.get("to") in A.atlases:
        yield from _map_ends(A, m, P)
    yield from _sources(A, m, P)


def _map_ends(A: Atlas, m: dict[str, Any], P: Path) -> Findings:
    """E026, E024: the map is defined between the kinds of its atlases, and `to_base` is a base of the target."""
    fk, tk = A.kind(m["from"]), A.kind(m["to"])
    hit = MAPS.get((m["kind"], fk))
    if hit is None or hit[0] != tk:
        yield Finding(
            "E026", f"{m['kind']} from {fk} to {tk} is not defined", P
        )
    base, bases = m.get("to_base"), A.atlas_bases(m["to"])
    if base == "same":
        if set(A.map_bases(m)) - set(bases):
            yield Finding(
                "E024",
                "to_base 'same' needs every source base in the target atlas",
                (*P, "to_base"),
            )
    elif base not in bases:
        yield Finding(
            "E024",
            f"to_base {base!r} is not a base of atlas {m['to']!r}",
            (*P, "to_base"),
        )


def _sheaf(A: Atlas, sh: dict[str, Any], P: Path) -> Findings:
    for j, n in enumerate(sh.get("normalize") or []):
        NP: Path = (*P, "normalize", j)
        yield from unknown(A, "sheaf", n.get("to"), (*NP, "to"))
        if n.get("ref"):
            yield from unknown(A, "reference", n["ref"], (*NP, "ref"))
    for j, ev in enumerate(sh.get("evaluations") or []):
        EP: Path = (*P, "evaluations", j)
        yield from unknown(A, "base", ev.get("base"), (*EP, "base"))
        yield from _sources(A, ev, EP)


# ---- what the items name

# SPEC §13.27: an effort whose own claims nobody has audited yet; what rests on it stays unverified (E093).
AUDITED_EFFORT = ("in_mathlib", "project_complete")


def check_refs(A: Atlas, d: dict[str, Any]) -> Findings:
    efforts = {
        str(ef.get("id")): ef.get("status") for _, ef in items(d, "efforts")
    }
    for key in ITEM_LISTS:
        for i, it in items(d, key):
            if it.get("atlas") in A.atlases:
                yield from _item(A, key, it, efforts, (key, i))
            else:
                yield from unknown(
                    A, "atlas", it.get("atlas"), (key, i, "atlas")
                )
    for i, e in items(d, "entries"):
        yield from _entry(A, e, ("entries", i))
    for i, n in items(d, "notes"):
        yield from _note(A, n, ("notes", i))
    for i, pr in items(d, "problems"):
        yield from _problem(A, pr, ("problems", i))
    for i, er in items(d, "errata"):
        yield from _erratum(A, er, ("errata", i))
    yield from _efforts(A, d)
    for i, r in items(d, "map_rules"):
        yield from _map_rule(A, r, ("map_rules", i))
    for i, q in items(d, "sequences"):
        yield from _sequence(A, q, ("sequences", i))


def _base_use(
    A: Atlas, base: dict[str, Any], atlas: str | None, P: Path
) -> Findings:
    if base.get("id") not in A.bases:
        yield from unknown(A, "base", base.get("id"), (*P, "base", "id"))
    elif atlas in A.atlases and not A.applicable_bases(base, atlas):
        yield Finding(
            "E024",
            f"base {base['id']!r} is not used by atlas {atlas!r}",
            (*P, "base", "id"),
        )
    yield from _all_known(
        A, "requirement", base.get("requires"), (*P, "base", "requires")
    )


def _item(
    A: Atlas,
    key: str,
    it: dict[str, Any],
    efforts: dict[str, Any],
    P: Path,
) -> Findings:
    """An entry, table, family or rule of a known atlas."""
    atlas = it["atlas"]
    kind = A.kind(atlas)
    cells = it.get("cells") or []
    yield from _base_use(A, it.get("base") or {}, atlas, P)
    if key == "rules":
        yield from _base_rule_shape(A, it, atlas, P)
    for j, t in enumerate(it.get("techniques") or []):
        yield from unknown(
            A, "technique", t.get("id"), (*P, "techniques", j, "id")
        )
    yield from _citations(A, it.get("citations"), P)
    if key == "tables":
        for j, c in enumerate(cells):
            yield from _citations(A, c.get("citations"), (*P, "cells", j))
    yield from _verification(it, P)
    yield from _conditions(A, it, efforts, P)
    for x in (it, *cells):
        value = x.get("value") or {}
        if "sheaf" in value:
            yield from unknown(
                A, "sheaf", value["sheaf"], (*P, "value", "sheaf")
            )
    if key in ("entries", "families"):
        yield from _keys(A, atlas, it, P)
    if key == "tables":
        for j, c in enumerate(cells):
            yield from _keys(A, atlas, c, (*P, "cells", j))
    if key == "rules" and it.get("kind") == "isomorphism":
        for j, t in enumerate(it.get("between") or []):
            if set(t) != set(KINDS[kind].target):
                yield Finding(
                    "E025",
                    f"between[{j}] keys do not fit {kind}",
                    (*P, "between", j),
                )
    if (it.get("level") or "sections") not in levels_of(kind):
        yield Finding(
            "E033",
            f"level {it.get('level')!r} not available in {kind}",
            (*P, "level"),
        )


def _conditions(
    A: Atlas, it: dict[str, Any], efforts: dict[str, Any], P: Path
) -> Findings:
    """E017, E093: an item is conditional on entries and efforts, on an unaudited effort only while unverified."""
    level = (it.get("verification") or {}).get("level")
    for j, c in enumerate(it.get("conditional_on") or []):
        if c not in A.entries and c not in efforts:
            yield Finding(
                "E017",
                f"unknown entry or effort {c!r}",
                (*P, "conditional_on", j),
            )
        elif (
            c in efforts
            and efforts[c] not in AUDITED_EFFORT
            and level != "unverified"
        ):
            yield Finding(
                "E093",
                f"conditional on the unaudited effort {c!r} ({efforts[c]}) but not unverified",
                (*P, "verification", "level"),
            )


def _integral_rule(A: Atlas, r: dict[str, Any], P: Path) -> Findings:
    """E095 for a base rule with `integral` (SPEC §13.29)."""
    try:
        faults = A.integral_rule_faults(r)
    except (ExprError, KeyError):
        return  # an expression that does not compile, or an unknown atlas: reported there
    for field, why in faults:
        yield Finding(
            "E095",
            f"integral values carried between bases: {why}",
            (*P, field),
        )


def _base_rule_shape(
    A: Atlas, r: dict[str, Any], atlas: str, P: Path
) -> Findings:
    """E095 (SPEC §13.29): `from_base` on a rule of another kind, or a base rule without one, without
    a completion as its localization (or `integral` where no source gives integral values: outside the
    range, on a base of another kind, without a citation), not at sections level, or carrying a base to itself; E010 and
    E024 for its source base as for any base."""
    frm = r.get("from_base")
    if r.get("kind") != "base_change":
        for field in ("from_base", "integral"):
            if r.get(field) is not None:
                yield Finding(
                    "E095",
                    f"{field} belongs to a rule of kind base_change",
                    (*P, field),
                )
        return
    if frm is None:
        yield Finding("E095", "a base rule needs from_base", P)
        return
    if frm not in A.bases:
        yield from unknown(A, "base", frm, (*P, "from_base"))
    elif frm not in A.atlas_bases(atlas):
        yield Finding(
            "E024",
            f"base {frm!r} is not used by atlas {atlas!r}",
            (*P, "from_base"),
        )
    if "integral" in r:
        yield from _integral_rule(A, r, P)
    elif (r.get("localization") or {}).get("kind") != "completion":
        yield Finding(
            "E095",
            "a base rule carries completed values: localization {kind: completion, at: ℓ} "
            "(integral ones only with `integral: true`, where a source gives them)",
            (*P, "localization"),
        )
    if (r.get("level") or "sections") != "sections":
        yield Finding(
            "E095",
            "a base rule carries groups (sections level): a homotopy sheaf over one base is not one over another",
            (*P, "level"),
        )
    if (r.get("base") or {}).get("id") == frm:
        yield Finding(
            "E095", f"base rule from {frm!r} to itself", (*P, "base", "id")
        )


def _entry(A: Atlas, e: dict[str, Any], P: Path) -> Findings:
    """The other items an entry names, and its implications."""
    for j, source in enumerate(e.get("derived_from") or []):
        for what in ("entry", "family", "rule", "table"):
            if what in source:
                yield from unknown(
                    A, what, source[what], (*P, "derived_from", j, what)
                )
    if e.get("supersedes"):
        yield from unknown(A, "entry", e["supersedes"], (*P, "supersedes"))
    for j, im in enumerate(e.get("implications") or []):
        IP: Path = (*P, "implications", j)
        yield from unknown(A, "map", im.get("via"), (*IP, "via"))
        if im.get("at_base"):
            yield from unknown(A, "base", im["at_base"], (*IP, "at_base"))
        yield from _citations(A, im.get("citations"), IP)


def _note(A: Atlas, n: dict[str, Any], P: Path) -> Findings:
    yield from _sources(A, n, P)
    yield from _brief(n.get("text") or "", NOTE_WORDS, (*P, "text"))
    yield from _located(n.get("citations"), (*P, "citations"))
    for j, c in enumerate(n.get("about") or []):
        atlas, AP = c.get("atlas"), (*P, "about", j)
        if atlas not in A.atlases:
            yield from unknown(A, "atlas", atlas, (*AP, "atlas"))
        elif "source" in c:
            yield from _keys(A, atlas, c, AP)
        else:
            yield from _sphere_keys(A, atlas, c, AP)


def _date_key(d: Any) -> tuple[int, ...]:
    """1984, '1984', '1984-07' and '1984-07-02' in the order of time (a year before its months)."""
    return tuple(int(x) for x in str(d).split("-") if x.isdigit())


def _problem(A: Atlas, pr: dict[str, Any], P: Path) -> Findings:
    """A problem (SPEC §13.13): known references (E014), atlases and cell keys of `about` (E023,
    E025), verification (E045), a short statement with located steps (E046), steps in the order of
    time (W087)."""
    history = pr.get("history") or []
    yield from _all_refs_known(A, history, (*P, "history"))
    yield from _verification(pr, P)
    yield from _brief(pr.get("statement") or "", NOTE_WORDS, (*P, "statement"))
    yield from _located(history, (*P, "history"))
    dates = [step.get("date") for step in history]
    for j, (a, b) in enumerate(pairwise(dates), 1):
        if _date_key(b) < _date_key(a):
            yield Finding(
                "W087",
                f"step {j} ({b}) comes before step {j - 1} ({a}) in time",
                (*P, "history", j, "date"),
            )
    for j, c in enumerate(pr.get("about") or []):
        atlas, AP = c.get("atlas"), (*P, "about", j)
        if atlas not in A.atlases:
            yield from unknown(A, "atlas", atlas, (*AP, "atlas"))
        elif "source" in c or "target" in c:
            yield from _keys(A, atlas, c, AP)


def _erratum(A: Atlas, er: dict[str, Any], P: Path) -> Findings:
    """SPEC §13.14: references known (E014), cells valid and shown (E023, E025, E030, E032), short quotations (E046),
    a disagreement between at least two sources, a resolution that names what settles it and on whose word, and a
    correction of one of the sources (E048)."""
    sources = er.get("sources") or []
    resolution = er.get("resolution") or {}
    by = resolution.get("by") or []
    RP: Path = (*P, "resolution")
    for j, s in enumerate(sources):
        yield from unknown(
            A, "reference", s.get("ref"), (*P, "sources", j, "ref")
        )
        yield from _quotes(s.get("says"), (*P, "sources", j, "says"))
    yield from _all_refs_known(A, by, (*RP, "by"))
    for field in ("statement", "atlas_choice"):
        yield from _quotes(er.get(field), (*P, field))
    yield from _quotes(resolution.get("text"), (*RP, "text"))
    for j, c in enumerate(er.get("about") or []):
        yield from _about_cell(A, c, (*P, "about", j))
    yield from _verification(er, P)
    if er.get("kind") == "disagreement" and len(sources) < 2:
        yield Finding(
            "E048",
            "a disagreement needs at least two sources (the sides)",
            (*P, "sources"),
        )
    correction = er.get("correction") or {}
    if correction and correction.get("ref") not in {
        s.get("ref") for s in sources
    }:
        yield Finding(
            "E048",
            "the paper to correct (`correction.ref`) is one of the sources",
            (*P, "correction", "ref"),
        )
    for field in ("place", "printed", "correct"):
        yield from _quotes(correction.get(field), (*P, "correction", field))
    if resolution.get("state") != "resolved":
        if resolution.get("basis"):
            yield Finding(
                "E048",
                "an open erratum is settled on nobody's word yet: no `resolution.basis`",
                (*RP, "basis"),
            )
        return
    if not resolution.get("basis"):
        yield Finding(
            "E048",
            "a resolved erratum says on whose word (`resolution.basis`: authors, other, source or atlas)",
            RP,
        )
    if not by:
        yield Finding(
            "E048",
            "a resolved erratum names what settles it (`resolution.by`)",
            RP,
        )
    elif er.get("kind") == "misprint" and not (
        {b.get("ref") for b in by} & {s.get("ref") for s in sources}
    ):
        yield Finding(
            "E048",
            "a misprint is settled by the source's own text: `resolution.by` must cite one of the sources",
            (*RP, "by"),
        )


def _efforts(A: Atlas, d: dict[str, Any]) -> Findings:
    """SPEC §13.17: efforts and formalization targets name known items (E090) and references (E014); an effort id
    is used once (E020)."""
    known = {
        str(it.get("id"))
        for key in (*ITEM_LISTS, "map_rules", "sequences", "problems", "notes")
        for _, it in items(d, key)
    }
    seen: set[str] = set()
    for i, ef in items(d, "efforts"):
        P: Path = ("efforts", i)
        if ef.get("id") in seen:
            yield Finding("E020", f"duplicate id {ef['id']!r}", (*P, "id"))
        seen.add(str(ef.get("id")))
        for j, it in enumerate(ef.get("about") or []):
            if it not in known:
                yield Finding(
                    "E090", f"unknown atlas item {it!r}", (*P, "about", j)
                )
        if ef.get("reference"):
            yield from unknown(
                A, "reference", ef["reference"], (*P, "reference")
            )
    for i, t in items(d, "formalization_targets"):
        if t.get("item") not in known:
            yield Finding(
                "E090",
                f"unknown atlas item {t.get('item')!r}",
                ("formalization_targets", i, "item"),
            )


def _map_rule(A: Atlas, r: dict[str, Any], P: Path) -> Findings:
    m = A.maps.get(r.get("map") or "")
    if m is None:
        yield from unknown(A, "map", r.get("map"), (*P, "map"))
        return
    yield from _base_use(A, r.get("base") or {}, m["from"], P)
    if r.get("property") == "completion" and m.get("kind") != "completion":
        yield Finding(
            "E084",
            f"map {r['map']!r} is not an ℓ-completion",
            (*P, "property"),
        )
    yield from _sources(A, r, P)


def _sequence(A: Atlas, q: dict[str, Any], P: Path) -> Findings:
    """The three groups lie in known atlases that all use the sequence's base."""
    bases: list[set[str]] = []
    for j, t in enumerate(q.get("terms") or []):
        aid = t.get("atlas")
        if aid not in A.atlases:
            yield from unknown(A, "atlas", aid, (*P, "terms", j, "atlas"))
            continue
        yield from _base_use(A, q.get("base") or {}, aid, P)
        bases.append(set(A.applicable_bases(q.get("base") or {}, aid)))
    if any(b != bases[0] for b in bases):
        yield Finding("E097", "the three groups are not over the same bases", P)
    yield from _sources(A, q, P)


def check_graph(A: Atlas, d: dict[str, Any]) -> Findings:
    """E021: no entry rests on itself, through `conditional_on` and `derived_from`."""
    graph = {
        e["id"]: [
            *(e.get("conditional_on") or []),
            *(x["entry"] for x in e.get("derived_from") or [] if "entry" in x),
        ]
        for e in A.entries.values()
    }
    index = {e.get("id"): i for i, e in items(d, "entries")}
    done: set[str] = set()

    def visit(stack: list[str]) -> Findings:
        n = stack[-1]
        for m in graph[n]:
            if m in stack:
                cycle = [*stack[stack.index(m) :], m]
                yield Finding(
                    "E021",
                    "cycle: " + " -> ".join(cycle),
                    ("entries", index.get(n, 0)),
                )
            elif m in graph and m not in done:
                yield from visit([*stack, m])
        done.add(n)

    for n in graph:
        if n not in done:
            yield from visit([n])
