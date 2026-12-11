"""Referential, index, status, cell, map and Lean checks (SPEC §3.1 and §13)."""

from __future__ import annotations

import re
from collections.abc import Iterator
from typing import Any

from . import domain
from . import lean as L
from . import terms as T
from .coefficients import Char, characteristic, loc_key, localize_nf
from .expr import ExprError, compile_expr
from .findings import Finding, Path
from .kinds import KINDS, MAPS, cell_key
from .lean import FOLDER
from .model import (
    LOCALIZABLE_PROPS,
    MOTIVIC_KINDS,
    Atlas,
    Candidate,
    bounds_texts,
    covers,
    levels_of,
    localization_label,
    proved_props,
    same_localization,
    template_exprs,
)

ITEM_LISTS = ("entries", "tables", "families", "rules")


def _items(d: dict[str, Any], key: str) -> Iterator[tuple[int, dict[str, Any]]]:
    for i, it in enumerate(d.get(key) or []):
        if isinstance(it, dict):
            yield i, it


def check_all(plain: dict[str, Any]) -> list[Finding]:
    A = Atlas(plain)
    out: list[Finding] = []
    out += check_ids(plain)
    out += check_titles(plain)
    out += check_vocab(A, plain)
    out += check_refs(A, plain)
    out += check_expressions(A, plain)
    out += check_terms(A, plain)
    if any(
        f.code
        in (
            "E050",
            "E053",
            "E016",
            "E010",
            "E023",
            "E025",
            "E015",
            "E026",
            "E095",
        )
        for f in out
    ):
        return out
    out += check_items(A, plain)
    out += check_localization(A, plain)
    out += check_graph(A, plain)
    out += check_cells(A, plain)
    out += check_exponents(A, plain)
    out += check_lean(A, plain)
    out += check_implications(A, plain)
    out += check_maps_agree(A)
    out += check_direct_sums(A)
    out += check_base_rules(A)
    out += check_map_constraints(A, plain)
    out += check_citation_roles(plain)
    if not any(f.severity == "error" for f in out):
        # SPEC §15.3: building raises if the validator missed something
        out += check_lean_statements(domain.build(plain), plain)
    return out


# Mathematics outside $…$ in a title: a symbol with a sub- or superscript (π_i, S^n, Z/3)^2, η_j) shows as raw TeX where
# titles are typeset (UX review 2026-12-07: "π_{n+3}(S^n) ≅ Z/24" in "Results used here"). Identifiers such as
# TOPALG_5 or min_res are not matched.
_RAW_TEX = re.compile(r"(?:(?<![A-Za-z_])[πSΩηαβ]|\)|\\[a-zA-Z]+)[_^]")


def check_titles(d: dict[str, Any]) -> list[Finding]:
    """W092: a title with mathematics outside $…$."""
    out: list[Finding] = []
    for key, items in d.items():
        if not isinstance(items, list):
            continue
        for i, it in enumerate(items):
            t = it.get("title") if isinstance(it, dict) else None
            if isinstance(t, str) and _RAW_TEX.search(
                re.sub(r"\$[^$]*\$", "", t)
            ):
                out.append(
                    Finding(
                        "W092",
                        "mathematics outside $…$ in the title",
                        (key, i, "title"),
                    )
                )
    return out


def check_ids(d: dict[str, Any]) -> list[Finding]:
    out: list[Finding] = []
    seen: dict[str, str] = {}
    for key in (*ITEM_LISTS, "map_rules", "notes", "problems", "errata"):
        for i, it in _items(d, key):
            iid = str(it.get("id"))
            if iid in seen:
                out.append(
                    Finding(
                        "E020",
                        f"id {iid!r} already used in {seen[iid]}",
                        (key, i, "id"),
                    )
                )
            else:
                seen[iid] = key
    for key in ("references", "atlases"):
        ids: set[Any] = set()
        for i, it in _items(d, key):
            if it.get("id") in ids:
                out.append(
                    Finding(
                        "E020", f"duplicate id {it.get('id')!r}", (key, i, "id")
                    )
                )
            ids.add(it.get("id"))
    for key, items in (d.get("vocabularies") or {}).items():
        ids = set()
        for i, it in enumerate(items or []):
            if isinstance(it, dict):
                if it.get("id") in ids:
                    out.append(
                        Finding(
                            "E020",
                            f"duplicate id {it.get('id')!r}",
                            ("vocabularies", key, i, "id"),
                        )
                    )
                ids.add(it.get("id"))
    return out


def _cyclic(A: Atlas, bid: str) -> bool:
    stack, seen = (
        [iter(A.bases.get(bid, {}).get("specializes", []) or [])],
        {bid},
    )
    while stack:
        nxt = next(stack[-1], None)
        if nxt is None:
            stack.pop()
            continue
        if nxt == bid:
            return True
        if nxt in seen or nxt not in A.bases:
            continue
        seen.add(nxt)
        stack.append(iter(A.bases[nxt].get("specializes", []) or []))
    return False


def _citations(A: Atlas, cits: Any, path: tuple[Any, ...]) -> list[Finding]:
    return [
        Finding(
            "E014",
            f"unknown reference {c.get('ref')!r}",
            path + ("citations", j, "ref"),
        )
        for j, c in enumerate(cits or [])
        if c.get("ref") not in A.references
    ]


def _verification(v: dict[str, Any], path: tuple[Any, ...]) -> list[Finding]:
    if v.get("level") == "citation_checked" and (
        not v.get("by") or not v.get("date")
    ):
        return [
            Finding(
                "E045",
                f"verification level {v.get('level')!r} needs `by` and `date`",
                path,
            )
        ]
    return []


SUMMARY_WORDS, QUOTE_WORDS, QUOTES = 90, 15, 2
_MATH = re.compile(r"\$[^$]*\$")
_QUOTE = re.compile(r"“([^”]*)”|\"([^\"]*)\"")


def _words(s: str) -> int:
    return len(_MATH.sub("M", s).split())


NOTE_WORDS = 160


def _summary(
    s: dict[str, Any], P: tuple[Any, ...], limit: int = SUMMARY_WORDS
) -> list[Finding]:
    """E046: a technique summary or a note is brief, quotes its sources only in short passages, and locates each citation."""
    out, text = [], s.get("text") or ""
    if _words(text) > limit:
        out.append(
            Finding(
                "E046",
                f"text has {_words(text)} words (at most {limit})",
                P + ("text",),
            )
        )
    quotes = [a or b for a, b in _QUOTE.findall(text)]
    if len(quotes) > QUOTES:
        out.append(
            Finding(
                "E046",
                f"text has {len(quotes)} quotations (at most {QUOTES})",
                P + ("text",),
            )
        )
    for q in quotes:
        if _words(q) > QUOTE_WORDS:
            out.append(
                Finding(
                    "E046",
                    f"quotation of {_words(q)} words (at most {QUOTE_WORDS}): {q[:40]}…",
                    P + ("text",),
                )
            )
    for j, c in enumerate(s.get("citations") or []):
        if not c.get("locator"):
            out.append(
                Finding(
                    "E046", "citation without a locator", P + ("citations", j)
                )
            )
    return out


def check_vocab(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []
    v = d.get("vocabularies") or {}
    for i, b in enumerate(v.get("bases") or []):
        for j, parent in enumerate(b.get("specializes", []) or []):
            if parent not in A.bases:
                out.append(
                    Finding(
                        "E022",
                        f"base {b['id']!r} specializes unknown base {parent!r}",
                        ("vocabularies", "bases", i, "specializes", j),
                    )
                )
        if _cyclic(A, b["id"]):
            out.append(
                Finding(
                    "E022",
                    f"base {b['id']!r} is in a specialization cycle",
                    ("vocabularies", "bases", i),
                )
            )
    for i, a in _items(d, "atlases"):
        for j, b in enumerate(a.get("bases", []) or []):
            if b not in A.bases:
                out.append(
                    Finding(
                        "E010",
                        f"unknown base {b!r}",
                        ("atlases", i, "bases", j),
                    )
                )
        db = a.get("default_base")
        if db is not None and db not in (a.get("bases") or []):
            out.append(
                Finding(
                    "E024",
                    f"default_base {db!r} is not a base of atlas {a.get('id')!r}",
                    ("atlases", i, "default_base"),
                )
            )
        dt = a.get("default_target")
        if dt is not None and set(dt) != set(KINDS[a["kind"]].target):
            out.append(
                Finding(
                    "E025",
                    f"default_target keys {sorted(dt)} do not fit kind {a['kind']}",
                    ("atlases", i, "default_target"),
                )
            )
    for i, t in enumerate(v.get("techniques") or []):
        if t.get("category") not in A.categories:
            out.append(
                Finding(
                    "E013",
                    f"unknown technique category {t.get('category')!r}",
                    ("vocabularies", "techniques", i, "category"),
                )
            )
        for j, ref in enumerate(t.get("references", []) or []):
            if ref not in A.references:
                out.append(
                    Finding(
                        "E014",
                        f"unknown reference {ref!r}",
                        ("vocabularies", "techniques", i, "references", j),
                    )
                )
        if t.get("summary"):
            P: Path = ("vocabularies", "techniques", i, "summary")
            out += _citations(A, t["summary"].get("citations"), P)
            out += _verification(
                t["summary"].get("verification") or {}, P + ("verification",)
            )
            out += _summary(t["summary"], P)
    for i, m in enumerate(v.get("maps") or []):
        P = ("vocabularies", "maps", i)
        for side in ("from", "to"):
            if m.get(side) not in A.atlases:
                out.append(
                    Finding(
                        "E023", f"unknown atlas {m.get(side)!r}", P + (side,)
                    )
                )
        if m.get("from") in A.atlases and m.get("to") in A.atlases:
            hit = MAPS.get((m["kind"], A.kind(m["from"])))
            if hit is None or hit[0] != A.kind(m["to"]):
                out.append(
                    Finding(
                        "E026",
                        f"{m['kind']} from {A.kind(m['from'])} to {A.kind(m['to'])} is not defined",
                        P,
                    )
                )
            tb = m.get("to_base")
            if tb == "same":
                if set(A.map_bases(m)) - set(A.atlas_bases(m["to"])):
                    out.append(
                        Finding(
                            "E024",
                            "to_base 'same' needs every source base in the target atlas",
                            P + ("to_base",),
                        )
                    )
            elif tb not in A.atlas_bases(m["to"]):
                out.append(
                    Finding(
                        "E024",
                        f"to_base {tb!r} is not a base of atlas {m['to']!r}",
                        P + ("to_base",),
                    )
                )
        out += _citations(A, m.get("citations"), P)
        out += _verification(m.get("verification") or {}, P + ("verification",))
    for i, sh in enumerate(v.get("sheaves") or []):
        for j, n in enumerate(sh.get("normalize", []) or []):
            if n.get("to") not in A.sheaves:
                out.append(
                    Finding(
                        "E016",
                        f"unknown sheaf {n.get('to')!r}",
                        ("vocabularies", "sheaves", i, "normalize", j, "to"),
                    )
                )
            if n.get("ref") and n["ref"] not in A.references:
                out.append(
                    Finding(
                        "E014",
                        f"unknown reference {n['ref']!r}",
                        ("vocabularies", "sheaves", i, "normalize", j, "ref"),
                    )
                )
        for j, ev in enumerate(sh.get("evaluations", []) or []):
            if ev.get("base") not in A.bases:
                out.append(
                    Finding(
                        "E010",
                        f"unknown base {ev.get('base')!r}",
                        (
                            "vocabularies",
                            "sheaves",
                            i,
                            "evaluations",
                            j,
                            "base",
                        ),
                    )
                )
            out += _citations(
                A,
                ev.get("citations"),
                ("vocabularies", "sheaves", i, "evaluations", j),
            )
            out += _verification(
                ev.get("verification") or {},
                (
                    "vocabularies",
                    "sheaves",
                    i,
                    "evaluations",
                    j,
                    "verification",
                ),
            )
    return out


def _base_use(
    A: Atlas, base: dict[str, Any], atlas: str | None, P: Path
) -> list[Finding]:
    out = []
    if base.get("id") not in A.bases:
        out.append(
            Finding(
                "E010", f"unknown base {base.get('id')!r}", P + ("base", "id")
            )
        )
    elif atlas in A.atlases and not A.applicable_bases(base, atlas):
        out.append(
            Finding(
                "E024",
                f"base {base['id']!r} is not used by atlas {atlas!r}",
                P + ("base", "id"),
            )
        )
    for j, r in enumerate(base.get("requires", []) or []):
        if r not in A.requirements:
            out.append(
                Finding(
                    "E011",
                    f"unknown requirement {r!r}",
                    P + ("base", "requires", j),
                )
            )
    return out


def _keys(
    A: Atlas, atlas: str, it: dict[str, Any], P: tuple[Any, ...]
) -> list[Finding]:
    k = KINDS[A.kind(atlas)]
    out = []
    if set(it.get("target") or {}) != set(k.target):
        out.append(
            Finding(
                "E025",
                f"target keys {sorted(it.get('target') or {})} do not fit {A.kind(atlas)} (want {list(k.target)})",
                P + ("target",),
            )
        )
    if set(it.get("source") or {}) != set(k.source):
        out.append(
            Finding(
                "E025",
                f"source keys {sorted(it.get('source') or {})} do not fit {A.kind(atlas)} (want {list(k.source)})",
                P + ("source",),
            )
        )
    return out


def _sphere_keys(
    A: Atlas, atlas: str, it: dict[str, Any], P: tuple[Any, ...]
) -> list[Finding]:
    """A note about a sphere (no `source`): the atlas has one page per sphere, and the target names its indices."""
    k = KINDS[A.kind(atlas)]
    if not (k.paged or A.kind(atlas) == "classical_unstable"):
        return [
            Finding(
                "E025",
                f"{atlas} has no sphere pages: a note about it needs a source",
                P + ("source",),
            )
        ]
    if set(it.get("target") or {}) != set(k.target):
        return [
            Finding(
                "E025",
                f"target keys {sorted(it.get('target') or {})} do not fit {A.kind(atlas)} (want {list(k.target)})",
                P + ("target",),
            )
        ]
    return []


def _date_key(d: Any) -> tuple[int, ...]:
    """1984, '1984', '1984-07' and '1984-07-02' in the order of time (a year before its months)."""
    return tuple(int(x) for x in str(d).split("-") if x.isdigit())


def _problem(A: Atlas, pr: dict[str, Any], P: Path) -> list[Finding]:
    """A problem (SPEC §13.13): known references (E014), atlases and cell keys of `about` (E023,
    E025), verification (E045), a short statement with located steps (E046), steps in the order of
    time (W087)."""
    out: list[Finding] = []
    hist = pr.get("history") or []
    for j, h in enumerate(hist):
        if h.get("ref") not in A.references:
            out.append(
                Finding(
                    "E014",
                    f"unknown reference {h.get('ref')!r}",
                    P + ("history", j, "ref"),
                )
            )
    out += _verification(pr.get("verification") or {}, P + ("verification",))
    out += [
        Finding(f.code, f.message, P + ("history",) + f.path[len(P) + 1 :])
        if f.path[len(P) : len(P) + 1] == ("citations",)
        else Finding(f.code, f.message, P + ("statement",))
        for f in _summary(
            {"text": pr.get("statement") or "", "citations": hist},
            P,
            NOTE_WORDS,
        )
    ]
    for j in range(1, len(hist)):
        a, b = hist[j - 1].get("date"), hist[j].get("date")
        if _date_key(b) < _date_key(a):
            out.append(
                Finding(
                    "W087",
                    f"step {j} ({b}) comes before step {j - 1} ({a}) in time",
                    P + ("history", j, "date"),
                )
            )
    for j, c in enumerate(pr.get("about") or []):
        if c.get("atlas") not in A.atlases:
            out.append(
                Finding(
                    "E023",
                    f"unknown atlas {c.get('atlas')!r}",
                    P + ("about", j, "atlas"),
                )
            )
        elif "source" in c or "target" in c:
            out += _keys(A, c["atlas"], c, P + ("about", j))
    return out


def _quotes(text: str, P: tuple[Any, ...]) -> list[Finding]:
    """E046 for a field that may quote: every quotation at most QUOTE_WORDS words."""
    return [
        Finding(
            "E046",
            f"quotation of {_words(q)} words (at most {QUOTE_WORDS}): {q[:40]}…",
            P,
        )
        for q in (a or b for a, b in _QUOTE.findall(text or ""))
        if _words(q) > QUOTE_WORDS
    ]


def _about_cell(
    A: Atlas, c: dict[str, Any], P: tuple[Any, ...]
) -> list[Finding]:
    """A cell named by an erratum: known atlas, its index names, a valid cell inside the display window. Without
    `target` in an atlas whose cells have one, it means every target, and some window cell must have that source."""
    if c.get("atlas") not in A.atlases:
        return [
            Finding("E023", f"unknown atlas {c.get('atlas')!r}", P + ("atlas",))
        ]
    atlas = c["atlas"]
    k = KINDS[A.kind(atlas)]
    s = dict(c.get("source") or {})
    if "target" not in c and k.target:
        if set(s) != set(k.source):
            return _keys(A, atlas, {**c, "target": dict.fromkeys(k.target)}, P)
        if not any(src == s for _, src in A.window(atlas)):
            return [
                Finding(
                    "E032",
                    f"no cell with source {s} in the display window of {atlas}",
                    P + ("source",),
                )
            ]
        return []
    out = _keys(A, atlas, c, P)
    if out:
        return out
    t = dict(c.get("target") or {})
    if not k.valid(t, s):
        return [
            Finding(
                "E030",
                f"{k.group_tex(t, s)} is outside the valid range of {A.kind(atlas)}",
                P + ("source",),
            )
        ]
    if not A.in_window(atlas, t, s):
        return [
            Finding(
                "E032",
                f"{k.group_tex(t, s)} is outside the display window of {atlas}",
                P + ("source",),
            )
        ]
    return []


def _efforts(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    """SPEC §13.17: efforts and formalization targets name known items (E090) and references (E014); an effort id
    is used once (E020)."""
    out: list[Finding] = []
    items = {
        str(it.get("id"))
        for key in (*ITEM_LISTS, "map_rules", "problems", "notes")
        for _, it in _items(d, key)
    }
    seen: set[str] = set()
    for i, ef in _items(d, "efforts"):
        P = ("efforts", i)
        if ef.get("id") in seen:
            out.append(
                Finding("E020", f"duplicate id {ef.get('id')!r}", P + ("id",))
            )
        seen.add(str(ef.get("id")))
        for j, it in enumerate(ef.get("about") or []):
            if it not in items:
                out.append(
                    Finding(
                        "E090", f"unknown atlas item {it!r}", P + ("about", j)
                    )
                )
        if ef.get("reference") and ef["reference"] not in A.references:
            out.append(
                Finding(
                    "E014",
                    f"unknown reference {ef['reference']!r}",
                    P + ("reference",),
                )
            )
    for i, t in _items(d, "formalization_targets"):
        if t.get("item") not in items:
            out.append(
                Finding(
                    "E090",
                    f"unknown atlas item {t.get('item')!r}",
                    ("formalization_targets", i, "item"),
                )
            )
    return out


def _erratum(A: Atlas, er: dict[str, Any], P: tuple[Any, ...]) -> list[Finding]:
    """SPEC §13.14: references known (E014), cells valid and shown (E023, E025, E030, E032), short quotations (E046),
    a disagreement between at least two sources and a resolution that names what settles it (E048)."""
    out: list[Finding] = []
    res = er.get("resolution") or {}
    for key, xs in (
        ("sources", er.get("sources")),
        ("by", res.get("by")),
    ):
        base = P + (("resolution",) if key == "by" else ()) + (key,)
        for j, s in enumerate(xs or []):
            if s.get("ref") not in A.references:
                out.append(
                    Finding(
                        "E014",
                        f"unknown reference {s.get('ref')!r}",
                        base + (j, "ref"),
                    )
                )
            if key == "sources":
                out += _quotes(s.get("says") or "", base + (j, "says"))
    for field in ("statement", "atlas_choice"):
        out += _quotes(er.get(field) or "", P + (field,))
    out += _quotes(res.get("text") or "", P + ("resolution", "text"))
    for j, c in enumerate(er.get("about") or []):
        out += _about_cell(A, c, P + ("about", j))
    out += _verification(er.get("verification") or {}, P + ("verification",))
    refs = {s.get("ref") for s in er.get("sources") or []}
    if er.get("kind") == "disagreement" and len(er.get("sources") or []) < 2:
        out.append(
            Finding(
                "E048",
                "a disagreement needs at least two sources (the sides)",
                P + ("sources",),
            )
        )
    if res.get("state") == "resolved" and not res.get("by"):
        out.append(
            Finding(
                "E048",
                "a resolved erratum names what settles it (`resolution.by`)",
                P + ("resolution",),
            )
        )
    if er.get("kind") == "misprint" and res.get("state") == "resolved":
        by = {b.get("ref") for b in res.get("by") or []}
        if by and not (by & refs):
            out.append(
                Finding(
                    "E048",
                    "a misprint is settled by the source's own text: `resolution.by` must cite one of the sources",
                    P + ("resolution", "by"),
                )
            )
    return out


# SPEC §13.27: an effort whose own claims nobody has audited yet; what rests on it stays unverified (E093).
AUDITED_EFFORT = ("in_mathlib", "project_complete")


def check_refs(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []
    efforts = {
        str(ef.get("id")): ef.get("status") for _, ef in _items(d, "efforts")
    }
    for key in ITEM_LISTS:
        for i, it in _items(d, key):
            P: Path = (key, i)
            atlas = it.get("atlas")
            if atlas not in A.atlases:
                out.append(
                    Finding("E023", f"unknown atlas {atlas!r}", P + ("atlas",))
                )
                continue
            out += _base_use(A, it.get("base") or {}, atlas, P)
            if key == "rules":
                out += _base_rule_shape(A, it, atlas, P)
            for j, t in enumerate(it.get("techniques", []) or []):
                if t.get("id") not in A.techniques:
                    out.append(
                        Finding(
                            "E012",
                            f"unknown technique {t.get('id')!r}",
                            P + ("techniques", j, "id"),
                        )
                    )
            out += _citations(A, it.get("citations"), P)
            for j, c in enumerate(
                it.get("cells", []) if key == "tables" else []
            ):
                out += _citations(A, c.get("citations"), P + ("cells", j))
            out += _verification(
                it.get("verification") or {}, P + ("verification",)
            )
            for j, c in enumerate(it.get("conditional_on", []) or []):
                if c not in A.entries and c not in efforts:
                    out.append(
                        Finding(
                            "E017",
                            f"unknown entry or effort {c!r}",
                            P + ("conditional_on", j),
                        )
                    )
                elif (
                    c in efforts
                    and efforts[c] not in AUDITED_EFFORT
                    and (it.get("verification") or {}).get("level")
                    != "unverified"
                ):
                    out.append(
                        Finding(
                            "E093",
                            f"conditional on the unaudited effort {c!r} ({efforts[c]}) but not unverified",
                            P + ("verification", "level"),
                        )
                    )
            vals = [it.get("value") or {}] + [
                c.get("value") or {} for c in it.get("cells", []) or []
            ]
            for val in vals:
                if "sheaf" in val and val["sheaf"] not in A.sheaves:
                    out.append(
                        Finding(
                            "E016",
                            f"unknown sheaf {val['sheaf']!r}",
                            P + ("value", "sheaf"),
                        )
                    )
            if key in ("entries", "families"):
                out += _keys(A, atlas, it, P)
            if key == "tables":
                for j, c in enumerate(it.get("cells", []) or []):
                    out += _keys(A, atlas, c, P + ("cells", j))
            if key == "rules" and it.get("kind") == "isomorphism":
                for j, t in enumerate(it.get("between") or []):
                    if set(t) != set(KINDS[A.kind(atlas)].target):
                        out.append(
                            Finding(
                                "E025",
                                f"between[{j}] keys do not fit {A.kind(atlas)}",
                                P + ("between", j),
                            )
                        )
            if (it.get("level") or "sections") not in levels_of(A.kind(atlas)):
                out.append(
                    Finding(
                        "E033",
                        f"level {it.get('level')!r} not available in {A.kind(atlas)}",
                        P + ("level",),
                    )
                )
    for i, e in _items(d, "entries"):
        for j, df in enumerate(e.get("derived_from", []) or []):
            if "entry" in df and df["entry"] not in A.entries:
                out.append(
                    Finding(
                        "E017",
                        f"unknown entry {df['entry']!r}",
                        ("entries", i, "derived_from", j, "entry"),
                    )
                )
            for k, coll in (
                ("family", A.families),
                ("rule", A.rules),
                ("table", A.tables),
            ):
                if k in df and df[k] not in coll:
                    out.append(
                        Finding(
                            "E018",
                            f"unknown {k} {df[k]!r}",
                            ("entries", i, "derived_from", j, k),
                        )
                    )
        if e.get("supersedes") and e["supersedes"] not in A.entries:
            out.append(
                Finding(
                    "E017",
                    f"unknown entry {e['supersedes']!r}",
                    ("entries", i, "supersedes"),
                )
            )
        for j, im in enumerate(e.get("implications", []) or []):
            P = ("entries", i, "implications", j)
            if im.get("via") not in A.maps:
                out.append(
                    Finding(
                        "E015", f"unknown map {im.get('via')!r}", P + ("via",)
                    )
                )
            if im.get("at_base") and im["at_base"] not in A.bases:
                out.append(
                    Finding(
                        "E010",
                        f"unknown base {im['at_base']!r}",
                        P + ("at_base",),
                    )
                )
            out += _citations(A, im.get("citations"), P)
    for i, n in _items(d, "notes"):
        P = ("notes", i)
        out += _citations(A, n.get("citations"), P)
        out += _verification(n.get("verification") or {}, P + ("verification",))
        out += _summary(n, P, NOTE_WORDS)
        for j, c in enumerate(n.get("about") or []):
            if c.get("atlas") not in A.atlases:
                out.append(
                    Finding(
                        "E023",
                        f"unknown atlas {c.get('atlas')!r}",
                        P + ("about", j, "atlas"),
                    )
                )
            elif "source" in c:
                out += _keys(A, c["atlas"], c, P + ("about", j))
            else:
                out += _sphere_keys(A, c["atlas"], c, P + ("about", j))
    for i, pr in _items(d, "problems"):
        out += _problem(A, pr, ("problems", i))
    for i, er in _items(d, "errata"):
        out += _erratum(A, er, ("errata", i))
    out += _efforts(A, d)
    for i, r in _items(d, "map_rules"):
        P = ("map_rules", i)
        if r.get("map") not in A.maps:
            out.append(
                Finding("E015", f"unknown map {r.get('map')!r}", P + ("map",))
            )
            continue
        out += _base_use(A, r.get("base") or {}, A.maps[r["map"]]["from"], P)
        if (
            r.get("property") == "completion"
            and A.maps[r["map"]].get("kind") != "completion"
        ):
            out.append(
                Finding(
                    "E084",
                    f"map {r['map']!r} is not an ℓ-completion",
                    P + ("property",),
                )
            )
        out += _citations(A, r.get("citations"), P)
        out += _verification(r.get("verification") or {}, P + ("verification",))
    return out


def check_expressions(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []
    names: set[str] | frozenset[str]
    for i, f in _items(d, "families"):
        names = set(f.get("params", []))
        exprs: list[tuple[Path, object]] = [(("where",), f.get("where"))]
        exprs += [
            (("target", k), v) for k, v in (f.get("target") or {}).items()
        ]
        exprs += [
            (("source", k), v) for k, v in (f.get("source") or {}).items()
        ]
        if "index" in (f.get("value") or {}):
            exprs.append((("value", "index"), f["value"]["index"]))
        for key in ("latex", "plain"):
            exprs += [
                (("value", key), tx)
                for tx in template_exprs((f.get("value") or {}).get(key, ""))
            ]
        for bp, text in bounds_texts(f.get("value") or {}):
            exprs += [(("value", *bp), tx) for tx in template_exprs(text)]
        for where, src in exprs:
            try:
                compile_expr(src, names)
            except ExprError as e:
                out.append(Finding("E050", str(e), ("families", i) + where))
    for i, r in _items(d, "rules"):
        if r.get("atlas") not in A.atlases:
            continue
        k = KINDS[A.kind(r["atlas"])]
        names = (
            set(k.source)
            if r.get("kind") == "isomorphism"
            else k.vanishing_names
        )
        try:
            if r.get("where") or r.get("kind") != "base_change":
                compile_expr(r.get("where", "True"), names)
        except ExprError as e:
            out.append(Finding("E050", str(e), ("rules", i, "where")))
        if (r.get("kind") == "exponent") != ("exponent" in r):
            out.append(
                Finding(
                    "E050",
                    "`exponent` belongs to a rule of kind exponent, and it needs one",
                    ("rules", i),
                )
            )
        elif r.get("kind") == "exponent":
            out += _exponent_shape(r["exponent"], k, ("rules", i, "exponent"))
        if (r.get("kind") == "direct_sum") != ("summands" in r):
            out.append(
                Finding(
                    "E050",
                    "`summands` belong to a rule of kind direct_sum, and it needs them",
                    ("rules", i),
                )
            )
        elif r.get("kind") == "direct_sum":
            for j, sm in enumerate(r["summands"]):
                SP: Path = ("rules", i, "summands", j)
                if set(sm.get("target") or {}) != set(k.target) or set(
                    sm.get("source") or {}
                ) != set(k.source):
                    out.append(
                        Finding(
                            "E050",
                            f"a summand needs the indices {[*k.target, *k.source]} of the atlas kind",
                            SP,
                        )
                    )
                    continue
                for side in ("target", "source"):
                    for key, v in (sm.get(side) or {}).items():
                        try:
                            compile_expr(v, k.vanishing_names)
                        except ExprError as e:
                            out.append(
                                Finding("E050", str(e), SP + (side, key))
                            )
        if r.get("kind") == "isomorphism" and len(r.get("between") or []) != 2:
            out.append(
                Finding(
                    "E050",
                    "isomorphism rule needs `between` with two spheres",
                    ("rules", i),
                )
            )
    for i, r in _items(d, "map_rules"):
        m = A.maps.get(r.get("map") or "")
        if not m or m.get("from") not in A.atlases:
            continue
        try:
            compile_expr(
                r.get("where"), KINDS[A.kind(m["from"])].vanishing_names
            )
        except ExprError as e:
            out.append(Finding("E050", str(e), ("map_rules", i, "where")))
        if (r.get("property") == "image_in") != ("image_in" in r):
            out.append(
                Finding(
                    "E050",
                    "`image_in` belongs to a map rule with property image_in, and it needs one",
                    ("map_rules", i),
                )
            )
        elif "image_in" in r:
            try:
                compile_expr(
                    r["image_in"].get("multiple"),
                    KINDS[A.kind(m["from"])].vanishing_names,
                )
            except ExprError as e:
                out.append(
                    Finding(
                        "E050", str(e), ("map_rules", i, "image_in", "multiple")
                    )
                )
    for i, sh in enumerate((d.get("vocabularies") or {}).get("sheaves") or []):
        for key in ("normalize", "evaluations"):
            for j, n in enumerate(sh.get(key, []) or []):
                if key == "evaluations" and not n.get("when"):
                    continue
                try:
                    compile_expr(n.get("when"), {"n"})
                except ExprError as ex:
                    out.append(
                        Finding(
                            "E050",
                            str(ex),
                            ("vocabularies", "sheaves", i, key, j, "when"),
                        )
                    )
    return out


def _exponent_shape(ex: dict[str, Any], k: Any, P: Path) -> list[Finding]:
    """E050 for an exponent rule's `exponent` (SPEC §2.4.1): a power that compiles and a prime
    that is one; or, for an unnamed bound, no power, no single prime, and `depends_on` naming
    coordinates of the atlas kind."""
    out: list[Finding] = []
    if ex.get("bound") == "unnamed":
        if "power" in ex or ex.get("prime", "all") != "all":
            out.append(
                Finding(
                    "E050",
                    "an unnamed bound has no power and speaks of all primes",
                    P,
                )
            )
        bad = sorted(set(ex.get("depends_on") or []) - set(k.vanishing_names))
        if bad:
            out.append(
                Finding(
                    "E050",
                    f"depends_on names {bad}, not coordinates of the atlas kind "
                    f"({', '.join(sorted(k.vanishing_names))})",
                    P + ("depends_on",),
                )
            )
        return out
    if "depends_on" in ex:
        out.append(
            Finding(
                "E050",
                "depends_on belongs to an unnamed bound",
                P + ("depends_on",),
            )
        )
    try:
        compile_expr(ex.get("power"), k.vanishing_names)
    except ExprError as e:
        out.append(Finding("E050", str(e), P + ("power",)))
    pr = ex.get("prime")
    if isinstance(pr, int) and not T.is_prime(pr):
        out.append(
            Finding(
                "E050",
                f"exponent at {pr}, which is not a prime",
                P + ("prime",),
            )
        )
    return out


def _status(it: dict[str, Any], P: tuple[Any, ...]) -> list[Finding]:
    out = []
    st = it.get("status")
    cond = it.get("conditional_on", []) or []
    if (st == "conditional") != bool(cond):
        out.append(
            Finding(
                "E040",
                f"status {st!r} with conditional_on={list(cond)}",
                P + ("status",),
            )
        )
    if st in ("proved", "announced") and not any(
        (c.get("locator") or "").strip() for c in it.get("citations", []) or []
    ):
        out.append(
            Finding(
                "E041",
                f"{st} needs at least one citation with a locator",
                P + ("citations",),
            )
        )
    vals = [it.get("value") or {}] + [
        c.get("value") or {} for c in it.get("cells", []) or []
    ]
    if st != "open_unknown" and any(
        (v.get("latex") or "").strip() == "?" for v in vals
    ):
        out.append(
            Finding(
                "E042", f"value '?' with status {st!r}", P + ("value", "latex")
            )
        )
    if st == "open_unknown" and any(
        im.get("property") == "iso" for im in it.get("implications", []) or []
    ):
        out.append(
            Finding(
                "E044",
                "open_unknown entry claims an isomorphism",
                P + ("implications",),
            )
        )
    return out


def check_items(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []

    def cell(
        atlas: str,
        t: dict[str, Any],
        s: dict[str, Any],
        gk: str | None,
        P: Path,
    ) -> list[Finding]:
        k = KINDS[A.kind(atlas)]
        res = []
        if not k.valid(t, s):
            res.append(
                Finding(
                    "E030",
                    f"{k.group_tex(t, s)} is outside the valid range of {A.kind(atlas)}",
                    P + ("source",),
                )
            )
            return res
        if A.kind(atlas) in ("motivic_unstable", "c2_unstable") and gk:
            n = s["a"] - s["b"]
            ok = {0: {"pointed_set"}, 1: {"group", "abelian"}}.get(
                n, {"abelian"}
            )
            if gk not in ok:
                res.append(
                    Finding(
                        "E031",
                        f"a - b = {n} allows group_kind {sorted(ok)}, not {gk!r}",
                        P + ("group_kind",),
                    )
                )
        if not A.in_window(atlas, t, s):
            res.append(
                Finding(
                    "E032",
                    f"{k.group_tex(t, s)} is outside the display window of {atlas}",
                    P + ("source",),
                )
            )
        return res

    for i, e in _items(d, "entries"):
        if e.get("regime") != "stable" or A.kind(e["atlas"]) not in (
            "motivic_unstable",
            "c2_unstable",
        ):
            out += cell(
                e["atlas"],
                e.get("target") or {},
                e["source"],
                e.get("group_kind"),
                ("entries", i),
            )
        out += _status(e, ("entries", i))
    for i, tb in _items(d, "tables"):
        for j, c in enumerate(tb.get("cells", []) or []):
            out += cell(
                tb["atlas"],
                c.get("target") or {},
                c["source"],
                tb.get("group_kind"),
                ("tables", i, "cells", j),
            )
        out += _status(tb, ("tables", i))
    for key in ("families", "rules", "map_rules"):
        for i, it in _items(d, key):
            out += _status(it, (key, i))
    return out


def check_graph(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    graph = {
        e["id"]: [
            *(e.get("conditional_on") or []),
            *[x["entry"] for x in e.get("derived_from") or [] if "entry" in x],
        ]
        for e in A.entries.values()
    }
    out, color = [], {}
    index = {e.get("id"): i for i, e in _items(d, "entries")}

    def visit(n: str, stack: list[str]) -> None:
        color[n] = 1
        for m in graph.get(n, []):
            if m not in graph:
                continue
            if color.get(m) == 1:
                cyc = stack[stack.index(m) :] + [m] if m in stack else [n, m]
                out.append(
                    Finding(
                        "E021",
                        "cycle: " + " -> ".join(cyc),
                        ("entries", index.get(n, 0)),
                    )
                )
            elif color.get(m) is None:
                visit(m, stack + [m])
        color[n] = 2

    for n in graph:
        if color.get(n) is None:
            visit(n, [n])
    return out


def _nonzero_against_zero(
    A: Atlas,
    explicit: list[tuple[Any, ...]],
    fam: dict[str, list[Candidate]],
    van: dict[str, list[Candidate]],
) -> list[Finding]:
    """E094: an open value bounded `nonzero` (SPEC §2.3.1) on a cell where an entry, table cell,
    family or vanishing rule says 0, on a shared base and in the same localization."""
    fams = list(A.families)
    bounded: list[tuple[Candidate, Path]] = [
        (c, P + ("value", "bounds", "nonzero"))
        for c, P, _it in explicit
        if (c.bounds or {}).get("nonzero")
    ]
    for fid, cs in fam.items():
        for c in cs:
            if (c.bounds or {}).get("nonzero"):
                fp: Path = ("families", fams.index(fid), "value", "bounds")
                bounded.append((c, fp + ("nonzero",)))
    zeros: dict[tuple[Any, ...], list[Candidate]] = {}
    for c, _P, _it in explicit:
        if c.zero:
            zeros.setdefault(c.pos, []).append(c)
    for cs in [*fam.values(), *van.values()]:
        for c in cs:
            if c.zero:
                zeros.setdefault(c.pos, []).append(c)
    out = []
    for c, P in bounded:
        for z in zeros.get(c.pos, []):
            if same_localization(z.localization, c.localization) and set(
                z.bases
            ) & set(c.bases):
                out.append(
                    Finding(
                        "E094",
                        f"{c.origin_id!r} is bounded nonzero, but {z.origin_id!r} says 0 here",
                        P,
                    )
                )
                break
    return out


def check_cells(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []
    index = {e.get("id"): i for i, e in _items(d, "entries")}
    explicit: list[tuple[Any, ...]] = []  # (candidate, path)
    for e in A.active_entries():
        explicit.append((A.entry_candidate(e), ("entries", index[e["id"]]), e))
    for i, tb in _items(d, "tables"):
        for j, c in enumerate(A.table_candidates(tb)):
            explicit.append((c, ("tables", i, "cells", j), tb))
    seen: dict[tuple[Any, ...], str] = {}
    for c, P, it in explicit:
        # an announced value may stand beside a proved one (SPEC §2.2.1); W043 compares them
        key = (
            c.pos,
            it["base"]["id"],
            loc_key(c.localization),
            c.status == "announced",
        )
        if key in seen:
            out.append(
                Finding(
                    "E060",
                    f"same cell, base and level as {seen[key]!r}; use `supersedes`",
                    P,
                )
            )
        else:
            seen[key] = c.origin_id
    by_pos: dict[tuple[Any, ...], list[tuple[Candidate, Path]]] = {}
    for c, P, _it in explicit:
        by_pos.setdefault(c.pos, []).append((c, P))
    for group in by_pos.values():
        for i, (c, P) in enumerate(group):
            for c2, _P2 in group[:i]:
                if (
                    (c.status == "announced") != (c2.status == "announced")
                    and same_localization(c.localization, c2.localization)
                    and set(c.bases) & set(c2.bases)
                    and compare_values(A, c.term, c.plain, c2.term, c2.plain)
                    == "different"
                ):
                    out.append(
                        Finding(
                            "W043",
                            f"{c2.origin_id!r} says {c2.plain!r}, here {c.plain!r}; "
                            "one of them is only announced",
                            P + ("value",),
                        )
                    )
                if same_localization(
                    c.localization, c2.localization
                ) or not set(c.bases) & set(c2.bases):
                    continue
                if localized_differs(A, c, c2):
                    out.append(
                        Finding(
                            "W068",
                            f"{c2.origin_id!r} says {c2.plain!r}, here {c.plain!r}; "
                            "they differ after localizing",
                            P + ("value",),
                        )
                    )
    for e in A.active_entries():
        app = A.applicable_bases(e["base"], e["atlas"])
        for j, im in enumerate(e.get("implications", []) or []):
            if (
                im.get("at_base")
                and im["at_base"] in A.bases
                and im["at_base"] not in app
            ):
                out.append(
                    Finding(
                        "E064",
                        f"at_base {im['at_base']!r} is not a specialization of {e['base']['id']!r} "
                        f"meeting {e['base'].get('requires', [])}",
                        (
                            "entries",
                            index[e["id"]],
                            "implications",
                            j,
                            "at_base",
                        ),
                    )
                )
    try:
        fam = {f["id"]: A.family_candidates(f) for f in A.families.values()}
        van = {
            r["id"]: A.vanishing_candidates(r)
            for r in A.rules.values()
            if r.get("kind") == "vanishing"
        }
    except (ExprError, KeyError) as ex:
        return out + [Finding("E050", f"expansion failed: {ex}")]
    out += _nonzero_against_zero(A, explicit, fam, van)
    for fid, cs in fam.items():
        if not cs:
            out.append(
                Finding(
                    "W052",
                    f"family {fid!r} has no cell in the display window",
                    ("families", list(A.families).index(fid)),
                )
            )
    regions = {
        r["id"]: len(A.region(r))
        for r in A.rules.values()
        if r.get("kind") in ("exponent", "direct_sum", "base_change")
    }
    for rid, n in regions.items():
        if not n:
            out.append(
                Finding(
                    "W052",
                    f"rule {rid!r} has no cell in the display window",
                    ("rules", list(A.rules).index(rid)),
                )
            )
    for rid, cs in van.items():
        if not cs:
            out.append(
                Finding(
                    "W052",
                    f"rule {rid!r} has no cell in the display window",
                    ("rules", list(A.rules).index(rid)),
                )
            )
    fam_at: dict[tuple[Any, ...], list[Any]] = {}
    for cs in fam.values():
        for c in cs:
            fam_at.setdefault(c.pos, []).append(c)
    for c, P, it in explicit:
        own = it["base"]["id"]
        k = KINDS[A.kind(c.atlas)]
        crd = k.coords(c.target, c.source)
        if not c.zero:
            for r in A.rules.values():
                if r.get("kind") != "vanishing" or r["atlas"] != c.atlas:
                    continue
                rloc = A.localization(r)
                if rloc and not same_localization(rloc, c.localization):
                    continue  # a localized group may vanish where the integral one does not
                if (c.localization or {}).get("eta") and not rloc:
                    continue  # 0 is not assumed to complete at η to 0 (SPEC §13.29)
                if own in A.applicable_bases(
                    r["base"], r["atlas"]
                ) and compile_expr(r["where"], k.vanishing_names)(crd):
                    out.append(
                        Finding(
                            "E061",
                            f"nonzero value where rule {r['id']!r} says 0",
                            P + ("value",),
                        )
                    )
        for fc in fam_at.get(c.pos, []):
            if own not in fc.bases:
                continue
            if not same_localization(fc.localization, c.localization):
                if localized_differs(A, fc, c):
                    out.append(
                        Finding(
                            "W068",
                            f"family {fc.origin_id!r} says {fc.plain!r}, here {c.plain!r}; "
                            "they differ after localizing",
                            P + ("value",),
                        )
                    )
                continue
            if fc.zero != c.zero:
                out.append(
                    Finding(
                        "E062",
                        f"family {fc.origin_id!r} says {fc.plain!r}, here {c.plain!r}",
                        P + ("value",),
                    )
                )
            else:
                how = compare_values(A, fc.term, fc.plain, c.term, c.plain)
                code = {"different": "W063", "incomparable": "W066"}.get(how)
                if code:
                    out.append(
                        Finding(
                            code,
                            f"family {fc.origin_id!r} says {fc.plain!r}, here {c.plain!r}",
                            P + ("value",),
                        )
                    )
    return out


def _primes_of(nf: T.NF, which: str) -> list[int]:
    """The primes of the known torsion of a normal form; without 2 for 'odd'."""
    ps = sorted(
        {
            p
            for q in nf.torsion
            for p in range(2, q + 1)
            if q % p == 0 and T.is_prime(p)
        }
    )
    return [p for p in ps if which == "all" or p != 2]


def check_exponents(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    """E069: a value whose p-primary part has a summand Z/p^f with f > e inside the region of an
    exponent rule `p^e` (SPEC §2.4.1). Checked against entries, table cells and family values on
    a base the rule applies to. A value completed at q has no p-part for p != q; a rule completed
    at q speaks only of q; an inverted characteristic is not checked (the prime is unknown).
    E056: a free, p-adic, ℓ-adic or rational summand inside the region of a rule with an unnamed
    bound (the groups there are torsion); checked whatever the localizations, since completing,
    rationalizing or inverting a prime keeps a torsion group torsion (or makes it 0)."""
    rules = [r for r in A.rules.values() if r.get("kind") == "exponent"]
    if not rules:
        return []
    out: list[Finding] = []
    index = {e.get("id"): i for i, e in _items(d, "entries")}
    vals: list[tuple[Candidate, Path, dict[str, Any]]] = []
    for en in A.active_entries():
        vals.append((A.entry_candidate(en), ("entries", index[en["id"]]), en))
    for i, tb in _items(d, "tables"):
        for j, c in enumerate(A.table_candidates(tb)):
            vals.append((c, ("tables", i, "cells", j), tb))
    for i, fam in _items(d, "families"):
        try:
            vals += [
                (c, ("families", i), fam) for c in A.family_candidates(fam)
            ]
        except (ExprError, KeyError):
            continue  # check_cells reports the expansion
    for r in rules:
        RP: Path = ("rules", list(A.rules).index(r["id"]))
        if (r.get("exponent") or {}).get("bound") == "unnamed":
            out += _unnamed_bound(A, r, vals)
            continue
        rloc = A.localization(r)
        if rloc and (rloc.get("kind") != "completion" or rloc.get("eta")):
            continue
        K = KINDS[A.kind(r["atlas"])]
        try:
            where = compile_expr(r["where"], K.vanishing_names)
        except ExprError:
            continue
        app = A.applicable_bases(r["base"], r["atlas"])
        try:
            neg = [
                K.group_tex(t, s)
                for t, s in A.region(r)
                if (A.exponent_of(r, t, s)[1] or 0) < 0
            ]
        except ExprError:
            continue  # check_expressions reports it
        if neg:
            out.append(
                Finding(
                    "E050",
                    f"exponent < 0 at {neg[0]}",
                    RP + ("exponent", "power"),
                )
            )
            continue
        for c, P, it in vals:
            if c.atlas != r["atlas"] or it["base"]["id"] not in app:
                continue
            if c.term is None or not where(K.coords(c.target, c.source)):
                continue
            if c.localization and (
                c.localization.get("kind") != "completion"
                or c.localization.get("eta")
            ):
                continue  # an η-completion may add η-adic summands (SPEC §13.29)
            try:
                nf = T.normalize(c.term, A.voc)
                primes, e = A.exponent_of(r, c.target, c.source)
            except (T.TermError, ExprError):
                continue
            ps = primes if isinstance(primes, list) else _primes_of(nf, primes)
            for loc in (rloc, c.localization):
                if loc:
                    ps = [p for p in ps if p == loc["at"]]
            for p in ps:
                f = T.p_exponent(nf, p)
                if e is not None and f > e:
                    out.append(
                        Finding(
                            "E069",
                            f"{c.plain!r} has the summand Z/{p**f}; rule {r['id']!r} "
                            f"says {p}^{e} kills its {p}-primary part",
                            P + ("value",),
                        )
                    )
    return out


def _unnamed_bound(
    A: Atlas,
    r: dict[str, Any],
    vals: list[tuple[Candidate, Path, dict[str, Any]]],
) -> list[Finding]:
    """E056 for one exponent rule with an unnamed bound (SPEC §2.4.1)."""
    K = KINDS[A.kind(r["atlas"])]
    try:
        where = compile_expr(r["where"], K.vanishing_names)
    except ExprError:
        return []  # check_expressions reports it
    app = A.applicable_bases(r["base"], r["atlas"])
    out: list[Finding] = []
    for c, P, it in vals:
        if c.atlas != r["atlas"] or it["base"]["id"] not in app:
            continue
        if c.term is None or not where(K.coords(c.target, c.source)):
            continue
        try:
            nf = T.normalize(c.term, A.voc)
        except (T.TermError, ExprError):
            continue
        free = nf.rank + nf.lrank + len(nf.padic) + nf.qrank
        if free:
            out.append(
                Finding(
                    "E056",
                    f"{c.plain!r} has a summand that is not torsion; rule {r['id']!r} says "
                    "some N kills every group there",
                    P + ("value",),
                )
            )
    return out


def _all_citations(
    d: dict[str, Any],
) -> Iterator[tuple[Path, dict[str, Any], list[Any]]]:
    """(path of the citations list, its item, the list) for every list of citations an item has:
    its own, its implications', its table cells'."""
    for key in (*ITEM_LISTS, "map_rules", "notes"):
        for i, it in _items(d, key):
            yield (key, i, "citations"), it, it.get("citations") or []
            for j, im in enumerate(it.get("implications") or []):
                yield (
                    (key, i, "implications", j, "citations"),
                    it,
                    im.get("citations") or [],
                )
            for j, c in enumerate(
                it.get("cells") or [] if key == "tables" else []
            ):
                yield (
                    (key, i, "cells", j, "citations"),
                    it,
                    c.get("citations") or [],
                )


def check_citation_roles(d: dict[str, Any]) -> list[Finding]:
    """SPEC §13.10. E088: a citation marked both `transcribed_from` and `second_hand` (the source
    the values were read off has been read). E089: an item at `citation_checked` whose own
    citations are all second hand (an attribution taken at second hand never raises the level).
    E091: a citation of a reference marked `not_seen` (no version of it was read) that is not
    `second_hand`."""
    out: list[Finding] = []
    unseen = {r["id"] for r in d.get("references") or [] if r.get("not_seen")}
    for P, it, cits in _all_citations(d):
        for j, c in enumerate(cits):
            if c.get("ref") in unseen and not c.get("second_hand"):
                out.append(
                    Finding(
                        "E091",
                        f"{c.get('ref')!r} is marked not_seen, so this citation is second hand",
                        P + (j,),
                    )
                )
            if c.get("second_hand") and c.get("role") == "transcribed_from":
                out.append(
                    Finding(
                        "E088",
                        f"{c.get('ref')!r} is what the values were transcribed from, "
                        "so it was read: not second hand",
                        P + (j,),
                    )
                )
        if (
            P[-1] == "citations"
            and len(P) == 3
            and (it.get("verification") or {}).get("level")
            == "citation_checked"
            and cits
            and all(c.get("second_hand") for c in cits)
        ):
            out.append(
                Finding(
                    "E089",
                    "citation_checked, but every citation is second hand",
                    P[:2] + ("verification", "level"),
                )
            )
    return out


def lean_ns(kind: str) -> str:
    return f"AtlasOfSpheres.{FOLDER.get(kind, 'Unstable')}"


def check_lean(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []
    for i, e in _items(d, "entries"):
        lean = e.get("lean") or {}
        P = ("entries", i, "lean")
        if lean.get("status", "none") == "none":
            if (
                lean.get("declaration")
                or lean.get("file")
                or lean.get("statement")
            ):
                out.append(
                    Finding(
                        "E072",
                        "declaration/file/statement set while status is none",
                        P,
                    )
                )
            continue
        kind = A.kind(e.get("atlas", ""))
        want = f"{lean_ns(kind)}.{e['id']}"
        if lean.get("declaration") and lean["declaration"] != want:
            out.append(
                Finding(
                    "E070",
                    f"declaration {lean['declaration']!r}, expected {want!r}",
                    P + ("declaration",),
                )
            )
    return out


def check_lean_statements(
    dom: domain.Domain, d: dict[str, Any]
) -> list[Finding]:
    """E071: an entry whose Lean status is tracked has a statement (SPEC §15.5)."""
    blocks, skipped = L.blocks(dom, d)
    have = {b.entry for b in blocks if b.entry}
    why = dict(s.split(": ", 1) for s in skipped)
    out = []
    for i, e in _items(d, "entries"):
        status = (e.get("lean") or {}).get("status", "none")
        if status != "none" and e["id"] not in have:
            out.append(
                Finding(
                    "E071",
                    f"no Lean statement ({why.get(e['id'], 'unknown')}); give lean.statement or status none",
                    ("entries", i, "lean"),
                )
            )
    return out


def check_implications(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    out = []
    for i, e in _items(d, "entries"):
        for j, im in enumerate(e.get("implications", []) or []):
            P = ("entries", i, "implications", j)
            m = A.maps.get(im.get("via"))
            if not m:
                continue
            if m["from"] != e["atlas"]:
                out.append(
                    Finding(
                        "E083",
                        f"map {m['id']!r} starts at {m['from']!r}, entry is in {e['atlas']!r}",
                        P + ("via",),
                    )
                )
                continue
            at = im.get("at_base") or e["base"]["id"]
            need = m.get("requires_property")
            if need and need not in (A.bases.get(at) or {}).get(
                "properties", []
            ):
                out.append(
                    Finding(
                        "E080",
                        f"{m['id']} needs a base with {need!r}; {at!r} has none (set at_base)",
                        P,
                    )
                )
    return out


def cell_resolver(
    A: Atlas,
    table: dict[tuple[Any, ...], dict[str, Any]],
    base: str,
    seen: list[tuple[T.Sym, dict[str, Any]]] | None = None,
) -> T.Resolver:
    """Resolve a cell symbol (`pi^s_k`, `stable pi_{a,b}`) to the value its cell holds, if known.

    A cell of an atlas over the same base is looked up over that base; an atlas without that
    base (the classical ones) over any of its bases. `seen`, if given, collects each symbol
    resolved with the value (`group_value`'s dict) it was resolved to."""

    def resolve(s: T.Sym) -> T.Term | None:
        sym = A.symbols.get(s.id) or {}
        cell = sym.get("cell")
        if not cell or cell.get("atlas") not in A.atlases:
            return None

        def fill(idx: dict[str, Any]) -> dict[str, int]:
            out: dict[str, int] = {}
            for k, v in idx.items():
                m = re.fullmatch(r"#(\d+)", str(v))
                if m:
                    i = int(m.group(1))
                    if i >= len(s.idx) or not isinstance(s.idx[i], int):
                        raise T.TermError(f"slot {v} of {s.id} is not a number")
                    out[k] = int(s.idx[i])
                else:
                    out[k] = int(v)
            return out

        aid = cell["atlas"]
        key = cell_key(
            fill(cell.get("target") or {}), fill(cell.get("source") or {})
        )
        bases = A.atlas_bases(aid)
        for b in [base] if base in bases else bases:
            gv = A.group_value(table, aid, key, b)
            if gv and not gv["cand"].localization:
                out = A.plain_term(str(gv["plain"]))
                if out is not None and seen is not None:
                    seen.append((s, gv))
                return out
        return None

    return resolve


def compare_values(
    A: Atlas,
    ta: T.Term | None,
    pa: str,
    tb: T.Term | None,
    pb: str,
    ra: T.Resolver | None = None,
    rb: T.Resolver | None = None,
) -> str:
    """'equal', 'different', 'incomparable' or 'open' (SPEC §15.2); free text compares as text."""
    if ta is None or tb is None:
        same = pa.replace(" ", "") == pb.replace(" ", "")
        return "equal" if same else "different"
    try:
        return T.compare(
            T.normalize(ta, A.voc, ra), T.normalize(tb, A.voc, rb or ra)
        )
    except T.TermError:
        return "incomparable"


def localized_differs(A: Atlas, ca: Candidate, cb: Candidate) -> bool:
    """W068: two candidates of one cell with different localizations differ after localizing.
    A completion is compared once; an inverted characteristic on every base the two share that
    fixes its characteristic (SPEC §13.15), so `Z/24` over a field of characteristic 2 differs
    from an inverted `Z/24`, and agrees with an inverted `Z/3`."""
    loc = ca.localization or cb.localization
    if not (
        loc
        and loc.get("kind") == "inversion"
        and not (ca.localization and cb.localization)
    ):
        return compare_localized(A, ca, cb) == "different"
    for b in sorted(set(ca.bases) & set(cb.bases)):
        ch = characteristic(A.bases.get(b) or {})
        if ch is None:
            continue
        how = compare_loc_terms(
            A,
            ca.term,
            ca.plain,
            ca.localization,
            cb.term,
            cb.plain,
            cb.localization,
            char=ch,
        )
        if how == "different":
            return True
    return False


def compare_localized(
    A: Atlas,
    ca: Candidate,
    cb: Candidate,
    ra: T.Resolver | None = None,
    rb: T.Resolver | None = None,
) -> str:
    """Two candidates of one cell, one of them (or both) localized (SPEC §13.11): the same
    localization compares directly; an integral value is completed at p before it is compared
    with a value completed at p. 'skip' where nothing can be said (different localizations, an
    inverted characteristic, free text, opaque summands)."""
    return compare_loc_terms(
        A,
        ca.term,
        ca.plain,
        ca.localization,
        cb.term,
        cb.plain,
        cb.localization,
        ra,
        rb,
    )


def compare_loc_terms(
    A: Atlas,
    ta: T.Term | None,
    pa: str,
    la: dict[str, Any] | None,
    tb: T.Term | None,
    pb: str,
    lb: dict[str, Any] | None,
    ra: T.Resolver | None = None,
    rb: T.Resolver | None = None,
    char: Char | None = None,
    at: dict[str, Any] | None = None,
) -> str:
    """As compare_localized; `char` is the characteristic of the base the two values meet on,
    for a value with the characteristic inverted (SPEC §13.15); without it that is skipped.
    With `at`, both values are first brought to that localization (a map rule that holds after
    completion, SPEC §13.19); without it, the integral one to the other's."""
    if at is None:
        if same_localization(la, lb):
            return compare_values(A, ta, pa, tb, pb, ra, rb)
        if la and lb:
            return "skip"
        to = la or lb
    else:
        to = at
        if same_localization(la, to) and same_localization(lb, to):
            return compare_values(A, ta, pa, tb, pb, ra, rb)
    if ta is None or tb is None:
        return "skip"
    try:
        a = localize_nf(T.normalize(ta, A.voc, ra), to, la, char)
        b = localize_nf(T.normalize(tb, A.voc, rb), to, lb, char)
    except (T.TermError, ExprError):
        return "skip"
    if a is None or b is None:
        return "skip"
    how = T.compare(a, b)
    return how if how in ("equal", "different", "open") else "skip"


def _padics(t: T.Term) -> set[int]:
    """The primes p of every Z_p in a term."""
    if isinstance(t, T.PAdic):
        return {t.p}
    if isinstance(t, T.Sum):
        return set().union(*(_padics(p) for p in t.parts))
    if isinstance(t, T.Ext):
        return _padics(t.sub) | _padics(t.quot)
    if isinstance(t, T.Quot | T.Pow | T.Compl):
        return _padics(t.base)
    return set()


def _has_rat(t: T.Term) -> bool:
    """A `Q` anywhere in a term."""
    if isinstance(t, T.Rat):
        return True
    if isinstance(t, T.Sum):
        return any(_has_rat(p) for p in t.parts)
    if isinstance(t, T.Ext):
        return _has_rat(t.sub) or _has_rat(t.quot)
    if isinstance(t, T.Quot | T.Pow | T.Compl):
        return _has_rat(t.base)
    return False


def check_localization(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    """E034 a localization that is not well placed (completion at a number that is not a prime,
    given on an item and on its base, a base specializing one with another localization, a base
    characteristic that is neither 0 nor a prime);
    E035 a p-adic integer Z_p in a value of an item that is not completed at p (SPEC §13.11);
    E036 `Q` in a value of an item that is not rationalized, E037 a rationalized value with a
    summand Z, Z/n or Z_p (SPEC §13.20); E081 a map rule's or an implication's localization on a
    property that is not an isomorphism, injection or surjection, an inversion, or beside a
    qualifier (SPEC §13.19)."""
    out: list[Finding] = []
    v = d.get("vocabularies") or {}

    def bad_at(loc: Any) -> bool:
        return (
            isinstance(loc, dict)
            and loc.get("kind") == "completion"
            and not (isinstance(loc.get("at"), int) and T.is_prime(loc["at"]))
        )

    for i, b in enumerate(v.get("bases") or []):
        if not isinstance(b, dict):
            continue
        ch = b.get("characteristic")
        if isinstance(ch, int) and ch != 0 and not T.is_prime(ch):
            out.append(
                Finding(
                    "E034",
                    f"characteristic {ch} is neither 0 nor a prime",
                    ("vocabularies", "bases", i, "characteristic"),
                )
            )
        P: Path = ("vocabularies", "bases", i, "localization")
        if bad_at(b.get("localization")):
            out.append(
                Finding("E034", "completion at a number that is not a prime", P)
            )
        for parent in b.get("specializes") or []:
            pl = (A.bases.get(parent) or {}).get("localization")
            if not same_localization(b.get("localization"), pl):
                out.append(
                    Finding(
                        "E034",
                        f"base {b.get('id')!r} specializes {parent!r} with another localization",
                        P,
                    )
                )
    for coll in ITEM_LISTS:
        for i, it in _items(d, coll):
            P = (coll, i, "localization")
            loc = it.get("localization")
            if bad_at(loc):
                out.append(
                    Finding(
                        "E034", "completion at a number that is not a prime", P
                    )
                )
            bid = str((it.get("base") or {}).get("id"))
            if loc and (A.bases.get(bid) or {}).get("localization"):
                out.append(
                    Finding("E034", f"base {bid!r} is localized already", P)
                )
            if isinstance(loc, dict) and loc.get("eta"):
                if A.kind(str(it.get("atlas"))) not in MOTIVIC_KINDS:
                    out.append(
                        Finding(
                            "E038",
                            f"completion at η in the {A.kind(str(it.get('atlas')))} atlas: η is a motivic class",
                            P,
                        )
                    )
                elif coll != "rules" or it.get("kind") != "base_change":
                    if A.eta_is_plain(bid, loc.get("at")):
                        out.append(
                            Finding(
                                "W039",
                                f"over {bid!r} the completion at {loc.get('at')} and η is the "
                                f"{loc.get('at')}-completion (Hu–Kriz–Ormsby): write "
                                f"{{kind: completion, at: {loc.get('at')}}}",
                                P,
                            )
                        )
            eff = A.localization(it)
            ok = (
                {eff["at"]}
                if eff and eff.get("kind") == "completion"
                else set()
            )
            vals: list[tuple[Any, Path]] = []
            if coll in ("entries", "families"):
                vals.append((it.get("value"), (coll, i, "value")))
            for j, c in enumerate(it.get("cells") or []):
                if isinstance(c, dict):
                    vals.append(
                        (c.get("value"), (coll, i, "cells", j, "value"))
                    )
            rational = (eff or {}).get("kind") == "rationalization"
            for val, VP in vals:
                if not isinstance(val, dict) or "sheaf" in val:
                    continue
                t = A.value_term(val)
                extra = (_padics(t) - ok) if t is not None else set()
                if extra:
                    out.append(
                        Finding(
                            "E035",
                            f"Z_{min(extra)} in a value of an item not completed at {min(extra)}",
                            VP,
                        )
                    )
                if t is not None and not rational and _has_rat(t):
                    out.append(
                        Finding(
                            "E036",
                            "Q in a value of an item not rationalized",
                            VP,
                        )
                    )
                if t is not None and rational:
                    try:
                        nf = T.normalize(T.instantiate(t, _ones(t)), A.voc)
                    except (T.TermError, ExprError, KeyError):
                        continue
                    if (
                        nf.rank
                        or nf.torsion
                        or nf.padic
                        or nf.lrank
                        or nf.ltorsion
                    ):
                        out.append(
                            Finding(
                                "E037",
                                f"a rationalized value with an integral, finite or p-adic summand: "
                                f"{T.nf_plain(nf)}",
                                VP,
                            )
                        )
    out += _map_rule_localizations(d)
    return out


def _ones(t: T.Term) -> dict[str, int]:
    """An environment giving 1 to every name of a family's templates in t (to read its shape)."""
    names: set[str] = set()

    def walk(x: T.Term) -> None:
        if isinstance(x, T.Sym | T.Quot):
            for i in x.idx if isinstance(x, T.Sym) else (x.n,):
                if isinstance(i, str):
                    names.update(re.findall(r"[A-Za-z_]\w*", i))
        if isinstance(x, T.Sum):
            for p in x.parts:
                walk(p)
        elif isinstance(x, T.Ext):
            walk(x.sub)
            walk(x.quot)
        elif isinstance(x, T.Quot | T.Pow | T.Compl):
            walk(x.base)

    walk(t)
    return dict.fromkeys(names, 1)


def _map_rule_localizations(d: dict[str, Any]) -> list[Finding]:
    """E081 (SPEC §13.19) on map rules and on entries' implications."""
    out: list[Finding] = []
    places: list[tuple[dict[str, Any], Path]] = [
        (r, ("map_rules", i)) for i, r in _items(d, "map_rules")
    ]
    for i, e in _items(d, "entries"):
        places += [
            (im, ("entries", i, "implications", j))
            for j, im in enumerate(e.get("implications") or [])
            if isinstance(im, dict)
        ]
    for it, P in places:
        loc = it.get("localization")
        if not loc:
            continue
        why = None
        if loc.get("kind") == "inversion":
            why = "the characteristic of which base? an inversion is not carried along a map"
        elif it.get("property") not in LOCALIZABLE_PROPS:
            why = f"property {it.get('property')!r} carries no value"
        elif it.get("qualifier"):
            why = "a qualifier beside a localization"
        elif loc.get("kind") == "completion" and not (
            isinstance(loc.get("at"), int) and T.is_prime(loc["at"])
        ):
            why = "completion at a number that is not a prime"
        if why:
            out.append(Finding("E081", why, P + ("localization",)))
    return out


def check_terms(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    """E053 broken symbol patterns; W067 values that are not terms (SPEC §15.2)."""
    out: list[Finding] = []
    v = d.get("vocabularies") or {}
    for key in ("sheaves", "symbols"):
        for i, sy in enumerate(v.get(key) or []):
            if key == "sheaves" and sy.get("constant"):
                continue
            try:
                sym = T.make_symbol(str(sy.get("id")), sy["plain"], sy["latex"])
            except (T.TermError, KeyError) as e:
                out.append(Finding("E053", str(e), ("vocabularies", key, i)))
                continue
            used = {int(x) for x in re.findall(r"#(\d+)", sy.get("lean") or "")}
            if not used <= set(range(sym.arity)):
                out.append(
                    Finding(
                        "E053",
                        f"lean uses slots {sorted(used)}, the symbol has {sym.arity}",
                        ("vocabularies", key, i, "lean"),
                    )
                )
            cell = sy.get("cell")
            if cell and cell.get("atlas") not in A.atlases:
                out.append(
                    Finding(
                        "E023",
                        f"unknown atlas {cell.get('atlas')!r}",
                        ("vocabularies", key, i, "cell", "atlas"),
                    )
                )

    def value(val: Any, P: Path) -> None:
        if not isinstance(val, dict) or "sheaf" in val:
            return
        try:
            T.parse(str(val.get("plain", "")), A.voc)
        except T.TermError as e:
            out.append(Finding("W067", f"value is not a term: {e}", P))

    for coll in ("entries", "families"):
        for i, it in _items(d, coll):
            value(it.get("value"), (coll, i, "value"))
    for i, tb in _items(d, "tables"):
        for j, c in enumerate(tb.get("cells") or []):
            if isinstance(c, dict):
                value(c.get("value"), ("tables", i, "cells", j, "value"))
    for i, sh in enumerate(v.get("sheaves") or []):
        for j, ev in enumerate(sh.get("evaluations") or []):
            value(ev, ("vocabularies", "sheaves", i, "evaluations", j))
    return out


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


def check_map_constraints(A: Atlas, d: dict[str, Any]) -> list[Finding]:
    """Map rules that say `nonzero` or `image_in` (SPEC §13.12), against the cells they join.

    E050 a multiple that is not positive on a cell of the region; E085 a nonzero map with a zero
    source or target, or with an entry saying the map is zero there, and an image in n·B (n > 1)
    of a map that is also an isomorphism or surjective onto a nonzero B; W086 an image_in whose
    target is known and is not ℤ. One finding per map rule (the first cell). Localized values are
    not used: a group that vanishes after completion need not vanish."""
    idx = {r.get("id"): i for i, r in _items(d, "map_rules")}
    rules = {
        rid
        for rid, r in A.map_rules.items()
        if r.get("property") in ("nonzero", "image_in")
    }
    if not rules:
        return []
    try:
        table = A.resolve(A.base_candidates())
        edges = A.edges()
    except (ExprError, KeyError, ValueError) as ex:
        return [Finding("E050", f"map rule evaluation failed: {ex}")]
    found: dict[str, Finding] = {}

    def report(rid: str, code: str, msg: str, *extra: str | int) -> None:
        found.setdefault(
            rid, Finding(code, msg, ("map_rules", idx[rid], *extra))
        )

    for ed in edges:
        mine = [
            p
            for p in ed["props"]
            if p["by"] in rules
            and not p.get("qualifier")
            and not p.get("localization")
        ]
        if not mine:
            continue
        (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
        FK, TK = KINDS[A.kind(ed["from"])], KINDS[A.kind(ed["to"])]
        where = f"{FK.group_tex(t0, s0)} → {TK.group_tex(t1, s1)}"
        for p in mine:
            if p["property"] == "image_in" and p["multiple"] < 1:
                report(
                    p["by"],
                    "E050",
                    f"multiple {p['multiple']} < 1 at {where}",
                    "image_in",
                    "multiple",
                )
        for base in ed["bases"]:
            tb = base if ed["to_base"] == "same" else ed["to_base"]
            a = _concrete_nf(
                A, A.group_value(table, ed["from"], cell_key(t0, s0), base)
            )
            b = _concrete_nf(
                A, A.group_value(table, ed["to"], cell_key(t1, s1), tb)
            )
            here = [p for p in mine if p["base"] in A.ancestors(base)]
            others = [
                p
                for p in ed["props"]
                if not p.get("qualifier")
                and not p.get(
                    "localization"
                )  # onto only after completion: not here
                and p["base"] in A.ancestors(base)
            ]
            for p in here:
                if p["property"] == "nonzero":
                    if (a is not None and a.zero) or (b is not None and b.zero):
                        report(
                            p["by"],
                            "E085",
                            f"the map is nonzero, but a group is 0 at {where}",
                        )
                    zero = [o["by"] for o in others if o["property"] == "zero"]
                    if zero:
                        report(
                            p["by"],
                            "E085",
                            f"the map is nonzero, but {zero[0]!r} says it is zero at {where}",
                        )
                    continue
                if b is not None and b != T.NF(rank=1):
                    report(
                        p["by"],
                        "W086",
                        f"image in {p['multiple']}·B for B = {T.nf_plain(b)}, not ℤ, at {where}",
                    )
                onto = [
                    o["by"]
                    for o in others
                    if o["property"]
                    in ("iso", "surjective", "split_surjective")
                ]
                if p["multiple"] > 1 and onto and b is not None and not b.zero:
                    report(
                        p["by"],
                        "E085",
                        f"the image lies in {p['multiple']}·B, but {onto[0]!r} says the map is onto "
                        f"B = {T.nf_plain(b)} at {where}",
                    )
    return list(found.values())


def check_maps_agree(A: Atlas) -> list[Finding]:
    """W065: two cells joined by a proved, unqualified isomorphism carry different values, or
    an ℓ-completion's target cell does not hold the completion of its source cell's value. An
    isomorphism after localization compares both values brought to that localization (SPEC
    §13.19); an integral one is preferred where both hold."""
    out: list[Finding] = []
    try:
        table = A.resolve(A.base_candidates())
    except (ExprError, KeyError):
        return out
    for ed in A.edges():
        for prop, label in (("iso", "iso"), ("completion", "ℓ-completion")):
            props = proved_props(ed, prop)
            if not props:
                continue
            (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
            for base in ed["bases"]:
                here = [p for p in props if p["base"] in A.ancestors(base)]
                if not here:
                    continue
                at = here[0].get("localization")
                tb = base if ed["to_base"] == "same" else ed["to_base"]
                a = A.group_value(table, ed["from"], cell_key(t0, s0), base)
                b = A.group_value(table, ed["to"], cell_key(t1, s1), tb)
                if not (a and b):
                    continue
                la, lb = a["cand"].localization, b["cand"].localization
                if prop == "completion" and la:
                    continue  # no ℓ-completion of a localized value
                ta = A.plain_term(a["plain"])
                if prop == "completion" and ta is not None:
                    ta = T.complete(ta)
                how = compare_loc_terms(
                    A,
                    ta,
                    a["plain"],
                    la,
                    A.plain_term(b["plain"]),
                    b["plain"],
                    lb,
                    cell_resolver(A, table, base),
                    cell_resolver(A, table, tb),
                    at=at,
                )
                code = {"different": "W065", "incomparable": "W066"}.get(how)
                if code:
                    after = f" after {localization_label(at)}" if at else ""
                    out.append(
                        Finding(
                            code,
                            f"{ed['map']}: {KINDS[A.kind(ed['from'])].group_tex(t0, s0)} = {a['plain']} "
                            f"but {KINDS[A.kind(ed['to'])].group_tex(t1, s1)} = {b['plain']} "
                            f"({label}{after} by {here[0]['by']})",
                        )
                    )
    return out


def check_direct_sums(A: Atlas) -> list[Finding]:
    """W065 (SPEC §2.4.2): a cell in the region of a direct-sum rule holds a value other than the
    sum of its summands' values; W066 where the two cannot be compared. Both come from the base
    candidates (entries, tables, families, isomorphism and vanishing rules), never from transport."""
    rules = [r for r in A.rules.values() if r.get("kind") == "direct_sum"]
    if not rules:
        return []
    out: list[Finding] = []
    try:
        table = A.resolve(A.base_candidates())
    except (ExprError, KeyError):
        return out
    for r in rules:
        K = KINDS[A.kind(r["atlas"])]
        P: Path = ("rules", list(A.rules).index(r["id"]))
        app = A.applicable_bases(r["base"], r["atlas"])
        try:
            region = [(t, s, A.summand_cells(r, t, s)) for t, s in A.region(r)]
        except (ExprError, KeyError):
            continue  # check_expressions reports it
        for t, s, cells in region:
            for b in sorted(app):
                have = A.group_value(table, r["atlas"], cell_key(t, s), b)
                if not have:
                    continue
                d = A.direct_sum(r, cells, b, table)
                if d is None:
                    continue
                how = compare_loc_terms(
                    A,
                    A.plain_term(str(have["plain"])),
                    str(have["plain"]),
                    have["cand"].localization,
                    d["term"],
                    d["plain"],
                    d["localization"],
                    cell_resolver(A, table, b),
                    cell_resolver(A, table, b),
                    char=characteristic(A.bases.get(b) or {}),
                )
                code = {"different": "W065", "incomparable": "W066"}.get(how)
                if code:
                    out.append(
                        Finding(
                            code,
                            f"{K.group_tex(t, s)} = {have['plain']} ({have['cand'].origin_id}), "
                            f"but the direct sum {r['id']!r} gives {d['plain']}",
                            P,
                        )
                    )
    return out


def _base_rule_shape(
    A: Atlas, r: dict[str, Any], atlas: str, P: Path
) -> list[Finding]:
    """E095 (SPEC §13.29): `from_base` on a rule of another kind, or a base rule without one, without
    a completion as its localization, not at sections level, or carrying a base to itself; E010 and
    E024 for its source base as for any base."""
    out: list[Finding] = []
    frm = r.get("from_base")
    if r.get("kind") != "base_change":
        if frm is not None:
            out.append(
                Finding(
                    "E095",
                    "from_base belongs to a rule of kind base_change",
                    P + ("from_base",),
                )
            )
        return out
    if frm is None:
        return out + [Finding("E095", "a base rule needs from_base", P)]
    if frm not in A.bases:
        out.append(Finding("E010", f"unknown base {frm!r}", P + ("from_base",)))
    elif frm not in A.atlas_bases(atlas):
        out.append(
            Finding(
                "E024",
                f"base {frm!r} is not used by atlas {atlas!r}",
                P + ("from_base",),
            )
        )
    loc = r.get("localization") or {}
    if loc.get("kind") != "completion":
        out.append(
            Finding(
                "E095",
                "a base rule carries completed values only: localization {kind: completion, at: ℓ}",
                P + ("localization",),
            )
        )
    if (r.get("level") or "sections") != "sections":
        out.append(
            Finding(
                "E095",
                "a base rule carries groups (sections level): a homotopy sheaf over one base is not one over another",
                P + ("level",),
            )
        )
    if (r.get("base") or {}).get("id") == frm:
        out.append(
            Finding(
                "E095",
                f"base rule from {frm!r} to itself",
                P + ("base", "id"),
            )
        )
    return out


def check_base_rules(A: Atlas) -> list[Finding]:
    """W065 for base rules (SPEC §13.29): where a target base holds its own value at the rule's
    localization (from an entry, table, family or rule, not carried), it agrees with the value the
    rule reads on its source base."""
    out: list[Finding] = []
    rules = [
        r
        for r in A.rules.values()
        if r.get("kind") == "base_change" and A.base_rule_ok(r)
    ]
    if not rules:
        return out
    try:
        table = A.resolve(A.base_candidates())
    except (ExprError, KeyError):
        return out
    for r in rules:
        atlas = r["atlas"]
        K = KINDS[A.kind(atlas)]
        try:
            where = A.rule_where(r)
        except ExprError:
            continue
        loc = r.get("localization") or {}
        targets = A.base_rule_targets(r)
        for t, s in A.window(atlas):
            if not where(K.coords(t, s)):
                continue
            key = cell_key(t, s)
            src = A.base_rule_source(table, r, key)
            slot = table.get((atlas, key, "sections"))
            if src is None or not slot:
                continue
            for c in slot["cands"]:
                if c.status == "open_unknown" or not same_localization(
                    c.localization, loc
                ):
                    continue
                req = list(r["base"].get("requires") or [])
                hit = [b for b in targets if covers(c, b, req)]
                if c is src["cand"] or not hit:
                    continue
                how = compare_values(
                    A,
                    A.plain_term(str(src["plain"])),
                    str(src["plain"]),
                    c.term,
                    c.plain,
                )
                code = {"different": "W065", "incomparable": "W066"}.get(how)
                if code:
                    out.append(
                        Finding(
                            code,
                            f"{r['id']}: {K.group_tex(t, s)} = {src['plain']} over {r['from_base']} "
                            f"but {c.plain} from {c.origin_id} over {hit[0]}",
                            ("rules", list(A.rules).index(r["id"])),
                        )
                    )
    return out
