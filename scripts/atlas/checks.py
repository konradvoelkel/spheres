"""Referential, index, status, cell, map and Lean checks (SPEC §3.1 and §13)."""

from __future__ import annotations

from collections.abc import Iterator

from .expr import ExprError, compile_expr
from .findings import Finding
from .kinds import KINDS, MAPS, cell_key
from .model import Atlas, levels_of, template_exprs

ITEM_LISTS = ("entries", "tables", "families", "rules")


def _items(d: dict, key: str) -> Iterator[tuple[int, dict]]:
    for i, it in enumerate(d.get(key) or []):
        if isinstance(it, dict):
            yield i, it


def check_all(plain: dict) -> list[Finding]:
    A = Atlas(plain)
    out: list[Finding] = []
    out += check_ids(plain)
    out += check_vocab(A, plain)
    out += check_refs(A, plain)
    out += check_expressions(A, plain)
    if any(
        f.code in ("E050", "E016", "E010", "E023", "E025", "E015", "E026")
        for f in out
    ):
        return out
    out += check_items(A, plain)
    out += check_graph(A, plain)
    out += check_cells(A, plain)
    out += check_lean(A, plain)
    out += check_implications(A, plain)
    out += check_maps_agree(A)
    return out


def check_ids(d: dict) -> list[Finding]:
    out, seen = [], {}
    for key in (*ITEM_LISTS, "map_rules", "notes"):
        for i, it in _items(d, key):
            iid = it.get("id")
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
        ids: set = set()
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


def _citations(A: Atlas, cits, path: tuple) -> list[Finding]:
    return [
        Finding(
            "E014",
            f"unknown reference {c.get('ref')!r}",
            path + ("citations", j, "ref"),
        )
        for j, c in enumerate(cits or [])
        if c.get("ref") not in A.references
    ]


def _verification(v: dict, path: tuple) -> list[Finding]:
    if v.get("level") in ("citation_checked", "expert_reviewed") and (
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
_MATH = __import__("re").compile(r"\$[^$]*\$")
_QUOTE = __import__("re").compile(r"“([^”]*)”|\"([^\"]*)\"")


def _words(s: str) -> int:
    return len(_MATH.sub("M", s).split())


NOTE_WORDS = 160


def _summary(s: dict, P: tuple, limit: int = SUMMARY_WORDS) -> list[Finding]:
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


def check_vocab(A: Atlas, d: dict) -> list[Finding]:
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
            P = ("vocabularies", "techniques", i, "summary")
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
                if set(A.atlas_bases(m["from"])) - set(A.atlas_bases(m["to"])):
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
    A: Atlas, base: dict, atlas: str | None, P: tuple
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


def _keys(A: Atlas, atlas: str, it: dict, P: tuple) -> list[Finding]:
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


def check_refs(A: Atlas, d: dict) -> list[Finding]:
    out = []
    for key in ITEM_LISTS:
        for i, it in _items(d, key):
            P = (key, i)
            atlas = it.get("atlas")
            if atlas not in A.atlases:
                out.append(
                    Finding("E023", f"unknown atlas {atlas!r}", P + ("atlas",))
                )
                continue
            out += _base_use(A, it.get("base") or {}, atlas, P)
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
            out += _verification(
                it.get("verification") or {}, P + ("verification",)
            )
            for j, c in enumerate(it.get("conditional_on", []) or []):
                if c not in A.entries:
                    out.append(
                        Finding(
                            "E017",
                            f"unknown entry {c!r}",
                            P + ("conditional_on", j),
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
            else:
                out += _keys(A, c["atlas"], c, P + ("about", j))
    for i, r in _items(d, "map_rules"):
        P = ("map_rules", i)
        if r.get("map") not in A.maps:
            out.append(
                Finding("E015", f"unknown map {r.get('map')!r}", P + ("map",))
            )
            continue
        out += _base_use(A, r.get("base") or {}, A.maps[r["map"]]["from"], P)
        out += _citations(A, r.get("citations"), P)
        out += _verification(r.get("verification") or {}, P + ("verification",))
    return out


def check_expressions(A: Atlas, d: dict) -> list[Finding]:
    out = []
    for i, f in _items(d, "families"):
        names = set(f.get("params", []))
        exprs = [(("where",), f.get("where"))]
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
            compile_expr(r.get("where", "True"), names)
        except ExprError as e:
            out.append(Finding("E050", str(e), ("rules", i, "where")))
        if r.get("kind") == "isomorphism" and len(r.get("between") or []) != 2:
            out.append(
                Finding(
                    "E050",
                    "isomorphism rule needs `between` with two spheres",
                    ("rules", i),
                )
            )
    for i, r in _items(d, "map_rules"):
        m = A.maps.get(r.get("map"))
        if not m or m.get("from") not in A.atlases:
            continue
        try:
            compile_expr(
                r.get("where"), KINDS[A.kind(m["from"])].vanishing_names
            )
        except ExprError as e:
            out.append(Finding("E050", str(e), ("map_rules", i, "where")))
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


def _status(it: dict, P: tuple) -> list[Finding]:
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
    if st == "proved" and not any(
        (c.get("locator") or "").strip() for c in it.get("citations", []) or []
    ):
        out.append(
            Finding(
                "E041",
                "proved needs at least one citation with a locator",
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


def check_items(A: Atlas, d: dict) -> list[Finding]:
    out = []

    def cell(atlas: str, t: dict, s: dict, gk, P: tuple):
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


def check_graph(A: Atlas, d: dict) -> list[Finding]:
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


def check_cells(A: Atlas, d: dict) -> list[Finding]:
    out = []
    index = {e.get("id"): i for i, e in _items(d, "entries")}
    explicit: list[tuple] = []  # (candidate, path)
    for e in A.active_entries():
        explicit.append((A.entry_candidate(e), ("entries", index[e["id"]]), e))
    for i, tb in _items(d, "tables"):
        for j, c in enumerate(A.table_candidates(tb)):
            explicit.append((c, ("tables", i, "cells", j), tb))
    seen: dict[tuple, str] = {}
    for c, P, it in explicit:
        key = (c.pos, it["base"]["id"])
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
    for fid, cs in fam.items():
        if not cs:
            out.append(
                Finding(
                    "W052",
                    f"family {fid!r} has no cell in the display window",
                    ("families", list(A.families).index(fid)),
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
    fam_at: dict[tuple, list] = {}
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
            if fc.zero != c.zero:
                out.append(
                    Finding(
                        "E062",
                        f"family {fc.origin_id!r} says {fc.plain!r}, here {c.plain!r}",
                        P + ("value",),
                    )
                )
            elif fc.plain.replace(" ", "") != c.plain.replace(" ", ""):
                out.append(
                    Finding(
                        "W063",
                        f"family {fc.origin_id!r} says {fc.plain!r}, here {c.plain!r}",
                        P + ("value",),
                    )
                )
    return out


def lean_expressible(e: dict, A: Atlas) -> bool:
    lean = e.get("lean") or {}
    if (lean.get("statement") or "").strip():
        return True
    if A.kind(e.get("atlas", "")) != "motivic_unstable":
        return False
    val = e.get("value") or {}
    if "sheaf" in val:
        return True
    try:
        return A.render_value(val)["zero"]
    except (KeyError, ExprError):
        return False


def check_lean(A: Atlas, d: dict) -> list[Finding]:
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
        want = f"MotivicAtlas.Unstable.{e['id']}"
        if lean.get("declaration") and lean["declaration"] != want:
            out.append(
                Finding(
                    "E070",
                    f"declaration {lean['declaration']!r}, expected {want!r}",
                    P + ("declaration",),
                )
            )
        if not lean_expressible(e, A):
            out.append(
                Finding(
                    "E071",
                    "value is neither zero nor a named sheaf of the motivic unstable atlas; give lean.statement or status none",
                    P,
                )
            )
    return out


def check_implications(A: Atlas, d: dict) -> list[Finding]:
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


STEM = __import__("re").compile(r"pi\^s_(-?\d+)")


def _resolve_stems(A: Atlas, table: dict, plain: str) -> str:
    """Replace a symbolic classical stem `pi^s_k` by its value in the classical stable atlas, if known."""
    stable = [a for a in A.atlases if A.kind(a) == "classical_stable"]

    def sub(m):
        for a in stable:
            for b in A.atlas_bases(a):
                gv = A.group_value(
                    table, a, cell_key({}, {"k": int(m.group(1))}), b
                )
                if gv:
                    return gv["plain"]
        return m.group(0)

    return STEM.sub(sub, plain)


def check_maps_agree(A: Atlas) -> list[Finding]:
    """W065: two cells joined by a proved, unqualified isomorphism carry different values."""
    out = []
    try:
        table = A.resolve(A.base_candidates())
    except (ExprError, KeyError):
        return out
    for ed in A.edges():
        iso = [
            p
            for p in ed["props"]
            if p["property"] == "iso"
            and not p.get("qualifier")
            and p["status"] == "proved"
        ]
        if not iso:
            continue
        (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
        for base in ed["bases"]:
            if not any(p["base"] in A.ancestors(base) for p in iso):
                continue
            tb = base if ed["to_base"] == "same" else ed["to_base"]
            a = A.group_value(table, ed["from"], cell_key(t0, s0), base)
            b = A.group_value(table, ed["to"], cell_key(t1, s1), tb)
            if (
                a
                and b
                and _resolve_stems(A, table, a["plain"]).replace(" ", "")
                != _resolve_stems(A, table, b["plain"]).replace(" ", "")
            ):
                out.append(
                    Finding(
                        "W065",
                        f"{ed['map']}: {KINDS[A.kind(ed['from'])].group_tex(t0, s0)} = {a['plain']} "
                        f"but {KINDS[A.kind(ed['to'])].group_tex(t1, s1)} = {b['plain']} (iso by {iso[0]['by']})",
                    )
                )
    return out
