"""Referential, index, status, cell-consistency and Lean checks (SPEC §3.1, items 2-6)."""
from __future__ import annotations

from typing import Any, Iterator

from .expr import CELL_NAMES, ExprError, compile_expr, coords
from .findings import Finding
from .model import Atlas, realization_target, template_exprs

ITEM_LISTS = ("entries", "families", "rules")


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
    if any(f.code in ("E050", "E016", "E010") for f in out):
        return out  # expansion would fail on the same errors
    out += check_entries(A, plain)
    out += check_graph(A, plain)
    out += check_cells(A, plain)
    out += check_lean(A, plain)
    out += check_implications(A, plain)
    return out


def check_ids(d: dict) -> list[Finding]:
    out = []
    seen: dict[str, tuple] = {}
    for key in ITEM_LISTS:
        for i, it in _items(d, key):
            iid = it.get("id")
            if iid in seen:
                out.append(Finding("E020", f"id {iid!r} already used at {seen[iid][0]}", (key, i, "id")))
            else:
                seen[iid] = (f"{key}[{iid}]",)
    for key in ("references", "external_targets"):
        ids: set = set()
        for i, it in _items(d, key):
            if it.get("id") in ids:
                out.append(Finding("E020", f"duplicate id {it.get('id')!r}", (key, i, "id")))
            ids.add(it.get("id"))
    for key, items in (d.get("vocabularies") or {}).items():
        ids = set()
        for i, it in enumerate(items or []):
            if isinstance(it, dict):
                if it.get("id") in ids:
                    out.append(Finding("E020", f"duplicate id {it.get('id')!r}", ("vocabularies", key, i, "id")))
                ids.add(it.get("id"))
    return out


def check_vocab(A: Atlas, d: dict) -> list[Finding]:
    out = []
    v = d.get("vocabularies") or {}
    for i, b in enumerate(v.get("bases") or []):
        for j, parent in enumerate(b.get("specializes", []) or []):
            if parent not in A.bases:
                out.append(Finding("E022", f"base {b['id']!r} specializes unknown base {parent!r}",
                                   ("vocabularies", "bases", i, "specializes", j)))
        if b["id"] in A.ancestors(b["id"])[1:] or _cyclic(A, b["id"]):
            out.append(Finding("E022", f"base {b['id']!r} is in a specialization cycle", ("vocabularies", "bases", i)))
    props = {p for b in A.bases.values() for p in b.get("properties", [])}
    for i, r in enumerate(v.get("requirements") or []):
        for j, p in enumerate(r.get("satisfied_by", [])):
            if p not in props:
                out.append(Finding("W052", f"requirement {r['id']!r}: no base has property {p!r}",
                                   ("vocabularies", "requirements", i, "satisfied_by", j)))
    for i, t in enumerate(v.get("techniques") or []):
        if t.get("category") not in A.categories:
            out.append(Finding("E013", f"unknown technique category {t.get('category')!r}",
                               ("vocabularies", "techniques", i, "category")))
        for j, ref in enumerate(t.get("references", []) or []):
            if ref not in A.references:
                out.append(Finding("E014", f"unknown reference {ref!r}", ("vocabularies", "techniques", i, "references", j)))
    for i, sh in enumerate(v.get("sheaves") or []):
        for j, n in enumerate(sh.get("normalize", []) or []):
            if n.get("to") not in A.sheaves:
                out.append(Finding("E016", f"unknown sheaf {n.get('to')!r}", ("vocabularies", "sheaves", i, "normalize", j, "to")))
            if n.get("ref") and n["ref"] not in A.references:
                out.append(Finding("E014", f"unknown reference {n['ref']!r}", ("vocabularies", "sheaves", i, "normalize", j, "ref")))
        for j, ev in enumerate(sh.get("evaluations", []) or []):
            if ev.get("base") not in A.bases:
                out.append(Finding("E010", f"unknown base {ev.get('base')!r}", ("vocabularies", "sheaves", i, "evaluations", j, "base")))
            out += _citations(A, ev.get("citations", []), ("vocabularies", "sheaves", i, "evaluations", j))
            out += _verification(ev.get("verification") or {}, ("vocabularies", "sheaves", i, "evaluations", j, "verification"))
    return out


def _cyclic(A: Atlas, bid: str) -> bool:
    stack, seen = [(bid, iter(A.bases.get(bid, {}).get("specializes", []) or []))], {bid}
    path = [bid]
    while stack:
        node, it = stack[-1]
        nxt = next(it, None)
        if nxt is None:
            stack.pop(); path.pop(); continue
        if nxt == bid:
            return True
        if nxt in seen or nxt not in A.bases:
            continue
        seen.add(nxt); path.append(nxt)
        stack.append((nxt, iter(A.bases[nxt].get("specializes", []) or [])))
    return False


def _citations(A: Atlas, cits: list, path: tuple) -> list[Finding]:
    out = []
    for j, c in enumerate(cits or []):
        if c.get("ref") not in A.references:
            out.append(Finding("E014", f"unknown reference {c.get('ref')!r}", path + ("citations", j, "ref")))
    return out


def _verification(v: dict, path: tuple) -> list[Finding]:
    if v.get("level") in ("citation_checked", "expert_reviewed") and (not v.get("by") or not v.get("date")):
        return [Finding("E045", f"verification level {v.get('level')!r} needs `by` and `date`", path)]
    return []


def check_refs(A: Atlas, d: dict) -> list[Finding]:
    out = []
    for key in ITEM_LISTS:
        for i, it in _items(d, key):
            base = (it.get("base") or {})
            if base.get("id") not in A.bases:
                out.append(Finding("E010", f"unknown base {base.get('id')!r}", (key, i, "base", "id")))
            for j, r in enumerate(base.get("requires", []) or []):
                if r not in A.requirements:
                    out.append(Finding("E011", f"unknown requirement {r!r}", (key, i, "base", "requires", j)))
            for j, t in enumerate(it.get("techniques", []) or []):
                if t.get("id") not in A.techniques:
                    out.append(Finding("E012", f"unknown technique {t.get('id')!r}", (key, i, "techniques", j, "id")))
            out += _citations(A, it.get("citations", []), (key, i))
            out += _verification(it.get("verification") or {}, (key, i, "verification"))
            for j, c in enumerate(it.get("conditional_on", []) or []):
                if c not in A.entries:
                    out.append(Finding("E017", f"unknown entry {c!r}", (key, i, "conditional_on", j)))
            val = it.get("value") or {}
            if "sheaf" in val and val["sheaf"] not in A.sheaves:
                out.append(Finding("E016", f"unknown sheaf {val['sheaf']!r}", (key, i, "value", "sheaf")))
    for i, e in _items(d, "entries"):
        for j, df in enumerate(e.get("derived_from", []) or []):
            if "entry" in df and df["entry"] not in A.entries:
                out.append(Finding("E017", f"unknown entry {df['entry']!r}", ("entries", i, "derived_from", j, "entry")))
            if "family" in df and df["family"] not in A.families:
                out.append(Finding("E018", f"unknown family {df['family']!r}", ("entries", i, "derived_from", j, "family")))
            if "rule" in df and df["rule"] not in A.rules:
                out.append(Finding("E018", f"unknown rule {df['rule']!r}", ("entries", i, "derived_from", j, "rule")))
        if e.get("supersedes") and e["supersedes"] not in A.entries:
            out.append(Finding("E017", f"unknown entry {e['supersedes']!r}", ("entries", i, "supersedes")))
        for j, im in enumerate(e.get("implications", []) or []):
            if im.get("realization") not in A.realizations:
                out.append(Finding("E015", f"unknown realization {im.get('realization')!r}", ("entries", i, "implications", j, "realization")))
            if im.get("at_base") and im["at_base"] not in A.bases:
                out.append(Finding("E010", f"unknown base {im['at_base']!r}", ("entries", i, "implications", j, "at_base")))
            if im.get("target") and im["target"] not in A.targets:
                out.append(Finding("E019", f"unknown external target {im['target']!r}", ("entries", i, "implications", j, "target")))
            out += _citations(A, im.get("citations", []), ("entries", i, "implications", j))
    for i, t in _items(d, "external_targets"):
        out += _citations(A, t.get("citations", []), ("external_targets", i))
        out += _verification(t.get("verification") or {}, ("external_targets", i, "verification"))
        if t.get("base") and t["base"] not in A.bases:
            out.append(Finding("E010", f"unknown base {t['base']!r}", ("external_targets", i, "base")))
    disp = (d.get("display") or {}).get("default_target") or {}
    if disp and not (0 <= disp.get("q", -1) <= disp.get("p", -1)):
        out.append(Finding("E030", "default_target must satisfy p >= q >= 0", ("display", "default_target")))
    return out


def check_expressions(A: Atlas, d: dict) -> list[Finding]:
    out = []
    for i, f in _items(d, "families"):
        names = set(f.get("params", []))
        exprs = [("where", f.get("where"))] + [(("target", k), (f.get("target") or {}).get(k)) for k in ("p", "q")] \
            + [(("source", k), (f.get("source") or {}).get(k)) for k in ("a", "b")]
        if "index" in (f.get("value") or {}):
            exprs.append((("value", "index"), f["value"]["index"]))
        for key in ("latex", "plain"):
            for tx in template_exprs((f.get("value") or {}).get(key, "")):
                exprs.append((("value", key), tx))
        for where, src in exprs:
            try:
                compile_expr(src, names)
            except ExprError as e:
                p = where if isinstance(where, tuple) else (where,)
                out.append(Finding("E050", str(e), ("families", i) + p))
    for i, r in _items(d, "rules"):
        names = {"a", "b"} if r.get("kind") == "isomorphism" else CELL_NAMES
        try:
            compile_expr(r.get("where", "True"), names)
        except ExprError as e:
            out.append(Finding("E050", str(e), ("rules", i, "where")))
        if r.get("kind") == "isomorphism" and len(r.get("between") or []) != 2:
            out.append(Finding("E050", "isomorphism rule needs `between` with two spheres", ("rules", i)))
    for i, e in _items(d, "entries"):
        if "index" in (e.get("value") or {}):
            try:
                compile_expr(e["value"]["index"], set())
            except ExprError as ex:
                out.append(Finding("E050", str(ex), ("entries", i, "value", "index")))
    for i, sh in enumerate((d.get("vocabularies") or {}).get("sheaves") or []):
        for key in ("normalize", "evaluations"):
            for j, n in enumerate(sh.get(key, []) or []):
                if key == "evaluations" and not n.get("when"):
                    continue
                try:
                    compile_expr(n.get("when"), {"n"})
                except ExprError as ex:
                    out.append(Finding("E050", str(ex), ("vocabularies", "sheaves", i, key, j, "when")))
    return out


def check_entries(A: Atlas, d: dict) -> list[Finding]:
    out = []
    for i, e in _items(d, "entries"):
        P = ("entries", i)
        p, q = e["target"]["p"], e["target"]["q"]
        a, b = e["source"]["a"], e["source"]["b"]
        if e.get("regime") != "stable":
            if not (p >= q >= 0):
                out.append(Finding("E030", f"target S^{{{p},{q}}} needs p >= q >= 0 (unstable)", P + ("target",)))
            if not (a >= b >= 0):
                out.append(Finding("E030", f"source pi_{{{a},{b}}} needs a >= b >= 0 (unstable)", P + ("source",)))
            gk, n = e.get("group_kind"), a - b
            ok = {0: {"pointed_set"}, 1: {"group", "abelian"}}.get(n, {"abelian"})
            if n >= 0 and gk not in ok:
                out.append(Finding("E031", f"a - b = {n} allows group_kind {sorted(ok)}, not {gk!r}", P + ("group_kind",)))
            if p >= q >= 0 and a >= b >= 0 and not A.in_window(p, q, a, b):
                c = coords(p, q, a, b)
                out.append(Finding("E032", f"pi_{{{a},{b}}}(S^{{{p},{q}}}) (m={c['m']}, t={c['t']}) is outside display",
                                   P + ("source",)))
        out += _status(e, P)
    for key in ("families", "rules"):
        for i, it in _items(d, key):
            out += _status(it, (key, i))
    return out


def _status(it: dict, P: tuple) -> list[Finding]:
    out = []
    st = it.get("status")
    cond = it.get("conditional_on", []) or []
    if (st == "conditional") != bool(cond):
        out.append(Finding("E040", f"status {st!r} with conditional_on={list(cond)}", P + ("status",)))
    if st == "proved" and not any((c.get("locator") or "").strip() for c in it.get("citations", []) or []):
        out.append(Finding("E041", "proved needs at least one citation with a locator", P + ("citations",)))
    val = it.get("value") or {}
    if (val.get("latex") or "").strip() == "?" and st != "open_unknown":
        out.append(Finding("E042", f"value '?' with status {st!r}", P + ("value", "latex")))
    if st == "open_unknown" and any(im.get("map") == "iso" for im in it.get("implications", []) or []):
        out.append(Finding("E044", "open_unknown entry claims map: iso", P + ("implications",)))
    return out


def check_graph(A: Atlas, d: dict) -> list[Finding]:
    graph = {e["id"]: [*(e.get("conditional_on") or []),
                       *[x["entry"] for x in e.get("derived_from") or [] if "entry" in x]]
             for e in A.entries.values()}
    out, color = [], {}
    index = {e.get("id"): i for i, e in _items(d, "entries")}

    def visit(n: str, stack: list[str]) -> None:
        color[n] = 1
        for m in graph.get(n, []):
            if m not in graph:
                continue
            if color.get(m) == 1:
                cyc = stack[stack.index(m):] + [m] if m in stack else [n, m]
                out.append(Finding("E021", "cycle: " + " -> ".join(cyc), ("entries", index.get(n, 0))))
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
    active = A.active_entries()
    # E060: two active entries on the same (cell, base, level)
    seen: dict[tuple, str] = {}
    for e in active:
        key = (e["target"]["p"], e["target"]["q"], e["source"]["a"], e["source"]["b"], e["level"], e["base"]["id"])
        if key in seen:
            out.append(Finding("E060", f"same cell, base and level as {seen[key]!r}; use `supersedes`",
                               ("entries", index[e["id"]])))
        else:
            seen[key] = e["id"]
    # E064: entry base requirements must be known requirements; at_base must specialize the entry
    for e in active:
        app = A.applicable_bases(e["base"])
        for j, im in enumerate(e.get("implications", []) or []):
            if im.get("at_base") and im["at_base"] in A.bases and im["at_base"] not in app:
                out.append(Finding("E064", f"at_base {im['at_base']!r} is not a specialization of "
                                           f"{e['base']['id']!r} meeting {e['base'].get('requires', [])}",
                                   ("entries", index[e["id"]], "implications", j, "at_base")))
    # rule / family coverage and contradictions
    try:
        fam = {f["id"]: A.family_candidates(f) for f in A.families.values()}
        van = {r["id"]: A.vanishing_candidates(r) for r in A.rules.values() if r.get("kind") == "vanishing"}
    except (ExprError, KeyError) as ex:
        return out + [Finding("E050", f"expansion failed: {ex}")]
    for fid, cs in fam.items():
        if not cs:
            out.append(Finding("W052", f"family {fid!r} has no cell in the display window",
                               ("families", list(A.families).index(fid))))
    for rid, cs in van.items():
        if not cs:
            out.append(Finding("W052", f"rule {rid!r} has no cell in the display window",
                               ("rules", list(A.rules).index(rid))))
    fam_at: dict[tuple, list] = {}
    for cs in fam.values():
        for c in cs:
            fam_at.setdefault(c.pos, []).append(c)
    van_at: dict[tuple, list] = {}
    for cs in van.values():
        for c in cs:
            van_at.setdefault(c.pos[:4], []).append(c)
    for e in active:
        ec = A.entry_candidate(e)
        P = ("entries", index[e["id"]])
        own = e["base"]["id"]
        c = coords(ec.p, ec.q, ec.a, ec.b)
        if not ec.zero:
            for r in A.rules.values():
                if r.get("kind") != "vanishing":
                    continue
                if own in A.applicable_bases(r["base"]) and compile_expr(r["where"], CELL_NAMES)(c):
                    out.append(Finding("E061", f"nonzero value where rule {r['id']!r} says 0", P + ("value",)))
        for fc in fam_at.get(ec.pos, []):
            if own not in fc.bases:
                continue
            if fc.zero != ec.zero:
                out.append(Finding("E062", f"family {fc.origin_id!r} says {fc.plain!r}, entry says {ec.plain!r}", P + ("value",)))
            elif fc.plain.replace(" ", "") != ec.plain.replace(" ", ""):
                out.append(Finding("W063", f"family {fc.origin_id!r} says {fc.plain!r}, entry says {ec.plain!r}", P + ("value",)))
    return out


def lean_expressible(e: dict, A: Atlas) -> bool:
    lean = e.get("lean") or {}
    if (lean.get("statement") or "").strip():
        return True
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
            if lean.get("declaration") or lean.get("file") or lean.get("statement"):
                out.append(Finding("E072", "declaration/file/statement set while status is none", P))
            continue
        want = f"MotivicAtlas.Unstable.{e['id']}"
        if lean.get("declaration") and lean["declaration"] != want:
            out.append(Finding("E070", f"declaration {lean['declaration']!r}, expected {want!r}", P + ("declaration",)))
        if not lean_expressible(e, A):
            out.append(Finding("E071", "value is neither zero nor a named sheaf; give lean.statement or status none", P))
    return out


def check_implications(A: Atlas, d: dict) -> list[Finding]:
    out = []
    for i, e in _items(d, "entries"):
        p, q, a, b = e["target"]["p"], e["target"]["q"], e["source"]["a"], e["source"]["b"]
        for j, im in enumerate(e.get("implications", []) or []):
            P = ("entries", i, "implications", j)
            real = A.realizations.get(im.get("realization"))
            if not real:
                continue
            at = im.get("at_base") or e["base"]["id"]
            need = real.get("requires_property")
            if need and need not in (A.bases.get(at) or {}).get("properties", []):
                out.append(Finding("E080", f"{real['id']} needs a base with {need!r}; {at!r} has none (set at_base)", P))
            if im.get("target") in A.targets:
                kind, c, _ = realization_target(real["kind"], p, q, a, b)
                t = A.targets[im["target"]]
                tc = {k: int(v) for k, v in (t.get("coords") or {}).items()}
                if t.get("kind") != kind or tc != c:
                    out.append(Finding("E081", f"target {im['target']!r} is {t.get('kind')} {tc}, computed {kind} {c}",
                                       P + ("target",)))
                elif t.get("base") and t["base"] not in A.ancestors(at):
                    out.append(Finding("E081", f"target {im['target']!r} is over {t['base']!r}, implication at {at!r}",
                                       P + ("target",)))
    return out
