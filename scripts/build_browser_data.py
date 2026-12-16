#!/usr/bin/env python3
"""Compile data/atlas.yaml into build/atlas-bundle.json for the static site (SPEC §4, §13).

    uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json [--lean-audit build/lean-audit.json]

Refuses to build from an atlas that does not validate. Also writes the validated data as
build/atlas.json (the downloadable dataset), the cells as build/data/cells.json and one
build/data/<atlas path>-cells.json per atlas (scripts/export_cells.py), each page's raw data as
build/data/<page path>.json (scripts/export_pages.py), and the Lean track as
build/lean.json (statements, skipped items, placeholders, toolchain; scripts/atlas/lean_report.py),
which web/build.mjs reads.
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import export_cells  # noqa: E402
import export_pages  # noqa: E402
from atlas import domain, lean_report  # noqa: E402
from atlas import lean as leanmod  # noqa: E402
from atlas import terms as T  # noqa: E402
from atlas.coefficients import fg_form  # noqa: E402
from atlas.compare import cell_resolver  # noqa: E402
from atlas.expr import ExprError  # noqa: E402
from atlas.kinds import KINDS, cell_key, transform  # noqa: E402
from atlas.model import (  # noqa: E402
    STATUS_ORDER,
    VERIF_ORDER,
    Atlas,
    Candidate,
    levels_of,
    ranked,
    weaker,
)
from validate_atlas import validate  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def cff_citation(path: Path = ROOT / "CITATION.cff") -> dict[str, Any]:
    """How to cite the atlas as a whole, from CITATION.cff: the one place to change (a DOI at M14).
    The site's BibTeX (item pages, About, "Cite this cell" in the drawer) is made from this."""
    from ruamel.yaml import YAML

    cff = YAML(typ="safe").load(path.read_text(encoding="utf-8"))
    return {
        "title": cff["title"],
        "authors": [
            {
                "family": a["family-names"],
                "given": a.get("given-names", ""),
                **({"orcid": a["orcid"]} if a.get("orcid") else {}),
            }
            for a in cff["authors"]
        ],
        "url": cff["url"],
        **({"doi": cff["doi"]} if cff.get("doi") else {}),
    }


def dataset_header(version: dict[str, Any]) -> dict[str, Any]:
    """The top-level fields that atlas.json carries before the data: which build it is.
    `built` is the commit date, as in the footer, so that a build is reproducible."""
    return {
        "release": version.get("release"),
        "commit": f"{version['commit']}{'+dirty' if version.get('dirty') else ''}",
        "built": version.get("date") or None,
    }


def git_version() -> dict[str, Any]:
    def run(*a: str) -> str:
        try:
            return subprocess.run(
                ["git", *a],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip()
        except (subprocess.CalledProcessError, FileNotFoundError):
            return ""

    # The last release tag vMAJOR.MINOR.PATCH and the commits since it ("v1.0.0", "v1.0.0+3"); None
    # before the first release.
    described = run("describe", "--tags", "--match", "v[0-9]*", "--long")
    release = None
    if described:
        tag, since, _ = described.rsplit("-", 2)
        release = tag if since == "0" else f"{tag}+{since}"
    return {
        "release": release,
        "commit": run("rev-parse", "--short=12", "HEAD") or "uncommitted",
        "date": run("log", "-1", "--format=%cs") or "",
        "dirty": bool(
            run(
                "status",
                "--porcelain",
                "--",
                "data",
                "schema",
                "scripts",
                "web",
            )
        ),
    }


def page_key(kind: str, t: dict[str, Any]) -> str:
    return (
        "-".join(str(t[k]) for k in KINDS[kind].target)
        if KINDS[kind].paged
        else ""
    )


def _has_sphere_pages(kind: str) -> bool:
    """The atlases with a page per sphere: the paged ones, and the classical unstable atlas (whose grid is one page, but
    which has the group pages /s/<n>/: web/build.mjs)."""
    return KINDS[kind].paged or kind == "classical_unstable"


def sphere_links(A: Atlas) -> list[dict[str, Any]]:
    """Where each sphere page goes under the maps (the sphere's image, by the same index transforms as the cells):
    {map, from, from_key, to, to_key}; `to_key` is the key of the sphere page in the target atlas, None for the
    sphere spectrum (a stable target has no sphere page: the link is to the atlas). A target with spheres but no
    sphere pages (the étale atlas) gives no link. The probe is the sphere's identity cell, a valid cell."""
    spheres: dict[str, dict[str, dict[str, Any]]] = {}
    for aid in A.atlases:
        kind = A.kind(aid)
        if _has_sphere_pages(kind):
            spheres[aid] = {page_key_any(kind, t): t for t, _ in A.window(aid)}
    out = []
    for mid, m in A.maps.items():
        fk, tk = A.kind(m["from"]), A.kind(m["to"])
        if m["from"] not in spheres:
            continue
        for key, t in sorted(spheres[m["from"]].items()):
            s = (
                {"i": t["n"]}
                if set(KINDS[fk].source) == {"i"}
                else {"a": t["p"], "b": t["q"]}
            )
            img = transform(m["kind"], fk, tk, t, s)
            if img is None:
                continue
            if m["to"] in spheres:
                to_key = page_key_any(tk, img[0])
                if to_key not in spheres[m["to"]]:
                    continue
            elif KINDS[tk].target:
                continue
            else:
                to_key = None
            out.append(
                {
                    "map": mid,
                    "from": m["from"],
                    "from_key": key,
                    "to": m["to"],
                    "to_key": to_key,
                }
            )
    return out


def page_key_any(kind: str, t: dict[str, Any]) -> str:
    """The key of a sphere in its atlas: its target indices joined ("7", "7-4"), also where the grid is one page."""
    return "-".join(str(t[k]) for k in KINDS[kind].target)


def show(
    A: Atlas, cands: list[Any], idx: int, base: str, sections: bool
) -> dict[str, Any] | None:
    c = cands[idx]
    if not sections or (c.level == "sections" and not c.sheaf and not c.zero):
        return {
            "c": idx,
            "latex": c.latex,
            "plain": c.plain,
            "status": c.status,
            "verification": c.verification,
            "derived": None,
        }
    sv = A.sections_value(c, base)
    if sv is None:
        return None
    return {
        "c": idx,
        "latex": sv["latex"],
        "plain": sv["plain"],
        "status": c.status,
        "verification": sv["verification"],
        "derived": sv["origin"],
        "note": sv.get("note"),
        "citations": sv.get("citations", []),
    }


OTHER_KEYS = ("c", "latex", "plain", "status", "verification", "derived")
# set only where they apply (display_form, with_others)
OPTIONAL_KEYS = ("printed", "read", "requires", "cell_latex", "cell_plain")


def shown_latex(A: Atlas, t: T.Term) -> str:
    """LaTeX of a displayed value: Z^2, not (Z)^2 (the term grammar has powers of parenthesized
    terms only)."""
    return re.sub(
        r"\((\\mathbb\{[ZQ]\}(?:_\{\d+\})?)\)\^",
        r"\1^",
        T.render_latex(t, A.voc),
    )


def display_form(
    A: Atlas,
    c: Candidate,
    d: dict[str, Any],
    base: str,
    table: dict[tuple[Any, ...], dict[str, Any]] | None,
) -> None:
    """The value of a shown dict (`show`) in the form the site displays it (UX review 2026-12-06,
    `terms.tidy`): equal summands merged, summands ordered by prime, and on a group (not a sheaf,
    not a localized value) a summand that is a bare cell symbol replaced by its cell's value
    (pi^s_3 over C is the classical stem Z/24). The form as written stays under `printed`; the
    symbols read from other cells under `read` as [symbol LaTeX, value LaTeX, item id], and the
    status and verification become the weaker of the value's and those cells'. In place."""
    t = A.plain_term(str(d["plain"]))
    if t is None:
        return
    seen: list[tuple[T.Sym, dict[str, Any]]] = []
    rs = (
        cell_resolver(A, table, base, seen)
        if table is not None and not c.localization
        else None
    )
    try:
        shown = T.tidy(t, rs)
        cell = T.invariant_factors(shown)
    except (T.TermError, ExprError):
        return
    if cell is not None:
        # a long value by prime (stem 23: eight summands) shows its invariant factors in the grid cell,
        # the drawer keeps the form by prime (Konrad, 2026-12-07)
        d["cell_latex"] = shown_latex(A, cell)
        d["cell_plain"] = T.render_plain(cell, A.voc)
    if shown == T.canon(t):
        return
    d["printed"] = d["latex"]
    d["latex"] = shown_latex(A, shown)
    d["plain"] = T.render_plain(shown, A.voc)
    if seen:
        d["read"] = [
            [T.render_latex(sym, A.voc), str(gv["latex"]), gv["cand"].origin_id]
            for sym, gv in seen
        ]
        d["status"] = weaker(
            STATUS_ORDER, d["status"], *(gv["cand"].status for _, gv in seen)
        )
        d["verification"] = weaker(
            VERIF_ORDER,
            d["verification"],
            *(gv["verification"] for _, gv in seen),
        )


def fg_of(
    A: Atlas, cand: Candidate, plain: str, resolve: T.Resolver | None
) -> list[Any] | None:
    """The structured form of a shown value for the coefficients view (SPEC §13.15): an explicit
    finitely generated group, cell symbols resolved to integral values (`pi^s_3` to Z/24), or None.
    A localized value is read as written: its cell symbols would name localized groups."""
    try:
        t = T.parse(plain, A.voc)
        if not T.is_concrete(t):
            return None
        nf = T.normalize(t, A.voc, None if cand.localization else resolve)
    except (T.TermError, ExprError):
        return None
    return fg_form(nf)


def finish(
    A: Atlas,
    c: Candidate,
    d: dict[str, Any],
    base: str,
    table: dict[tuple[Any, ...], dict[str, Any]] | None,
) -> None:
    """Display form (`display_form`) and the unmet hypotheses on the base (UX review 2026-12-06:
    pi_{6,4}(S^{3,2}) = Z/3 needs char != 2 and k nonreal, and showed under "perfect field k")."""
    display_form(A, c, d, base, table)
    req = [r for r in c.hypotheses if not A.satisfies(base, [r])]
    if req:
        d["requires"] = req


def with_others(
    A: Atlas,
    cands: list[Any],
    slots: list[tuple[int, dict[str, Any]]],
    base: str,
    sections: bool,
    resolve: T.Resolver | None = None,
    table: dict[tuple[Any, ...], dict[str, Any]] | None = None,
) -> dict[str, Any] | None:
    """The value a cell shows on a base (the first slot's pick), with every other value known
    there under `others`, best first (SPEC §13.11: no value is dropped, ranking only orders them).
    `slots` are (offset into cands, resolver slot); the sections slot comes before the sheaf slot.
    Each value is in display form (`display_form`; cell symbols resolved through `table` on groups
    only), with the base's extra hypotheses the item needs and the base lacks under `requires`."""
    off, slot = slots[0]
    main = show(A, cands, off + slot["pick"][base], base, sections)
    if main is None:
        return None
    finish(A, cands[main["c"]], main, base, table if sections else None)
    fg = fg_of(A, cands[main["c"]], main["plain"], resolve)
    if fg is not None:
        main["fg"] = fg
    others = []
    for off, slot in slots:
        for i in ranked(slot["cands"], base):
            if off + i == main["c"]:
                continue
            o = show(A, cands, off + i, base, sections)
            if o is not None:
                finish(A, cands[off + i], o, base, table if sections else None)
                other = {k: o[k] for k in OTHER_KEYS + OPTIONAL_KEYS if k in o}
                fg = fg_of(A, cands[off + i], o["plain"], resolve)
                if fg is not None:
                    other["fg"] = fg
                others.append(other)
    if others:
        main["others"] = others
    return main


SUPER = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")


def exponent_text(
    primes: list[int] | str, e: int | None, depends_on: list[str] | None = None
) -> str:
    """'3¹ kills the 3-primary part', 'pᵉ kills the p-primary part for every odd prime p'; for an
    unnamed bound 'some N, depending only on m, w (the same for every base), kills the group'."""
    if e is None:
        dep = ", ".join(depends_on or [])
        on = f", depending only on {dep}" if dep else ""
        return f"some N{on} (the same for every base), kills the group"
    sup = str(e).translate(SUPER)
    if isinstance(primes, list):
        return " and ".join(
            f"{p}{sup} kills the {p}-primary part" for p in primes
        )
    which = "odd prime" if primes == "odd" else "prime"
    return f"p{sup} kills the p-primary part for every {which} p"


def constraints(A: Atlas) -> dict[tuple[Any, ...], list[dict[str, Any]]]:
    """Per cell, what exponent rules say about it (SPEC §2.4.1): shown in the drawer."""
    out: dict[tuple[Any, ...], list[dict[str, Any]]] = {}
    for r in A.rules.values():
        if r.get("kind") != "exponent":
            continue
        bases = sorted(A.applicable_bases(r["base"], r["atlas"]))
        for t, s in A.region(r):
            primes, e = A.exponent_of(r, t, s)
            out.setdefault((r["atlas"], cell_key(t, s)), []).append(
                {
                    "rule": r["id"],
                    "kind": "exponent",
                    "text": exponent_text(
                        primes, e, r["exponent"].get("depends_on")
                    ),
                    "status": r["status"],
                    "bases": bases,
                    # p^e kills the p-primary part, for `primes` (a list, "odd" or "all")
                    "primes": primes,
                    "e": e,
                }
            )
    return out


def carried_cells(
    A: Atlas, cands: list[Candidate], r: dict[str, Any]
) -> list[dict[str, Any]]:
    """The cells a base rule carried a value to, in the order of the window (SPEC §13.29)."""
    K = KINDS[A.kind(r["atlas"])]
    seen: set[tuple[Any, ...]] = set()
    out = []
    for c in cands:
        if c.origin != "transport" or c.origin_id != r["id"] or c.key in seen:
            continue
        seen.add(c.key)
        out.append(
            {
                "target": c.target,
                "source": c.source,
                "group_tex": K.group_tex(c.target, c.source),
                "page": page_key(A.kind(r["atlas"]), c.target),
            }
        )
    return out


def sum_tex(A: Atlas, r: dict[str, Any]) -> str:
    """A direct-sum rule as TeX over the kind's index names (SPEC §2.4.2), e.g.
    `π_i(S^n) ≅ π_{i-1}(S^{n-1}) ⊕ π_i(S^{2n-1})`; `*` is dropped from the expressions."""
    K = KINDS[A.kind(r["atlas"])]
    tex: Any = (
        K.group_tex
    )  # called with expressions for indices: only formatted

    def idx(d: dict[str, Any] | None) -> dict[str, str]:
        return {k: str(v).replace("*", "") for k, v in (d or {}).items()}

    cell = tex({n: n for n in K.target}, {n: n for n in K.source})
    parts = [
        tex(idx(x.get("target")), idx(x.get("source"))) for x in r["summands"]
    ]
    return f"{cell}\\cong " + "\\oplus ".join(parts)


def link_value(
    A: Atlas,
    gv: dict[str, Any],
    base: str,
    table: dict[tuple[Any, ...], dict[str, Any]],
) -> dict[str, Any]:
    """A value a link shows (`group_value`'s dict) in display form (`display_form`)."""
    d = {
        "c": 0,
        "latex": gv["latex"],
        "plain": gv["plain"],
        "status": gv["cand"].status,
        "verification": gv["verification"],
    }
    display_form(A, gv["cand"], d, base, table)
    return {**gv, "latex": d["latex"], "plain": d["plain"]}


def build(
    plain: dict[str, Any], lean_audit: dict[str, Any] | None
) -> dict[str, Any]:
    A = Atlas(plain)
    cands_all = A.candidates()
    table = A.resolve(cands_all)
    edges = A.edges()
    cons = constraints(A)

    # links per cell, both directions
    links: dict[tuple[Any, ...], list[Any]] = {}
    for ed in edges:
        m = A.maps[ed["map"]]
        (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
        out_val = in_val = None
        out_base = in_base = None
        for base in ed["bases"]:
            tb = base if ed["to_base"] == "same" else ed["to_base"]
            gv = A.group_value(table, ed["to"], cell_key(t1, s1), tb)
            if gv and out_val is None:
                out_val, out_base = link_value(A, gv, tb, table), base
            gs = A.group_value(table, ed["from"], cell_key(t0, s0), base)
            if gs and in_val is None:
                in_val, in_base = link_value(A, gs, base, table), base
        props = ed["props"]
        fk, tk = A.kind(ed["from"]), A.kind(ed["to"])
        if out_val or props:
            links.setdefault((ed["from"], cell_key(t0, s0)), []).append(
                {
                    "map": ed["map"],
                    "label": m["label"],
                    "dir": "out",
                    "atlas": ed["to"],
                    "target": t1,
                    "source": s1,
                    "page": page_key(tk, t1),
                    "group_tex": KINDS[tk].group_tex(t1, s1),
                    "value": out_val["latex"] if out_val else None,
                    "value_status": out_val["cand"].status if out_val else None,
                    # a localized value (UX review 2026-12-06: a rationalized one read as the group)
                    "value_localization": out_val["cand"].localization
                    if out_val
                    else None,
                    "at_base": out_base,
                    "props": props,
                    "bases": ed["bases"],
                }
            )
        if in_val or props:
            links.setdefault((ed["to"], cell_key(t1, s1)), []).append(
                {
                    "map": ed["map"],
                    "label": m["label"],
                    "dir": "in",
                    "atlas": ed["from"],
                    "target": t0,
                    "source": s0,
                    "page": page_key(fk, t0),
                    "group_tex": KINDS[fk].group_tex(t0, s0),
                    "value": in_val["latex"] if in_val else None,
                    "value_status": in_val["cand"].status if in_val else None,
                    # a localized value (UX review 2026-12-06: a rationalized one read as the group)
                    "value_localization": in_val["cand"].localization
                    if in_val
                    else None,
                    "at_base": in_base,
                    "props": props,
                    "bases": ed["bases"],
                }
            )

    for lk in links.values():
        lk.sort(
            key=lambda lnk: (
                not lnk["props"],
                lnk["value"] in (None, "0"),
                lnk["dir"],
                lnk["map"],
                lnk["group_tex"],
            )
        )

    atlases = []
    open_cells = []
    resolvers: dict[str, T.Resolver] = {}
    for aid, a in A.atlases.items():
        kind = A.kind(aid)
        K = KINDS[kind]
        pages: dict[str, dict[str, Any]] = {}
        for t, s in A.window(aid):
            pk = page_key(kind, t)
            pg = pages.setdefault(
                pk,
                {
                    "key": pk,
                    "target": t if K.paged else {},
                    "cells": [],
                    "sphere_tex": K.sphere_tex(t) if K.paged else None,
                },
            )
            crd = K.coords(t, s)
            slots = [
                table.get((aid, cell_key(t, s), lv)) for lv in levels_of(kind)
            ]
            lk = links.get((aid, cell_key(t, s)), [])
            # Every cell of the window is kept, empty or not, so the reader can open it (and add to it).
            cands: list[Candidate] = []
            view: dict[str, dict[str, Any]] = {"sheaf": {}, "sections": {}}
            offs: dict[str, int] = {}
            for lv, slot in zip(levels_of(kind), slots, strict=True):
                if not slot:
                    continue
                offs[lv] = len(cands)
                cands += slot["cands"]
            sl = (
                slots[levels_of(kind).index("sheaf")]
                if "sheaf" in offs
                else None
            )
            sect = (
                slots[levels_of(kind).index("sections")]
                if "sections" in offs
                else None
            )
            for base in A.atlas_bases(aid):
                if base not in resolvers:
                    resolvers[base] = cell_resolver(A, table, base)
                rs = resolvers[base]
                if sl is not None:
                    if base in sl["pick"]:
                        view["sheaf"][base] = with_others(
                            A,
                            cands,
                            [(offs["sheaf"], sl)],
                            base,
                            False,
                            rs,
                            table,
                        )
                if sect and base in sect["pick"]:
                    order = [(offs["sections"], sect)]
                    if sl is not None:
                        order.append((offs["sheaf"], sl))
                    v = with_others(A, cands, order, base, True, rs, table)
                elif sl is not None and base in sl["pick"]:
                    v = with_others(
                        A, cands, [(offs["sheaf"], sl)], base, True, rs, table
                    )
                else:
                    v = None
                if v:
                    view["sections"][base] = v
            cj = [c.to_json() for c in cands]
            xy = {mode: [crd[x], crd[y]] for mode, (x, y) in K.modes.items()}
            pg["cells"].append(
                {
                    "target": t,
                    "source": s,
                    "coords": crd,
                    "xy": xy,
                    "cands": cj,
                    "view": view,
                    "links": lk,
                    "group_tex": K.group_tex(t, s),
                    "constraints": cons.get((aid, cell_key(t, s)), []),
                }
            )
            seen_open = set()
            for lv in ("sheaf", "sections"):
                for base, v in view[lv].items():
                    if not v or v["status"] not in (
                        "open_unknown",
                        "conjecture",
                    ):
                        continue
                    oid = cands[v["c"]].origin_id
                    if (oid, base) in seen_open:
                        continue
                    seen_open.add((oid, base))
                    open_cells.append(
                        {
                            "atlas": aid,
                            "page": pk,
                            "target": t,
                            "source": s,
                            "base": base,
                            "level": lv,
                            "group_tex": K.group_tex(t, s),
                            "latex": v["latex"],
                            "status": v["status"],
                            "origin_id": oid,
                            "links": lk,
                        }
                    )
        ranges = {}
        win = A.window(aid)
        for mode, (x, y) in K.modes.items():
            xs = [K.coords(t, s)[x] for t, s in win]
            ys = [K.coords(t, s)[y] for t, s in win]
            ranges[mode] = {
                "x": [min(xs), max(xs)] if xs else [0, 0],
                "y": [min(ys), max(ys)] if ys else [0, 0],
            }
        for pg in pages.values():
            if K.paged:
                cells_win = [
                    (t, s) for t, s in win if page_key(kind, t) == pg["key"]
                ]
                pg["ranges"] = {}
                for mode, (x, y) in K.modes.items():
                    xs = [K.coords(t, s)[x] for t, s in cells_win]
                    ys = [K.coords(t, s)[y] for t, s in cells_win]
                    pg["ranges"][mode] = {
                        "x": [min(xs), max(xs)],
                        "y": [min(ys), max(ys)],
                    }
        atlases.append(
            {
                **a,
                "paged": K.paged,
                "modes": {m: list(v) for m, v in K.modes.items()},
                "mode_labels": {m: list(v) for m, v in K.mode_labels.items()},
                "levels": list(levels_of(kind)),
                "ranges": ranges,
                "pages": list(pages.values()),
                "target_keys": list(K.target),
                "source_keys": list(K.source),
            }
        )

    entries = []
    lean_blocks = leanmod.entry_blocks(domain.build(plain), plain)
    for e in A.entries.values():
        kind = A.kind(e["atlas"])
        t = e.get("target") or {}
        lean = dict(e.get("lean") or {"status": "none"})
        blk = lean_blocks.get(e["id"])
        if lean.get("status", "none") != "none" and blk is not None:
            lean["file"] = blk.file
            lean["declaration"] = leanmod.decl(blk)
            lean["stub"] = leanmod.render(blk)
            if lean_audit and e["id"] in lean_audit.get("entries", {}):
                lean["audit"] = lean_audit["entries"][e["id"]]
        entries.append(
            {
                **e,
                "kind": kind,
                "coords": KINDS[kind].coords(t, e["source"]),
                "page": page_key(kind, t),
                "group_tex": KINDS[kind].group_tex(t, e["source"]),
                "rendered": {
                    k: v
                    for k, v in A.render_value(e["value"]).items()
                    if k != "term"
                },
                "links": links.get((e["atlas"], cell_key(t, e["source"])), []),
                "lean": lean,
            }
        )

    families = [
        {
            **f,
            "cells": [
                {
                    "target": c.target,
                    "source": c.source,
                    "latex": c.latex,
                    "page": page_key(A.kind(f["atlas"]), c.target),
                }
                for c in A.family_candidates(f)
            ],
        }
        for f in A.families.values()
    ]
    tables = [
        {
            **tb,
            "cells_rendered": [
                {
                    "target": c.target,
                    "source": c.source,
                    "latex": c.latex,
                    "group_tex": KINDS[A.kind(tb["atlas"])].group_tex(
                        c.target, c.source
                    ),
                    "page": page_key(A.kind(tb["atlas"]), c.target),
                }
                for c in A.table_candidates(tb)
            ],
        }
        for tb in A.tables.values()
    ]
    rules = [
        {
            **r,
            "cell_count": len(A.region(r))
            if r.get("kind") == "exponent"
            else sum(1 for c in cands_all if c.origin_id == r["id"]),
            **({"sum_tex": sum_tex(A, r)} if r.get("summands") else {}),
            # a base rule's page lists the cells it filled (SPEC §13.29)
            **(
                {"cells_carried": carried_cells(A, cands_all, r)}
                if r.get("kind") == "base_change"
                else {}
            ),
        }
        for r in A.rules.values()
    ]
    map_rules = [
        {
            **r,
            "edge_count": sum(
                1 for ed in edges for p in ed["props"] if p["by"] == r["id"]
            ),
        }
        for r in A.map_rules.values()
    ]

    targets_count: dict[str, int] = {}
    for e in entries:
        for tg in e["lean"].get("mathlib_targets", []) or []:
            targets_count[tg] = targets_count.get(tg, 0) + 1

    items = [*entries, *families, *rules, *tables, *map_rules]
    counts: dict[str, Any] = {
        "entries": len(entries),
        "families": len(families),
        "rules": len(rules),
        "tables": len(tables),
        "map_rules": len(map_rules),
        "errata": len(plain.get("errata") or []),
        "efforts": len(plain.get("efforts") or []),
        "table_cells": sum(len(t["cells"]) for t in tables),
        "cells": sum(len(p["cells"]) for a in atlases for p in a["pages"]),
        "by_status": {},
        "by_verification": {},
        "per_atlas": {
            a["id"]: sum(
                1
                for it in [*entries, *families, *rules, *tables]
                if it.get("atlas") == a["id"]
            )
            for a in atlases
        },
    }
    for it in items:
        counts["by_status"][it["status"]] = (
            counts["by_status"].get(it["status"], 0) + 1
        )
        lv = it["verification"]["level"]
        counts["by_verification"][lv] = counts["by_verification"].get(lv, 0) + 1

    return {
        "version": {
            **git_version(),
            "schema_version": plain["schema_version"],
            "conventions_version": plain["conventions_version"],
        },
        "citation": cff_citation(),
        "title": plain["title"],
        "license": plain["license"],
        "atlases": atlases,
        "vocabularies": plain["vocabularies"],
        "references": plain["references"],
        "rules": rules,
        "map_rules": map_rules,
        "families": families,
        "tables": tables,
        "entries": entries,
        "notes": plain.get("notes") or [],
        "sphere_links": sphere_links(A),
        "problems": plain.get("problems") or [],
        "errata": plain.get("errata") or [],
        "efforts": plain.get("efforts") or [],
        "formalization_targets": plain.get("formalization_targets") or [],
        "open_cells": open_cells,
        "lean_targets": dict(
            sorted(targets_count.items(), key=lambda kv: (-kv[1], kv[0]))
        ),
        "counts": counts,
    }


# Every grid shows where the known values end (Konrad, 2026-12-04: "at least one column that stays
# empty"). If the last column of a window has no open cell, the window grows to the first column that
# has one, looking at most FIT_MAX columns further. Only the bundle grows; `display` in the data stays
# the minimum, and the validator's E032 still uses it. Paged unstable atlases have open pages anyway.
FIT_AXIS: dict[str, tuple[str, str]] = {
    "classical_unstable": ("k_max", "k"),
    "etale": ("k_max", "k"),
    "classical_stable": ("k_max", "k"),
    "motivic_stable": ("m_max", "m"),
    "c2_stable": ("m_max", "m"),
}
FIT_MAX = 120


def open_columns(
    bundle: dict[str, Any], atlas_id: str, coord: str
) -> dict[int, bool]:
    """Column -> whether it has a cell with no candidate at all, for one atlas of a bundle. A rationalized
    value does not count (SPEC §13.20): Serre's rational groups fill every column of the classical atlases."""
    cols: dict[int, bool] = {}
    for a in bundle["atlases"]:
        if a["id"] != atlas_id:
            continue
        for pg in a["pages"]:
            for c in pg["cells"]:
                x = c["coords"][coord]
                cols[x] = cols.get(x, False) or not any(
                    (k.get("localization") or {}).get("kind")
                    != "rationalization"
                    for k in c["cands"]
                )
    return cols


def first_open_column(cols: dict[int, bool], last: int, limit: int) -> int:
    """The window's new last column: `last` if it has an open cell, else the first column after it
    that has one, else `last + limit`."""
    if cols.get(last, True):
        return last
    return next(
        (x for x in range(last + 1, last + limit + 1) if cols.get(x, True)),
        last + limit,
    )


def fit_windows(
    plain: dict[str, Any], audit: dict[str, Any] | None
) -> tuple[dict[str, Any], dict[str, Any], dict[str, tuple[int, int]]]:
    """Build the bundle; widen windows whose last column is full.

    One probe build widens every such window by FIT_MAX at once and gives each its first open
    column. The probe can overstate: a value it carries along a map out of one widened window into
    another (the weight-zero stems `pi^s_k` of the motivic window into the classical one) is gone
    once the first window ends where it will. So the bundle is built with those ends and every end
    moves back to the first open column of that bundle, until none moves (ends only move back, so
    this stops): the columns a window gains are full in the bundle that is shipped."""
    bundle = build(plain, audit)
    need: dict[str, int] = {}
    for a in plain["atlases"]:
        ax = FIT_AXIS.get(a["kind"])
        if ax:
            key, coord = ax
            last = a["display"].get(key, 0)
            if not open_columns(bundle, a["id"], coord).get(last, True):
                need[a["id"]] = last
    if not need:
        return bundle, plain, {}
    probe = copy.deepcopy(plain)
    for a in probe["atlases"]:
        if a["id"] in need:
            a["display"][FIT_AXIS[a["kind"]][0]] += FIT_MAX
    pb = build(probe, audit)
    kinds = {a["id"]: a["kind"] for a in plain["atlases"]}
    ends = {
        aid: first_open_column(
            open_columns(pb, aid, FIT_AXIS[kinds[aid]][1]), last, FIT_MAX
        )
        for aid, last in need.items()
    }
    while True:
        out = copy.deepcopy(plain)
        for a in out["atlases"]:
            if a["id"] in ends:
                a["display"][FIT_AXIS[a["kind"]][0]] = ends[a["id"]]
        bundle = build(out, audit)
        moved = False
        for aid, last in need.items():
            back = first_open_column(
                open_columns(bundle, aid, FIT_AXIS[kinds[aid]][1]),
                last,
                ends[aid] - last,
            )
            if back < ends[aid]:
                ends[aid], moved = back, True
        if not moved:
            return bundle, out, {aid: (need[aid], ends[aid]) for aid in need}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="compile the atlas into the browser bundle"
    )
    ap.add_argument("atlas", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument(
        "--schema", type=Path, default=ROOT / "schema" / "atlas.schema.json"
    )
    ap.add_argument("--lean-audit", type=Path, default=None)
    ap.add_argument("--plain-out", type=Path, default=None)
    ap.add_argument("--lean-out", type=Path, default=None)
    ap.add_argument("--data-out", type=Path, default=None)
    ap.add_argument("--lean-dir", type=Path, default=ROOT / "lean")
    args = ap.parse_args(argv)
    found, _, plain = validate(args.atlas, args.schema)
    errors = [f for f in found if f.severity == "error"]
    if errors:
        print(
            f"build_browser_data: atlas has {len(errors)} error(s); run validate_atlas.py",
            file=sys.stderr,
        )
        return 1
    assert isinstance(plain, dict), "an atlas without errors is a mapping"
    audit = (
        json.loads(args.lean_audit.read_text())
        if args.lean_audit and args.lean_audit.is_file()
        else None
    )
    bundle, plain, grown = fit_windows(plain, audit)
    for aid, (old, new) in grown.items():
        print(
            f"build_browser_data: {aid}: window widened to {new} (column {old} was full)"
        )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(
        json.dumps(bundle, ensure_ascii=False, sort_keys=True, indent=1) + "\n",
        encoding="utf-8",
    )
    plain_out = args.plain_out or args.out.with_name("atlas.json")
    # release, commit and build date first, then the data (atlas.schema.json allows the three).
    plain_out.write_text(
        json.dumps(
            {**dataset_header(bundle["version"]), **plain},
            ensure_ascii=False,
            indent=1,
        )
        + "\n",
        encoding="utf-8",
    )
    # The cells as data (/data/, research/archive/data-api.md): every atlas in one file and one file per atlas;
    # and each page's raw data, /data/<page path>.json (scripts/export_pages.py). Old files go first.
    data_out = args.data_out or args.out.with_name("data")
    data_out.mkdir(parents=True, exist_ok=True)
    for old in data_out.rglob("*.json"):
        old.unlink()
    header = dataset_header(bundle["version"])
    items = export_cells.item_index(plain)
    origin = export_cells.origin_of(bundle)
    pages = {
        a["id"]: export_cells.cells_by_page(a, origin, items)
        for a in bundle["atlases"]
    }
    files = {
        name: export_cells.render(head, cells)
        for name, (head, cells) in export_cells.documents(
            bundle, plain, header, pages
        ).items()
    }
    files.update(export_pages.documents(bundle, plain, header, pages))
    for name, text in files.items():
        (data_out / name).parent.mkdir(parents=True, exist_ok=True)
        (data_out / name).write_text(text, encoding="utf-8")
    # The Lean track for /lean/ and the item pages, beside the bundle (read at build time only).
    lean_out = args.lean_out or args.out.with_name("lean.json")
    rep = lean_report.report(domain.build(plain), plain, args.lean_dir, audit)
    for c in rep["companions"]:
        if c["unknown"]:
            print(
                f"build_browser_data: companion {c['name']} names {', '.join(c['unknown'])}, not in this data",
                file=sys.stderr,
            )
    lean_out.write_text(
        json.dumps(rep, ensure_ascii=False, sort_keys=True, indent=None) + "\n",
        encoding="utf-8",
    )
    print(
        f"build_browser_data: {args.out} ({args.out.stat().st_size // 1024} KiB, {bundle['counts']['cells']} cells, "
        f"{len(bundle['atlases'])} atlases, {len(bundle['entries'])} entries, {len(bundle['open_cells'])} open cells); "
        f"{lean_out.name} ({lean_out.stat().st_size // 1024} KiB, {rep['summary']['statements']} Lean statements, "
        f"{rep['summary']['skipped']} skipped)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
