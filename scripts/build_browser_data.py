#!/usr/bin/env python3
"""Compile data/atlas.yaml into build/atlas-bundle.json for the static site (SPEC §10.1, §1.2).

    uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json [--lean-audit build/lean-audit.json]
    (the marks "proved in Lean" come from lean/proved.txt; an audit given here is only compared with it)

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
import functools
import gc
import itertools
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterator
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import deal
import export_cells
import export_pages
import how_known
from atlas import domain, homotopy_spheres, lean_report, progress
from atlas import lean as leanmod
from atlas import terms as T
from atlas.candidates import (
    STATUS_ORDER,
    VERIF_ORDER,
    Candidate,
    Key,
    Table,
    ranked,
    weaker,
)
from atlas.coefficients import fg_form
from atlas.compare import cell_resolver
from atlas.expr import ExprError
from atlas.kinds import (
    GROUPS,
    INFTY,
    KINDS,
    Idx,
    Kind,
    cell_key,
    shown_index,
    shown_indices,
    transform,
)
from atlas.loader import load_plain
from atlas.model import Atlas
from atlas.values import levels_of
from validate_atlas import validate

ROOT = Path(__file__).resolve().parents[1]

# per (atlas, cell): the links along the maps, and what exponent rules say
Links = dict[tuple[str, Key], list[dict[str, Any]]]
Constraints = dict[tuple[str, Key], list[dict[str, Any]]]
# where a slot's candidates begin in the list of a cell's candidates, and the slot (`Atlas.resolve`)
Slot = tuple[int, dict[str, Any]]
# level -> base -> the value shown
View = dict[str, dict[str, dict[str, Any]]]
# the levels whose values a level shows: the group over a base is a value of the group, and without one the sheaf's,
# evaluated on the base
SHOWN_FROM = {"sheaf": ("sheaf",), "sections": ("sections", "sheaf")}


def cff_citation(path: Path = ROOT / "CITATION.cff") -> dict[str, Any]:
    """How to cite the atlas as a whole, from CITATION.cff: the one place to change (a DOI at M14).
    The site's BibTeX (item pages, About, "Cite this cell" in the drawer) is made from this.
    An author that is a group (`name` in the file) has its whole name as `family` and an empty `given`."""
    from ruamel.yaml import YAML

    cff = YAML(typ="safe").load(path.read_text(encoding="utf-8"))
    return {
        "title": cff["title"],
        "authors": [
            {
                "family": a.get("name") or a["family-names"],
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


def page_key(kind: str, t: Idx) -> str:
    """The key of the page a cell is on: its sphere's, or nothing where the grid is one page."""
    return sphere_key(kind, t) if KINDS[kind].paged else ""


def _has_sphere_pages(kind: str) -> bool:
    """The atlases with a page per sphere: the paged ones, and the classical unstable atlas (whose grid is one page, but
    which has the group pages /s/<n>/: web/build.mjs)."""
    return KINDS[kind].paged or kind == "classical_unstable"


def sphere_links(A: Atlas) -> list[dict[str, Any]]:
    """Where each sphere page goes under the maps (the sphere's image, by the same index transforms as the cells):
    {map, from, from_key, to, to_key}; `to_key` is the key of the sphere page in the target atlas, None for the
    sphere spectrum (a stable target has no sphere page: the link is to the atlas). A target with spheres but no
    sphere pages (the étale atlas) gives no link. The probe is the sphere's identity cell, a valid cell. The pages of the
    split groups (SPEC §2.13) count as sphere pages."""
    spheres: dict[str, dict[str, dict[str, Any]]] = {}
    for aid in A.atlases:
        kind = A.kind(aid)
        if _has_sphere_pages(kind):
            spheres[aid] = {sphere_key(kind, t): t for t, _ in A.window(aid)}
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
                if "p" in t
                else {"s": 0, "w": 0}  # a spectrum: its π₀,₀
                if set(KINDS[fk].source) == {"s", "w"}
                else {"a": 1, "b": 0}  # a split group: its π₁
            )
            img = transform(m["kind"], fk, tk, t, s)
            if img is None:
                continue
            if m["to"] in spheres:
                to_key = sphere_key(tk, img[0])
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


def sphere_key(kind: str, t: Idx) -> str:
    """The key of a sphere in its atlas: its target indices joined ("7", "7-4"), also where the grid is one page; or
    the name of the group or spectrum ("g2", "kq")."""
    if names := KINDS[kind].page_names:
        return names[t[KINDS[kind].target[0]]]
    return "-".join(str(shown_index(t[k])) for k in KINDS[kind].target)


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
    table: Table | None,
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
        cut = t
        if table is not None:  # a group, not a sheaf
            cut = T.drop_quotients(
                t, lambda sheaf, n: A.zero_mod(sheaf, n, base)
            )
        shown = T.tidy(cut, rs)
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
    if cut != t and d.get("derived") is None:
        d["derived"] = "evaluation"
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
    """The structured form of a shown value for the coefficients view (SPEC §9.9): an explicit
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
    table: Table | None,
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
    slots: list[Slot],
    base: str,
    sections: bool,
    resolve: T.Resolver | None = None,
    table: Table | None = None,
) -> dict[str, Any] | None:
    """The value a cell shows on a base (the first slot's pick), with every other value known
    there under `others`, best first (SPEC §4.9: no value is dropped, ranking only orders them).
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


def constraints(A: Atlas, table: Table) -> Constraints:
    """Per cell, what exponent rules (SPEC §4.2) and, where the group is not known, exact sequences (§3.12) say
    about it: shown in the drawer."""
    out: Constraints = {}
    for atlas, key, said in A.exact_sequences().says(table):
        base = said.pop("base")
        here = out.setdefault((atlas, key), [])
        same = next((x for x in here if x.items() >= said.items()), None)
        if same:
            same["bases"].append(base)
        else:
            here.append({**said, "bases": [base]})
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


def sequence_tex(A: Atlas, q: dict[str, Any]) -> str:
    """An exact sequence as TeX over its parameters (SPEC §3.12), up to the group where it starts again."""

    def group(t: dict[str, Any], env: dict[str, str]) -> str:
        def idx(d: dict[str, Any] | None) -> dict[str, str]:
            return {
                k: env.get(str(v), str(v)).replace("*", "").replace(" ", "")
                for k, v in (d or {}).items()
            }

        tex: Any = KINDS[A.kind(t["atlas"])].group_tex
        return str(tex(idx(t.get("target")), idx(t.get("source"))))

    moved = {p: f"{p}{n:+d}" for p, n in q["shift"].items() if n}
    return "".join(
        f"{group(t, {})}\\xrightarrow{{{t['map']}}}" for t in q["terms"]
    ) + group(q["terms"][0], moved)


def sum_tex(A: Atlas, r: dict[str, Any]) -> str:
    """A direct-sum rule as TeX over the kind's index names (SPEC §4.3), e.g.
    `π_i(S^n) ≅ π_{i-1}(S^{n-1}) ⊕ π_i(S^{2n-1})`; `*` is dropped from the expressions."""
    K = KINDS[A.kind(r["atlas"])]
    tex: Any = (
        K.group_tex
    )  # called with expressions for indices: only formatted

    def idx(d: dict[str, Any] | None) -> dict[str, str]:
        return {k: str(v).replace("*", "") for k, v in (d or {}).items()}

    def summand(x: dict[str, Any]) -> str:
        at: Any = KINDS[A.kind(x.get("atlas") or r["atlas"])].group_tex
        return str(at(idx(x.get("target")), idx(x.get("source"))))

    cell = tex({n: n for n in K.target}, {n: n for n in K.source})
    return f"{cell}\\cong " + "\\oplus ".join(summand(x) for x in r["summands"])


def link_value(
    A: Atlas,
    gv: dict[str, Any],
    base: str,
    table: Table,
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
    return {
        **gv,
        "latex": d["latex"],
        "plain": d["plain"],
        "requires": A.unmet(gv["cand"].hypotheses, base),
    }


def cell_links(A: Atlas, edges: list[dict[str, Any]], table: Table) -> Links:
    """Per cell, the maps out of it and into it, each with the cell at the other end and the value there."""
    links: Links = {}
    for ed in edges:
        here = (ed["from"], *ed["source_cell"])
        there = (ed["to"], *ed["target_cell"])
        to_base = None if ed["to_base"] == "same" else ed["to_base"]
        for way, (aid, t, s), other_end, base in (
            ("out", here, there, to_base),
            ("in", there, here, None),
        ):
            other, t1, s1 = other_end
            value, at_base = first_value(
                A, table, (other, cell_key(t1, s1)), ed["bases"], base
            )
            if value is None and not ed["props"]:
                continue
            cand = value["cand"] if value else None
            links.setdefault((aid, cell_key(t, s)), []).append(
                {
                    "map": ed["map"],
                    "label": A.maps[ed["map"]]["label"],
                    "dir": way,
                    "atlas": other,
                    **cell_place(A, other, t1, s1),
                    "value": value["latex"] if value else None,
                    "value_status": cand.status if cand else None,
                    # a localized value (UX review 2026-12-06: a rationalized one read as the group)
                    "value_localization": cand.localization if cand else None,
                    "at_base": at_base,
                    # the conditions of the value that the base it is read on does not meet
                    **(
                        {"requires": value["requires"]}
                        if value and value["requires"]
                        else {}
                    ),
                    "props": ed["props"],
                    "bases": ed["bases"],
                }
            )
    # first the maps with a property, then those to a value that is known and not 0
    for (aid, _), lk in links.items():
        lk.sort(
            key=lambda x: (
                not x["props"],
                x["value"] in (None, "0"),
                x["dir"],
                x["map"],
                # into a stable group: the smallest size first
                x["target"].get("n", 0)
                if x["target"].get("n") != "inf" and x["atlas"] == aid
                else 0,
                x["group_tex"],
            )
        )
    return links


def first_value(
    A: Atlas,
    table: Table,
    cell: tuple[str, Key],
    bases: list[str],
    to_base: str | None,
) -> tuple[dict[str, Any] | None, str | None]:
    """The value of a cell over the first of a map's bases that has one, and that base. `to_base` is the base of the
    cell where the map changes it."""
    for base in bases:
        b = to_base or base
        value = A.group_value(table, *cell, b)
        if value:
            return link_value(A, value, b, table), base
    return None, None


def cell_place(A: Atlas, aid: str, t: Idx, s: Idx) -> dict[str, Any]:
    """Where a cell is: its indices, its group as TeX and its page."""
    kind = A.kind(aid)
    return {
        "target": shown_indices(t),
        "source": s,
        "group_tex": KINDS[kind].group_tex(t, s),
        "page": page_key(kind, t),
    }


def cell_values(
    A: Atlas,
    table: Table,
    aid: str,
    key: Key,
    resolver: Callable[[str], T.Resolver],
) -> tuple[list[Candidate], View]:
    """Every value known of a cell, and per level and base the one it shows (`with_others`)."""
    cands: list[Candidate] = []
    slots: dict[str, Slot] = {}
    for level in levels_of(A.kind(aid)):
        slot = table.get((aid, key, level))
        if slot:
            slots[level] = (len(cands), slot)
            cands += slot["cands"]
    view: View = {level: {} for level in SHOWN_FROM}
    for level, levels in SHOWN_FROM.items():
        known = [slots[lv] for lv in levels if lv in slots]
        for base in A.atlas_bases(aid):
            picked = [base in slot["pick"] for _, slot in known]
            if True not in picked:
                continue
            shown = with_others(
                A,
                cands,
                known[picked.index(True) :],
                base,
                level == "sections",
                resolver(base),
                table,
            )
            if shown:
                view[level][base] = shown
    return cands, view


def open_values(aid: str, page: str, cell: dict[str, Any]) -> Iterator[Any]:
    """The open or conjectural values a cell shows, one per item and base (at sheaf level, if it is there)."""
    seen = set()
    for level, by_base in cell["view"].items():
        for base, v in by_base.items():
            if v["status"] not in ("open_unknown", "conjecture"):
                continue
            origin = cell["cands"][v["c"]]["origin_id"]
            if (origin, base) in seen:
                continue
            seen.add((origin, base))
            yield {
                "atlas": aid,
                "page": page,
                "target": cell["target"],
                "source": cell["source"],
                "base": base,
                "level": level,
                "group_tex": cell["group_tex"],
                "latex": v["latex"],
                "status": v["status"],
                "origin_id": origin,
                "links": cell["links"],
            }


def ranges(K: Kind, cells: list[dict[str, Any]]) -> dict[str, Any]:
    """Per grid mode, the first and last column and row that the cells take."""

    def extent(mode: str, axis: int) -> list[int]:
        xs = [c["xy"][mode][axis] for c in cells]
        return [min(xs), max(xs)] if xs else [0, 0]

    return {m: {"x": extent(m, 0), "y": extent(m, 1)} for m in K.modes}


def atlas_grid(
    A: Atlas,
    aid: str,
    table: Table,
    links: Links,
    limits: Constraints,
    resolver: Callable[[str], T.Resolver],
) -> dict[str, Any]:
    """An atlas with its pages of cells. Every cell of the window is kept, empty or not, so the reader can open it
    (and add to it)."""
    kind = A.kind(aid)
    K = KINDS[kind]
    pages: dict[str, dict[str, Any]] = {}
    cells = []
    # the row n = ∞ stands above the largest size
    top = int(A.atlases[aid]["display"].get("n_max", 0)) + 1

    def at(x: int) -> int:
        return top if x == INFTY else x

    for t, s in A.window(aid):
        key = cell_key(t, s)
        cands, view = cell_values(A, table, aid, key, resolver)
        coords = K.coords(t, s)
        cell = {
            "target": shown_indices(t),
            "source": s,
            "coords": shown_indices(coords),
            "xy": {
                m: [at(coords[x]), at(coords[y])]
                for m, (x, y) in K.modes.items()
            },
            "cands": [c.to_json() for c in cands],
            "view": view,
            "links": links.get((aid, key), []),
            "group_tex": K.group_tex(t, s),
            "constraints": limits.get((aid, key), []),
        }
        page = page_key(kind, t)
        if page not in pages:
            pages[page] = {
                "key": page,
                "target": t if K.paged else {},
                "cells": [],
                "sphere_tex": K.sphere_tex(t) if K.paged else None,
            }
        pages[page]["cells"].append(cell)
        cells.append(cell)
    if K.paged:
        for pg in pages.values():
            pg["ranges"] = ranges(K, pg["cells"])
    return {
        **A.atlases[aid],
        "paged": K.paged,
        "modes": {m: list(v) for m, v in K.modes.items()},
        "mode_labels": {m: list(v) for m, v in K.mode_labels.items()},
        "levels": list(levels_of(kind)),
        "ranges": ranges(K, cells),
        **(
            {"row_names": K.row_names or {top: "∞"}}
            if K.row_names or kind in GROUPS
            else {}
        ),
        "pages": list(pages.values()),
        "target_keys": list(K.target),
        "source_keys": list(K.source),
    }


def entry_record(
    A: Atlas,
    e: dict[str, Any],
    block: leanmod.Block | None,
    audit: dict[str, Any] | None,
    links: Links,
) -> dict[str, Any]:
    """An entry with its cell, its rendered value and its Lean statement."""
    t, s = e.get("target") or {}, e["source"]
    lean = dict(e.get("lean") or {"status": "none"})
    if lean.get("status", "none") != "none" and block is not None:
        lean["file"] = block.file
        lean["declaration"] = leanmod.decl(block)
        lean["stub"] = leanmod.render(block)
        if audit and e["id"] in audit.get("entries", {}):
            lean["audit"] = audit["entries"][e["id"]]
    kind = A.kind(e["atlas"])
    rendered = A.render_value(e["value"])
    return {
        **e,
        "kind": kind,
        "coords": KINDS[kind].coords(t, s),
        "page": page_key(kind, t),
        "group_tex": KINDS[kind].group_tex(t, s),
        "rendered": {k: v for k, v in rendered.items() if k != "term"},
        "links": links.get((e["atlas"], cell_key(t, s)), []),
        "lean": lean,
    }


def family_record(A: Atlas, f: dict[str, Any]) -> dict[str, Any]:
    cells = [
        {
            "target": shown_indices(c.target),
            "source": c.source,
            "latex": c.latex,
            "page": page_key(A.kind(f["atlas"]), c.target),
        }
        for c in A.family_candidates(f)
    ]
    return {**f, "cells": cells}


def table_record(A: Atlas, tb: dict[str, Any]) -> dict[str, Any]:
    cells = [
        {"latex": c.latex, **cell_place(A, tb["atlas"], c.target, c.source)}
        for c in A.table_candidates(tb)
    ]
    return {**tb, "cells_rendered": cells}


def rule_record(
    A: Atlas, r: dict[str, Any], cands: list[Candidate]
) -> dict[str, Any]:
    """A rule with the number of cells it speaks of; `cands` are the values that come from it."""
    exponent = r.get("kind") == "exponent"
    out = {**r, "cell_count": len(A.region(r) if exponent else cands)}
    if r.get("summands"):
        out["sum_tex"] = sum_tex(A, r)
    if r.get("kind") == "base_change":
        # a base rule's page lists the cells it filled, in the order of the window (SPEC §4.13)
        carried: dict[Key, Candidate] = {}
        for c in cands:
            if c.origin == "transport":
                carried.setdefault(c.key, c)
        out["cells_carried"] = [
            cell_place(A, r["atlas"], c.target, c.source)
            for c in carried.values()
        ]
    return out


def counts(bundle: dict[str, Any]) -> dict[str, Any]:
    in_atlases = [
        it
        for k in ("entries", "families", "rules", "tables")
        for it in bundle[k]
    ]
    items = [*in_atlases, *bundle["map_rules"], *bundle["sequences"]]
    per_atlas = Counter(it.get("atlas") for it in in_atlases)
    sizes = {
        k: len(bundle[k])
        for k in (
            "entries",
            "families",
            "rules",
            "tables",
            "map_rules",
            "errata",
            "efforts",
        )
    }
    return {
        **sizes,
        "table_cells": sum(len(t["cells"]) for t in bundle["tables"]),
        "cells": sum(
            len(p["cells"]) for a in bundle["atlases"] for p in a["pages"]
        ),
        "by_status": dict(Counter(it["status"] for it in items)),
        "by_verification": dict(
            Counter(it["verification"]["level"] for it in items)
        ),
        "per_atlas": {a["id"]: per_atlas[a["id"]] for a in bundle["atlases"]},
    }


@dataclass(frozen=True)
class Expanded:
    """An atlas with every value of its windows: half the work of a bundle, and all that the choice of the windows needs."""

    atlas: Atlas
    cands: list[Candidate]
    table: Table


def expand(plain: dict[str, Any]) -> Expanded:
    A = Atlas(plain)
    cands = A.candidates()
    return Expanded(A, cands, A.resolve(cands))


def sphere_rows(A: Atlas, table: Table) -> list[dict[str, Any]]:
    """The groups of homotopy spheres (SPEC §6.6), for an atlas with the stable stems."""
    if "classical_stable" not in A.atlases:
        return []

    def ext(name: str) -> dict[str, Any]:
        doc: dict[str, Any] = json.loads(
            (ROOT / f"data/ext/{name}.json").read_text(encoding="utf-8")
        )
        return doc

    ranges, odd = homotopy_spheres.inputs(
        ext("stem-ranges-lwx-2"),
        {p: ext(f"adams-novikov-{p}") for p in homotopy_spheres.TABLES},
    )
    return [
        homotopy_spheres.to_json(x)
        for x in homotopy_spheres.spheres(A, table, ranges, odd)
    ]


def build(
    plain: dict[str, Any],
    lean_audit: dict[str, Any] | None,
    expanded: Expanded | None = None,
) -> dict[str, Any]:
    """The bundle. `expanded`: the same atlas, if it is there already."""
    e = expanded or expand(plain)
    A, cands, table = e.atlas, e.cands, e.table
    edges = A.edges()
    links = cell_links(A, edges, table)
    limits = constraints(A, table)
    resolver = functools.cache(functools.partial(cell_resolver, A, table))
    atlases = [
        atlas_grid(A, aid, table, links, limits, resolver) for aid in A.atlases
    ]
    blocks = leanmod.entry_blocks(domain.build(plain), plain)
    entries = [
        entry_record(A, e, blocks.get(e["id"]), lean_audit, links)
        for e in A.entries.values()
    ]
    by_origin: defaultdict[str, list[Candidate]] = defaultdict(list)
    for c in cands:
        by_origin[c.origin_id].append(c)
    edges_by_rule = Counter(p["by"] for ed in edges for p in ed["props"])
    notions = Counter(
        x for e in entries for x in e["lean"].get("mathlib_targets") or []
    )
    bundle = {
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
        "rules": [
            rule_record(A, r, by_origin[r["id"]]) for r in A.rules.values()
        ],
        "map_rules": [
            {**r, "edge_count": edges_by_rule[r["id"]]}
            for r in A.map_rules.values()
        ],
        "sequences": [
            {
                **A.sequences[q.id],
                "places": len(q.exact),
                "tex": sequence_tex(A, A.sequences[q.id]),
            }
            for q in A.exact_sequences().all
        ],
        "families": [family_record(A, f) for f in A.families.values()],
        "tables": [table_record(A, tb) for tb in A.tables.values()],
        "entries": entries,
        "element_tables": plain.get("element_tables") or [],
        "real_forms": plain.get("real_forms") or [],
        "relations": plain.get("relations") or [],
        "notes": plain.get("notes") or [],
        "sphere_links": sphere_links(A),
        "problems": plain.get("problems") or [],
        "errata": plain.get("errata") or [],
        "homotopy_spheres": sphere_rows(A, table),
        "efforts": plain.get("efforts") or [],
        "formalization_targets": plain.get("formalization_targets") or [],
        "open_cells": [
            x
            for a in atlases
            for pg in a["pages"]
            for cell in pg["cells"]
            for x in open_values(a["id"], pg["key"], cell)
        ],
        "lean_targets": dict(
            sorted(notions.items(), key=lambda kv: (-kv[1], kv[0]))
        ),
    }
    return {**bundle, "counts": counts(bundle)}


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


def open_columns(e: Expanded, atlas_id: str, coord: str) -> dict[int, bool]:
    """Column -> whether it has a cell with no candidate at all, for one atlas. A rationalized value does not
    count (SPEC §4.11): Serre's rational groups fill every column of the classical atlases."""
    if atlas_id not in e.atlas.atlases:
        return {}
    kind = e.atlas.kind(atlas_id)
    cols: dict[int, bool] = {}
    for t, s in e.atlas.window(atlas_id):
        x = KINDS[kind].coords(t, s)[coord]
        key = cell_key(t, s)
        cols[x] = cols.get(x, False) or not any(
            (c.localization or {}).get("kind") != "rationalization"
            for level in levels_of(kind)
            for c in e.table.get((atlas_id, key, level), {"cands": []})["cands"]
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
    plain: dict[str, Any],
) -> tuple[Expanded, dict[str, Any], dict[str, tuple[int, int]]]:
    """Expand the atlas; widen windows whose last column is full.

    One probe widens every such window by FIT_MAX at once and gives each its first open
    column. The probe can overstate: a value it carries along a map out of one widened window into
    another (the weight-zero stems `pi^s_k` of the motivic window into the classical one) is gone
    once the first window ends where it will. So the atlas is expanded with those ends and every end
    moves back to the first open column there, until none moves (ends only move back, so
    this stops): the columns a window gains are full in the bundle that is shipped.

    That is three expansions, 11 s each. A window that ends in the data where it ends on the site costs one: when the
    build says that a window was widened, write the new end into the atlas's `display`."""
    axis = {
        a["id"]: FIT_AXIS[a["kind"]]
        for a in plain["atlases"]
        if a["kind"] in FIT_AXIS
    }

    def widened(ends: dict[str, int]) -> dict[str, Any]:
        out = copy.deepcopy(plain)
        for a in out["atlases"]:
            if a["id"] in ends:
                a["display"][axis[a["id"]][0]] = ends[a["id"]]
        return out

    def open_ends(e: Expanded, ends: dict[str, int]) -> dict[str, int]:
        return {
            aid: first_open_column(
                open_columns(e, aid, axis[aid][1]),
                last[aid],
                end - last[aid],
            )
            for aid, end in ends.items()
        }

    # The collector is off in the build (below, at the end) and an atlas has cycles: an expansion that is done with goes
    # by an explicit collection, 1 s for 300 MB. Two of them at once were a third of the build's memory.
    e = expand(plain)
    last = {
        a["id"]: a["display"].get(axis[a["id"]][0], 0)
        for a in plain["atlases"]
        if a["id"] in axis
    }
    far = {
        aid: end + FIT_MAX
        for aid, end in last.items()
        if not open_columns(e, aid, axis[aid][1]).get(end, True)
    }
    if not far:
        return e, plain, {}
    del e
    gc.collect()
    ends = open_ends(expand(widened(far)), far)
    while True:
        gc.collect()
        out = widened(ends)
        e = expand(out)
        back = open_ends(e, ends)
        if back == ends:
            return e, out, {aid: (last[aid], ends[aid]) for aid in ends}
        ends = back
        del e


def json_pieces(x: Any, depth: int) -> Iterator[str]:
    """`x` as JSON on one line with sorted keys, in pieces: `depth` levels are opened, what is below is one piece, and
    so is a dict with numbers as keys. The bundle as one string took 400 MB, four bytes for each character."""
    if depth and isinstance(x, dict) and x and all(type(k) is str for k in x):
        for i, k in enumerate(sorted(x)):
            yield f"{',' if i else '{'}{json.dumps(k, ensure_ascii=False)}:"
            yield from json_pieces(x[k], depth - 1)
        yield "}"
    elif depth and isinstance(x, list) and x:
        for i, item in enumerate(x):
            yield "," if i else "["
            yield from json_pieces(item, depth - 1)
        yield "]"
    else:
        yield json.dumps(
            x, ensure_ascii=False, sort_keys=True, separators=(",", ":")
        )


def write_data_files(
    out: Path,
    bundle: dict[str, Any],
    plain: dict[str, Any],
    goals: list[dict[str, Any]],
    lean: dict[str, Any],
) -> None:
    """The cells as data (/data/, SPEC §10.2): every atlas in one file and one file per atlas; and
    each page's raw data, /data/<page path>.json (scripts/export_pages.py). Old files go first."""
    out.mkdir(parents=True, exist_ok=True)
    for old in [*out.rglob("*.json"), out / export_cells.CSV_NAME]:
        old.unlink(missing_ok=True)
    header = dataset_header(bundle["version"])
    items = export_cells.item_index(plain)
    origin = export_cells.origin_of(bundle)
    marks = export_cells.Marks(
        export_cells.unchecked_preprints(plain),
        export_cells.lean_statements(bundle, lean),
    )
    pages = {
        a["id"]: export_cells.cells_by_page(a, origin, items, marks)
        for a in bundle["atlases"]
    }
    cells = export_cells.documents(bundle, plain, header, pages)
    # written one by one: together their texts are 150 MB
    for name, text in itertools.chain(
        ((name, export_cells.render(*doc)) for name, doc in cells.items()),
        export_pages.documents(bundle, plain, header, pages, goals),
    ):
        (out / name).parent.mkdir(parents=True, exist_ok=True)
        (out / name).write_text(text, encoding="utf-8")
    every = cells[export_cells.ALL_NAME][1]
    (out / export_cells.CSV_NAME).write_text(
        export_cells.table(every), encoding="utf-8"
    )
    # for the pages of the works (web/site/pages/refs.mjs), not served
    out.with_name("resting.json").write_text(
        json.dumps(export_cells.resting(every), sort_keys=True) + "\n",
        encoding="utf-8",
    )
    # for /how-known/ (web/site/pages/how-known.mjs), not served
    out.with_name("how-known.json").write_text(
        json.dumps(
            how_known.report(
                every,
                cells[export_cells.ALL_NAME][0]["atlases"],
                items,
                how_known.records(),
            ),
            sort_keys=True,
        )
        + "\n",
        encoding="utf-8",
    )


def bad_findings(atlas: Path, schema: Path, strict: bool) -> int:
    """The validator's errors, with `strict` its warnings too."""
    found, _, _ = validate(atlas, schema)
    return sum(strict or f.severity == "error" for f in found)


def site_audit(
    plain: dict[str, Any], lean_dir: Path, audit: dict[str, Any] | None
) -> dict[str, Any]:
    """The audit the site is built from: `lean/proved.txt`'s (`lean_report.audit_from_proved`), whether or not a
    `#print axioms` audit is at hand. That one is only compared, and a stale one is said loudly."""
    recorded = lean_report.audit_from_proved(
        domain.build(plain), plain, lean_dir
    )
    if audit is not None and (
        diff := lean_report.audit_disagreements(audit, recorded)
    ):
        print(
            f"build_browser_data: the Lean audit disagrees with lean/proved.txt on {len(diff)} declaration(s), "
            f"e.g. {diff[0]}; it is older than the Lean files (run the Lean build and "
            "`sync_lean_stubs.py --status-from-lean` to renew it). The site takes lean/proved.txt either way.",
            file=sys.stderr,
        )
    return recorded


def compiled(
    args: argparse.Namespace, audit: dict[str, Any] | None
) -> tuple[Any, ...] | None:
    """(bundle, data with the windows as shown, windows that grew, Lean report, progress, the audit used); None for an
    atlas that does not validate. The validator and the count for /progress/ take as long as half of the rest and need
    nothing from it: they run beside it, one after the other, each in a process that ends with it and gives its memory back."""
    with ProcessPoolExecutor(1, max_tasks_per_child=1) as pool:
        bad = pool.submit(bad_findings, args.atlas, args.schema, args.strict)
        try:
            plain = load_plain(args.atlas)
            audit = site_audit(plain, args.lean_dir, audit)
            rep = lean_report.report(
                domain.build(plain), plain, args.lean_dir, audit
            )
            goals = pool.submit(progress.report, plain, rep)
            expanded, plain, grown = fit_windows(plain)
            bundle = build(plain, audit, expanded)
            del expanded
            gc.collect()
            rep = lean_report.report(
                domain.build(plain), plain, args.lean_dir, audit
            )
            made = (bundle, plain, grown, rep, goals.result(), audit)
        except Exception:
            if not bad.result():
                raise  # not the data's fault
            made = None
        if n := bad.result():
            print(
                f"build_browser_data: atlas has {n} finding(s); run validate_atlas.py",
                file=sys.stderr,
            )
            return None
        return made


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="compile the atlas into the browser bundle"
    )
    ap.add_argument("atlas", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument(
        "--schema", type=Path, default=ROOT / "schema" / "atlas.schema.json"
    )
    # only compared with lean/proved.txt, which the site is built from (site_audit)
    ap.add_argument("--lean-audit", type=Path, default=None)
    ap.add_argument("--plain-out", type=Path, default=None)
    ap.add_argument("--lean-out", type=Path, default=None)
    ap.add_argument("--data-out", type=Path, default=None)
    ap.add_argument("--lean-dir", type=Path, default=ROOT / "lean")
    ap.add_argument("--strict", action="store_true", help="refuse warnings too")
    args = ap.parse_args(argv)
    audit = (
        json.loads(args.lean_audit.read_text())
        if args.lean_audit and args.lean_audit.is_file()
        else None
    )
    made = compiled(args, audit)
    if made is None:
        return 1
    bundle, plain, grown, rep, goals, used = made
    for aid, (old, new) in grown.items():
        print(
            f"build_browser_data: {aid}: window widened to {new} (column {old} was full); "
            "with this end in `display` in the data the build is faster"
        )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    # On one line: only programs read it, and indented it is almost twice as large.
    with args.out.open("w", encoding="utf-8") as f:
        f.writelines(json_pieces(bundle, 5))
        f.write("\n")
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
    # What the site serves as /data/lean-audit.json (web/site/write.mjs): the `#print axioms` audit where it agrees with
    # lean/proved.txt (it has the exact axioms), else the one recorded in lean/proved.txt.
    agrees = audit is not None and not lean_report.audit_disagreements(
        audit, used
    )
    args.out.with_name("lean-audit.site.json").write_text(
        json.dumps(audit if agrees else used, indent=1, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    # The Lean track for /lean/ and the item pages, beside the bundle (read at build time only).
    lean_out = args.lean_out or args.out.with_name("lean.json")
    write_data_files(
        args.data_out or args.out.with_name("data"),
        bundle,
        plain,
        goals,
        rep,
    )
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
        f"{rep['summary']['skipped']} without one, {rep['summary']['open']} open)"
    )
    return 0


if __name__ == "__main__":
    # A fifth of the time. The tests check the contracts on the same data, and the validator, in a process of its own,
    # keeps them (SPEC §7.7).
    deal.disable()
    # A tenth of the time: the atlas is built once and kept to the end, so there is next to nothing to collect (4 MB of 470).
    gc.disable()
    sys.exit(main())
