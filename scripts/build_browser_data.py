#!/usr/bin/env python3
"""Compile data/atlas.yaml into build/atlas-bundle.json for the static site (SPEC §4).

    uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json [--lean-audit build/lean-audit.json]

Refuses to build from an atlas that does not validate. Output is deterministic (sorted keys)
apart from the version block, which records the git commit and whether the tree was dirty.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import lean as leanmod  # noqa: E402
from atlas.expr import coords  # noqa: E402
from atlas.loader import load_rt, to_plain  # noqa: E402
from atlas.model import Atlas, realization_target, target_key  # noqa: E402
from validate_atlas import validate  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def git_version() -> dict:
    def run(*a: str) -> str:
        try:
            return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
        except (subprocess.CalledProcessError, FileNotFoundError):
            return ""
    return {"commit": run("rev-parse", "--short=12", "HEAD") or "uncommitted",
            "date": run("log", "-1", "--format=%cs") or "",
            "dirty": bool(run("status", "--porcelain", "--", "data", "schema", "scripts", "web"))}


def show(A: Atlas, cands: list, idx: int, base: str, sections: bool) -> dict | None:
    c = cands[idx]
    if not sections or c.level == "sections" and not c.sheaf and not c.zero:
        return {"c": idx, "latex": c.latex, "plain": c.plain, "status": c.status, "verification": c.verification,
                "derived": None}
    sv = A.sections_value(c, base)
    if sv is None:
        return None
    return {"c": idx, "latex": sv["latex"], "plain": sv["plain"], "status": c.status,
            "verification": sv["verification"], "derived": sv["origin"], "note": sv.get("note"),
            "citations": sv.get("citations", [])}


def build(plain: dict, lean_audit: dict | None) -> dict:
    A = Atlas(plain)
    table = A.resolve(A.candidates())
    stable = A.stable_range_flags()
    spheres = []
    for p, q in A.window_targets():
        cells = []
        for a, b in A.window_sources(p, q):
            sheaf = table.get((p, q, a, b, "sheaf"))
            sect = table.get((p, q, a, b, "sections"))
            if not sheaf and not sect:
                continue
            cands, view = [], {"sheaf": {}, "sections": {}}
            for slot in (sheaf, sect):
                if not slot:
                    continue
                off = len(cands)
                cands += slot["cands"]
                for base, i in slot["pick"].items():
                    lvl = slot["cands"][i].level
                    if lvl == "sheaf":
                        view["sheaf"][base] = show(A, cands, off + i, base, False)
            for base in A.bases:
                # sections: explicit sections entry first, else derived from the sheaf pick
                if sect and base in sect["pick"]:
                    off = len(sheaf["cands"]) if sheaf else 0
                    v = show(A, cands, off + sect["pick"][base], base, True)
                elif sheaf and base in sheaf["pick"]:
                    v = show(A, cands, sheaf["pick"][base], base, True)
                else:
                    v = None
                if v:
                    view["sections"][base] = v
            cj = [c.to_json() for c in cands]
            for c in cj:
                c.pop("specificity", None)
            cells.append({**coords(p, q, a, b), "cands": cj, "view": view,
                          "stable_range": stable.get((p, q, a, b), [])})
        spheres.append({"p": p, "q": q, "s": p - q, "cells": cells})

    entries = []
    for e in A.entries.values():
        p, q, a, b = e["target"]["p"], e["target"]["q"], e["source"]["a"], e["source"]["b"]
        given = {im["realization"]: im for im in e.get("implications", []) or []}
        imps = []
        for rid, real in A.realizations.items():
            kind, c, group = realization_target(real["kind"], p, q, a, b)
            im = given.get(rid)
            at = (im or {}).get("at_base")
            ext = A.targets.get((im or {}).get("target", ""))
            if ext is None:
                ext = next((t for t in A.targets.values() if t["kind"] == kind and
                            {k: int(v) for k, v in (t.get("coords") or {}).items()} == c), None)
            imps.append({"realization": rid, "label": real["label"], "kind": kind, "coords": c, "group_latex": group,
                         "key": target_key(kind, c), "given": im is not None, "map": (im or {}).get("map"),
                         "at_base": at, "note": (im or {}).get("note"), "citations": (im or {}).get("citations", []),
                         "target": ext["id"] if ext else None,
                         "applies": not real.get("requires_property") or any(
                             real["requires_property"] in A.bases[bb].get("properties", [])
                             for bb in A.applicable_bases(e["base"]))})
        lean = dict(e.get("lean") or {"status": "none"})
        if lean.get("status", "none") != "none":
            lean["file"] = leanmod.lean_file(e)
            lean["declaration"] = leanmod.decl_name(e)
            lean["stub"] = leanmod.render_block(e, A)
            if lean_audit and e["id"] in lean_audit.get("entries", {}):
                lean["audit"] = lean_audit["entries"][e["id"]]
        entries.append({**e, "coords": coords(p, q, a, b), "rendered": A.render_value(e["value"]),
                        "bases_applicable": sorted(A.applicable_bases(e["base"])), "implications_all": imps,
                        "lean": lean})

    families = []
    for f in A.families.values():
        cs = A.family_candidates(f)
        families.append({**f, "cells": [{"p": c.p, "q": c.q, "a": c.a, "b": c.b, "latex": c.latex} for c in cs]})
    rules = []
    for r in A.rules.values():
        rules.append({**r, "cell_count": sum(1 for c in A.candidates() if c.origin_id == r["id"])})

    projection: dict[str, dict] = {}
    for e in entries:
        for im in e["implications_all"]:
            if not im["given"]:
                continue
            slot = projection.setdefault(im["key"], {"key": im["key"], "kind": im["kind"], "coords": im["coords"],
                                                     "group_latex": im["group_latex"], "target": im["target"],
                                                     "sources": []})
            slot["sources"].append({"entry": e["id"], "realization": im["realization"], "at_base": im["at_base"],
                                    "map": im["map"], "note": im["note"]})

    targets_count: dict[str, int] = {}
    for e in entries:
        for t in e["lean"].get("mathlib_targets", []) or []:
            targets_count[t] = targets_count.get(t, 0) + 1

    counts = {"entries": len(entries), "families": len(families), "rules": len(rules),
              "cells": sum(len(s["cells"]) for s in spheres),
              "by_status": {}, "by_verification": {}}
    for it in [*entries, *families, *rules]:
        counts["by_status"][it["status"]] = counts["by_status"].get(it["status"], 0) + 1
        lv = it["verification"]["level"]
        counts["by_verification"][lv] = counts["by_verification"].get(lv, 0) + 1

    return {"version": {**git_version(), "schema_version": plain["schema_version"],
                        "conventions_version": plain["conventions_version"]},
            "title": plain["title"], "license": plain["license"], "display": plain["display"],
            "vocabularies": plain["vocabularies"], "references": plain["references"],
            "rules": rules, "families": families, "entries": entries,
            "external_targets": plain["external_targets"], "spheres": spheres,
            "projection": sorted(projection.values(), key=lambda x: x["key"]),
            "lean_targets": dict(sorted(targets_count.items(), key=lambda kv: (-kv[1], kv[0]))),
            "counts": counts}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="compile the atlas into the browser bundle")
    ap.add_argument("atlas", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--schema", type=Path, default=ROOT / "schema" / "atlas.schema.json")
    ap.add_argument("--lean-audit", type=Path, default=None)
    ap.add_argument("--plain-out", type=Path, default=None, help="also write the validated data as JSON (default: next to out, atlas.json)")
    args = ap.parse_args(argv)
    found, _, plain = validate(args.atlas, args.schema)
    errors = [f for f in found if f.severity == "error"]
    if errors:
        print(f"build_browser_data: atlas has {len(errors)} error(s); run validate_atlas.py", file=sys.stderr)
        return 1
    audit = json.loads(args.lean_audit.read_text()) if args.lean_audit and args.lean_audit.is_file() else None
    bundle = build(plain, audit)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(bundle, ensure_ascii=False, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    plain_out = args.plain_out or args.out.with_name("atlas.json")
    plain_out.write_text(json.dumps(plain, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(f"build_browser_data: {args.out} ({args.out.stat().st_size // 1024} KiB, "
          f"{bundle['counts']['cells']} cells, {len(bundle['entries'])} entries)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
