"""The cells of the atlas as data (research/archive/data-api.md, Konrad 2026-12-07): `/data/cells.json` with every atlas and
`/data/<atlas path>-cells.json` with one, written by build_browser_data.py beside atlas.json and copied into the site
by web/build.mjs. Schema: schema/cells.schema.json (published as /data/cells.schema.json).

atlas.json holds the items (entries, families, tables, rules, map rules); a cell's value comes only after the
families are expanded, the rules applied and values carried along the maps. These files hold that result, read from
the browser bundle: per cell every value known for it (`values`, as its source states it, with the bases it holds
over) and what the site shows on each level and base (`shown`, in display form, best first). The ids in `origin`,
`root`, `via` and `sources` are those of atlas.json.
"""

from __future__ import annotations

from typing import Any

FORMAT_VERSION = 1
SCHEMA_NAME = "cells.schema.json"
ALL_NAME = "cells.json"


def file_name(path: str) -> str:
    """The per-atlas file, named by the atlas's URL path as its pages are: motivic-unstable-cells.json."""
    return f"{path}-cells.json"


def item_index(plain: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Every item that a value can rest on, by id (ids are unique across the collections, as the validator checks)."""
    return {
        it["id"]: it
        for coll in (
            "entries",
            "families",
            "tables",
            "rules",
            "map_rules",
            "sequences",
        )
        for it in plain.get(coll, [])
    }


def refs(citations: list[dict[str, Any]] | None) -> list[dict[str, Any]]:
    return [
        {
            "ref": c["ref"],
            **({"locator": c["locator"]} if c.get("locator") else {}),
        }
        for c in citations or []
    ]


def sources(
    cand: dict[str, Any], items: dict[str, dict[str, Any]]
) -> list[dict[str, Any]]:
    """The works a value rests on, with their locators: a table cell's own sources where it has them, else those of the
    item it comes from, of the item it was first carried from (`root`, a transported value) and of the item a rule
    carried it from (`via`, where that names an item and not a map); each pair once, in that order."""
    out: list[dict[str, Any]] = []
    if cand.get("citations"):
        out += refs(cand["citations"])
    else:
        out += refs(items.get(cand["origin_id"], {}).get("citations"))
    for extra in (cand.get("root"), cand.get("via")):
        if extra and extra in items and extra != cand["origin_id"]:
            out += refs(items[extra].get("citations"))
    seen: set[tuple[str, str]] = set()
    uniq = []
    for r in out:
        k = (r["ref"], r.get("locator", ""))
        if k not in seen:
            seen.add(k)
            uniq.append(r)
    return uniq


def value(
    cand: dict[str, Any], items: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    v: dict[str, Any] = {
        "level": cand["level"],
        "bases": cand["bases"],
        "tex": cand["latex"],
        "plain": cand["plain"],
        "group_kind": cand["group_kind"],
        "localization": cand["localization"],
        "status": cand["status"],
        "verification": cand["verification"],
        "origin": {"kind": cand["origin"], "id": cand["origin_id"]},
        "via": cand["via"],
        "hypotheses": cand["hypotheses"],
        "zero": cand["zero"],
        "note": cand["note"],
        "techniques": cand["techniques"],
        "sources": sources(cand, items),
    }
    if any(
        items.get(i, {}).get("conclusion") == "atlas"
        for i in (cand["origin_id"], cand.get("via"), cand.get("root"))
        if i
    ):
        v["conclusion"] = "atlas"
    if cand.get("root"):
        v["root"] = cand["root"]
        v["chain"] = cand.get("chain", [])
    if cand.get("bounds"):
        v["bounds"] = cand["bounds"]
    return v


def whole_group(s: dict[str, Any], cand: dict[str, Any]) -> bool:
    """Whether a shown value is the group itself: not a localization or completion of it, with no unknown part ("?") or
    mere bounds, and with every hypothesis given by the base. How sure the value is, is `status`."""
    return (
        cand["localization"] is None
        and not cand.get("bounds")
        and "?" not in s["plain"]
        and not s.get("requires")
    )


def shown_value(
    s: dict[str, Any], cands: list[dict[str, Any]]
) -> dict[str, Any]:
    """A value as the site shows it on one base and level (build_browser_data.with_others), without the drawing aids.
    It repeats its value's localization: a rationalized 0 shown where no integral value is known is not the group 0."""
    out: dict[str, Any] = {
        "value": s["c"],
        "tex": s["latex"],
        "plain": s["plain"],
        "localization": cands[s["c"]]["localization"],
        "whole_group": whole_group(s, cands[s["c"]]),
        "status": s["status"],
        "verification": s["verification"],
    }
    if s.get("derived"):
        out["derived"] = s["derived"]
    if s.get("printed"):
        out["printed"] = s["printed"]
    if s.get("read"):
        out["read"] = [
            {"symbol": sym, "value": val, "item": item}
            for sym, val, item in s["read"]
        ]
    if s.get("requires"):
        out["requires"] = s["requires"]
    if s.get("note"):
        out["note"] = s["note"]
    if s.get("citations"):
        out["sources"] = refs(s["citations"])
    return out


def shown(
    view: dict[str, dict[str, Any]], cands: list[dict[str, Any]]
) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for level in ("sections", "sheaf"):
        per = {}
        for base, s in (view.get(level) or {}).items():
            if not s:
                continue
            d = shown_value(s, cands)
            if s.get("others"):
                d["others"] = [shown_value(o, cands) for o in s["others"]]
            per[base] = d
        if per:
            out[level] = per
    return out


def cell_id(
    a: dict[str, Any], target: dict[str, Any], source: dict[str, Any]
) -> str:
    """The cell's id as in `#cell=` of its address (web/site/bundle.mjs cellId): target indices, "_", source indices."""
    parts = (
        [str(target[k]) for k in a["target_keys"]]
        + ["_"]
        + [str(source[k]) for k in a["source_keys"]]
    )
    return ".".join(parts).replace("._.", "_")


def page_path(a: dict[str, Any], page: str) -> str:
    """The page a cell is on (web/site/links.mjs pageUrl): the sphere's own page in a paged atlas."""
    return (
        f"/{a['path']}/s/{page}/" if a["paged"] and page else f"/{a['path']}/"
    )


def atlas_header(a: dict[str, Any], origin: str) -> dict[str, Any]:
    return {
        "id": a["id"],
        "label": a["label"],
        "kind": a["kind"],
        "url": f"{origin}/{a['path']}/",
        "file": f"{origin}/data/{file_name(a['path'])}",
        "bases": a["bases"],
        "levels": a["levels"],
        "target_keys": a["target_keys"],
        "source_keys": a["source_keys"],
    }


def cells_by_page(
    a: dict[str, Any], origin: str, items: dict[str, dict[str, Any]]
) -> dict[str, list[dict[str, Any]]]:
    """The atlas's cells with a value, per page of the site ("" for an atlas on one page; "3-2" for S^{3,2})."""
    out: dict[str, list[dict[str, Any]]] = {}
    for pg in a["pages"]:
        cells = out.setdefault(pg["key"], [])
        for c in pg["cells"]:
            if not c["cands"]:
                continue  # in the grid's window, but nothing is catalogued
            cid = cell_id(a, c["target"], c["source"])
            cells.append(
                {
                    "atlas": a["id"],
                    "id": cid,
                    "group": c["group_tex"],
                    "target": c["target"],
                    "source": c["source"],
                    "coords": c["coords"],
                    "url": f"{origin}{page_path(a, pg['key'])}#cell={cid}",
                    "values": [value(x, items) for x in c["cands"]],
                    "shown": shown(c["view"], c["cands"]),
                }
            )
    return out


def origin_of(bundle: dict[str, Any]) -> str:
    return str(bundle["citation"]["url"]).rstrip("/")


def cells_head(
    bundle: dict[str, Any],
    header: dict[str, Any],
    atlases: list[dict[str, Any]],
    cells: list[dict[str, Any]],
    title: str = "cells",
) -> dict[str, Any]:
    """The head of a cells file: the build (`header`, atlas.json's release, commit, built), format, licence, citation,
    the atlases it covers and its counts."""
    origin = origin_of(bundle)
    return {
        **header,
        "format_version": FORMAT_VERSION,
        "schema": f"{origin}/data/{SCHEMA_NAME}",
        "title": f"{bundle['title']}: {title}",
        "license": bundle["license"],
        "citation": bundle["citation"],
        "items": f"{origin}/atlas.json",
        "atlases": [atlas_header(a, origin) for a in atlases],
        "counts": {
            "cells": len(cells),
            "values": sum(len(c["values"]) for c in cells),
        },
    }


def documents(
    bundle: dict[str, Any],
    plain: dict[str, Any],
    header: dict[str, Any],
    pages: dict[str, dict[str, list[dict[str, Any]]]] | None = None,
) -> dict[str, tuple[dict[str, Any], list[dict[str, Any]]]]:
    """File name -> (head, cells): cells.json with every atlas, then one file per atlas with the same head
    restricted to it. `pages` (atlas id -> cells_by_page) when the caller has them already."""
    origin = origin_of(bundle)
    if pages is None:
        items = item_index(plain)
        pages = {
            a["id"]: cells_by_page(a, origin, items) for a in bundle["atlases"]
        }
    per = {
        aid: [c for cs in pp.values() for c in cs] for aid, pp in pages.items()
    }
    every = [c for a in bundle["atlases"] for c in per[a["id"]]]
    out = {
        ALL_NAME: (cells_head(bundle, header, bundle["atlases"], every), every)
    }
    for a in bundle["atlases"]:
        out[file_name(a["path"])] = (
            cells_head(bundle, header, [a], per[a["id"]]),
            per[a["id"]],
        )
    return out


def render(header: dict[str, Any], cells: list[dict[str, Any]]) -> str:
    """The header indented as atlas.json is, then one cell per line (diffable, and greppable by cell)."""
    import json

    head = json.dumps({**header, "cells": []}, ensure_ascii=False, indent=1)
    assert head.endswith('"cells": []\n}'), "cells is the last key"
    body = ",\n".join(
        json.dumps(c, ensure_ascii=False, separators=(",", ":")) for c in cells
    )
    return head[: -len("[]\n}")] + (
        "[\n" + body + "\n ]\n}\n" if cells else "[]\n}\n"
    )
