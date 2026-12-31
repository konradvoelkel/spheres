"""Raw data per page (Konrad, 2026-12-07: "Download raw data [JSON]" on each page): `/data/<page path>.json` beside
the cells files, so that /motivic-unstable/s/3-2/ has /data/motivic-unstable/s/3-2.json and /refs/ has
/data/refs.json. Written by build_browser_data.py; web/build.mjs links a page to its file where there is one
(`dataHref`). An atlas's own page links its cells file (/data/<atlas path>-cells.json), text pages have none.

- a sphere's page: a cells file (schema cells.schema.json) with that sphere's cells;
- an item's page (entry, family, table, rule): the item as in atlas.json, the cells with values that rest on it (from
  it, first carried from it, or carried by a rule from it), each with those values only, and the references it cites;
- a technique's page: the technique, the items that use it and the references;
- the list pages (/maps/, /open/, /refs/, /notes/, /corrections/, /techniques/, /tools/others/, /tables/): their list;
- /progress/: for each atlas its goal, and every cell of the goal as a letter (scripts/atlas/progress.py).

Every file but the cells files has the head of a cells file without atlases and counts, then `page`, `kind` and its
content (schema/page.schema.json, published as /data/page.schema.json); `references` holds every work the content
cites, in full.
"""

from __future__ import annotations

import json
from collections.abc import Iterator
from typing import Any

import export_cells as C
from atlas import progress

PAGE_SCHEMA = "page.schema.json"
ITEM_PATH = {"entries": "e", "families": "f", "tables": "t", "rules": "r"}
ITEM_KIND = {
    "entries": "entry",
    "families": "family",
    "tables": "table",
    "rules": "rule",
}


def cited(obj: Any, out: set[str]) -> set[str]:
    """Every reference id in an object: values of "ref" and members of "references" lists."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k == "ref" and isinstance(v, str):
                out.add(v)
            elif k == "references" and isinstance(v, list):
                out.update(x for x in v if isinstance(x, str))
            else:
                cited(v, out)
    elif isinstance(obj, list):
        for x in obj:
            cited(x, out)
    return out


def rests_on(cells: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    """Item id -> the cells with a value from it (first carried from it, or carried by a rule from it), each with
    only those values, beside their place among the cell's values (`index`): the whole cell is in the atlas's file."""
    out: dict[str, list[dict[str, Any]]] = {}
    for c in cells:
        per: dict[str, list[dict[str, Any]]] = {}
        for i, v in enumerate(c["values"]):
            ids = {v["origin"]["id"]}
            if v.get("root"):
                ids.add(v["root"])
            if v["via"] and v["origin"]["kind"] == "rule_iso":
                ids.add(v["via"])
            for item in ids:
                per.setdefault(item, []).append({"index": i, **v})
        for item, vals in sorted(per.items()):
            out.setdefault(item, []).append(
                {k: c[k] for k in ("atlas", "id", "group", "url")}
                | {"values": vals}
            )
    return out


def _technique_users(
    plain: dict[str, Any],
) -> dict[str, list[dict[str, Any]]]:
    """Technique id -> the items that use it, with the role it has there."""
    users: dict[str, list[dict[str, Any]]] = {}
    kinds = ITEM_KIND | {"map_rules": "map_rule", "sequences": "sequence"}
    for coll, kind in kinds.items():
        for it in plain.get(coll, []):
            for t in it.get("techniques", []):
                users.setdefault(t["id"], []).append(
                    {
                        "id": it["id"],
                        "kind": kind,
                        # a map rule and a sequence join atlases and have none of their own
                        **({"atlas": it["atlas"]} if "atlas" in it else {}),
                        "role": t["role"],
                    }
                )
    return users


def _list_pages(
    bundle: dict[str, Any], plain: dict[str, Any]
) -> dict[str, tuple[str, dict[str, Any]]]:
    """Path -> (kind, content) of the pages that list a whole collection."""
    voc = plain["vocabularies"]
    # the programs only: the formalizations are on /lean/ and in atlas.json
    tools = [e for e in plain.get("efforts", []) if e["kind"] == "tool"]
    open_cells = [
        {
            k: oc[k]
            for k in (
                "atlas",
                "target",
                "source",
                "base",
                "level",
                "group_tex",
                "latex",
                "status",
                "origin_id",
            )
        }
        for oc in bundle.get("open_cells", [])
    ]
    return {
        "/maps/": (
            "maps",
            {
                "maps": voc.get("maps", []),
                "list": plain.get("map_rules", []),
                "sequences": plain.get("sequences", []),
            },
        ),
        "/open/": (
            "problems",
            {"list": plain.get("problems", []), "open_cells": open_cells},
        ),
        "/refs/": ("references", {"list": plain.get("references", [])}),
        "/notes/": ("notes", {"list": plain.get("notes", [])}),
        "/corrections/": ("errata", {"list": plain.get("errata", [])}),
        # the name until 2026-12-23; its file keeps that address too
        "/dissent/": ("errata", {"list": plain.get("errata", [])}),
        "/techniques/": (
            "techniques",
            {
                "categories": voc.get("technique_categories", []),
                "list": voc.get("techniques", []),
            },
        ),
        # the list stood on /tools/ until 2026-12-22; its file keeps that address too
        "/tools/": ("efforts", {"list": tools}),
        "/tools/others/": ("efforts", {"list": tools}),
        "/tables/": ("tables", {"list": plain.get("tables", [])}),
    }


def _classical_spheres(
    bundle: dict[str, Any],
    header: dict[str, Any],
    pages: dict[str, dict[str, list[dict[str, Any]]]],
) -> Iterator[tuple[str, str]]:
    """The classical unstable atlas is one grid, and each of its spheres has a page of its own all the same."""
    for a in bundle["atlases"]:
        if a["id"] != "classical_unstable":
            continue
        spheres: dict[int, list[dict[str, Any]]] = {}
        for cells in pages[a["id"]].values():
            for c in cells:
                spheres.setdefault(c["target"]["n"], []).append(c)
        for n, cells in sorted(spheres.items()):
            title = f"cells of $S^{{{n}}}$, {a['label']}"
            doc = C.cells_head(bundle, header, [a], cells, title)
            yield f"{a['path']}/s/{n}.json", C.render(doc, cells)


def documents(
    bundle: dict[str, Any],
    plain: dict[str, Any],
    header: dict[str, Any],
    pages: dict[str, dict[str, list[dict[str, Any]]]],
    goals: list[dict[str, Any]],
) -> Iterator[tuple[str, str]]:
    """(path under /data/, file text) for every page with raw data of its own. `pages` is atlas id ->
    export_cells.cells_by_page, `goals` progress.report."""
    origin = C.origin_of(bundle)
    refs = {r["id"]: r for r in plain.get("references", [])}
    by_id = {a["id"]: a for a in bundle["atlases"]}

    def head(path: str, kind: str, title: str) -> dict[str, Any]:
        return {
            **header,
            "format_version": C.FORMAT_VERSION,
            "schema": f"{origin}/data/{PAGE_SCHEMA}",
            "title": f"{bundle['title']}: {title}",
            "license": bundle["license"],
            "citation": bundle["citation"],
            "items": f"{origin}/data/atlas.json",
            "page": f"{origin}{path}",
            "kind": kind,
        }

    def file(
        path: str,
        doc: dict[str, Any],
        cells: list[dict[str, Any]] | None = None,
    ) -> tuple[str, str]:
        """Content first, then `references` in full, then the cells (one per line) where the page has some."""
        ids = cited(doc, set())
        for c in cells or []:
            cited(c, ids)
        doc["references"] = [refs[i] for i in sorted(ids) if i in refs]
        rel = path.strip("/") + ".json"
        if cells is None:
            return rel, json.dumps(doc, ensure_ascii=False, indent=1) + "\n"
        return rel, C.render(doc, cells)

    # the spheres of a paged atlas
    for aid, per in pages.items():
        a = by_id[aid]
        if not a["paged"]:
            continue
        sphere = {
            pg["key"]: pg.get("sphere_tex") or pg["key"] for pg in a["pages"]
        }
        for key, cells in per.items():
            path = C.page_path(a, key)
            doc = C.cells_head(
                bundle,
                header,
                [a],
                cells,
                f"cells of ${sphere[key]}$, {a['label']}",
            )
            yield path.strip("/") + ".json", C.render(doc, cells)

    yield from _classical_spheres(bundle, header, pages)

    # items with a page of their own
    every = [c for per in pages.values() for cs in per.values() for c in cs]
    on = rests_on(every)
    paths = {a["id"]: a["path"] for a in plain["atlases"]}
    for coll, letter in ITEM_PATH.items():
        for it in plain.get(coll, []):
            path = f"/{paths[it['atlas']]}/{letter}/{it['id']}/"
            doc = head(path, ITEM_KIND[coll], it["id"])
            doc["item"] = it
            yield file(path, doc, on.get(it["id"], []))

    # techniques
    users = _technique_users(plain)
    for t in plain["vocabularies"].get("techniques", []):
        path = f"/techniques/{t['id']}/"
        doc = head(path, "technique", t["id"])
        doc["item"] = t
        doc["used_by"] = users.get(t["id"], [])
        yield file(path, doc)

    # the list pages, and how far each atlas is
    lists = _list_pages(bundle, plain)
    lists["/progress/"] = (
        "progress",
        {"letters": progress.MEANING, "list": goals},
    )
    if bundle["homotopy_spheres"]:
        lists["/groups-of-homotopy-spheres/"] = (
            "homotopy_spheres",
            {"list": bundle["homotopy_spheres"]},
        )
    for path, (kind, content) in lists.items():
        doc = head(path, kind, kind)
        doc.update(content)
        yield file(path, doc)
