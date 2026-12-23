"""Raw data per page (Konrad, 2026-12-07: "Download raw data [JSON]" on each page): /data/<page path>.json, written
by build_browser_data.py (scripts/export_pages.py); sphere pages as cells files, the rest valid against
schema/page.schema.json."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from conftest import ROOT, minimal
from jsonschema import Draft202012Validator


def schema(name: str) -> Draft202012Validator:
    s = json.loads((ROOT / "schema" / name).read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(s)
    return Draft202012Validator(s)


def test_a_file_per_page_with_data(tmp_path: Path) -> None:
    import build_browser_data as B

    src = tmp_path / "atlas.yaml"
    src.write_text(json.dumps(minimal(), ensure_ascii=False), encoding="utf-8")
    assert B.main([str(src), str(tmp_path / "atlas-bundle.json")]) == 0
    data = tmp_path / "data"
    rel = sorted(
        str(p.relative_to(data))
        for p in data.rglob("*.json")
        if not p.name.endswith("cells.json")
    )
    # an item's page, a technique's page, the list pages, a sphere's page of the paged atlas
    for want in (
        "mot/e/deg.json",
        "mot/f/line.json",
        "cl/t/tab.json",
        "refs.json",
        "maps.json",
        "open.json",
        "notes.json",
        "corrections.json",
        "dissent.json",
        "techniques.json",
        "tools.json",
        "tools/others.json",
        "tables.json",
        "progress.json",
        "mot/s/3-2.json",
    ):
        assert want in rel, want
    assert any(r.startswith("techniques/") for r in rel)
    cells_v, page_v = schema("cells.schema.json"), schema("page.schema.json")
    plain = json.loads((tmp_path / "atlas.json").read_text(encoding="utf-8"))
    head = {k: plain[k] for k in ("release", "commit", "built")}
    spheres: list[dict[str, Any]] = []
    for r in rel:
        d = json.loads((data / r).read_text(encoding="utf-8"))
        assert {k: d[k] for k in head} == head, r
        if "/s/" in r:
            assert list(cells_v.iter_errors(d)) == [], r
            spheres += d["cells"]
        else:
            assert list(page_v.iter_errors(d)) == [], r
            assert d["page"].endswith("/" + r.removesuffix(".json") + "/"), r
    # the spheres' files split the atlas's file
    mot = json.loads((data / "mot-cells.json").read_text(encoding="utf-8"))
    assert sorted(spheres, key=lambda c: c["id"]) == sorted(
        mot["cells"], key=lambda c: c["id"]
    )
    # an item's page: the item as in atlas.json, its references in full, its cells with its values only
    deg = json.loads((data / "mot/e/deg.json").read_text(encoding="utf-8"))
    assert deg["kind"] == "entry"
    assert deg["item"] == next(e for e in plain["entries"] if e["id"] == "deg")
    assert [r["id"] for r in deg["references"]] == ["Ref1"]
    assert deg["cells"], "the entry gives a value"
    for c in deg["cells"]:
        assert c["url"].endswith(f"#cell={c['id']}")
        assert all(
            "deg" in (v["origin"]["id"], v.get("root"), v["via"])
            for v in c["values"]
        )
    # the references page lists every reference
    refs = json.loads((data / "refs.json").read_text(encoding="utf-8"))
    assert [r["id"] for r in refs["list"]] == [
        r["id"] for r in plain["references"]
    ]


def test_the_tools_files_list_only_tools() -> None:
    """The formalizations are on /lean/; until 2026-12-23 they were in the two files of /tools/ too."""
    from export_pages import _list_pages

    tool = {"id": "t", "kind": "tool"}
    plain = {
        "vocabularies": {},
        "efforts": [{"id": "f", "kind": "formalization"}, tool],
    }
    lists = _list_pages({}, plain)
    for path in ("/tools/", "/tools/others/"):
        assert lists[path] == ("efforts", {"list": [tool]})


def test_cited_and_rests_on() -> None:
    from export_pages import cited, rests_on

    assert cited(
        {
            "citations": [{"ref": "A"}],
            "x": {"references": ["B", "C"]},
            "y": [{"ref": "A"}],
        },
        set(),
    ) == {"A", "B", "C"}
    v = {"via": None, "root": None}
    cell = {
        "atlas": "a",
        "id": "1_2",
        "group": "g",
        "url": "u",
        "values": [
            {**v, "origin": {"kind": "family", "id": "fam"}},
            {
                **v,
                "origin": {"kind": "transport", "id": "map_rule"},
                "root": "fam",
            },
            {
                "origin": {"kind": "rule_iso", "id": "iso"},
                "via": "entry",
                "root": None,
            },
        ],
    }
    on = rests_on([cell])
    assert [x["index"] for x in on["fam"][0]["values"]] == [0, 1]
    assert [x["index"] for x in on["map_rule"][0]["values"]] == [1]
    assert [x["index"] for x in on["entry"][0]["values"]] == [2]
    assert set(on) == {"fam", "map_rule", "iso", "entry"}
