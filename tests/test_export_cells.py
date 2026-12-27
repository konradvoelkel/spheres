"""The cells as data (/data/, SPEC §13.26, Konrad 2026-12-07): /data/cells.json with every atlas and
/data/<atlas path>-cells.json per atlas, written by build_browser_data.py (scripts/export_cells.py), valid against
schema/cells.schema.json, and holding the values the site shows."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest
from conftest import ROOT, minimal, real_bundle, real_plain
from jsonschema import Draft202012Validator

CELLS_SCHEMA = ROOT / "schema" / "cells.schema.json"


def validator() -> Draft202012Validator:
    schema = json.loads(CELLS_SCHEMA.read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(schema)
    return Draft202012Validator(schema)


def test_files_per_atlas_and_one_for_all(tmp_path: Path) -> None:
    import build_browser_data as B

    src = tmp_path / "atlas.yaml"
    src.write_text(json.dumps(minimal(), ensure_ascii=False), encoding="utf-8")
    assert B.main([str(src), str(tmp_path / "atlas-bundle.json")]) == 0
    data = tmp_path / "data"
    names = sorted(p.name for p in data.glob("*cells.json"))
    paths = [a["path"] for a in minimal()["atlases"]]
    assert names == sorted(["cells.json", *(f"{p}-cells.json" for p in paths)])
    v = validator()
    docs = {
        n: json.loads((data / n).read_text(encoding="utf-8")) for n in names
    }
    for n, d in docs.items():
        assert list(v.iter_errors(d)) == [], n
        assert list(d)[:4] == ["release", "commit", "built", "format_version"]
        assert d["counts"] == {
            "cells": len(d["cells"]),
            "values": sum(len(c["values"]) for c in d["cells"]),
        }
    every = docs["cells.json"]
    assert every["cells"], "the fixture has values"
    # each atlas's file is the big file restricted to it, with the same head
    for a in every["atlases"]:
        one = docs[a["file"].rsplit("/", 1)[1]]
        assert [x["id"] for x in one["atlases"]] == [a["id"]]
        assert one["cells"] == [
            c for c in every["cells"] if c["atlas"] == a["id"]
        ]
        assert {k: one[k] for k in ("release", "commit", "built")} == {
            k: every[k] for k in ("release", "commit", "built")
        }
    ids = [(c["atlas"], c["id"]) for c in every["cells"]]
    assert len(ids) == len(set(ids))
    plain = json.loads((tmp_path / "atlas.json").read_text(encoding="utf-8"))
    refs = {r["id"] for r in plain["references"]}
    for c in every["cells"]:
        assert c["url"].endswith(f"#cell={c['id']}")
        for val in c["values"]:
            assert {s["ref"] for s in val["sources"]} <= refs
        for per in c["shown"].values():
            for s in per.values():
                assert (
                    s["localization"] == c["values"][s["value"]]["localization"]
                )
                assert not (s["whole_group"] and s["localization"])
    # a rebuild leaves no file of an atlas that is gone
    (data / "gone-cells.json").write_text("{}", encoding="utf-8")
    assert B.main([str(src), str(tmp_path / "atlas-bundle.json")]) == 0
    assert not (data / "gone-cells.json").exists()


def test_sources_of_a_value() -> None:
    from export_cells import sources

    items: dict[str, dict[str, Any]] = {
        "tab": {"citations": [{"ref": "T", "locator": "Table 1"}]},
        "map_rule": {"citations": [{"ref": "M", "locator": "Thm 2"}]},
        "root": {
            "citations": [
                {"ref": "R", "locator": "Thm 3"},
                {"ref": "M", "locator": "Thm 2"},
            ]
        },
    }
    # a table cell's own sources replace the table's
    own = {
        "origin_id": "tab",
        "citations": [{"ref": "O", "locator": "p. 4", "role": "original"}],
    }
    assert sources(own, items) == [{"ref": "O", "locator": "p. 4"}]
    # a transported value: the map rule's, then the root's, each pair once
    moved = {"origin_id": "map_rule", "root": "root", "via": "a_map → b_map"}
    assert sources(moved, items) == [
        {"ref": "M", "locator": "Thm 2"},
        {"ref": "R", "locator": "Thm 3"},
    ]
    # an isomorphism rule names the item it carries the value from
    iso = {"origin_id": "tab", "via": "root"}
    assert [s["ref"] for s in sources(iso, items)] == ["T", "R", "M"]


def test_cell_id_as_in_the_address() -> None:
    from export_cells import cell_id, page_path

    mot = {
        "target_keys": ["p", "q"],
        "source_keys": ["a", "b"],
        "path": "motivic-unstable",
        "paged": True,
    }
    assert cell_id(mot, {"p": 3, "q": 2}, {"a": 6, "b": 4}) == "3.2_6.4"
    assert page_path(mot, "3-2") == "/motivic-unstable/s/3-2/"
    st = {
        "target_keys": [],
        "source_keys": ["k"],
        "path": "classical-stable",
        "paged": False,
    }
    assert cell_id(st, {}, {"k": -1}) == "_.-1"
    assert page_path(st, "") == "/classical-stable/"


@pytest.fixture(scope="module")
def real() -> dict[str, Any]:
    """The cells of the real atlas (one build; test_atlas checks that the atlas is valid)."""
    import build_browser_data as B
    import export_cells

    plain = real_plain()
    bundle = real_bundle()
    docs = export_cells.documents(
        bundle, plain, B.dataset_header(bundle["version"])
    )
    head, cells = docs["cells.json"]
    return {**head, "cells": cells}


def cell(doc: dict[str, Any], atlas: str, cid: str) -> dict[str, Any]:
    return next(
        c for c in doc["cells"] if c["atlas"] == atlas and c["id"] == cid
    )


def test_real_cells_hold_what_the_site_shows(real: dict[str, Any]) -> None:
    assert list(validator().iter_errors(real)) == []
    assert len(real["atlases"]) == 21
    # pi_3^s = Z/24
    s3 = cell(real, "classical_stable", "_.3")
    assert s3["shown"]["sections"]["integral"]["plain"] == "Z/24"
    # pi_6(S^3) = Z/12
    assert (
        cell(real, "classical_unstable", "3_6")["shown"]["sections"][
            "integral"
        ]["plain"]
        == "Z/12"
    )
    # pi_9(SO), the row n = ∞: an id and indices that are JSON, not the number the model uses
    so = cell(real, "classical_so", "inf_9")
    assert (so["group"], so["target"]) == (
        "\\pi_{9}(\\operatorname{SO})",
        {"n": "inf"},
    )
    assert so["shown"]["sections"]["integral"]["plain"] == "Z/2"
    # pi_{6,4}(S^{3,2}): Z/12 over C; the 3-primary Z/3 on a perfect field only with char != 2 and k nonreal
    m = cell(real, "motivic_unstable", "3.2_6.4")
    assert m["group"] == "\\pi_{6,4}(S^{3,2})"
    assert (
        m["url"]
        == "https://spheres.konradvoelkel.com/motivic-unstable/s/3-2/#cell=3.2_6.4"
    )
    c = m["shown"]["sections"]["C"]
    assert (c["plain"], c["localization"]) == ("Z/12", None)
    z3 = next(
        o
        for o in m["shown"]["sheaf"]["perfect_field"]["others"]
        if o["plain"] == "Z/3"
    )
    assert z3["requires"] == ["char_ne_2", "nonreal"]
    assert z3["localization"]["kind"] == "completion"
    assert (
        m["values"][z3["value"]]["sources"][0]["ref"] == "AsokFaselHopkins2025"
    )
    # whole_group: the group itself, not a part of it
    assert (c["whole_group"], z3["whole_group"]) == (True, False)
    for cid, plain in (("4_49", "0"), ("9_54", "Z/9 + Z/3")):
        part = cell(real, "classical_unstable", cid)
        v = part["shown"]["sections"]["integral"]
        assert (v["plain"], v["status"]) == (plain, "proved")
        assert v["whole_group"] is False
    unknown_part = cell(real, "motivic_unstable", "8.4_6.0")
    v = unknown_part["shown"]["sections"]["char0_field"]
    assert "?" in v["plain"] and v["whole_group"] is False
    # a transported value names the item it came from and the maps it went along
    moved = [
        v
        for c in real["cells"]
        for v in c["values"]
        if v["origin"]["kind"] == "transport"
    ]
    assert moved and all(v["root"] and v["chain"] for v in moved)


def test_a_group_as_numbers() -> None:
    from export_cells import finitely_generated as fg

    def is_(rank: int, factors: list[int], order: int | None) -> dict[str, Any]:
        return {"rank": rank, "invariant_factors": factors, "order": order}

    assert fg("0") == is_(0, [], 1)
    assert fg("Z") == is_(1, [], None)
    assert fg("Z/12 + Z/2") == is_(0, [12, 2], 24)
    assert fg("Z/8 + Z/3") == is_(0, [24], 24)
    assert fg("Z^2 + (Z/2)^3 + Z/9") == is_(2, [18, 2, 2], None)
    assert fg("Z+Z/2") == is_(1, [2], None)
    for other in (
        "?",
        "Z/2 + ?",
        "K^M_2/2",
        "pi^s_3",
        "Z/8 + pi^s_3",
        "GW(C)",
        "(Z/2",
        "Z/2)",
        "Z_2",
        "",
    ):
        assert fg(other) is None, other


def test_groups_as_numbers_and_the_table(real: dict[str, Any]) -> None:
    import csv
    import io
    import itertools
    import math

    import export_cells

    at = {(c["atlas"], c["id"]): c for c in real["cells"]}

    def group(atlas: str, cell: str) -> Any:
        view = at[atlas, cell]["shown"]["sections"]["integral"]
        return view.get("finitely_generated")

    # Toda 1962; Isaksen-Wang-Xu 2023 for stem 23
    assert group("classical_unstable", "2_6")["invariant_factors"] == [12]
    assert group("classical_unstable", "4_7") == {
        "rank": 1,
        "invariant_factors": [12],
        "order": None,
    }
    assert group("classical_stable", "_.15")["order"] == 960
    assert group("classical_stable", "_.23")["invariant_factors"] == [
        65520,
        24,
        2,
    ]
    # known only rationally: no numbers for the group
    assert group("classical_unstable", "4_49") is None
    shown = [
        (c, s)
        for c in real["cells"]
        for per in c["shown"].values()
        for s in per.values()
    ]
    for _, s in shown:
        g = s.get("finitely_generated")
        if g:
            f = g["invariant_factors"]
            assert s["whole_group"]
            assert all(a % b == 0 for a, b in itertools.pairwise(f))
            assert g["order"] == (None if g["rank"] else math.prod(f))
            assert math.prod(f) < 2**53  # exact in JavaScript too
    rows = list(csv.DictReader(io.StringIO(export_cells.table(real["cells"]))))
    assert len(rows) == len(shown)
    row = next(
        r
        for r in rows
        if (r["atlas"], r["cell"]) == ("classical_stable", "_.15")
        and r["base"] == "integral"
    )
    assert (row["invariant_factors"], row["order"]) == ("480 2", "960")
    assert not any(r["order"] for r in rows if r["whole_group"] == "no")


def test_what_rests_on_a_work_counts_a_cell_once_and_sees_other_sources() -> (
    None
):
    import export_cells

    def val(plain: str, works: list[str], bases: list[str]) -> dict[str, Any]:
        return {
            "plain": plain,
            "level": "sections",
            "localization": None,
            "bases": bases,
            "status": "proved",
            "sources": [{"ref": w} for w in works],
        }

    def cell(
        values: list[dict[str, Any]], shown: dict[str, int]
    ) -> dict[str, Any]:
        per = {b: {"value": i} for b, i in shown.items()}
        return {"atlas": "a", "values": values, "shown": {"sections": per}}

    cells = [
        # the same value from another entry with another work
        cell([val("Z/2", ["X"], ["b"]), val("Z/2", ["Y"], ["b"])], {"b": 0}),
        # another value beside it is no second source, and two bases are one cell
        cell(
            [val("Z/4", ["X"], ["b", "c"]), val("Z/2", ["Z"], ["b"])],
            {"b": 0, "c": 0},
        ),
        # two works on one entry
        cell([val("Z/8", ["X", "Y"], ["b"])], {"b": 0}),
    ]
    assert export_cells.resting(cells) == {
        "X": {"a": [3, 1]},
        "Y": {"a": [1, 0]},
    }


def test_the_mark_proved_in_lean_is_the_grids() -> None:
    """The rule of web/site/grid-data.mjs leanOf."""
    from export_cells import Marks, lean_statements

    atlas = {
        "id": "a",
        "target_keys": ["n"],
        "source_keys": ["i"],
        "path": "a",
        "paged": False,
    }

    def statement(
        item: str, i: int | None, audit: str, atlas: str = "a"
    ) -> dict[str, Any]:
        at = {"target": {"n": 2}, "source": {"i": i}} if i else None
        decl = f"L.{item}" + (f".{i}" if i else "")
        return {
            "item": item,
            "atlas": atlas,
            "cell": at,
            "audit": audit,
            "decl": decl,
        }

    report = {
        "statements": [
            statement("table", 3, "proved"),
            statement("table", 4, "open"),
            statement("rule", None, "proved"),
            statement("half", None, "proved"),
            statement("half", 5, "open"),
        ]
    }
    marks = Marks(lean=lean_statements({"atlases": [atlas]}, report))

    def of(item: str, i: int, n: Any = 2, **cand: Any) -> str | None:
        c = {"origin_id": item, "origin": "entry", **cand}
        return marks.proved(c, f"{n}_{i}", {"n": n})

    assert of("table", 3) == "L.table.3"
    assert of("table", 4) is None
    assert of("table", 6) is None  # no statement, and not all are proved
    assert of("rule", 9) == "L.rule"
    assert of("rule", 9, via="x") is None
    assert of("rule", 9, origin="transport") is None
    assert of("rule", 9, n="inf") is None
    assert of("half", 9) is None
    assert of("no_statement", 9) is None
