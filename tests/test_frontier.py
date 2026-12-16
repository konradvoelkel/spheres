"""scripts/frontier.py: ranking the unknown cells of a small bundle."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import frontier as F


def cell(
    x: int,
    y: int,
    value: dict[str, Any] | None = None,
    links: list[Any] | None = None,
) -> dict[str, Any]:
    return {
        "target": {"n": y},
        "source": {"i": x},
        "xy": {"stem": [x, y]},
        "group_tex": f"\\pi_{{{x}}}(S^{{{y}}})",
        "view": {"sections": {"integral": value} if value else {}, "sheaf": {}},
        "links": links or [],
        "constraints": [],
    }


KNOWN = {"status": "proved", "plain": "Z/2", "latex": "\\mathbb{Z}/2"}


def bundle() -> dict[str, Any]:
    cells = [
        cell(x, y, KNOWN)
        for x in range(3)
        for y in range(3)
        if (x, y) != (1, 1)
    ]
    cells.append(cell(1, 1))  # surrounded by known cells
    cells.append(cell(9, 9))  # far away, alone
    iso = [
        {
            "at_base": "integral",
            "map": "m",
            "value": "Z",
            "value_status": "proved",
            "props": [{"property": "iso", "status": "proved"}],
        }
    ]
    cells.append(cell(8, 0, links=iso))
    return {
        "atlases": [
            {
                "id": "a",
                "modes": {"stem": ["k", "n"]},
                "bases": ["integral"],
                "pages": [{"key": "", "cells": cells}],
            }
        ]
    }


def test_the_edge_of_the_known_ranks_first_and_isomorphisms_are_derivable() -> (
    None
):
    rows = F.frontier(bundle())
    assert rows[0]["cell"] == "a integral n=1 i=1"
    assert rows[0]["why"].startswith("4 known neighbours")
    by = {r["cell"]: r for r in rows}
    assert by["a integral n=0 i=8"]["kind"] == "derivable"
    assert by["a integral n=9 i=9"]["kind"] == "empty"
    assert by["a integral n=9 i=9"]["score"] < by["a integral n=0 i=8"]["score"]


def test_of_equally_promising_bases_the_first_is_named() -> None:
    """The score was once compared with the rounded best one, and the noise of the rounding chose the base."""
    b = bundle()
    b["atlases"][0]["bases"] = ["integral", "C"]
    b["atlases"][0]["pages"][0]["cells"] = [cell(x, 0) for x in range(40)]
    rows = F.frontier(b)
    assert len(rows) == 40
    assert {r["base"] for r in rows} == {"integral"}
    assert all(r["score"] == round(r["score"], 2) for r in rows)


def test_searched_cells_drop_out(tmp_path: Path, capsys: Any) -> None:
    import json

    b = tmp_path / "bundle.json"
    b.write_text(json.dumps(bundle()), encoding="utf-8")
    s = tmp_path / "searches.yaml"
    s.write_text(
        "- {cell: a integral n=1 i=1, on: '2026-12-05', outcome: not_found}\n",
        encoding="utf-8",
    )
    assert F.main(["--bundle", str(b), "--searches", str(s)]) == 0
    out = capsys.readouterr().out
    assert "n=1 i=1" not in out and "1 searched" in out
    assert F.main(["--bundle", str(b), "--searches", str(s), "--all"]) == 0
    assert "[not_found 2026-12-05]" in capsys.readouterr().out


def test_an_isomorphism_over_another_base_does_not_make_a_cell_derivable() -> (
    None
):
    """ABH's isomorphism holds over fields of characteristic 0: it says nothing over a perfect
    field, nor does a qualified isomorphism (after completion at 2 and eta) say anything."""
    iso = {
        "dir": "out",
        "at_base": "perfect_field",
        "map": "m",
        "value": "Z",
        "value_status": "proved",
        "props": [{"property": "iso", "status": "proved", "base": "char0"}],
    }
    c = cell(8, 0, links=[iso])
    anc = F.ancestors(
        {
            "vocabularies": {
                "bases": [
                    {"id": "perfect_field"},
                    {"id": "char0", "specializes": ["perfect_field"]},
                    {"id": "C", "specializes": ["char0"]},
                ]
            }
        }
    )
    assert anc["C"] == {"C", "char0", "perfect_field"}
    assert F._said(c, "perfect_field", anc) == (["m"], False)
    c["links"][0]["at_base"] = "C"
    assert F._said(c, "C", anc) == (["m"], True)
    c["links"][0]["props"][0]["qualifier"] = "after completion at 2 and eta"
    assert F._said(c, "C", anc) == (["m"], False)
    # a link into the cell counts over the base the map sends its source base to
    into = {
        **iso,
        "dir": "in",
        "at_base": "C",
        "props": [{"property": "iso", "status": "proved", "base": "C"}],
    }
    maps = {"m": {"to_base": "integral"}}
    assert F._said(cell(8, 0, links=[into]), "integral", anc, maps)[1]
    assert not F._said(cell(8, 0, links=[into]), "C", anc, maps)[1]
