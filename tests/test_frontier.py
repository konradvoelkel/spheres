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
    assert [r["cell"] for r in rows][0] == "a integral n=1 i=1"
    assert rows[0]["why"].startswith("4 known neighbours")
    by = {r["cell"]: r for r in rows}
    assert by["a integral n=0 i=8"]["kind"] == "derivable"
    assert by["a integral n=9 i=9"]["kind"] == "empty"
    assert by["a integral n=9 i=9"]["score"] < by["a integral n=0 i=8"]["score"]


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
