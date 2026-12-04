"""The bundle's windows end with a column that still has an open cell (SPEC §11a)."""

from __future__ import annotations

from typing import Any

from build_browser_data import first_open_column, open_columns


def _bundle(cols: dict[int, list[bool]]) -> dict[str, Any]:
    cells = [
        {"coords": {"k": k}, "cands": [] if is_open else [{"plain": "0"}]}
        for k, opens in cols.items()
        for is_open in opens
    ]
    return {"atlases": [{"id": "x", "pages": [{"cells": cells}]}]}


def test_open_columns_marks_a_column_open_if_any_cell_is() -> None:
    b = _bundle({0: [False, False], 1: [False, True], 2: [True]})
    assert open_columns(b, "x", "k") == {0: False, 1: True, 2: True}
    assert open_columns(b, "y", "k") == {}


def test_last_column_with_an_open_cell_stays() -> None:
    assert first_open_column({0: False, 1: True}, 1, 10) == 1


def test_full_last_column_grows_to_the_first_open_one() -> None:
    cols = {0: False, 1: False, 2: False, 3: False, 4: True, 5: True}
    assert first_open_column(cols, 1, 10) == 4


def test_columns_beyond_the_probe_count_as_open() -> None:
    assert first_open_column({0: False, 1: False}, 0, 10) == 2


def test_growth_is_capped() -> None:
    cols = dict.fromkeys(range(30), False)
    assert first_open_column(cols, 0, 5) == 5
