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


def test_a_window_does_not_keep_columns_another_probe_filled(
    monkeypatch: Any,
) -> None:
    """The probe widens every window at once. Values carried out of the widened motivic window
    (up to its column m) fill the classical columns up to m there, not in the bundle shipped."""
    import build_browser_data as B

    real = {"X": 7, "Y": 4}  # the last column each atlas fills by itself
    builds: list[dict[str, int]] = []

    def fake(plain: dict[str, Any], audit: Any) -> dict[str, Any]:
        ends = {
            a["id"]: next(iter(a["display"].values())) for a in plain["atlases"]
        }
        builds.append(ends)
        full = {"X": max(real["X"], ends["Y"]), "Y": real["Y"]}
        return {
            "atlases": [
                {
                    "id": aid,
                    "pages": [
                        {
                            "cells": [
                                {
                                    "coords": {"k": k},
                                    "cands": [{"plain": "Z"}]
                                    if k <= full[aid]
                                    else [],
                                }
                                for k in range(end + 1)
                            ]
                        }
                    ],
                }
                for aid, end in ends.items()
            ]
        }

    monkeypatch.setattr(B, "build", fake)
    monkeypatch.setattr(
        B, "FIT_AXIS", {"cs": ("k_max", "k"), "ms": ("m_max", "k")}
    )
    plain = {
        "atlases": [
            {"id": "X", "kind": "cs", "display": {"k_max": 5}},
            {"id": "Y", "kind": "ms", "display": {"m_max": 3}},
        ]
    }
    _, out, grown = B.fit_windows(plain, None)
    assert grown == {"X": (5, 8), "Y": (3, 5)}
    assert [a["display"] for a in out["atlases"]] == [
        {"k_max": 8},
        {"m_max": 5},
    ]
    assert builds[1] == {"X": 5 + B.FIT_MAX, "Y": 3 + B.FIT_MAX}  # the probe
    assert builds[-1] == {"X": 8, "Y": 5}
    assert plain["atlases"][0]["display"] == {"k_max": 5}  # the data stays
