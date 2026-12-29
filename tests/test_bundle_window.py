"""The bundle's windows end with a column that still has an open cell (SPEC §3.11)."""

from __future__ import annotations

from types import SimpleNamespace
from typing import Any, ClassVar

from atlas.kinds import cell_key
from build_browser_data import Expanded, first_open_column, open_columns


class Grid:
    """The cells pi_{n+k}(S^n) of an atlas "x", for the stems and spheres given."""

    atlases: ClassVar[dict[str, Any]] = {"x": {}}

    def __init__(self, cells: list[tuple[int, int]]) -> None:
        self.cells = cells

    def kind(self, aid: str) -> str:
        return "classical_unstable"

    def window(self, aid: str) -> list[tuple[dict[str, int], dict[str, int]]]:
        return [({"n": n}, {"i": n + k}) for k, n in self.cells]


def _expanded(cells: dict[tuple[int, int], str | None]) -> Expanded:
    """(stem, sphere) -> None for an open cell, else the kind of its value's localization ("" for none)."""
    table = {
        ("x", cell_key({"n": n}, {"i": n + k}), "sections"): {
            "cands": [
                SimpleNamespace(localization={"kind": loc} if loc else None)
            ]
        }
        for (k, n), loc in cells.items()
        if loc is not None
    }
    grid: Any = Grid(list(cells))
    return Expanded(grid, [], table)


def test_open_columns_marks_a_column_open_if_any_cell_is() -> None:
    e = _expanded(
        {(0, 2): "", (0, 3): "", (1, 2): "", (1, 3): None, (2, 2): None}
    )
    assert open_columns(e, "x", "k") == {0: False, 1: True, 2: True}
    assert open_columns(e, "y", "k") == {}


def test_a_rational_value_leaves_a_cell_open() -> None:
    e = _expanded({(0, 2): "rationalization", (1, 2): "completion"})
    assert open_columns(e, "x", "k") == {0: True, 1: False}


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

    def expand(plain: dict[str, Any]) -> dict[str, int]:
        ends = {
            a["id"]: next(iter(a["display"].values())) for a in plain["atlases"]
        }
        builds.append(ends)
        return ends

    def columns(ends: dict[str, int], aid: str, coord: str) -> dict[int, bool]:
        full = {"X": max(real["X"], ends["Y"]), "Y": real["Y"]}
        return {k: k > full[aid] for k in range(ends[aid] + 1)}

    monkeypatch.setattr(B, "expand", expand)
    monkeypatch.setattr(B, "open_columns", columns)
    monkeypatch.setattr(
        B, "FIT_AXIS", {"cs": ("k_max", "k"), "ms": ("m_max", "k")}
    )
    plain = {
        "atlases": [
            {"id": "X", "kind": "cs", "display": {"k_max": 5}},
            {"id": "Y", "kind": "ms", "display": {"m_max": 3}},
        ]
    }
    _, out, grown = B.fit_windows(plain)
    assert grown == {"X": (5, 8), "Y": (3, 5)}
    assert [a["display"] for a in out["atlases"]] == [
        {"k_max": 8},
        {"m_max": 5},
    ]
    assert builds[1] == {"X": 5 + B.FIT_MAX, "Y": 3 + B.FIT_MAX}  # the probe
    assert builds[-1] == {"X": 8, "Y": 5}
    assert plain["atlases"][0]["display"] == {"k_max": 5}  # the data stays
