"""scripts/atlas/progress.py: how much of its goal each atlas fills (/progress/)."""

from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Any

import pytest
from atlas import domain, lean_report, progress
from conftest import ROOT, real_plain


@pytest.fixture(scope="module")
def records() -> dict[str, dict[str, Any]]:
    plain = real_plain()
    shown = [dict(a["display"]) for a in plain["atlases"]]
    lean = lean_report.report(domain.build(plain), plain, Path(ROOT / "lean"))
    out = progress.report(plain, lean)
    assert [dict(a["display"]) for a in plain["atlases"]] == shown
    return {r["atlas"]: r for r in out}


def letter(rec: dict[str, Any], *at: int) -> str:
    """The letter of a cell: its column, then its other coordinates."""
    column, *others = at
    row = next(r for r in rec["rows"] if r[:-2] == others)
    return str(row[-1][column - row[-2]])


def test_every_goal_is_counted_once(records: dict[str, dict[str, Any]]) -> None:
    assert list(records) == list(progress.GOALS)
    for aid, r in records.items():
        letters = Counter("".join(row[-1] for row in r["rows"]))
        assert letters == Counter(r["counts"]), aid
        assert sum(letters.values()) == r["groups"], aid
    # stems 0 to 128; one stable group per stem, and the spheres S^2 to S^{k+1} before it
    assert records["classical_stable"]["groups"] == 129
    assert records["classical_unstable"]["groups"] == sum(
        k + 1 for k in range(65)
    )


def test_known_cells(records: dict[str, dict[str, Any]]) -> None:
    """Cells whose class was looked up by hand (2026-12-17). A value that gets better may need a new letter here."""
    unstable = records["classical_unstable"]
    assert letter(unstable, 1, 2) == "L"  # pi_3(S^2)
    assert letter(unstable, 31, 4) == "W"  # Z/510 + (Z/2)^7
    assert letter(unstable, 24, 26) == "W"  # stable
    assert letter(unstable, 32, 5) != "W"  # only at 2 and 3
    stable = records["classical_stable"]
    assert letter(stable, 84) == "W"
    assert letter(stable, 85) == "W"  # concluded here, 2026-12-26
    assert letter(stable, 86) == "W"  # concluded here, 2026-12-26
    assert letter(stable, 95) != "W"  # only the order at 2
    assert letter(records["classical_su"], 12, 5) == "W"  # Z/360
    assert letter(records["motivic_stable"], 3, 3) == "W"  # Milnor-Witt


def test_rows_and_gap() -> None:
    cells = [
        ({"k": 0, "n": 2}, None, "W"),
        ({"k": 1, "n": 2}, None, "L"),
        ({"k": 1, "n": 3}, None, "W"),
        ({"k": 2, "n": 2}, None, "W"),
        ({"k": 2, "n": 3}, None, "p"),
    ]
    rows = progress.letter_rows(("k", "n"), cells)
    assert rows == [[2, 0, "WLW"], [3, 1, "Wp"]]
    assert progress.no_gap_to(rows) == 1
    assert progress.no_gap_to([[0, "p"]]) is None
