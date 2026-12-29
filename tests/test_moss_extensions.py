"""Condition (2) of Moss's theorem (`moss_extensions.py`): the chart rule on made-up charts, the clash of choices, eta-local classes.

The rules on the engine are tested against the hidden extensions of the real chart by `moss_extensions.py --blind`, which needs local data.
"""

from __future__ import annotations

import sys
from pathlib import Path
from types import SimpleNamespace
from typing import Any, cast

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts" / d) for d in ("", "stems")]

from moss import FAILS, HOLDS, OPEN  # noqa: E402
from moss_extensions import (  # noqa: E402
    Charts,
    Evidence,
    Extensions,
    compatible,
    in_use,
)

COLUMNS = (
    "name,stem,Adams filtration,h0info,h0target,h1info,h1target,h2info,h2target"
)


def charts(folder: Path, classical: list[str], motivic: list[str]) -> Charts:
    (folder / "Adams-classical-Einfty.csv").write_text(
        "\n".join([COLUMNS, *classical]) + "\n"
    )
    (folder / "Adams-motivic-Einfty.csv").write_text(
        "\n".join(["name,stem,Adams filtration,weight,tautorsion", *motivic])
        + "\n"
    )
    return Charts(folder)


def test_no_hidden_extension(tmp_path: Path) -> None:
    made = charts(tmp_path, ["x,20,4,,,,,,"], ["x,20,4,11,0"])
    assert made.extension(["x"], (20, 4, 11), "h0") == HOLDS
    assert made.extension(["t x"], (20, 4, 10), "h1") == HOLDS
    assert made.extension(["y"], (20, 4, 11), "h0") == OPEN  # not on the chart


@pytest.mark.parametrize(("weight", "verdict"), [(12, FAILS), (11, OPEN)])
def test_hidden_extension(tmp_path: Path, weight: int, verdict: str) -> None:
    """By eta from weight 11 into weight 12: a target of a smaller weight says nothing over C."""
    made = charts(
        tmp_path,
        ["x,20,4,,,h,z,,"],
        ["x,20,4,11,0", f"z,21,7,{weight},0"],
    )
    assert made.extension(["x"], (20, 4, 11), "h1") == verdict


@pytest.mark.parametrize(
    "above",
    [
        "u,20,6,12,1",  # tau-torsion at the weight of alpha beta, which lies in the same stem
        "v,20,7,10,0",  # a class that does not exist in the weight of a
    ],
)
def test_side_conditions_over_c(tmp_path: Path, above: str) -> None:
    made = charts(tmp_path, ["x,20,4,,,,,,"], ["x,20,4,12,0", above])
    assert made.extension(["x"], (20, 4, 12), "h0") == OPEN


def test_unresolved_in_print(tmp_path: Path) -> None:
    made = charts(tmp_path, ["j1,59,7,,,,,,"], ["j1,59,7,33,0"])
    assert made.extension(["j1"], (59, 7, 33), "h0") == OPEN
    assert made.extension(["j1"], (59, 7, 33), "h1") == HOLDS


def test_choices_that_clash() -> None:
    lift_b = Evidence("lift of b", frozenset((0,)), frozenset((1,)))
    standard_b = Evidence("lift of a", frozenset((0,)), frozenset((1,)))
    any_b = Evidence("room")
    assert compatible(any_b, any_b, False)
    assert compatible(any_b, lift_b, False)
    # b is taken as h in the first pair (entry 1) and chosen in the second (entry 0)
    assert not compatible(standard_b, lift_b, False)
    assert compatible(standard_b, lift_b, True)


@pytest.mark.parametrize(
    ("x", "expected"),
    [
        (
            ((6, 2, 4), 1),
            "always",
        ),  # coweight 2: nothing is left after inverting eta
        (
            ((9, 2, 5), 1),
            "chosen",
        ),  # coweight 4: P h1 lies in filtration 5, above
        (((9, 5, 5), 1), None),  # P h1 itself
        (((7, 1, 4), 1), None),  # coweight 3: no P^k h1^m c0 in stem 7
    ],
)
def test_zero_after_inverting_eta(
    x: tuple[tuple[int, int, int], int], expected: str | None
) -> None:
    assert Extensions.quiet(cast(Any, SimpleNamespace()), x) == expected


def test_local_classes() -> None:
    """P h1 (9, 5, 5) and c0 (8, 3, 5) with products by h1 up to the vanishing line; not a class off these degrees."""
    check = cast(
        Any,
        SimpleNamespace(
            standard={"h1": ((1, 1, 1), 1)},
            classes=SimpleNamespace(times=lambda a, b: 1),
        ),
    )
    assert Extensions.local(check, (9, 5, 5), 1)
    assert Extensions.local(check, (8, 3, 5), 1)
    assert not Extensions.local(check, (14, 4, 8), 1)  # d0
    check.classes = SimpleNamespace(times=lambda a, b: 0)
    assert not Extensions.local(check, (8, 3, 5), 1)  # h1 times it is zero


def test_brackets_in_use() -> None:
    used = in_use()
    assert ("h4 * h4", "h0", "n") in used
    assert ("h0^7 * h4", "h0", "h5 * h5") in used
    assert len(used) > 70
