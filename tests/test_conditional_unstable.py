"""The data of UnstableCells*.lean: generated, and the groups they give are those of the atlas."""

import subprocess
import sys
from functools import cache
from pathlib import Path

import conditional_unstable as cu

ROOT = Path(__file__).resolve().parents[1]


@cache
def world() -> cu.World:
    return cu.build()


def test_the_unstable_data_are_generated() -> None:
    subprocess.run(
        [sys.executable, ROOT / "scripts/conditional_unstable.py"], check=True
    )


def test_the_chains_give_the_groups_of_the_atlas() -> None:
    w, atlas = world(), cu.atlas_groups()
    for cell, ids in w.chains:
        assert (
            sorted((w.steps[i].chain[1] for i in ids), reverse=True)
            == atlas[cell]
        ), cell
    assert len(w.chains) == 414
    assert sum(not cu.assumed(w, ids) for _, ids in w.chains) == 109


def test_known_groups_are_only_taken_from_low_stems() -> None:
    w = world()
    assert all(cell[1] <= cu.KNOWN_TO < min(cu.STEMS) for cell, _ in w.groups)


def test_no_step_rests_on_a_later_one() -> None:
    for i, step in enumerate(world().steps):
        match step.why:
            case ("map", _, j):
                assert j < i
            case ("add", a, b):
                assert a < i and b < i
