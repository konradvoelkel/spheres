"""The program for the unstable E2 page (programs/unstable-ext)."""

import shutil
import subprocess
from pathlib import Path

import pytest
import unstable_compare as uc

PROGRAM = Path(__file__).resolve().parent.parent / "programs" / "unstable-ext"
TOP = 22

if shutil.which("cargo") is None:
    pytest.skip("needs cargo", allow_module_level=True)


def cargo(*args: str) -> None:
    done = subprocess.run(
        ["cargo", *args], cwd=PROGRAM, capture_output=True, text=True
    )
    assert done.returncode == 0, done.stdout + done.stderr


def test_its_own_tests() -> None:
    cargo("test", "--release", "--locked")


def test_against_curtis(tmp_path: Path) -> None:
    cargo(
        "run", "--release", "--locked", "--", str(TOP), "--out", str(tmp_path)
    )
    page = uc.read_ours(tmp_path)
    found = uc.differences_from_curtis(page, TOP, TOP)
    assert {k: wrong for k, (_, _, wrong) in found.items()} == {
        "dimension": [],
        "E^k": [],
    }
    assert all(nonzero > 1000 for _, nonzero, _ in found.values())

    # η on S^2 has Hopf invariant one; P(ι_5) is [ι_2, ι_2] = 2η
    assert page.h[2, 1, 1] == [1]
    assert page.p[5, 0, 0] == [1]

    # an error in one place of E is found
    spoiled = uc.read_ours(tmp_path)
    place = next(k for k, v in spoiled.e.items() if k[1] == 9 and any(v))
    spoiled.e[place] = [0] * len(spoiled.e[place])
    wrong = uc.differences(page, spoiled, TOP, TOP)["E"][2]
    assert wrong == [place]
