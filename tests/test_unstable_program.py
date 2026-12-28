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


def test_its_output(tmp_path: Path) -> None:
    run = ("run", "--release", "--locked", "--", str(TOP), "--compositions")
    cargo(*run, "--out", str(tmp_path))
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

    products = uc.read_our_compositions(tmp_path)
    # η² on S^2, and h0² h2 = h1³ on S^5: the element 4ν = η³
    assert products[(2, 1, 1), (3, 1, 1)] == {(0, 0): 1}
    assert products[(5, 1, 1), (6, 2, 2)] == {(0, 0): 1}
    assert products[(5, 3, 1), (8, 0, 2)] == {(0, 0): 1}

    # a product that is left out is found
    assert uc.different_compositions(products, products, TOP, TOP)[1] == {
        "less": [],
        "more": [],
        "unclear": [],
    }
    pair = ((5, 1, 1), (6, 2, 2))
    fewer = {k: v for k, v in products.items() if k != pair}
    _, wrong_products = uc.different_compositions(fewer, products, TOP, TOP)
    assert wrong_products == {"less": [pair], "more": [], "unclear": []}


def test_ranks_of_a_bilinear_map() -> None:
    assert uc.ranks({}) == (0, 0, 0)
    # x0 y0 = a, x1 y0 = b, x1 y1 = a
    assert uc.ranks({(0, 0): 1, (1, 0): 2, (1, 1): 1}) == (2, 2, 2)
    # x0 and x1 act alike
    assert uc.ranks({(0, 0): 1, (1, 0): 1}) == (1, 1, 1)
