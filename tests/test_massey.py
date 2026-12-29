"""Massey products in Ext over C (`massey.py`, `massey.cpp`) and the verdicts of `massey_brackets.py`, right ones and wrong ones.

The resolution is made by `ext_motivic.py` to a small degree, not taken from `cmot`, so that nothing from outside is needed.
"""

from __future__ import annotations

import shutil
import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts" / d) for d in ("", "tables", "stems")]

import massey  # noqa: E402
import massey_brackets as brackets  # noqa: E402
from ext_mmf import save  # noqa: E402
from ext_motivic import WeightedResolution, motivic_products  # noqa: E402

TOP = 36


@pytest.fixture(scope="module")
def ext(tmp_path_factory: pytest.TempPathFactory) -> Iterator[massey.Ext]:
    if not shutil.which("g++"):
        pytest.skip("no C++ compiler")
    folder = tmp_path_factory.mktemp("massey")
    path = folder / "sphere.bin"
    save(WeightedResolution(TOP), path)
    found = massey.Ext(path, TOP, folder)
    yield found
    found.close()


@pytest.fixture(scope="module")
def names(
    ext: massey.Ext, tmp_path_factory: pytest.TempPathFactory
) -> massey.Names:
    factors = tmp_path_factory.mktemp("names") / "factors.csv"
    rows = [f"S,h{i},{2**i - 1},1,{2**i // 2 or 0},0" for i in range(4)]
    factors.write_text(
        "\n".join(["ring,factor,stem,filtration,weight,class", *rows]) + "\n"
    )
    return massey.Names(ext, factors)


def three(ext: massey.Ext, names: massey.Names, text: str) -> massey.Bracket:
    return ext.massey(*[names.read(x) for x in text.split(", ")])


def test_products_as_in_python(ext: massey.Ext, names: massey.Names) -> None:
    """The products with h_0, h_1, h_2 by a lift in C++ are those that `ext_motivic.py` reads off the differentials."""
    here = motivic_products(ext.r, ext.bars)
    count = 0
    for i in range(3):
        h = names.read(f"h{i}")
        for b in ext.bars:
            x = ext.basis(ext.of_row[b.row])
            if b.t + 2**i > TOP:
                continue
            got = ext.times(h, x)
            assert sorted(got.terms) == sorted(
                (r, p) for r, p in here[b.row][i]
            )
            count += bool(got)
    assert count > 100


@pytest.mark.parametrize(
    ("text", "value"),
    [
        ("h0, h1, h0", "t * h1 * h1"),
        ("h1, h0, h1", "h0 * h2"),
        ("h1, h2, h1", "h2 * h2"),
        ("h2, h1, h2", "h1 * h3"),
        ("h1, h2, h0 * h2", "c0"),
        ("h1, h0, h0^3 * h3", "P h1"),
    ],
)
def test_known(
    ext: massey.Ext, names: massey.Names, text: str, value: str
) -> None:
    got = three(ext, names, text)
    assert got.value == names.read(value)
    assert got.indeterminacy == ()
    assert (
        three(ext, names, ", ".join(reversed(text.split(", ")))).value
        == got.value
    )


@pytest.mark.parametrize(
    "text", ["h1, h1, h1", "h1, h0, h3 * h3", "h0^3, h0 * h3, h3"]
)
def test_not_defined_on_e2(
    ext: massey.Ext, names: massey.Names, text: str
) -> None:
    assert three(ext, names, text).value is None


@pytest.mark.parametrize(
    ("text", "value"),
    [
        ("h1 * h1, h2, h1, h0", "c0"),
        ("h0, h1, h2, h1 * h1", "c0"),
        ("h1, h3 * h3, h1, h3 * h3", "d1"),
    ],
)
def test_fourfold(
    ext: massey.Ext, names: massey.Names, text: str, value: str
) -> None:
    got = ext.fourfold(*[names.read(x) for x in text.split(", ")])
    assert got.values == (names.read(value),)
    assert got.linear == ()


def test_fourfold_not_defined(ext: massey.Ext, names: massey.Names) -> None:
    """<h1, h0, h1> = h0 h2 is not zero."""
    got = ext.fourfold(*[names.read(x) for x in ("h1", "h0", "h1", "h0")])
    assert got.values == ()


def judged(ext: massey.Ext, names: massey.Names, *row: object) -> str:
    return brackets.row(ext, names, row, None)[0]  # type: ignore[arg-type]


def test_verdicts(ext: massey.Ext, names: massey.Names) -> None:
    good = ((3, 2), ("h1", "h0", "h1"), 2)
    assert judged(ext, names, *good, "h0 * h2", ()) == "agrees"
    # deliberately wrong: another element, another degree, zero entry, undefined bracket, missing differential
    assert (
        judged(ext, names, (6, 4), ("h1", "h2", "h1"), 2, "h1 * h3", ())
        == "differs"
    )
    assert (
        judged(ext, names, (8, 5), ("h2", "h1", "h2"), 2, "c0", ()) == "differs"
    )
    assert (
        judged(ext, names, (3, 3), ("h1", "h0", "h1"), 2, "h0 * h2", ())
        == "differs"
    )
    assert (
        judged(ext, names, (2, 2), ("h1", "h0 * h1", "h0"), 2, "h1 * h1", ())
        == "differs"
    )
    assert (
        judged(ext, names, (4, 3), ("h1", "h1", "h1"), 2, "h1 * h3", ())
        == "cannot decide"
    )
    assert (
        judged(ext, names, (16, 9), ("h1", "h0", "h3 * h3"), 2, "h1 * h4", ())
        == "cannot decide"
    )
    assert (
        judged(ext, names, (3, 2), ("h1", "h0", "h1"), 2, "no such name", ())
        == "cannot decide"
    )
    # the same on E_3, with d_2(h4) = h0 h3^2: the value is u c + a v, and without pages the indeterminacy is all of Ext
    third = brackets.row(
        ext, names, ((16, 9), ("h1", "h0", "h3 * h3"), 3, "h1 * h4", ()), None
    )
    assert third[0].startswith("agrees")
    assert "d_2(h4)" in third[1]
