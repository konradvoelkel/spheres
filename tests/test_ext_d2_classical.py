"""`scripts/tables/ext_d2_classical.py`: the published d_2 in another basis, as sets of possible values."""

from __future__ import annotations

import csv
import gzip
from pathlib import Path

import ext_d2_classical as d2
import pytest


def test_an_affine_space() -> None:
    a = d2.Forms(3)
    a.add(0b011 | a.one)  # u0 + u1 = 1
    a.reduce()
    points = a.points([0, 1])
    assert points is not None and sorted(points) == [0b01, 0b10]
    points = a.points([2])
    assert points is not None and sorted(points) == [0, 1]
    with pytest.raises(ArithmeticError):
        a.add(0b011)


def write(path: Path, rows: list[list[object]]) -> None:
    with (
        gzip.open(path, "wt", newline="")
        if path.suffix == ".gz"
        else path.open("w", newline="")
    ) as fh:
        csv.writer(fh).writerows(rows)


def tables(tmp_path: Path, product: str) -> tuple[Path, Path]:
    """1, a factor f in (0,1), a plane in (5,1), a plane in (4,3) with one class of it a multiple of f, which comes from (4,2)."""
    ref, own = tmp_path / "theirs", tmp_path / "ours"
    ref.mkdir()
    own.mkdir()
    write(
        ref / "rank.csv",
        [
            ["stem", "Adams_filtration", "rank"],
            [0, 0, 1],
            [0, 1, 1],
            [4, 2, 1],
            [4, 3, 2],
            [5, 1, 1],
        ],
    )
    head = [
        f"{a}_{k}" for k in "12" for a in ("stem", "Adams_filtration", "index")
    ]
    write(
        ref / "products.csv", [[*head, "product"], [0, 1, 0, 4, 2, 0, "[1, 0]"]]
    )
    write(
        ref / "d2.csv",
        [["stem", "Adams_filtration", "index", "target"], [5, 1, 0, product]],
    )
    classes = [[0, 0, 0], [0, 1, 0], [4, 2, 0], [4, 3, 0], [4, 3, 1], [5, 1, 0]]
    write(
        own / "sphere.csv.gz",
        [
            ["stem", "filtration", "index", "weight", "tau_torsion"],
            *([*c, 0, "free"] for c in classes),
        ],
    )
    write(
        own / "factors.csv",
        [
            ["ring", "factor", "stem", "filtration", "weight", "class"],
            ["S", "f", 0, 1, 0, 0],
        ],
    )
    # f times the class in (4,2) is the second class of ours, the first one of theirs
    cells = {(0, 0, 0): "0", (4, 2, 0): "1"}
    write(
        own / "products-sphere.csv.gz",
        [
            ["stem", "filtration", "index", "f"],
            *([*c, cells.get((c[0], c[1], c[2]), "-")] for c in classes),
        ],
    )
    return ref, own


def test_a_value_that_the_products_name(tmp_path: Path) -> None:
    phi, theirs, _ = d2.compare(*tables(tmp_path, "[1, 0]"), 9)
    assert phi.d2((5, 1), theirs[5, 1]) == [{0b10}]


def test_a_value_that_the_products_do_not_name(tmp_path: Path) -> None:
    phi, theirs, _ = d2.compare(*tables(tmp_path, "[0, 1]"), 9)
    # their second class is no multiple of f: ours is the first, or the sum
    assert phi.d2((5, 1), theirs[5, 1]) == [{0b01, 0b11}]


def test_zero_is_zero_in_every_basis(tmp_path: Path) -> None:
    phi, theirs, _ = d2.compare(*tables(tmp_path, "[0, 0]"), 9)
    assert phi.d2((5, 1), theirs[5, 1]) == [{0}]
