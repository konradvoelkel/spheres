"""The reader of the secondary-Steenrod-algebra files (scripts/tables/ext_d2_secondary.py), on made-up files: the data are not here."""

from __future__ import annotations

from pathlib import Path

import ext_d2_secondary as S
import pytest


def write(folder: Path, extra: str = "") -> None:
    (folder / "num_gens_X").write_text(
        "0,0,1\n0,1,1\n14,3,1\n14,4,0\n15,1,1\n14,80,1\n15,81,0\n"
    )
    (folder / "filtration_one_X").write_text(
        "h_0 x_(0, 0, 0) = [1]\nh_0 x_(14, 3, 0) = []\n" + extra
    )
    (folder / "d2_X").write_text("d_2 x_(15, 1, 0) = [1]\n")


def test_the_files_become_a_side(tmp_path: Path) -> None:
    write(tmp_path)
    side = S.secondary(tmp_path, 15)
    assert side.d2[15, 1] == {0: 1}  # d_2(h_4) = h_0 h_3^2
    assert side.h[0, (0, 0)] == {0: 1}
    # above the filtration of the last product nothing is known, so nothing is taken to be zero
    assert (0, (14, 80)) not in side.h
    assert (14, 80) not in side.d2
    assert side.dim[14, 80] == 1


def test_a_line_that_is_not_understood_stops(tmp_path: Path) -> None:
    write(tmp_path, "something else\n")
    with pytest.raises(SystemExit):
        S.secondary(tmp_path, 15)


def test_one_file_of_each_kind(tmp_path: Path) -> None:
    write(tmp_path)
    (tmp_path / "d2_Y").write_text("")
    with pytest.raises(SystemExit):
        S.secondary(tmp_path, 15)
