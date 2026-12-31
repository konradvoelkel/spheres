"""`scripts/tables/massey_classical.cpp` on the classical Ext: two known Massey products and the one for theta_{4.5} of `proofs/unexplained-generators.md`."""

import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(
    0, str(Path(__file__).resolve().parents[1] / "scripts" / "tables")
)

from massey_unexplained import Ext


@pytest.mark.skipif(shutil.which("g++") is None, reason="needs g++")
def test_massey_products(tmp_path: Path) -> None:
    ext = Ext(tmp_path, top=50, height=5)
    h0, h1, h2 = (0, 1), (1, 1), (3, 1)
    h3h5 = (38, 2)
    values = ext.massey(
        [
            (h1, "1", h0, "1", h1, "1"),  # = h0 h2
            (h0, "1", h1, "1", h0, "1"),  # = h1^2
            (h2, "1", h3h5, "1", h2, "1"),  # = h3^2 h5
        ]
    )
    assert values == [("1", []), ("1", []), ("1", [])]
    assert ext.basis[(45, 3)] == 1
