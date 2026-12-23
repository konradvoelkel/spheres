"""The data of the Ext computation in Lean (`scripts/ext_certificate.py`, `lean/AtlasOfSpheres/Theory/Steenrod/SteenrodExt.lean`)."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from ext_certificate import Resolution, coproduct, lean, monomials  # noqa: E402

LEAN = ROOT / "lean" / "AtlasOfSpheres" / "Theory" / "Steenrod"


def test_the_lean_data_is_what_the_script_writes() -> None:
    text = (LEAN / "SteenrodResolutionData.lean").read_text(encoding="utf-8")
    top = re.search(r"top := (\d+)", text)
    assert top
    assert text == lean(Resolution(int(top[1])))


def test_the_places_in_the_theorem_are_the_generators() -> None:
    text = (LEAN / "SteenrodExt.lean").read_text(encoding="utf-8")
    listed = re.search(r"def extPlaces .*?:=\n(.*?)\n\n", text, re.DOTALL)
    assert listed
    places = [
        (int(s), int(t)) for s, t in re.findall(r"\((\d+), (\d+)\)", listed[1])
    ]
    resolution = Resolution(20)
    assert places == [
        (s, t) for s, g in enumerate(resolution.gens) for t in g if s != t
    ]


def test_coproducts_preserve_the_degree() -> None:
    degree = {m: t for t in range(12) for m in monomials(t)}
    for m, t in degree.items():
        assert all(degree[a] + degree[b] == t for a, b in coproduct(m))
    # Milnor's formula for xi_2: xi_2 x 1 + xi_1^2 x xi_1 + 1 x xi_2
    assert coproduct(3) == {(3, 1), (4, 2), (1, 3)}
