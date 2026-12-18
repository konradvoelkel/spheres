"""The data of the weighted Ext certificate (`scripts/ext_certificate_motivic.py`, `lean/AtlasOfSpheres/Theory/Steenrod/MotivicExt.lean`)."""

from __future__ import annotations

import ast
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "AtlasOfSpheres" / "Theory" / "Steenrod"


def test_the_lean_data_is_what_the_script_writes() -> None:
    text = (LEAN / "MotivicResolutionData.lean").read_text(encoding="utf-8")
    top = re.search(r"top := (\d+)", text)
    assert top
    out = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts" / "ext_certificate_motivic.py"),
            top[1],
        ],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    assert text == out


def test_the_places_in_the_theorem_are_the_generators() -> None:
    """The places `extCPlaces` of the theorem are the generator degrees, but for (3, 8) and (4, 8)."""
    text = (LEAN / "MotivicExt.lean").read_text(encoding="utf-8")
    listed = re.search(r"def extCPlaces .*?:=\n(.*?)\n\n", text, re.DOTALL)
    assert listed
    places = [
        (int(s), int(t)) for s, t in re.findall(r"\((\d+), (\d+)\)", listed[1])
    ]
    data = (LEAN / "MotivicResolutionData.lean").read_text(encoding="utf-8")
    gens = re.search(r"gens :=\s*(\[.*?\])\s*diff", data, re.DOTALL)
    assert gens
    levels = ast.literal_eval(gens[1])
    expected = [
        (s, t)
        for s, g in enumerate(levels)
        for t in g
        if (s, t) not in {(3, 8), (4, 8)}
    ]
    assert sorted(places) == sorted(expected)
