"""The data of the weighted Ext certificate (`scripts/ext_certificate_motivic.py`, `lean/AtlasOfSpheres/Theory/Steenrod/MotivicExt.lean`)."""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from ext_certificate_motivic import certificate  # noqa: E402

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


def places(name: str) -> list[tuple[int, int]]:
    text = (LEAN / "MotivicExt.lean").read_text(encoding="utf-8")
    listed = re.search(rf"def {name} .*?:=\n(.*?)\n\n", text, re.DOTALL)
    assert listed
    return [
        (int(s), int(t)) for s, t in re.findall(r"\((\d+), (\d+)\)", listed[1])
    ]


def test_the_places_in_the_theorem_are_the_generators() -> None:
    """The generators that cancel in pairs (a term with S = 1) are the torsion places; the rest are `extCPlaces`."""
    data = (LEAN / "MotivicResolutionData.lean").read_text(encoding="utf-8")
    top = re.search(r"top := (\d+)", data)
    assert top
    c, weights = certificate(int(top[1]))
    pairs = [
        (s, i, j)
        for s, rows in enumerate(c.diff)
        for i, row in enumerate(rows)
        for j, m in row
        if m == 1
    ]
    assert all(weights[s + 1][i] == weights[s][j] + 1 for s, i, j in pairs)
    targets = {(s + 1, i) for s, i, _ in pairs}
    sources = {(s, j) for s, _, j in pairs}
    assert places("extCTorsionPlaces") == [
        (s, c.gens[s][i]) for s, i in sorted(targets)
    ]
    assert places("extCPlaces") == [
        (s, t)
        for s, g in enumerate(c.gens)
        for i, t in enumerate(g)
        if (s, i) not in targets | sources
    ]


def test_the_theorem_agrees_with_the_published_table() -> None:
    """The places of the theorem are those of `data/ext/motivic-c-2.json`, with the same torsion."""
    table = json.loads(
        (ROOT / "data" / "ext" / "motivic-c-2.json").read_text(encoding="utf-8")
    )
    rows = [r for r in table["rows"] if r[0] + r[1] <= 16]
    assert {r[3] for r in rows} == {None, 1}
    for name, kill in (("extCPlaces", None), ("extCTorsionPlaces", 1)):
        assert places(name) == sorted(
            (f, stem + f) for stem, f, _, k, *_ in rows if k == kill
        )
