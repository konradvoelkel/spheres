"""The certificate made from a save file of `cmot` (`scripts/ext_certificate_cmot.py`, `MotivicBitExt.lean`).

The save file itself is not in the repository. The reader is tested on a small file written here, and the places in the
theorem are compared with the table of the independent Python program.
"""

from __future__ import annotations

import json
import re
import struct
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from ext_certificate_cmot import (  # noqa: E402
    MARKER,
    exponents,
    lean,
    number,
    operations,
    read,
    resolution,
)
from ext_motivic import WeightedResolution, weight  # noqa: E402

LEAN = ROOT / "lean" / "AtlasOfSpheres" / "Theory" / "Steenrod"
TOP = 8


def saved(r: WeightedResolution, top: int) -> bytes:
    """A resolution in the format of `cmot`."""
    out = b""
    for t in range(top + 1):
        for s, generators in enumerate(r.gens):
            for i, (degree, w) in enumerate(generators):
                if degree != t:
                    continue
                blocks: dict[int, tuple[list[int], list[int]]] = {}
                for j, m in r.diff[s - 1][i] if s else []:
                    d, v = r.gens[s - 1][j]
                    index = [number(e) for e in operations(t - d)].index(m)
                    free = w == v + weight(m)
                    blocks.setdefault(j, ([], []))[0 if free else 1].append(
                        index
                    )
                out += struct.pack("<4I", s, t, w, len(blocks))
                for j, (unit, divisible) in sorted(blocks.items()):
                    terms = [*unit, *divisible]
                    out += struct.pack("<3I", j, len(unit), len(divisible))
                    out += struct.pack(f"<{len(terms)}H", *terms)
        out += struct.pack("<2I", MARKER, t)
    return out


def test_a_save_file_is_read_back() -> None:
    r = WeightedResolution(TOP)
    data = saved(r, TOP)
    again = resolution(read(data, TOP), TOP)
    n = max(s for s, g in enumerate(r.gens) if g) + 1
    assert [[tuple(g) for g in gens] for gens in r.gens[:n]] == again.gens[:n]
    for s in range(n - 1):
        assert [sorted(d) for d in r.diff[s]] == [
            sorted(d) for d in again.diff[s]
        ]
    # records after the last complete degree are void where a run was resumed
    broken = struct.pack("<4I", 1, TOP + 1, 5, 0)
    resumed = data + broken + struct.pack("<2I", MARKER, MARKER)
    assert read(resumed, TOP) == read(data, TOP)
    with pytest.raises(ValueError, match="complete to degree 8 only"):
        read(data, TOP + 1)
    assert f"  top := {TOP}\n" in lean(again)


def test_the_numbers_of_the_operations() -> None:
    """Every monomial once in each degree, and `exponents` inverts `number`."""
    for d in range(1, 31):
        listed = [number(e) for e in operations(d)]
        assert len(set(listed)) == len(listed)
        for n in listed:
            e = exponents(n)
            assert number(e) == n
            assert sum(k * (2 ** (i + 1) - 1) for i, k in enumerate(e)) == d


def places(name: str) -> list[tuple[int, int]]:
    text = (LEAN / "MotivicBitExt.lean").read_text(encoding="utf-8")
    listed = re.search(rf"def {name} .*?:=\n(.*?)\n\n", text, re.DOTALL)
    assert listed
    return [
        (int(s), int(t))
        for s, t in re.findall(r"\((\d+),\s+(\d+)\)", listed[1])
    ]


def test_the_theorem_agrees_with_the_published_table() -> None:
    """`data/ext/motivic-c-2.json` comes from another program, with another minimal resolution."""
    data = (LEAN / "MotivicBitData.lean").read_text(encoding="utf-8")
    top = re.search(r"top := (\d+)", data)
    assert top
    table = json.loads(
        (ROOT / "data" / "ext" / "motivic-c-2.json").read_text(encoding="utf-8")
    )
    rows = [r for r in table["rows"] if r[0] + r[1] <= int(top[1])]
    assert {r[3] for r in rows} == {None, 1}
    for name, kill in (("extCPlaces30", None), ("extCTorsionPlaces30", 1)):
        assert places(name) == sorted(
            (f, stem + f) for stem, f, _, k, *_ in rows if k == kill
        )
