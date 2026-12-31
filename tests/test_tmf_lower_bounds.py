"""The lower bounds of proofs/tmf-lower-bounds.md against the stems the atlas knows and its upper bounds."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import test_classical_spectra as spectra
from atlas.kinds import cell_key
from conftest import real_atlas, real_plain, real_table

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "tables"))
import tmf_lower_bounds as T  # noqa: E402


def two_order(n: int) -> int | None:
    """log2 of the order of the 2-primary stem, where the atlas has the integral group."""
    atlas, table = real_atlas(), real_table()
    v = atlas.group_value(
        table, "classical_stable", cell_key({}, {"k": n}), "integral"
    )
    if v is None or not re.fullmatch(r"[Z/0-9 +()^]+", v["plain"]):
        return None
    if (v["cand"].localization or {"at": 2}).get("at") != 2:
        return None
    _, tors = spectra.group(v["plain"])
    return (spectra.order(spectra.part(tors, 2))).bit_length() - 1


def test_no_known_stem_is_too_small() -> None:
    seen = 0
    for n in range(1, 91):
        order = two_order(n)
        if order is None:
            continue
        assert T.bound(n) <= order, n
        seen += 1
    assert seen >= 85


def test_below_the_upper_bounds() -> None:
    data = json.loads((ROOT / "data/ext/stem-bounds-2.json").read_text())
    for n, _, _, upper in data["rows"]:
        assert T.bound(n) <= upper, n


def test_where_the_image_is_not_zero() -> None:
    """In the degrees 7 to 191 the same degrees as the rule `unit_tmf_nonzero`, less those that only the prime 3 reaches."""
    where = next(
        r for r in real_plain()["map_rules"] if r["id"] == "unit_tmf_onto_2"
    )["where"]
    for k in map(int, re.findall(r"\d+", where)):
        assert T.tmf_image(k) == sorted(
            (x for x in T.torsion()[k] if x), reverse=True
        ), k
    listed = {n for n in range(7, 192) if T.tmf_image(n)}
    assert listed == {r for r in T.residues() if 7 <= r < 192}


def test_the_stems_that_gain() -> None:
    gain = {n: T.bound(n) - sum(T.j_image(n)) for n in range(91, 192)}
    assert [n for n, g in gain.items() if g] == [
        100,
        102,
        105,
        110,
        116,
        117,
        118,
        124,
        125,
        130,
        138,
        142,
        148,
        149,
        150,
        156,
        162,
        164,
    ]
