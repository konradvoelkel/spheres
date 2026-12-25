"""The bounds of `scripts/ext_bounds.py` (research/stem-bounds.md) against the large table. The program itself needs published
data that are not in the repository; its blind tests run with it."""

from __future__ import annotations

import json
from pathlib import Path

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"


def test_the_bounds_continue_the_large_table() -> None:
    large = json.loads((EXT / "large-2.json").read_text(encoding="utf-8"))
    after_d2 = {r[0]: r[2] for r in large["rows"]}
    rows = json.loads((EXT / "stem-bounds-2.json").read_text(encoding="utf-8"))[
        "rows"
    ]
    assert [r[0] for r in rows] == list(
        range(91, large["complete_to_stem"]["classical"])
    )
    for stem, e3, bound, with_tmf in rows:
        assert e3 == after_d2[stem]
        assert 0 < with_tmf < bound <= e3


def test_the_bounds_leave_room_for_the_image_of_j() -> None:
    """In stem 8k + 7 the image of J alone has 2-primary order 2^(4 + v_2(k + 1))."""
    rows = json.loads((EXT / "stem-bounds-2.json").read_text(encoding="utf-8"))[
        "rows"
    ]
    for stem, _, _, bound in rows:
        if stem % 8 == 7:
            k = (stem + 1) // 8
            assert bound >= 4 + (k & -k).bit_length() - 1


def test_what_single_differentials_carry() -> None:
    """The page and research/stem-bounds.md §5 name the differentials behind these bounds: a change needs a change there."""
    doc = json.loads((EXT / "stem-bounds-2.json").read_text(encoding="utf-8"))
    bound = {r[0]: r[2] for r in doc["rows"]}
    assert [bound[n] for n in (94, 95, 110, 111)] == [17, 29, 23, 31]
    assert [bound[n] for n in (108, 109, 112, 116, 117)] == [12, 13, 25, 25, 23]
    assert {
        n: bound[n]
        for n in [*range(120, 128), *range(130, 135), *range(139, 151)]
        if n not in (122, 145, 146)
    } == {
        120: 29, 121: 27, 123: 33, 124: 31, 125: 32, 126: 42, 127: 56, 130: 43, 131: 40, 132: 43, 133: 46, 134: 50,
        139: 45, 140: 50, 141: 59, 142: 56, 143: 66, 144: 58, 147: 52, 148: 55, 149: 67, 150: 65,
    }  # fmt: skip
    assert any("algnov-150" in s for s in doc["sources"])
    # the page: "by at most a factor 2^6"
    assert max(r[2] - r[3] for r in doc["rows"]) == 6


def test_the_published_ranges() -> None:
    """`scripts/ext_published_ranges.py`: inside the bounds, and exact where the atlas has entries that say so."""
    doc = json.loads(
        (EXT / "stem-ranges-lwx-2.json").read_text(encoding="utf-8")
    )
    bounds = json.loads(
        (EXT / "stem-bounds-2.json").read_text(encoding="utf-8")
    )
    bound = {r[0]: r[3] for r in bounds["rows"]}
    assert [r[0] for r in doc["rows"]] == list(range(91, 128))
    assert all(0 <= low <= high <= bound[n] for n, low, high in doc["rows"])
    exact = {n: low for n, low, high in doc["rows"] if low == high}
    assert exact == {91: 5, 92: 5, 93: 8, 97: 7, 109: 6, 110: 12}
