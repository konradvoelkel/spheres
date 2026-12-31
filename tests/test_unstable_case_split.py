"""scripts/stems/unstable_case_split.py: made-up cases, and a control on the
pages of tests/fixtures/unstable_propagation.json with known groups withheld."""

import json
import random
from pathlib import Path
from typing import Any, ClassVar

import unstable_case_split as split
import unstable_propagation as up

FIXTURE = (
    Path(__file__).resolve().parent / "fixtures" / "unstable_propagation.json"
)

Z4, TWICE_Z2 = (2,), (1, 1)


def toy(h0: up.Matrix | None) -> list[up.Partition]:
    """One group of order 4 with one class in filtration 1 and one in 2."""
    run: split.Run = ({(10, 40): {1: (1, h0), 2: (1, (0,))}}, {}, [], {})
    groups = split.candidates(up.Propagation(*run).states[10, 40])
    return split.survivors(run, (10, 40), groups)


def test_a_known_h0_decides_the_extension() -> None:
    assert toy((1,)) == [Z4]
    assert toy((0,)) == [TWICE_Z2]


def test_an_unknown_h0_keeps_both_candidates() -> None:
    assert sorted(toy(None)) == [TWICE_Z2, Z4]


class Undefined:
    """Pages with y ∘ h0 listed, its value not on the last page."""

    y, z, t = (10, 40, 1), (50, 0, 1), (10, 40, 2)
    reps: ClassVar[dict[up.Tri, list[int]]] = {y: [1], z: [1], t: [1]}

    def table(self, name: str) -> dict[Any, Any]:
        return {}

    def products(self) -> dict[Any, Any]:
        return {(self.y, self.z): {(0, 0): 1}}

    def coordinates(self, t: up.Tri, v: int) -> None:
        return None


def test_an_undefined_product_is_not_read_as_zero() -> None:
    maps = up.Maps(Undefined())  # type: ignore[arg-type]
    assert maps.h0_of(Undefined.y, 1) is None
    assert maps.h0_of(Undefined.t, 1) == (0,)


def fixture_run(stems: range, hide: tuple[up.Cell, ...]) -> split.Run:
    data = json.loads(FIXTURE.read_text())

    def cell(name: str) -> up.Cell:
        n, s = name.split(",")
        return int(n), int(s)

    pages = {
        cell(k): {
            f: (d, None if h is None else tuple(h) if h else (0,) * d)
            for f, d, h in v
        }
        for k, v in data["cells"].items()
        if cell(k)[1] in stems
    }
    given = {
        cell(k): tuple(g)
        for part in ("given", "groups")
        for k, g in data[part].items()
        if cell(k) not in hide
    }
    maps = [
        up.Map(name, tuple(a), tuple(b), tuple(m))
        for name, a, b, m in data["maps"]
    ]
    doubles = {
        cell(k): (a, b)
        for k, (a, b) in data["doubles"].items()
        if cell(k) in pages
    }
    return pages, given, maps, doubles


def test_no_true_group_is_rejected_when_groups_are_withheld() -> None:
    """The stems 36 to 38, with half of the known groups not given."""
    full = fixture_run(range(33, 51), ())[1]
    pages = fixture_run(range(33, 51), ())[0]
    known = [c for c, g in full.items() if c in pages and max(g, default=0) > 1]
    hide = tuple(random.Random(3).sample(sorted(known), len(known) // 2))
    run = fixture_run(range(36, 39), hide)
    base = up.Propagation(*run)
    tried = before = after = 0
    for c in hide:
        state = base.states.get(c)
        if state is None or state.total != sum(full[c]):
            continue
        groups = split.candidates(state)
        if 2 <= len(groups) <= 6:
            alive = split.survivors(run, c, groups)
            assert full[c] in alive, c
            tried, before, after = (
                tried + 1,
                before + len(groups),
                after + len(alive),
            )
    assert tried >= 8 and after < before
