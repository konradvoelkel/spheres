"""Products on the cofibre of h_0 (`Cone.times` in `spectra_tables.py`): what is known, and up to what."""

from __future__ import annotations

from types import SimpleNamespace
from typing import Any, cast

from cofibre_transport import Space
from spectra_engine import Deg, Map
from spectra_tables import Cone

# e in (5,3) with h_0 e = 0, y e in (7,4), a class b in (8,4), y in (2,1); a in (6,3) and y a = b
CLASSES = {(5, 3, 0): 1, (7, 4, 0): 1, (8, 4, 0): 1, (6, 3, 0): 1}


def cone(classes: dict[Deg, int]) -> Cone:
    sphere = SimpleNamespace(
        h=lambda _h, deg: [0] * classes.get(deg, 0),
        tau=lambda deg: [0] * classes.get(deg, 0),
    )
    table = SimpleNamespace(stem=1, weight=0, h=0)
    s = SimpleNamespace(dim=lambda deg: classes.get(deg, 0))
    a, b, c = (cast("Any", x) for x in (table, sphere, s))
    return Cone(a, b, c)


def by_y(classes: dict[Deg, int]) -> Map:
    def table(deg: Deg) -> list[int]:
        to = deg[0] + 2, deg[1] + 1, deg[2]
        return [0, classes.get(to, 0)] if classes.get(deg) else [0]

    return cast(
        "Map", SimpleNamespace(name="by y", shift=(2, 1, 0), table=table)
    )


def test_products_on_both_cells() -> None:
    m, y = cone(CLASSES), by_y(CLASSES)
    # in (6,3): a on the bottom cell, a lift of e; in (8,4): b and a lift of y e
    assert m.dim((6, 3, 0)) == m.dim((8, 4, 0)) == 2
    assert m.times(y, (6, 3, 0)) == [0b01, 0b10]


def test_a_lift_is_known_up_to_the_bottom_cell() -> None:
    which, space = cone(CLASSES).times_loose(by_y(CLASSES), (6, 3, 0))
    assert which == 0b10  # the lift, not the class a
    assert isinstance(space, Space) and len(space) == 1 and 0b01 in space


def test_nothing_is_loose_without_a_bottom_cell() -> None:
    classes = {d: n for d, n in CLASSES.items() if d != (8, 4, 0)}
    assert cone(classes).times_loose(by_y(classes), (6, 3, 0))[0] == 0
