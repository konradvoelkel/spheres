"""`scripts/tables/tmf_map.py` on made-up data: the files of Lin, Wang and Xu are not in the repository."""

from __future__ import annotations

from collections import defaultdict
from types import SimpleNamespace
from typing import Any

import pytest
import tmf_map as tm


def ring() -> tm.Ring:
    """h_0, h_1, h_2 with the relations of Ext in low degrees."""
    return tm.Ring(
        [(0, 1), (1, 1), (3, 1)], ["0,1,1,1", "1,1,2,1", "1,3;0,2,2,1"]
    )


def test_a_monomial_is_reduced_by_the_relations() -> None:
    r = ring()
    assert tm.monomial("0,2,2,1") == (0, 0, 2)
    assert r.reduce((1, 1, 1)) == {(0, 0, 2)}
    assert r.reduce((0, 1)) == tm.ZERO
    assert r.reduce((1, 1, 1, 1)) == tm.ZERO  # h_1 h_0^2 h_2
    assert r.is_normal((1, 1)) and not r.is_normal((0, 1, 1))


def test_products_are_taken_modulo_two() -> None:
    r = ring()
    a = frozenset({(1,), (0,)})
    assert r.times(a, a) == {(1, 1), (0, 0)}


def test_a_class_with_two_images_is_an_error() -> None:
    e = tm.Echelon()
    e.add(0b01, frozenset({(0,)}))
    e.add(0b11, frozenset({(1,)}))
    assert e.split(0b10) == (0, frozenset({(0,), (1,)}))
    with pytest.raises(ArithmeticError):
        e.add(0b10, tm.ZERO)


def differentials(rows: dict[Any, Any]) -> tm.Tmf:
    out = object.__new__(tm.Tmf)
    out.rows, out.last = defaultdict(list, rows), 50
    return out


def test_the_table_of_tmf_is_read_linearly_and_by_page() -> None:
    k, t3 = (10, 2), (9, 5)
    t = differentials(
        {
            k: [(0b01, None, 3, 1), (0b11, None, None, None)],
            t3: [(1, 3, None, None)],
        }
    )
    assert t.differential(k, 0b01, 3) == 1
    assert t.differential(k, 0b10, 3) == 1  # the sum with a permanent cycle
    assert t.differential(k, 0b11, 3) == 0
    assert t.first(k, 0b10, 2) == (3, 1)
    assert t.first(k, 0b11, 2) is None
    with pytest.raises(ArithmeticError):
        t.differential(k, 0b01, 4)


def unit(tmf: tm.Tmf, images: dict[Any, int | None]) -> tm.UnitMap:
    out = object.__new__(tm.UnitMap)
    out.tmf = tmf
    out.of = lambda k, v: images[k] if v else 0  # type: ignore[method-assign]
    return out


def equations(u: tm.UnitMap, r: int, page: dict[Any, int]) -> list[int]:
    var = {
        (k, i, j): 0
        for k in page
        for i in range(page[k])
        for j in range(page.get((k[0] - 1, k[1] + r), 0))
    }
    out: list[int] = []
    u.equations(
        r,
        {k: SimpleNamespace(d=d) for k, d in page.items()},
        lambda k: "known" if k in page else "zero",
        lambda _, x: x,
        var,
        2,
        out.append,
        set(),
    )
    return out


def test_a_differential_of_tmf_is_one_of_the_sphere() -> None:
    k, t = (10, 2), (9, 5)
    tmf = differentials({k: [(1, None, 3, 1)], t: [(1, 3, None, None)]})
    assert equations(unit(tmf, {k: 1, t: 1}), 3, {k: 1, t: 1}) == [0b11]
    assert equations(unit(tmf, {k: 1, t: None}), 3, {k: 1, t: 1}) == []


def test_a_longer_differential_of_tmf_that_the_sphere_cannot_follow() -> None:
    """d_0 i^2: tmf has a d_4, the sphere has no class for its value, so d_3 is not zero in the sphere."""
    k, t3, t4 = (10, 2), (9, 5), (9, 6)
    tmf = differentials({k: [(1, None, 4, 1)], t4: [(1, 4, None, None)]})
    u = unit(tmf, {k: 1, t3: 0, t4: 1})
    assert equations(u, 3, {k: 1, t3: 1}) == [0b11]
    assert equations(u, 3, {k: 1, t3: 1, t4: 1}) == []  # d_4 is possible


def test_what_maps_to_a_class_with_a_differential_does_not_survive() -> None:
    """The rank of (d_2, phi modulo the classes of tmf without a known differential)."""
    k = (10, 3)
    m: list[tm.Monomial] = [(0,), (1,), (2,)]
    tmf = object.__new__(tm.Tmf)
    tmf.basis = {k: m}
    tmf.index = {x: i for i, x in enumerate(m)}
    # e_0 is hit, e_1 has a d_4, of e_2 the table knows only that it has some differential
    tmf.rows = {k: [(1, 2, None, None), (2, None, 4, 1), (4, None, 5, None)]}
    u = object.__new__(tm.UnitMap)
    u.tmf = tmf
    u.at = {k: tm.Echelon()}
    for x, value in ((1, {m[0]}), (2, {m[1]}), (4, {m[0], m[1]}), (8, {m[2]})):
        u.at[k].add(x, frozenset(value))
    u.b = SimpleNamespace(d2={})
    assert u.stopped(k) == 1
    u.b = SimpleNamespace(d2={k: {2: 1}})
    assert u.stopped(k) == 2
    assert u.stopped((11, 3)) == 0


def test_a_source_beside_an_undetermined_class_may_survive() -> None:
    """z is undetermined from E_3 on: if d_4(z) = d_4(s), then z + s is permanent, so s is not counted; a d_2 is."""
    k = (10, 3)
    m: list[tm.Monomial] = [(0,), (1,), (2,)]
    tmf = object.__new__(tm.Tmf)
    tmf.basis = {k: m}
    tmf.index = {x: i for i, x in enumerate(m)}
    tmf.rows = {k: [(1, None, 3, None), (2, None, 4, 1), (4, None, 2, 1)]}
    u = object.__new__(tm.UnitMap)
    u.tmf = tmf
    u.at = {k: tm.Echelon()}
    for i, x in enumerate(m):
        u.at[k].add(1 << i, frozenset({x}))
    u.b = SimpleNamespace(d2={})
    assert u.stopped(k) == 1
