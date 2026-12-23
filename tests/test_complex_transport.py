"""Rule M on a made-up sphere: the tables of the small complexes are not in the repository.

The sphere has e in (10, 2) with h_0 e = 0, w' in (9, 4) and u = h_0 w' with tau u = 0. In the cofibre of tau p(v) = u.
In the cofibre of 2 the lift z of e has d_2(z) = j(v) modulo tau, which says d_2(e) = tau w'.
"""

from __future__ import annotations

from collections import Counter
from pathlib import Path

import cofibre_transport as ct
import complex_transport as cx
import pytest

E, W, U, T = (10, 2, 0), (9, 4, 0), (9, 5, 0), (10, 4, 0)
OPEN = ct.Verdict("open", "B2-", "", "2,3")


def sphere(extra: bool = False) -> cx.Sphere:
    ext, co, maps = ct.Ext(), ct.Cofibre(), ct.Maps()
    gens = [(E, 5, None), (W, 6, None), (U, 6, 1)]
    if extra:  # a class whose tau-multiple is where d_2(z) lies
        gens.append((T, 6, None))
    for g, w, t in gens:
        ext.weight[g], ext.torsion[g] = w, t
        ext.by_bidegree[g[0], g[1]].append(g)
        for h in range(3):
            ext.products[h, g] = []
    ext.products[0, W] = [(U, 0)]
    for g, w, _ in gens:
        deg = (g[0], g[1], w)
        co.basis[deg].append("0")
        maps.bottom[g] = (deg, 1)
    co.basis[10, 4, 5].append("0")
    maps.top["10.4.5.0"] = ((9, 5, 6), 1)
    co.basis[20, 0, 0].append("0")  # the tables reach this far
    co.vec = lambda deg, cell: (
        None
        if cell == "?"
        else sum(
            1 << co.basis[deg].index(x) for x in cell.split("+") if x != "-"
        )
    )
    return cx.Sphere(ext, co, maps)


HEADS = {
    "classes": "index,cell,name",
    "bottom": "generator,image",
    "top": "class,image",
    "differentials": "page,source,target",
    "permanent": "class,zero_through",
    "degrees": "differentials",
}


def complex_of_2(
    tmp_path: Path, s: cx.Sphere, differential: str | None, **more: list[str]
) -> cx.Complex:
    """z over e in (11, 2, 5) and j(v) in (10, 4, 5)."""
    tables = {
        "classes": ["11,2,5,0,top,0", "10,4,5,0,bottom,0"],
        "bottom": ["10,4,5,0,0"],
        "top": ["11,2,5,0,0", "10,4,5,0,-"],
        "differentials": [differential] if differential else [],
        "permanent": ["10,4,5,0,all"]
        + ([] if differential else ["11,2,5,0,all"]),
        "degrees": ["11,2,5,complete", "10,4,5,complete", "20,0,0,complete"],
    }
    (tmp_path / "C2").mkdir()
    for name, lines in (tables | more).items():
        head = "stem,filtration,weight," + HEADS[name]
        (tmp_path / "C2" / f"{name}.csv").write_text(
            "\n".join([head, *lines]) + "\n"
        )
    return cx.Complex(tmp_path, "C2", s)


def rule(s: cx.Sphere, *complexes: cx.Complex) -> cx.RuleM:
    out = object.__new__(cx.RuleM)
    out.sphere, out.complexes = s, list(complexes)
    out.tally, out.checked = Counter(), False
    out.mortal, out.homotopy = {}, None
    return out


def test_a_differential_into_the_bottom_cell_is_a_tau_multiple(
    tmp_path: Path,
) -> None:
    s = sphere()
    m = complex_of_2(tmp_path, s, "11,2,5,2,0,0")
    assert m.study((E, 0), [2, 3]) == {2: {1}}
    out = {(E, 0): OPEN}
    assert rule(s, m).apply(out, 20) == 1
    assert (out[E, 0].status, out[E, 0].detail) == (
        "dies",
        "d_2(x) = 9.4.0*tau^1",
    )


def test_a_permanent_lift_makes_the_class_permanent(tmp_path: Path) -> None:
    s = sphere()
    m = complex_of_2(tmp_path, s, None)
    # W' = tau w'' with h_0 w'' = 0 stays possible in general; here there is none
    assert m.study((E, 0), [2, 3]) == {2: {0}, 3: {0}}
    out = {(E, 0): OPEN}
    assert rule(s, m).apply(out, 20) == 1
    assert out[E, 0].status == "survives"


def test_a_lift_may_die_unseen_modulo_tau(tmp_path: Path) -> None:
    """d_2(z) = j(tau t) is zero modulo tau; so after page 2 nothing is known, and d_3(e) stays possible."""
    s = sphere(extra=True)
    m = complex_of_2(tmp_path, s, None)
    assert m.study((E, 0), [2, 3]) == {2: {0}}


def test_a_class_that_does_not_lift_or_lies_too_high_is_left_out(
    tmp_path: Path,
) -> None:
    s = sphere()
    m = complex_of_2(tmp_path, s, None)
    assert m.study((W, 0), [2]) is None  # h_0 w' = u
    m.last = 10
    assert m.study((E, 0), [2]) is None


@pytest.mark.parametrize(
    "more",
    [
        {"degrees": ["11,2,5,unknown", "20,0,0,complete"]},
        {"bottom": ["10,4,5,0,?"]},
        {"permanent": ["10,4,5,0,all"]},  # no row for the lift
    ],
)
def test_what_the_tables_leave_open_is_not_zero(
    tmp_path: Path, more: dict[str, list[str]]
) -> None:
    s = sphere()
    m = complex_of_2(tmp_path, s, None, **more)
    with pytest.raises(cx.Unknown):
        m.study((E, 0), [2, 3])
    out = {(E, 0): OPEN}
    assert rule(s, m).apply(out, 20) == 0
    # d_2 stays possible; on page 3 there is nothing to hit
    assert (out[E, 0].status, out[E, 0].pages) == ("open", "2")


def test_a_known_verdict_that_the_rule_denies_stops_the_program(
    tmp_path: Path,
) -> None:
    s = sphere()
    m = complex_of_2(tmp_path, s, "11,2,5,2,0,0")
    out = {(E, 0): ct.Verdict("survives", "B2")}
    with pytest.raises(ArithmeticError):
        rule(s, m).apply(out, 20)


def test_no_value_on_a_later_page_means_an_earlier_death(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """If d_2(e) may be nonzero, an empty page 3 excludes neither the lift nor the class."""
    s = sphere()
    m = complex_of_2(tmp_path, s, None)
    monkeypatch.setattr(m, "survives", lambda deg, page: True)
    values = {2: {0, 1}, 3: set[int]()}
    monkeypatch.setattr(m, "values", lambda v, deg, page: values[page])
    assert m.study((E, 0), [2, 3]) == values
    out = {(E, 0): OPEN}
    rule(s, m).apply(out, 20)
    assert (out[E, 0].status, out[E, 0].pages) == ("open", "2")
    values[2] = {0}
    with pytest.raises(ArithmeticError):
        m.study((E, 0), [2, 3])


def test_a_class_known_up_to_a_page_speaks_up_to_that_page(
    tmp_path: Path,
) -> None:
    s = sphere()
    m = complex_of_2(
        tmp_path,
        s,
        None,
        permanent=["10,4,5,0,all", "11,2,5,0,2"],
        degrees=["11,2,5,h1", "10,4,5,complete", "20,0,0,complete"],
    )
    assert m.study((E, 0), [2, 3]) == {2: {0}}
    # its unknown d_3 may hit something, which matters from page 4 on
    assert m.boundaries((10, 5, 5), 3) == {0}
    with pytest.raises(cx.Unknown):
        m.boundaries((10, 5, 5), 4)


def test_a_target_that_may_be_hit_is_not_zero(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Whether a shorter differential hits the value of d_3(e) is open, so d_3 stays possible."""
    s = sphere()
    m = complex_of_2(tmp_path, s, None)
    monkeypatch.setattr(m, "survives", lambda deg, page: True)
    monkeypatch.setattr(
        m, "values", lambda v, deg, page: {0} if page == 2 else {1}
    )
    monkeypatch.setattr(s.ext, "nonzero", lambda deg: True)
    monkeypatch.setattr(
        s, "targets", lambda deg, page: cx.span([1] if page == 3 else [])
    )
    # the classes here are made up, so rule K has nothing to look at
    monkeypatch.setattr(s, "candidates", lambda e, deg, page, given: given)
    monkeypatch.setattr(s, "proved", lambda deg, page: cx.span([]))
    found = rule(s, m).decide((E, 0), OPEN)
    assert found is not None and (found.status, found.pages) == ("open", "3")
    monkeypatch.setattr(s, "proved", lambda deg, page: cx.span([1]))
    found = rule(s, m).decide((E, 0), OPEN)
    assert found is not None and found.status == "survives"
