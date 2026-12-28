"""`scripts/tables/ext_pages.py` on small made-up pages: the program itself needs published data that are not in the repository."""

from __future__ import annotations

from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import ext_pages as ep
import pytest
from ext_bounds import Quotient

X, Y, P = (10, 2), (9, 6), (4, 1)
XP, YP = (14, 3), (13, 7)


def page(
    products: dict[Any, int], bidegrees: list[Any], r: int = 4
) -> ep.Pages:
    """One class in each bidegree, the unit in (0, 0), and the products given."""
    pages = object.__new__(ep.Pages)

    def mul2(a: Any, x: int, b: Any, y: int) -> int:
        if not x or not y:
            return 0
        if a == (0, 0) or b == (0, 0):
            return 1
        return products.get((a, b), products.get((b, a), 0))

    everything = [(0, 0), *bidegrees]
    pages.b = SimpleNamespace(mul2=mul2, dim=dict.fromkeys(everything, 1))
    pages.chart, pages.seed, pages.extra = None, 0, None
    pages.r, pages.top = r, 40
    pages.E = {k: Quotient([1], []) for k in everything}
    pages.im = {k: [] for k in everything}
    pages.unknown, pages.D, pages.rank = set(), {}, Counter()
    return pages


def chart(classes: dict[Any, int], rank: dict[Any, int]) -> Any:
    out = object.__new__(ep.Chart)
    out.classes, out.rank = Counter(classes), Counter(rank)
    return out


def test_a_product_carries_a_differential() -> None:
    p = page({(X, P): 1, (Y, P): 1}, [X, Y, P, XP, YP])
    p.chart, p.seed = chart({X: 1}, {(X, 4): 1}), 10
    p.solve()
    assert p.D[X] == [1] and p.D[XP] == [1]
    p.advance()
    assert set(p.E) == {(0, 0), P} and not p.unknown


def test_without_a_known_differential_nothing_is_claimed() -> None:
    p = page({(X, P): 1, (Y, P): 1}, [X, Y, P, XP, YP])
    p.solve()
    assert p.D[X] is None and p.D[XP] is None and not +p.rank
    p.advance()
    assert p.unknown == {X, Y, XP, YP}


def test_an_unknown_target_gives_no_equation() -> None:
    p = page({(X, P): 1, (Y, P): 1}, [X, Y, P, XP, YP])
    p.chart, p.seed = chart({X: 1}, {(X, 4): 1}), 10
    del p.E[YP]
    p.unknown = {YP}
    p.solve()
    assert XP not in p.D
    p.advance()
    assert {XP, YP} <= p.unknown


def test_the_chart_is_not_used_where_the_pages_disagree_or_the_source_is_disputed(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    p = page({}, [X, Y])
    p.chart, p.seed = chart({X: 2}, {(X, 4): 1}), 10
    p.solve()
    assert p.D[X] is None
    p.chart = chart({X: 1}, {(X, 4): 1})
    monkeypatch.setattr(ep, "DISPUTED", frozenset({X}))
    p.solve()
    assert p.D[X] is None


def test_a_contradiction_stops_the_program() -> None:
    p = page({(X, P): 1, (Y, P): 1}, [X, Y, P, XP, YP])
    p.chart = chart({X: 1, XP: 1}, {(X, 4): 1})
    p.seed = 14  # says d_4(X) is not zero and d_4(X P) is
    with pytest.raises(ArithmeticError):
        p.solve()


def test_the_ledger_page_of_rule_c_is_not_the_classical_one(
    tmp_path: Path,
) -> None:
    path = tmp_path / "ledger.csv"
    path.write_text(
        "stem,filtration,rule,detail,classical\n"
        "64,14,C,d_3(x) = 63.17.0*tau^2,dies\n"
        "64,14,C+P,d_3(x) = 63.17.0*tau^2,dies\n"
        "31,8,H,d_3(x) = 30.11.0,dies\n"
    )
    assert ep.Ledger(path).found == {((31, 8), 3)}


def test_the_largest_subspace_without_a_vector() -> None:
    assert ep.largest_without(3, set()) == 3
    assert ep.largest_without(2, {1}) == 1
    # x and y die, x + y is open: the sum may be permanent
    assert ep.largest_without(2, {1, 2}) == 1
    assert ep.largest_without(2, {1, 2, 3}) == 0
    # the vectors outside a plane
    assert ep.largest_without(3, {4, 5, 6, 7}) == 2


def test_only_the_least_weight_of_the_stem_counts(tmp_path: Path) -> None:
    path = tmp_path / "classes.csv"
    path.write_text(
        "stem,filtration,weight,vector,status\n"
        "10,2,4,1,survives\n"  # x in the weight where Ext is classical
        "10,2,5,1,dies\n"  # a higher weight: a target there may be tau-torsion
        "10,3,4,1,dies\n10,3,4,2,dies\n10,3,4,3,open\n"
        "10,4,5,1,dies\n"  # only tau-torsion lives here
    )
    assert ep.stopped(path) == {(10, 2): (1, 0), (10, 3): (2, 1)}
