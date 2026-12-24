"""Hidden extensions across tau (`tau_extensions.py`) on made-up pages: each condition has a case where it matters."""

from __future__ import annotations

from types import SimpleNamespace
from typing import Any

import cofibre_transport as ct
import pytest
import tau_extensions as te
from cofibre_transport import Trideg
from complex_transport import Sphere, Unknown, span
from proof_trace import Ledger
from test_cofibre_transport import Y1, X, small_ext

# the order of the exact sequence: Z -tau-> Y -i-> C -p-> Z one stem lower
Z, Y, C = ("Z", 9, 4), ("Y", 9, 6), ("C", 9, 8)


def forced(sizes: dict[te.Node, int | None]) -> list[tuple[te.Node, te.Node]]:
    graph = te.Pairing(sizes)
    out = []
    for part in graph.parts():
        assert graph.possible(part)
        out += graph.forced(part)
    return out


def test_two_left_over_classes_cancel() -> None:
    assert forced({Z: 1, Y: 1}) == [(Z, Y)]


def test_with_a_choice_nothing_is_forced() -> None:
    assert forced({Z: 1, Y: 1, ("Z", 9, 3): 1, ("Y", 9, 7): 1}) == []


def test_a_place_that_is_not_known_can_take_anything() -> None:
    assert forced({Z: 1, Y: 1, ("Y", 9, 7): None, ("Z", 9, 3): None}) == []
    # but not what lies in a lower filtration
    assert forced({Z: 1, Y: 1, ("Y", 9, 4): None}) == [(Z, Y)]


@pytest.mark.parametrize(
    "sizes",
    [
        {Z: 1},
        {Z: 1, ("Y", 9, 4): 1},  # tau raises the filtration
        {Z: 1, ("Y", 8, 6): 1},  # and keeps the stem
        {Z: 2, Y: 1},
        {C: 1, ("Z", 8, 9): 1},  # p raises it by one on E_infinity already
    ],
)
def test_what_cannot_cancel_is_a_contradiction(
    sizes: dict[te.Node, int | None],
) -> None:
    graph = te.Pairing(sizes)
    assert not all(graph.possible(part) for part in graph.parts())


def test_the_three_maps() -> None:
    assert forced({Y: 1, C: 1}) == [(Y, C)]
    assert forced({C: 1, ("Z", 8, 10): 1}) == [(C, ("Z", 8, 10))]


def test_a_kernel_and_a_normal_form() -> None:
    assert te.kernel([1, 2, 4], [1, 1, 0]) == [3, 4]
    hits = span([0b110, 0b011])
    assert te.normal(hits, 0b101) == 0
    assert te.normal(hits, 0b100) == te.normal(hits, 0b010) != 0


def test_a_sum_of_two_classes_that_die_together_may_live_longer() -> None:
    """tau^2 d_0 e_0 may support only d_3, h_0^7 h_5 supports d_3; their sum supports d_4."""
    fate = te.Fate(dying=[(2, 3, 1)], open=[(1, {3})])
    assert te.with_sums(fate, 6).open == [(1, {3, 4, 5, 6})]
    apart = te.Fate(dying=[(2, 4, 1)], open=[(1, {3})])
    assert te.with_sums(apart, 6).open == [(1, {3})]
    two = te.Fate(open=[(1, {3}), (2, {3, 5})])
    assert [q for _, q in te.with_sums(two, 6).open] == [{3, 4, 5, 6}] * 2


# squares, on pages with one class in each degree

A: Trideg = (20, 4, 12)
WEIGHT = {"tau": -1, "2": 0, "eta": 1}


def plus(deg: Trideg, m: str, more: int = 0) -> Trideg:
    n, f, w = te.SHIFT[m]
    return deg[0] + n, deg[1] + f + more, deg[2] + w


class Named(te.Extensions):
    def name(self, x: te.Place) -> str:
        return ".".join(map(str, x[0]))


def world(
    degrees: list[Trideg],
    products: dict[tuple[str, Trideg], int],
    unknown: tuple[Trideg, ...] = (),
) -> te.Extensions:
    """`products`: those that are not zero in Ext."""

    def page(deg: Trideg) -> te.Page | None:
        if deg in unknown:
            return None
        return te.Page([1]) if deg in degrees else te.EMPTY

    def times(m: str, deg: Trideg, v: int) -> te.Place:
        if (m, deg) in products and products[m, deg] < 0:
            raise Unknown("a product")
        return plus(deg, m), v if (m, deg) in products else 0

    s = SimpleNamespace(basis=lambda d: [d] if d in degrees else [])
    inf: Any = SimpleNamespace(
        s=s, page=page, times=times, last=60, out=Ledger()
    )
    return Named(inf)


def known(
    x: te.Extensions, m: str, a: Trideg, b: Trideg, every: bool = True
) -> None:
    x.add(
        te.Extension(m, (a, 1), ((b, 1),), every, "exactness", frozenset({7}))
    )


B = plus(A, "tau", 2)  # tau a, hidden
V = plus(A, "eta")  # eta a, in Ext
END = plus(V, "tau", 3)  # tau eta a, hidden


def test_an_extension_is_carried_across_tau() -> None:
    x = world([A, B, V, END], {("eta", A): 1})
    known(x, "tau", A, B)
    known(x, "tau", V, END)
    assert x.square((A, 1), "tau", "eta")
    found = x.known["eta", (B, 1)]
    assert found.targets == ((END, 1),)
    assert found.every
    assert found.premises == {7}


def test_a_class_between_them_leaves_it_to_some_elements() -> None:
    between = plus(B, "tau")[0], B[1] + 1, B[2]
    x = world([A, B, V, END, between], {("eta", A): 1})
    known(x, "tau", A, B)
    known(x, "tau", V, END)
    x.square((A, 1), "tau", "eta")
    assert not x.known["eta", (B, 1)].every


@pytest.mark.parametrize("weak", ["first", "second"])
def test_a_value_for_some_elements_carries_nothing(weak: str) -> None:
    x = world([A, B, V, END], {("eta", A): 1})
    known(x, "tau", A, B, weak != "first")
    known(x, "tau", V, END, weak != "second")
    assert not x.square((A, 1), "tau", "eta")
    assert ("eta", (B, 1)) not in x.known


W = plus(A, "eta", 2)  # where eta a may be
TOP = plus(W, "tau")


def test_an_extension_is_divided_by_tau() -> None:
    """tau a is b in Ext, eta b is TOP: so eta a is not zero, and W is the only class that can detect it."""
    b = plus(A, "tau")
    x = world([A, b, W, TOP], {("tau", A): 1, ("tau", W): 1})
    known(x, "eta", b, TOP)
    assert x.square((A, 1), "tau", "eta")
    assert x.known["eta", (A, 1)].targets == ((W, 1),)


def test_a_class_with_another_multiple_is_no_candidate_and_an_open_degree_stops_it() -> (
    None
):
    b, other = plus(A, "tau"), plus(A, "eta", 1)
    products = {("tau", A): 1, ("tau", W): 1, ("tau", other): 1}
    degrees = [A, b, W, TOP, other, plus(other, "tau")]
    x = world(degrees, products)
    known(x, "eta", b, TOP)
    assert x.square((A, 1), "tau", "eta")
    assert x.known["eta", (A, 1)].targets == ((W, 1),)
    x = world(degrees, products, unknown=(other,))
    known(x, "eta", b, TOP)
    assert not x.square((A, 1), "tau", "eta")


def test_an_unknown_product_is_not_zero() -> None:
    b = plus(A, "tau")
    x = world([A, b, W, TOP], {("tau", A): 1, ("tau", W): 1, ("eta", A): -1})
    known(x, "eta", b, TOP)
    assert not x.square((A, 1), "tau", "eta")
    assert ("eta", (A, 1)) not in x.known


def test_no_class_to_detect_a_product_is_a_conflict() -> None:
    b = plus(A, "tau")
    x = world([A, b, TOP], {("tau", A): 1})
    known(x, "eta", b, TOP)
    assert not x.square((A, 1), "tau", "eta")
    assert [ids for _, ids in x.conflicts] == [{7}]


def test_two_values_are_a_conflict_and_the_first_stays() -> None:
    x = world([], {})
    known(x, "eta", A, W)
    known(x, "eta", A, V)
    assert len(x.conflicts) == 1
    assert x.known["eta", (A, 1)].targets == ((W, 1),)


def test_the_two_ways_round_a_square_must_agree() -> None:
    other = plus(V, "tau", 1)
    x = world([A, B, V, END, other], {("eta", A): 1})
    known(x, "tau", A, B)
    known(x, "tau", V, END)
    known(x, "eta", B, other)
    assert not x.square((A, 1), "tau", "eta")
    assert len(x.conflicts) == 1


def test_the_multiples_that_the_ledger_does_not_list() -> None:
    """d_2(x) = t: tau x supports d_2 if tau t is not zero, and else nothing up to d_2."""
    ext = small_ext((X, 5, None), (Y1, 5, 2))
    for g, last in ((X, 2), (Y1, 1)):
        for j in range(1, last + 1):
            deg = g[0], g[1], 5 - j
            if (g, j) not in ext.index:
                ext.index[g, j] = deg, len(ext.basis[deg])
                ext.basis[deg].append((g, j))
    sphere = Sphere(ext, ct.Cofibre(), ct.Maps())
    out = Ledger()
    out[X, 0] = ct.Verdict("dies", "B1!", "d_2(x) = 9.4.0")
    out[Y1, 0] = out[Y1, 1] = ct.Verdict("survives", "D")
    sphere.know(out, 30)
    inf = te.Infinity(sphere, out, 30)
    assert inf.fate((10, 2, 4)).dying == [(1, 2, 1)]
    assert inf.fate((10, 2, 3)) == te.Fate(open=[(1, set(range(3, 13)))])
    out[X, 1] = ct.Verdict("open", "-")  # listed, so the ledger has the word
    assert inf.multiple((X, 1)) is None
