"""Ext of the cofibres of 2, eta and nu from the products in the committed table, in low degrees that are known."""

from __future__ import annotations

import cofibre_transport as ct
import pytest
import small_complexes as sc


@pytest.fixture(scope="module")
def ext() -> ct.Ext:
    return ct.read_ext(ct.TABLE, 12, 10**6)


def test_the_cofibre_of_2_has_no_tower_left(ext: ct.Ext) -> None:
    m = sc.Multiplication(ext, 0)
    assert sc.classical_dimension(m, (0, 0)) == 1
    assert [sc.classical_dimension(m, (0, f)) for f in range(1, 5)] == [0] * 4
    # h_1 on the bottom cell, and its lift to the top cell
    assert sc.classical_dimension(m, (1, 1)) == 1
    assert sc.classical_dimension(m, (2, 1)) == 1


def test_the_top_cell_carries_its_weight(ext: ct.Ext) -> None:
    """h_0 on the top cell of the cofibre of eta: stem 2, filtration 1, weight 1, since h_1 h_0 = 0."""
    m = sc.Multiplication(ext, 1)
    assert sc.dimension(m, (2, 1, 1)) == 1
    assert sc.dimension(m, (2, 0, 1)) == 0  # h_1 is not zero on the unit


def test_eta_is_not_nilpotent_over_c_and_h1_dies_in_its_cofibre(
    ext: ct.Ext,
) -> None:
    m = sc.Multiplication(ext, 1)
    assert [sc.dimension(m, (f, f, f)) for f in range(1, 9)] == [0] * 8


@pytest.mark.parametrize("name", list(sc.COMPLEXES))
def test_the_weights_listed_are_all_that_matter(name: str) -> None:
    """Torsion of higher order, and torsion in the target of h, reach below the weights of the generators."""
    ext = ct.read_ext(ct.TABLE, 50, 10**6)
    m = sc.Multiplication(ext, sc.COMPLEXES[name][0])
    for n in range(47):
        for f in range(1, 26):
            listed = sc.weights(m, (n, f))
            if not listed:
                continue
            lowest = sc.dimension(m, (n, f, listed[0]))
            for k in range(1, 30):
                assert sc.dimension(m, (n, f, listed[0] - k)) == lowest
                assert sc.dimension(m, (n, f, listed[-1] + k)) == 0


def test_a_class_on_torsion_of_higher_order() -> None:
    m = sc.Multiplication(ct.read_ext(ct.TABLE, 48, 10**6), 0)
    assert 24 in sc.weights(m, (46, 12))
    assert sc.dimension(m, (46, 12, 24)) == 1
