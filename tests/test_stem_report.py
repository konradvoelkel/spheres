"""The one-stem report: what may be named, what bounds a classical differential, and what an unlisted multiple means."""

from __future__ import annotations

import cofibre_transport as ct
import stem_report as sr


def chart(name: str, drinfo: str = "", target: str = "") -> sr.Row:
    return {"name": name, "drinfo": drinfo, "drtarget": target}


def test_the_ledgers_pages_are_read_and_all_is_not_a_list() -> None:
    assert sr.open_pages({"open_pages": "3,6,7,8"}) == [3, 6, 7, 8]
    assert sr.open_pages({"open_pages": ""}) == []
    assert sr.open_pages({}) == []
    assert sr.open_pages({"open_pages": "all"}) == []


def test_a_class_is_named_only_if_names_and_dimension_agree() -> None:
    """Filtration 17 of stem 91: two classes on E_3, one hit by a d_3 whose target the chart names."""
    e3 = {
        (91, 17): [chart("M d0 l"), chart("g^3 n")],
        (92, 14): [chart("m Q2", "3", "g^3 n")],
        (91, 18): [chart("a", "3", "b"), chart("c")],
    }
    assert sr.left_names(e3, (91, 17), 1) == ["M d0 l"]
    assert sr.left_names(e3, (91, 17), 2) == []
    assert sr.left_names(e3, (91, 18), 1) == ["c"]


def test_a_class_below_that_neither_survives_nor_supports_must_be_hit() -> None:
    e3 = {(90, 18): [chart("x", "4", "y"), chart("z")], (90, 23): [chart("u")]}
    einf = {(90, 18): [chart("z")]}
    assert sr.unexplained({18: 2, 23: 1}, e3, einf, 90) == [23]


def test_the_levels_of_the_machine_table() -> None:
    assert sr.lwx_page(9000) == ("permanent", 0)
    assert sr.lwx_page(8) == ("target", 8)
    assert sr.lwx_page(9991) == ("source", 9)


def test_the_power_of_tau_that_kills_a_target() -> None:
    ext = ct.Ext()
    ext.torsion.update({(90, 20, 2): 2, (90, 21, 2): 1, (90, 5, 0): None})
    assert sr.torsion_exponent(ext, "d_2(x) = 90.20.2") == 2
    assert sr.torsion_exponent(ext, "d_2(x) = 90.20.2*tau^1") == 1
    assert sr.torsion_exponent(ext, "d_2(x) = 90.21.2 + 90.20.2") == 2
    assert sr.torsion_exponent(ext, "d_2(x) = 90.21.2 + 90.5.0") is None
    assert sr.torsion_exponent(ext, "i(x) supports d_2 of the cofibre") is None
