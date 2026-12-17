"""Comparing two values (scripts/atlas/compare.py): free text, localizations, cell symbols. What a conflict in the atlas
is (W063, W068, E080 ...) rests on these answers."""

from __future__ import annotations

from typing import Any

import pytest
from atlas import terms as T
from atlas.compare import (
    cell_resolver,
    compare_loc_terms,
    compare_values,
    localized_differs,
)
from atlas.model import Atlas
from conftest import minimal

AT2 = {"kind": "completion", "at": 2}
AT3 = {"kind": "completion", "at": 3}


def small(**symbol: Any) -> Atlas:
    d = minimal()
    if symbol:
        d["vocabularies"]["symbols"] = [
            {"plain": "pi_#0", "latex": "\\pi_{#0}", "role": "group", **symbol}
        ]
    return Atlas(d)


@pytest.mark.parametrize(
    ("a", "b", "how"),
    [
        ("some group", "some  group", "equal"),
        ("some group", "another group", "different"),
        ("some group", "Z/2", "different"),
        ("Z/2 + Z/3", "Z/6", "equal"),
        ("Z/2", "Z/4", "different"),
    ],
)
def test_values_compare_as_groups_or_else_as_text(
    a: str, b: str, how: str
) -> None:
    A = small()
    for x, y in ((a, b), (b, a)):
        assert compare_values(A, A.plain_term(x), x, A.plain_term(y), y) == how


@pytest.mark.parametrize(
    ("a", "la", "b", "lb", "at", "how"),
    [
        # one of them completed: the integral one is completed first
        ("Z/24", None, "Z/8", AT2, None, "equal"),
        ("Z/24", None, "Z/4", AT2, None, "different"),
        ("Z/24", None, "Z/3", AT3, None, "equal"),
        # both alike: as they stand, free text too
        ("Z/8", AT2, "Z/8", AT2, None, "equal"),
        ("Z/8", AT2, "Z/4", AT2, None, "different"),
        ("some group", AT2, "some group", AT2, None, "equal"),
        # nothing to say
        ("Z/8", AT2, "Z/3", AT3, None, "skip"),
        ("some group", None, "Z/8", AT2, None, "skip"),
        ("Z/8", AT2, "some group", None, None, "skip"),
        # a map rule that holds after completion at 2
        ("Z/24", None, "Z/8", None, AT2, "equal"),
        ("Z/8", AT2, "Z/24", None, AT2, "equal"),
        ("Z/24", None, "Z/12", None, AT2, "different"),
        ("some group", AT2, "some group", AT2, AT2, "equal"),
        ("Z/3", AT3, "Z/8", None, AT2, "skip"),
    ],
)
def test_localized_values(
    a: str, la: Any, b: str, lb: Any, at: Any, how: str
) -> None:
    A = small()
    ta, tb = A.plain_term(a), A.plain_term(b)
    assert compare_loc_terms(A, ta, a, la, tb, b, lb, at=at) == how
    assert compare_loc_terms(A, tb, b, lb, ta, a, la, at=at) == how


def test_each_side_is_read_with_its_own_symbols() -> None:
    """A map compares values over two bases, where a cell symbol may stand for two groups."""
    A = small(id="cl", cell={"atlas": "cls", "source": {"k": "#0"}})
    t = A.plain_term("pi_3")
    assert t is not None

    def said(plain: str) -> T.Resolver:
        return lambda _: T.parse(plain, A.voc)

    z2, z4 = said("Z/2"), said("Z/4")
    assert compare_values(A, t, "", t, "", z2, z4) == "different"
    assert compare_values(A, t, "", t, "", z2, z2) == "equal"
    # with one reading it is used for both
    assert compare_values(A, t, "", t, "", z2) == "equal"


def test_a_cell_symbol_is_the_value_of_its_cell() -> None:
    d = minimal()
    d["vocabularies"]["symbols"] = [
        {
            "id": "cl",
            "plain": "pi_{#0,#1}",
            "latex": "\\pi_{#0,#1}",
            "role": "group",
            "cell": {
                "atlas": "cl",
                "target": {"n": "#1"},
                "source": {"i": "#0"},
            },
        }
    ]
    A = Atlas(d)
    res = cell_resolver(A, A.resolve(A.candidates()), "C")
    # the classical atlas is not over C: its own base is read (the table's pi_5(S^4) = Z/2)
    got = res(T.Sym("cl", (5, 4)))
    assert got == T.Quot(T.Int(), 2)
    assert res(T.Sym("cl", (6, 4))) is None  # a cell without a value
    for bad in ((5,), (5, "n")):  # no second slot; a slot that is no number
        with pytest.raises(T.TermError, match="is not a number"):
            res(T.Sym("cl", bad))


def test_inverting_an_unknown_characteristic_says_nothing() -> None:
    """Over a base without a fixed characteristic a value with it inverted is not compared, and the next base is."""
    d = minimal()
    bases = d["vocabularies"]["bases"]
    bases.append(
        {
            "id": "z_char3",
            "label": "char 3",
            "symbol": "k",
            "properties": ["field", "perfect"],
            "characteristic": 3,
            "specializes": ["perfect_field"],
        }
    )
    d["atlases"][0]["bases"] = ["perfect_field", "z_char3"]
    inverted = {"kind": "inversion", "at": "char"}
    e = d["entries"][0]
    e.update(implications=[], value={"latex": "\\mathbb{Z}/3", "plain": "Z/3"})
    d["entries"].append(
        {
            **e,
            "id": "other",
            "localization": inverted,
            "value": {"latex": "\\mathbb{Z}/3", "plain": "Z/3"},
        }
    )
    A = Atlas(d)
    ca, cb = (c for c in A.candidates() if c.origin == "entry")
    assert {"perfect_field", "z_char3"} <= set(ca.bases) & set(cb.bases)
    # Z/3 with 3 inverted is 0
    assert localized_differs(A, ca, cb)
