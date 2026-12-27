"""What a value keeps when an isomorphism rule or a constant sheaf carries it, which value a cell shows first
(`atlas.model`)."""

from __future__ import annotations

import itertools
from typing import Any

import pytest
from atlas import terms as T
from atlas.model import Atlas
from conftest import minimal
from test_model_properties import AT2, candidate


def iso(atlas: str, where: str, *between: Any, **kw: Any) -> dict[str, Any]:
    d = minimal()
    d["rules"].append(
        {
            **d["rules"][0],
            "id": "iso",
            "atlas": atlas,
            "kind": "isomorphism",
            "where": where,
            "between": list(between),
            "base": {"id": "integral" if atlas == "cl" else "perfect_field"},
            **kw,
        }
    )
    return d


def carried(d: dict[str, Any]) -> list[Any]:
    A = Atlas(d)
    return [c for c in A.candidates() if c.origin_id == "iso"]


# ---- along an isomorphism ------------------------------------------------------------------


@pytest.mark.parametrize("plain, zero", [("Z/2", False), ("0", True)])
def test_a_value_carried_as_it_stands_stays_what_it_is(
    plain: str, zero: bool
) -> None:
    d = iso("cl", "i == 5", {"n": 4}, {"n": 5})
    d["tables"][0]["cells"][1]["value"] = {"latex": plain, "plain": plain}
    (c,) = carried(d)
    assert (c.target, c.plain, c.zero) == ({"n": 5}, plain, zero)


def test_a_group_that_the_completion_kills_arrives_as_zero() -> None:
    d = iso("cl", "i == 5", {"n": 4}, {"n": 5}, localization=dict(AT2 or {}))
    d["tables"][0]["cells"][1]["value"] = {"latex": "Z/3", "plain": "Z/3"}
    (c,) = carried(d)
    assert (c.plain, c.zero, c.localization) == ("0", True, AT2)


def test_a_sheaf_stays_a_sheaf_along_an_isomorphism() -> None:
    d = iso("mot", "a == 3 and b == 2", {"p": 3, "q": 2}, {"p": 4, "q": 2})
    d["families"] = []
    (c,) = carried(d)
    assert (c.target, c.sheaf) == ({"p": 4, "q": 2}, "GW")


@pytest.mark.parametrize("loc", [None, AT2])
def test_what_is_known_of_an_open_group_goes_along_unless_localized(
    loc: dict[str, Any] | None,
) -> None:
    extra = {"localization": dict(loc)} if loc else {}
    d = iso("cl", "i == 5", {"n": 4}, {"n": 5}, **extra)
    d["tables"][0]["cells"][1]["value"] = {
        "latex": "?",
        "plain": "?",
        "bounds": {"nonzero": True},
    }
    got = [c.bounds for c in carried(d)]
    # "not zero" of the whole group says nothing of its completion
    assert got == [{"nonzero": True}] if loc is None else not any(got)


# ---- a constant sheaf ----------------------------------------------------------------------


def with_constant() -> dict[str, Any]:
    d = minimal()
    d["vocabularies"]["sheaves"].append(
        {
            "id": "ZZ",
            "latex": "\\mathbb{Z}",
            "plain": "Z",
            "indexed": False,
            "constant": True,
        }
    )
    d["entries"][0]["value"] = {"sheaf": "ZZ"}
    return d


def test_a_constant_sheaf_has_the_same_sections_over_every_field() -> None:
    A = Atlas(with_constant())
    assert A.value_term({"sheaf": "ZZ"}) == T.Int()
    (c,) = [c for c in A.candidates() if c.origin_id == "deg"]
    assert c.term == T.Int()
    for base in ("perfect_field", "C"):
        s = A.sections_value(c, base)
        assert s and (s["plain"], s["origin"]) == ("Z", "constant")


def test_a_sheaf_with_an_index_is_read_with_it() -> None:
    A = Atlas(minimal())
    assert A.value_term({"sheaf": "GW"}) == T.Sym("GW")
    assert A.value_term({"sheaf": "KMW", "index": 2}) == T.Sym("KMW", (2,))
    assert A.value_term({"sheaf": "KMW", "index": "q - b"}) == T.Sym(
        "KMW", ("q - b",)
    )


def test_an_evaluation_holds_only_for_the_degrees_it_names() -> None:
    d = minimal()
    d["vocabularies"]["sheaves"][0]["evaluations"] = [
        {
            "base": "C",
            "when": "n == 2",
            "latex": "D",
            "plain": "D",
            "verification": {"level": "unverified"},
        }
    ]
    A = Atlas(d)
    of = [candidate(0, atlas="mot", sheaf="KMW", n=n) for n in (2, 3)]
    got = [(A.sections_value(c, "C") or {})["origin"] for c in of]
    assert got == ["evaluation", "formal"]


# ---- which value stands first --------------------------------------------------------------


def test_the_values_of_a_cell_stand_in_their_order_however_they_come() -> None:
    best_first = [
        candidate(0),
        candidate(1, status="announced"),
        candidate(2, origin="family"),
        candidate(3, plain="?", latex="?"),
        candidate(4, localization=AT2),
        candidate(5, localization=AT2, plain="?", latex="?"),
    ]
    want = [c.origin_id for c in best_first]
    for order in itertools.permutations(best_first):
        (slot,) = Atlas.resolve(list(order)).values()
        assert [c.origin_id for c in slot["cands"]] == want
        assert slot["pick"] == {"integral": 0}
