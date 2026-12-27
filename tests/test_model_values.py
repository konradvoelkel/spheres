"""What a value keeps when an isomorphism rule or a constant sheaf carries it, which value a cell shows first
(`atlas.model`)."""

from __future__ import annotations

import itertools
from typing import Any

import pytest
from atlas import terms as T
from atlas.kinds import INFTY, cell_key
from atlas.model import Atlas
from conftest import CHECKED, minimal
from test_base_rules import base_rule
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


def test_a_cell_of_a_family_of_sheaves_carries_its_own_index() -> None:
    cands = {
        c.key: c for c in Atlas(minimal()).candidates() if c.origin_id == "line"
    }
    at = cell_key({"p": 5, "q": 3}, {"a": 3, "b": 1})
    assert (cands[at].plain, cands[at].n) == ("K^MW_2", 2)
    assert cands[at].term == T.Sym("KMW", (2,))
    # in degree 0 the sheaf has a name of its own, without an index
    zero = cell_key({"p": 5, "q": 3}, {"a": 5, "b": 3})
    assert (cands[zero].plain, cands[zero].term) == ("GW", T.Sym("GW"))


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


# ---- groups: the row of the stable group, and sums of classical groups ------------------------


def with_group(kind: str, base: str) -> dict[str, Any]:
    """The fixture with an atlas `G` of the homotopy of a series of groups, sizes 2 and 3, and a family of zeros in it."""
    d = minimal()
    if base not in {b["id"] for b in d["vocabularies"]["bases"]}:
        d["vocabularies"]["bases"].append(
            {"id": base, "label": base, "symbol": "", "properties": ["c2"]}
        )
    two = kind != "classical_su"  # two indices of the sphere
    d["atlases"].append(
        {
            "id": "G",
            "label": "groups",
            "kind": kind,
            "path": "g",
            "bases": [base],
            "display": {"n_min": 2, "n_max": 3, "i_min": 1, "i_max": 3}
            | ({"b_min": 0, "b_max": 0} if two else {}),
        }
    )
    d["families"] = [
        {
            **d["families"][0],
            "id": "evens",
            "atlas": "G",
            "params": ["n", "i"],
            "where": "n >= 2 and i == 2",
            "target": {"n": "n"},
            "source": {"a": "i", "b": "0"} if two else {"i": "i"},
            "base": {"id": base},
            "level": "sections",
            "value": {"latex": "0", "plain": "0"},
        }
    ]
    return d


@pytest.mark.parametrize(
    "kind, base", [("classical_su", "integral"), ("c2_spin", "C2")]
)
def test_a_family_reaches_the_row_of_the_stable_group(
    kind: str, base: str
) -> None:
    A = Atlas(with_group(kind, base))
    sizes = {t["n"] for t, _ in A.window("G")}
    assert INFTY in sizes
    got = {c.target["n"] for c in A.candidates() if c.origin_id == "evens"}
    assert got == {n for n in sizes if n >= 2}


def test_a_family_of_spheres_has_no_stable_row() -> None:
    d = minimal()
    d["families"][0] |= {
        "atlas": "cl",
        "params": ["n"],
        "where": "n >= 1",
        "target": {"n": "n"},
        "source": {"i": "n"},
        "base": {"id": "integral"},
        "level": "sections",
        "value": {"latex": "Z", "plain": "Z"},
    }
    got = [
        c.target["n"] for c in Atlas(d).candidates() if c.origin_id == "line"
    ]
    assert sorted(got) == [1, 2, 3, 4, 5, 6]


def test_a_group_with_an_involution_is_a_sum_of_classical_groups() -> None:
    d = with_group("c2_spin", "C2")
    d["families"] = []
    d["rules"].append(
        {
            **{k: d["rules"][0][k] for k in ("title", "status", "statement")},
            "id": "split",
            "atlas": "G",
            "kind": "direct_sum",
            "where": "n == 3 and a == 3 and b == 0",
            "summands": [
                {"atlas": "cl", "target": {"n": 3}, "source": {"i": "a"}},
                {"atlas": "cl", "target": {"n": 3}, "source": {"i": "a"}},
            ],
            "base": {"id": "C2"},
            "techniques": [],
            "citations": [{"ref": "Ref1", "locator": "Thm 6"}],
            "verification": dict(CHECKED),
            "added": "2026-12-27",
        }
    )
    (c,) = [c for c in Atlas(d).candidates() if c.origin == "rule_sum"]
    assert (c.atlas, c.bases) == ("G", ["C2"])
    A = Atlas(d)
    t = A.plain_term(c.plain)
    assert t and T.normalize(t, A.voc) == T.NF(rank=2)


# ---- what a base rule reads ----------------------------------------------------------------


@pytest.mark.parametrize("evaluated", [True, False])
def test_a_base_rule_reads_a_sheaf_where_its_sections_are_known(
    evaluated: bool,
) -> None:
    """GW over the field ℂ is ℤ; without that evaluation there is nothing to complete."""
    d = minimal()
    d["families"] = []
    # without the map to π_3(S^3) = ℤ, which would bring the sections by another way
    d["entries"][0] |= {"base": {"id": "C"}, "level": "sheaf"}
    d["entries"][0]["implications"] = []
    if evaluated:
        d["vocabularies"]["sheaves"][1]["evaluations"] = [
            {
                "base": "C",
                "latex": "\\mathbb{Z}",
                "plain": "Z",
                "verification": {"level": "unverified"},
            }
        ]
    d["rules"].append(base_rule())
    at = cell_key({"p": 3, "q": 2}, {"a": 3, "b": 2})
    got = [
        (c.plain, c.localization)
        for c in Atlas(d).candidates()
        if c.origin == "transport" and (c.atlas, c.key) == ("mot", at)
    ]
    assert got == ([("Z_2", AT2)] if evaluated else [])
