"""Transport along maps (SPEC §4.7): sheaf values along isomorphisms of homotopy sheaves, chains of
maps up to a fixed point with a cycle guard, and no placeholder carried into the cell it names."""

from __future__ import annotations

from typing import Any

from atlas.candidates import Candidate
from atlas.kinds import cell_key
from atlas.model import Atlas
from conftest import CHECKED, minimal, real_atlas

UNCHECKED = {"level": "unverified"}


def entry(eid: str, atlas: str, t: Any, s: Any, **kw: Any) -> dict[str, Any]:
    e: dict[str, Any] = {
        "id": eid,
        "atlas": atlas,
        "title": eid,
        "source": s,
        "base": {"id": "perfect_field"},
        "level": "sections",
        "group_kind": "abelian",
        "regime": "unstable",
        "status": "proved",
        "value": {"latex": "Z/2", "plain": "Z/2"},
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 9"}],
        "verification": dict(CHECKED),
        "added": "2026-12-06",
    }
    if t:
        e["target"] = t
    e.update(kw)
    return e


def found(
    A: Atlas, atlas: str, t: Any, s: Any, level: str = "sections"
) -> list[Candidate]:
    return [
        c
        for c in A.candidates()
        if c.atlas == atlas and c.key == cell_key(t, s) and c.level == level
    ]


# ---- chains (motivic → classical → stable) --------------------------------------------------


def chained() -> dict[str, Any]:
    """A motivic group over C, an isomorphism by complex realization to π_7(S^5), and the
    fixture's Freudenthal isomorphism π_7(S^5) → π^s_2: two maps, one value."""
    d: dict[str, Any] = minimal()
    d["entries"].append(
        entry(
            "mot_z2",
            "mot",
            {"p": 5, "q": 2},
            {"a": 7, "b": 2},
            implications=[{"via": "cx", "at_base": "C", "property": "iso"}],
        )
    )
    d["map_rules"][0]["verification"] = dict(UNCHECKED)
    return d


def test_a_value_goes_along_a_chain_of_maps() -> None:
    A = Atlas(chained())
    (c,) = found(A, "cl", {"n": 5}, {"i": 7})
    assert (c.plain, c.via, c.bases) == ("Z/2", "cx", ["integral"])
    (s,) = found(A, "cls", {}, {"k": 2})
    assert (s.plain, s.origin, s.origin_id) == ("Z/2", "transport", "freud")
    assert s.via == "cx → st"
    assert s.note == "transported from mot_z2 along cx, then st"
    # the weakest verification along the whole chain, never raised
    assert (c.status, c.verification) == ("proved", "citation_checked")
    assert (s.status, s.verification) == ("proved", "unverified")
    assert s.to_json()["via"] == "cx → st" and "trail" not in s.to_json()


def test_one_map_short_of_the_chain_nothing_arrives() -> None:
    d = chained()
    d["map_rules"][0]["status"] = "conjecture"  # Freudenthal no longer proved
    assert found(Atlas(d), "cls", {}, {"k": 2}) == []


def test_the_passes_stop_and_never_go_back() -> None:
    A = Atlas(chained())
    cands = A.candidates()
    for c in cands:
        if c.origin == "transport":
            here = [x for x in c.trail if x[:2] == (c.atlas, c.key)]
            assert here == [(c.atlas, c.key, c.bases[0])], c
    # one value per slot and base: the classical value is not carried back to the motivic cell
    mot = found(A, "mot", {"p": 5, "q": 2}, {"a": 7, "b": 2})
    assert [c.origin for c in mot] == ["entry"]


def test_the_cycle_guard_stops_a_value_where_it_has_been() -> None:
    A = Atlas(chained())
    table = A.resolve(A.candidates())
    slot = table[("cl", cell_key({"n": 5}, {"i": 7}), "sections")]
    (c,) = slot["cands"]
    # pretend the stable value had been there first: then it is not carried there again
    c.trail = (("cls", cell_key({}, {"k": 2}), "integral"),)
    del table[("cls", cell_key({}, {"k": 2}), "sections")]
    assert not [
        x
        for x in A._isomorphisms(table, A.edges())
        if x.atlas == "cls" and x.source == {"k": 2}
    ]


# ---- isomorphisms of homotopy sheaves --------------------------------------------------------


def stable_sheaf(level: str | None = "sheaf") -> dict[str, Any]:
    """A motivic stable atlas, P¹-stabilization into it, an isomorphism of sheaves on the cells of
    Milnor–Witt stem 1 and weight >= 2, and a stable sheaf known only as a sheaf (free text)."""
    d: dict[str, Any] = minimal()
    d["atlases"].append(
        {
            "id": "mst",
            "label": "motivic stable",
            "kind": "motivic_stable",
            "path": "mst",
            "bases": ["perfect_field", "C"],
            "display": {"m_min": -1, "m_max": 3, "w_min": -2, "w_max": 3},
        }
    )
    d["vocabularies"]["maps"].append(
        {
            "id": "sm",
            "label": "P1-stabilization",
            "kind": "stabilization",
            "from": "mot",
            "to": "mst",
            "requires_property": None,
            "to_base": "same",
            "citations": [],
            "verification": {"level": "unverified"},
        }
    )
    rule: dict[str, Any] = {
        **d["map_rules"][0],
        "id": "abh",
        "map": "sm",
        "where": "q >= 2 and m == 1",
        "base": {"id": "perfect_field"},
        "status": "proved",
    }
    if level:
        rule["level"] = level
    d["map_rules"].append(rule)
    d["entries"].append(
        entry(
            "first_stem",
            "mst",
            None,
            {"s": 1, "w": 0},
            level="sheaf",
            regime="stable",
            status="announced",
            value={"latex": r"\mathrm{X}", "plain": "an extension of X by Y"},
        )
    )
    return d


def test_a_sheaf_isomorphism_carries_sheaf_values() -> None:
    A = Atlas(stable_sheaf())
    for t, s in (
        ({"p": 5, "q": 2}, {"a": 6, "b": 2}),
        ({"p": 6, "q": 3}, {"a": 7, "b": 3}),
    ):
        cs = found(A, "mot", t, s, "sheaf")
        assert sorted(b for c in cs for b in c.bases) == ["C", "perfect_field"]
        for c in cs:
            assert (c.plain, c.origin, c.origin_id, c.via) == (
                "an extension of X by Y",
                "transport",
                "abh",
                "sm",
            )
            assert (c.status, c.level) == ("announced", "sheaf")
        # its sections are not known: free text has no evaluation on a base
        assert found(A, "mot", t, s) == []


def test_a_sheaf_value_keeps_its_evaluations() -> None:
    d = stable_sheaf()
    d["entries"][-1]["value"] = {
        "sheaf": "KMW",
        "index": -1,
    }  # W, the Witt sheaf
    d["vocabularies"]["sheaves"][2]["evaluations"] = [
        {
            "base": "C",
            "latex": r"\mathbb{Z}/2",
            "plain": "Z/2",
            "verification": dict(CHECKED),
        }
    ]
    A = Atlas(d)
    (c,) = [
        c
        for c in found(A, "mot", {"p": 5, "q": 2}, {"a": 6, "b": 2}, "sheaf")
        if c.bases == ["C"]
    ]
    assert (c.sheaf, c.plain) == ("W", "W")
    table = A.resolve(A.candidates())
    gv = A.group_value(
        table, "mot", cell_key({"p": 5, "q": 2}, {"a": 6, "b": 2}), "C"
    )
    assert gv is not None and gv["plain"] == "Z/2"


def test_an_isomorphism_of_groups_carries_no_sheaf() -> None:
    A = Atlas(stable_sheaf(level=None))
    assert found(A, "mot", {"p": 5, "q": 2}, {"a": 6, "b": 2}, "sheaf") == []


def test_a_sheaf_isomorphism_holds_only_over_its_base() -> None:
    d = stable_sheaf()
    d["map_rules"][-1]["base"] = {"id": "C"}
    cs = found(Atlas(d), "mot", {"p": 5, "q": 2}, {"a": 6, "b": 2}, "sheaf")
    assert [c.bases for c in cs] == [["C"]]


# ---- placeholders ---------------------------------------------------------------------------


def test_a_value_naming_the_cell_is_not_carried_there() -> None:
    d: dict[str, Any] = minimal()
    d["vocabularies"]["symbols"] = [
        {
            "id": "pi_s",
            "plain": "pi^s_#0",
            "latex": r"\pi^s_{#0}",
            "role": "cell",
            "cell": {"atlas": "cls", "source": {"k": "#0"}},
            "description": "stable stem",
        }
    ]
    d["tables"][0]["cells"].append(
        {
            "target": {"n": 5},
            "source": {"i": 7},
            "value": {"latex": r"\pi^s_{2}", "plain": "pi^s_2"},
        }
    )
    A = Atlas(d)
    assert A.names_cell("Z/2 + pi^s_2", "cls", cell_key({}, {"k": 2}))
    assert not A.names_cell("pi^s_3", "cls", cell_key({}, {"k": 2}))
    assert found(A, "cls", {}, {"k": 2}) == []


def test_no_value_is_carried_under_a_condition_its_base_cannot_meet() -> None:
    """The maps of the second and third stem need an algebraically closed subfield, which ℝ, number
    fields, p-adic and finite fields do not have (second reading, 2026-12-31)."""
    A = real_atlas()
    for r in A.dom.requirements.values():
        assert set(r.excluded_on) <= set(A.dom.bases), r.id
    for c in A.candidates():
        if c.origin in ("transport", "rule_sum"):
            for b in c.bases:
                assert not A.impossible(c.hypotheses, b), (
                    c.origin_id,
                    b,
                    c.pos,
                )


def test_a_carried_value_keeps_what_its_source_and_the_map_require() -> None:
    """What the value read and what carries it require, and the base does not meet, is named on the
    carried value (found 2026-12-31: (Z/2)^4 for q ≡ 1 mod 4 stood over every p-adic field)."""
    A = real_atlas()
    d = A.dom
    items = (d.entries, d.tables, d.families, d.map_rules)
    checked = 0
    for c in A.candidates():
        # a base rule or a map that changes the base reads where a requirement may be met
        maps = [d.maps[m] for m in c.chain if m in d.maps]
        if c.origin != "transport" or len(maps) != len(c.chain):
            continue
        if any(m.to_base != "same" for m in maps):
            continue
        for held in items:
            for i in (c.root, c.origin_id):
                if i and i in held:
                    for b in c.bases:
                        lost = set(A.unmet(held[i].base.requires, b))
                        assert lost <= set(c.hypotheses), (i, b, c.pos)
                        checked += bool(lost)
    assert checked > 300


def test_a_superseded_entry_stays_where_its_successor_needs_more() -> None:
    """The later sequence for π₄(S^{6,3}) asks char ≠ 3, the one for π₂(G₂) no more than the earlier one."""
    A = real_atlas()
    assert A.entry_candidate(A.dom.entries["pi_4_0_of_s_6_3"]).bases == ["F_q"]
    for eid in ("mexc_g2_pi2", "mexc_g2_pi2_weight_1"):
        assert A.entry_candidate(A.dom.entries[eid]).bases == [], eid
