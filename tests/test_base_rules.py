"""Completion at ℓ and η, and base rules (SPEC §13.29): a value completed at 2 and η is never a 2-complete one, except
where a base rule reads a base on which Hu–Kriz–Ormsby make them one; a base rule carries completed values from one
base of an atlas to others, marked `transport`, with the weaker status and verification and the rule's hypotheses. With
`integral` it carries integral values, in the range and between the fields for which a source gives them, and E095
refuses it everywhere else."""

from __future__ import annotations

from typing import Any

import pytest
from atlas.candidates import Candidate, localization_label, same_localization
from atlas.checks_maps import DISAGREE
from atlas.coefficients import localize_nf
from atlas.compare import compare_values
from atlas.kinds import cell_key
from atlas.model import Atlas
from atlas.terms import NF
from conftest import CHECKED, ValidateCodes, minimal, real_atlas

T = {"p": 5, "q": 2}
S = {"a": 7, "b": 3}
ETA2 = {"kind": "completion", "at": 2, "eta": True}
TWO = {"kind": "completion", "at": 2}


def entry(eid: str, plain: str, base: str = "C", **kw: Any) -> dict[str, Any]:
    e: dict[str, Any] = {
        "id": eid,
        "atlas": "mot",
        "title": eid,
        "target": T,
        "source": S,
        "base": {"id": base},
        "level": "sections",
        "group_kind": "abelian",
        "regime": "unstable",
        "status": "proved",
        "value": {"latex": plain, "plain": plain},
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 9"}],
        "verification": dict(CHECKED),
        "lean": {"status": "none"},
        "added": "2026-12-11",
    }
    e.update(kw)
    return e


def base_rule(rid: str = "bc", **kw: Any) -> dict[str, Any]:
    r: dict[str, Any] = {
        "id": rid,
        "atlas": "mot",
        "title": "from C",
        "kind": "base_change",
        "from_base": "C",
        "base": {"id": "perfect_field", "requires": ["char_ne_2"]},
        "level": "sections",
        "status": "proved",
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 7"}],
        "verification": dict(CHECKED),
        "added": "2026-12-11",
        "localization": dict(TWO),
    }
    r.update(kw)
    return r


def with_hko(d: dict[str, Any]) -> dict[str, Any]:
    """The fixture's C as a base where the completion at 2 and η is the 2-completion."""
    v = d["vocabularies"]
    v["requirements"].append(
        {
            "id": "hko_eta_2",
            "label": "char 0, cd_2(k[i]) finite",
            "satisfied_by": ["hko_2"],
        }
    )
    for b in v["bases"]:
        if b["id"] == "C":
            b["properties"].append("hko_2")
    return d


def carried(A: Atlas) -> list[Candidate]:
    return [
        c
        for c in A.candidates()
        if c.origin == "transport"
        and c.key == cell_key(T, S)
        and c.atlas == "mot"
    ]


# ---- η-completion -------------------------------------------------------------------------


def test_eta_is_its_own_localization() -> None:
    assert not same_localization(ETA2, TWO)
    assert same_localization(ETA2, dict(ETA2, note="n"))
    assert localization_label(ETA2) == "(2,η)-complete"
    # the atlas never computes the (2,η)-completion of an integral group
    assert localize_nf(NF(rank=1), ETA2) is None
    assert localize_nf(NF(rank=1), TWO) is not None


def test_eta_and_plain_values_side_by_side(
    validate_codes: ValidateCodes,
) -> None:
    """A 2-complete and a (2,η)-complete value on one cell and base are not a conflict (E060) and are not compared
    (W068); the (2,η)-complete one ranks below."""
    d = minimal()
    d["entries"] += [
        entry("two", "Z/2", localization=dict(TWO)),
        entry("eta", "Z/4", localization=dict(ETA2)),
    ]
    assert validate_codes(d) == []
    A = Atlas(d)
    slot = A.resolve(A.candidates())[("mot", cell_key(T, S), "sections")]
    assert slot["cands"][slot["pick"]["C"]].origin_id == "two"


def test_eta_on_a_base_where_it_is_plain(validate_codes: ValidateCodes) -> None:
    d = with_hko(minimal())
    d["entries"].append(entry("eta", "Z/4", localization=dict(ETA2)))
    assert validate_codes(d) == ["W039"]


# ---- base rules -----------------------------------------------------------------------------


def test_base_rule_carries_a_completed_value(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["entries"].append(
        entry("c2", "Z/8", localization=dict(TWO), status="announced")
    )
    d["rules"].append(base_rule(verification={"level": "unverified"}))
    assert validate_codes(d) == []
    (c,) = carried(Atlas(d))
    assert c.bases == ["perfect_field"]
    assert c.plain == "Z/8" and same_localization(c.localization, TWO)
    assert (c.status, c.verification) == ("announced", "unverified")
    assert c.origin_id == "bc" and c.via == "bc" and c.root == "c2"
    assert c.hypotheses == ["char_ne_2"]


def test_base_rule_completes_an_integral_value() -> None:
    d = minimal()
    d["entries"].append(entry("int24", "Z/24"))
    d["rules"].append(base_rule())
    (c,) = carried(Atlas(d))
    assert c.plain == "Z/8" and same_localization(c.localization, TWO)


def test_base_rule_never_completes_at_eta() -> None:
    """An integral or 2-complete value over C reaches the (2,η)-complete level only where C meets hko_eta_2."""
    d = minimal()
    d["entries"] += [
        entry("int24", "Z/24"),
        entry("c2", "Z/8", localization=dict(TWO)),
    ]
    d["rules"].append(base_rule(localization=dict(ETA2)))
    assert carried(Atlas(d)) == []
    (c,) = carried(Atlas(with_hko(d)))
    assert c.plain == "Z/8" and same_localization(c.localization, ETA2)


def test_base_rule_respects_the_target_value(
    validate_codes: ValidateCodes,
) -> None:
    """Where the target base has its own value at the rule's localization, nothing is carried; a different one is
    W065."""
    d = minimal()
    d["entries"] += [
        entry("c2", "Z/8", localization=dict(TWO)),
        entry("own", "Z/4", base="perfect_field", localization=dict(TWO)),
    ]
    d["rules"].append(base_rule(base={"id": "perfect_field"}))
    assert carried(Atlas(d)) == []
    assert "W065" in validate_codes(d)


def test_base_rule_region() -> None:
    d = minimal()
    d["entries"].append(entry("c2", "Z/8", localization=dict(TWO)))
    d["rules"].append(base_rule(where="a < 7"))
    assert carried(Atlas(d)) == []


def test_base_rule_shape(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["rules"].append(base_rule(localization={"kind": "rationalization"}))
    assert "E095" in validate_codes(d)
    d = minimal()
    d["rules"].append(base_rule(level="sheaf"))
    assert "E095" in validate_codes(d)
    d = minimal()
    d["rules"].append(base_rule(base={"id": "C"}))
    assert "E095" in validate_codes(d)
    d = minimal()
    d["rules"].append(base_rule(from_base="integral"))
    assert "E024" in validate_codes(d)


def test_base_rules_under_different_hypotheses() -> None:
    """A value carried under one hypothesis on the target base (characteristic 0) does not stop another rule from
    carrying it under another (characteristic ≠ 2): each holds only under its own."""
    d = minimal()
    d["vocabularies"]["requirements"].append(
        {"id": "char_0", "label": "char 0", "satisfied_by": ["char_0"]}
    )
    d["entries"].append(entry("c2", "Z/8", localization=dict(TWO)))
    d["rules"] += [
        base_rule("bc0", base={"id": "perfect_field", "requires": ["char_0"]}),
        base_rule("bc2"),
    ]
    got = sorted((c.origin_id, tuple(c.hypotheses)) for c in carried(Atlas(d)))
    assert got == [("bc0", ("char_0",)), ("bc2", ("char_ne_2",))]


# ---- integral values between algebraically closed fields of characteristic 0 (Gant–Williams) ----


def stable() -> dict[str, Any]:
    """The fixture with a motivic stable atlas over C and over algebraically closed fields."""
    d = minimal()
    d["atlases"].append(
        {
            "id": "ms",
            "label": "motivic, stable",
            "kind": "motivic_stable",
            "path": "ms",
            "bases": ["perfect_field", "alg_closed", "C"],
            "display": {"m_min": -1, "m_max": 6, "w_min": -4, "w_max": 6},
        }
    )
    v = d["vocabularies"]
    v["requirements"] += [
        {"id": "char_0", "label": "char 0", "satisfied_by": ["char_0"]},
        {
            "id": "level_4",
            "label": "-1 a sum of four squares",
            "satisfied_by": ["alg_closed"],
        },
        {
            "id": "char_pos",
            "label": "char p",
            "satisfied_by": ["char_odd"],
        },
    ]
    for b in v["bases"]:
        if b["id"] == "C":
            b["properties"].append("alg_closed")
            b["specializes"] = ["alg_closed"]
    v["bases"].append(
        {
            "id": "alg_closed",
            "label": "k algebraically closed",
            "symbol": "k",
            "properties": ["field", "perfect", "alg_closed"],
            "specializes": ["perfect_field"],
        }
    )
    return d


def stem(eid: str, plain: str, s: int, w: int, **kw: Any) -> dict[str, Any]:
    e = entry(eid, plain, **{"regime": "stable", **kw})
    del e["target"]
    return {**e, "atlas": "ms", "source": {"s": s, "w": w}}


def integral_rule(**kw: Any) -> dict[str, Any]:
    r = base_rule(
        "gw",
        atlas="ms",
        base={"id": "alg_closed", "requires": ["char_0"]},
        where="s >= 1 and w >= -1",
        integral=True,
    )
    del r["localization"]
    r.update(kw)
    return {k: v for k, v in r.items() if v is not None}


def over_k(d: dict[str, Any]) -> list[Candidate]:
    return [
        c
        for c in Atlas(d).candidates()
        if c.atlas == "ms" and c.origin == "transport"
    ]


def test_integral_rule_carries_integral_values(
    validate_codes: ValidateCodes,
) -> None:
    d = stable()
    d["entries"].append(stem("nu", "Z/24", 3, 2, status="announced"))
    d["rules"].append(integral_rule())
    assert validate_codes(d) == []
    (c,) = over_k(d)
    assert (c.plain, c.localization, c.bases) == ("Z/24", None, ["alg_closed"])
    assert (c.status, c.root, c.hypotheses) == ("announced", "nu", ["char_0"])


def test_integral_rule_never_drops_a_completion_mark() -> None:
    """A completed value over C stays there: the rule reads integral ones only. A completed rule beside it carries it,
    with its mark; and from an integral value each rule makes its own."""
    d = stable()
    d["entries"].append(stem("two", "Z/8", 3, 2, localization=dict(TWO)))
    d["rules"].append(integral_rule())
    assert over_k(d) == []
    at_two = integral_rule(id="two", integral=None, localization=dict(TWO))
    d["rules"].append(at_two)
    (c,) = over_k(d)
    assert c.plain == "Z/8" and same_localization(c.localization, TWO)
    d = stable()
    d["entries"].append(stem("nu", "Z/24", 3, 2))
    d["rules"] += [at_two, integral_rule()]
    got = {(c.origin_id, c.plain, c.localization is None) for c in over_k(d)}
    assert got == {("two", "Z/8", False), ("gw", "Z/24", True)}
    A = Atlas(d)
    slot = A.resolve(A.candidates())[
        ("ms", cell_key({}, {"s": 3, "w": 2}), "sections")
    ]
    assert slot["cands"][slot["pick"]["alg_closed"]].origin_id == "gw"


def test_integral_rule_reads_its_range_only() -> None:
    d = stable()
    d["entries"] += [
        stem("zero_stem", "Z", 0, 0),
        stem("weight_m2", "Z/24", 3, -2),
        stem("minus_one", "Z/5", -1, -1),
        stem("edge", "Z/2", 1, -1),
    ]
    d["rules"].append(integral_rule())
    assert [c.root for c in over_k(d)] == ["edge"]


def test_integral_rule_leaves_out_groups_of_the_field() -> None:
    """A value written with a group of the field (`K^M_1` of C) is not the same group over another field."""
    d = stable()
    d["entries"].append(stem("nu", "Z/24", 3, 2))
    A = Atlas(d)
    assert A._same_on_every_base("Z/24 + Z/2")
    assert not A._same_on_every_base("?")
    assert not A._same_on_every_base("Z/2 + K^M_1/24")


@pytest.mark.parametrize(
    "wrong",
    [
        pytest.param({"where": "s >= 0 and w >= -1"}, id="the 0-stem"),
        pytest.param({"where": "s >= 1 and w >= -2"}, id="weight -2"),
        pytest.param({"where": "s >= -1 and w >= -1 and s != 0"}, id="k^x"),
        pytest.param({"where": None}, id="no range"),
        pytest.param({"citations": []}, id="no citation"),
        pytest.param({"citations": [{"ref": "Ref1"}]}, id="no locator"),
        pytest.param(
            {
                "citations": [
                    {"ref": "Ref1", "locator": "p. 1", "second_hand": True}
                ]
            },
            id="second hand",
        ),
        pytest.param({"base": {"id": "alg_closed"}}, id="any characteristic"),
        pytest.param(
            {"base": {"id": "alg_closed", "requires": ["char_pos"]}},
            id="characteristic p",
        ),
        pytest.param(
            {"base": {"id": "perfect_field", "requires": ["char_0"]}},
            id="not algebraically closed",
        ),
        pytest.param(
            {
                "base": {
                    "id": "perfect_field",
                    "requires": ["char_0", "level_4"],
                }
            },
            id="a requirement weaker than algebraically closed",
        ),
        pytest.param({"localization": dict(TWO)}, id="completed as well"),
        pytest.param({"level": "sheaf"}, id="sheaves"),
        pytest.param({"integral": None}, id="the mark forgotten"),
    ],
)
def test_integral_rule_is_refused(
    wrong: dict[str, Any], validate_codes: ValidateCodes
) -> None:
    """Outside what the source gives, E095, and the model carries nothing."""
    d = stable()
    d["entries"] += [
        stem("nu", "Z/24", 3, 2),
        stem("zero_stem", "Z", 0, 0),
        stem("weight_m2", "Z/24", 3, -2),
    ]
    d["rules"].append(integral_rule(**wrong))
    assert "E095" in validate_codes(d)
    assert over_k(d) == []


def test_integral_is_for_base_rules_of_the_stable_atlas(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["entries"].append(entry("int24", "Z/24"))
    r = base_rule(integral=True)
    del r["localization"]
    d["rules"].append(r)
    assert "E095" in validate_codes(d)
    assert carried(Atlas(d)) == []
    d = minimal()
    d["rules"][0]["integral"] = True
    assert "E095" in validate_codes(d)


def test_integral_rule_against_the_target_value(
    validate_codes: ValidateCodes,
) -> None:
    """The target's own integral value stays, and a different one is W065."""
    d = stable()
    d["entries"] += [
        stem("nu", "Z/24", 3, 2),
        stem("own", "Z/12", 3, 2, base="alg_closed"),
    ]
    d["rules"].append(integral_rule())
    assert over_k(d) == []
    assert "W065" in validate_codes(d)


def test_integral_rule_in_the_atlas() -> None:
    """The rule of the atlas: every value it carries is integral, over algebraically closed fields of characteristic 0,
    within its range, and completed at 2 it is the 2-complete value carried there."""
    rid = "gant_williams_alg_closed_char0_from_c"
    A = real_atlas()
    cs = A.candidates()
    got = [c for c in cs if c.origin_id == rid]
    at_two = {
        c.key: c for c in cs if c.origin_id == "bbx_alg_closed_char0_from_c"
    }
    assert got
    for c in got:
        assert c.localization is None and c.hypotheses == ["char_0"]
        assert c.bases == ["alg_closed"]
        assert c.source["s"] >= 1 and c.source["w"] >= -1
        two = at_two.get(c.key)
        if two is None:
            continue
        lv = A.localized_value(
            {"cand": c, "latex": c.latex, "plain": c.plain}, TWO
        )
        if lv is None:
            continue  # a stem the atlas names without knowing it
        how = compare_values(
            A,
            A.plain_term(str(lv["plain"])),
            str(lv["plain"]),
            two.term,
            two.plain,
        )
        assert how not in DISAGREE, (c.source, lv["plain"], two.plain)
