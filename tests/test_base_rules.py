"""Completion at ℓ and η, and base rules (SPEC §13.29): a value completed at 2 and η is never a 2-complete one, except
where a base rule reads a base on which Hu–Kriz–Ormsby make them one; a base rule carries completed values from one
base of an atlas to others, marked `transport`, with the weaker status and verification and the rule's hypotheses."""

from __future__ import annotations

from typing import Any

from atlas.candidates import Candidate, localization_label, same_localization
from atlas.coefficients import localize_nf
from atlas.kinds import cell_key
from atlas.model import Atlas
from atlas.terms import NF
from conftest import CHECKED, ValidateCodes, minimal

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
