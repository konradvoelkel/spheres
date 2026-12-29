"""One mutation of the minimal fixture per finding code; every code in CODES must be covered."""

from __future__ import annotations

import json
from collections.abc import Callable
from typing import Any

import pytest
from atlas.checks import check_all
from atlas.findings import CODES
from atlas.loader import format_path
from conftest import SCHEMA, ValidateCodes, minimal
from test_elements import element_table, relation
from validate_atlas import schema_findings

SCHEMA_JSON = json.loads(SCHEMA.read_text(encoding="utf-8"))


def entry(d: dict[str, Any]) -> dict[str, Any]:
    e: dict[str, Any] = d["entries"][0]
    return e


def add_entry(d: dict[str, Any], **kw: Any) -> None:
    e = dict(entry(d))
    e.update({"id": "extra", "lean": {"status": "none"}, "implications": []})
    e.update(kw)
    d["entries"].append(e)


def m_e001(d: dict[str, Any]) -> None:
    entry(d)["status"] = "maybe"


def m_e002(d: dict[str, Any]) -> str:
    return "entries: [ {unclosed"


def m_e010(d: dict[str, Any]) -> None:
    entry(d)["base"]["id"] = "nowhere"


def m_e011(d: dict[str, Any]) -> None:
    entry(d)["base"]["requires"] = ["bogus"]


def m_e012(d: dict[str, Any]) -> None:
    entry(d)["techniques"][0]["id"] = "bogus"


def m_e013(d: dict[str, Any]) -> None:
    d["vocabularies"]["techniques"][0]["category"] = "bogus"


def m_e014(d: dict[str, Any]) -> None:
    entry(d)["citations"][0]["ref"] = "Nobody1999"


def m_e015(d: dict[str, Any]) -> None:
    entry(d)["implications"][0]["via"] = "bogus"


def m_e016(d: dict[str, Any]) -> None:
    entry(d)["value"] = {"sheaf": "Bogus"}


def m_e017(d: dict[str, Any]) -> None:
    entry(d)["supersedes"] = "ghost"


def m_e018(d: dict[str, Any]) -> None:
    entry(d)["derived_from"] = [{"family": "ghost", "via": "other"}]


def m_e020(d: dict[str, Any]) -> None:
    d["entries"].append(dict(entry(d)))


def m_e021(d: dict[str, Any]) -> None:
    add_entry(
        d,
        source={"a": 4, "b": 3},
        derived_from=[{"entry": "deg", "via": "other"}],
    )
    entry(d)["derived_from"] = [{"entry": "extra", "via": "other"}]


def m_e022(d: dict[str, Any]) -> None:
    d["vocabularies"]["bases"][1]["specializes"] = ["ghost"]


def m_e023(d: dict[str, Any]) -> None:
    entry(d)["atlas"] = "nowhere"


def m_e024(d: dict[str, Any]) -> None:
    entry(d)["base"] = {"id": "integral"}


def m_e025(d: dict[str, Any]) -> None:
    entry(d)["target"] = {"n": 3}


def m_e026(d: dict[str, Any]) -> None:
    d["vocabularies"]["maps"][0]["kind"] = "fixed_points"


def m_e030(d: dict[str, Any]) -> None:
    entry(d)["target"] = {"p": 1, "q": 2}


def m_e031(d: dict[str, Any]) -> None:
    entry(d)["group_kind"] = "pointed_set"


def m_e032(d: dict[str, Any]) -> None:
    entry(d)["source"] = {"a": 12, "b": 2}


def m_e033(d: dict[str, Any]) -> None:
    d["tables"][0]["level"] = "sheaf"


def localized_table(d: dict[str, Any], plain: str, latex: str) -> None:
    tb = dict(d["tables"][0])
    tb.update(
        {
            "id": "tab2",
            "localization": {"kind": "completion", "at": 2},
            "cells": [
                {
                    "target": {"n": 4},
                    "source": {"i": 5},
                    "value": {"latex": latex, "plain": plain},
                }
            ],
        }
    )
    d["tables"].append(tb)


def m_e034(d: dict[str, Any]) -> None:
    d["tables"][0]["localization"] = {"kind": "completion", "at": 4}


def m_e038(d: dict[str, Any]) -> None:
    # η is a motivic class: no completion at η in the classical atlas
    d["tables"][0]["localization"] = {
        "kind": "completion",
        "at": 2,
        "eta": True,
    }


def m_w039(d: dict[str, Any]) -> None:
    # over a base where Hu–Kriz–Ormsby make the completion at 2 and η the 2-completion
    v = d["vocabularies"]
    v["requirements"].append(
        {"id": "hko_eta_2", "label": "hko", "satisfied_by": ["hko_2"]}
    )
    v["bases"][1]["properties"].append("hko_2")
    add_entry(
        d,
        base={"id": "C"},
        value={"latex": "0", "plain": "0"},
        localization={"kind": "completion", "at": 2, "eta": True},
    )


def sequence(d: dict[str, Any], **kw: Any) -> None:
    """π_3(S^3) = ℤ → π_5(S^4) = ℤ/2 → π_3(S^3) → …, which is exact nowhere."""
    s3 = {"atlas": "cl", "target": {"n": 3}, "source": {"i": "i"}, "map": "f"}
    s4 = {**s3, "target": {"n": 4}, "source": {"i": 5}}
    d["sequences"] = [
        {
            "id": "seq",
            "title": "T",
            "params": ["i"],
            "where": "i == 3",
            "terms": [s4, s3, s4],
            "shift": {"i": -1},
            "base": {"id": "integral"},
            "status": "proved",
            "statement": "s",
            "citations": [{"ref": "Ref1", "locator": "Thm 4"}],
            "verification": dict(d["rules"][0]["verification"]),
            "added": "2026-12-17",
            **kw,
        }
    ]


def m_e096(d: dict[str, Any]) -> None:
    sequence(d)  # Z/2 -> Z -> Z/2


def m_e097(d: dict[str, Any]) -> None:
    sequence(d, where="i == 2", shift={"j": -1})


def m_e095(d: dict[str, Any]) -> None:
    # a base rule without a completion or `integral`: integral values are not carried by omission
    d["rules"].append(
        {
            **d["rules"][0],
            "id": "from_c",
            "kind": "base_change",
            "from_base": "C",
            "base": {"id": "perfect_field"},
            "level": "sections",
        }
    )


def m_e035(d: dict[str, Any]) -> None:
    # the 2-adic integers in a table that is not completed at 2
    d["tables"][0]["cells"][0]["value"] = {
        "latex": "\\mathbb{Z}_{2}",
        "plain": "Z_2",
    }


def m_e036(d: dict[str, Any]) -> None:
    # the rationals in a table that is not rationalized
    d["tables"][0]["cells"][0]["value"] = {"latex": "\\mathbb{Q}", "plain": "Q"}


def m_e037(d: dict[str, Any]) -> None:
    # a rationalized table that writes Z where it means Q
    tb = dict(d["tables"][0])
    tb.update(
        id="rational",
        localization={"kind": "rationalization"},
        cells=[
            {
                "target": {"n": 3},
                "source": {"i": 3},
                "value": {"latex": "\\mathbb{Z}", "plain": "Z"},
            }
        ],
    )
    d["tables"].append(tb)


def m_e056(d: dict[str, Any]) -> None:
    # pi_3(S^3) = Z where a rule says some N kills every group
    d["rules"].append(
        {
            **d["rules"][0],
            "id": "torsion",
            "atlas": "cl",
            "kind": "exponent",
            "where": "n == 3",
            "exponent": {"bound": "unnamed", "depends_on": ["n", "i"]},
            "base": {"id": "integral"},
        }
    )


def m_e081(d: dict[str, Any]) -> None:
    # an isomorphism "after inverting the characteristic": of which base?
    d["map_rules"][0]["localization"] = {"kind": "inversion", "at": "char"}


def m_e040(d: dict[str, Any]) -> None:
    entry(d)["status"] = "conditional"


def m_e041(d: dict[str, Any]) -> None:
    entry(d)["citations"][0]["locator"] = None


def m_e042(d: dict[str, Any]) -> None:
    entry(d)["value"] = {"latex": "?", "plain": "?"}


def m_w043(d: dict[str, Any]) -> None:
    # an announcement of Z/4 where the table proves Z/2
    tb = dict(d["tables"][0])
    tb.update(
        id="announcement",
        status="announced",
        cells=[
            {
                "target": {"n": 4},
                "source": {"i": 5},
                "value": {"latex": "\\mathbb{Z}/4", "plain": "Z/4"},
            }
        ],
    )
    d["tables"].append(tb)


def m_e044(d: dict[str, Any]) -> None:
    entry(d)["status"] = "open_unknown"


def m_e045(d: dict[str, Any]) -> None:
    entry(d)["verification"] = {
        "level": "citation_checked",
        "by": None,
        "date": None,
    }


def m_e046(d: dict[str, Any]) -> None:
    d["vocabularies"]["techniques"][0]["summary"] = {
        "text": "It says “" + " ".join(["word"] * 16) + "”.",
        "citations": [
            {"ref": entry(d)["citations"][0]["ref"], "locator": "Thm 1"}
        ],
        "verification": {"level": "unverified"},
    }


def m_e048(d: dict[str, Any]) -> None:
    d["errata"] = [
        {
            "id": "two_sides",
            "kind": "disagreement",  # needs two sources
            "title": "t",
            "statement": "s",
            "sources": [{"ref": "Ref1", "locator": "p. 1", "says": "x"}],
            "resolution": {"state": "open", "text": "open"},
            "atlas_choice": "c",
            "verification": {"level": "unverified"},
            "added": "2026-12-04",
        }
    ]


def m_e050(d: dict[str, Any]) -> None:
    d["families"][0]["where"] = "__import__('os')"


def m_e060(d: dict[str, Any]) -> None:
    add_entry(d)


def m_e061(d: dict[str, Any]) -> None:
    add_entry(
        d,
        level="sheaf",
        source={"a": 2, "b": 2},
        value={"latex": "\\mathbb{Z}", "plain": "Z"},
    )


def m_e062(d: dict[str, Any]) -> None:
    add_entry(
        d,
        level="sheaf",
        target={"p": 4, "q": 2},
        source={"a": 4, "b": 2},
        value={"latex": "0", "plain": "0"},
    )


def m_w063(d: dict[str, Any]) -> None:
    # Z/2 and Z are provably different groups
    d["families"][0]["value"] = {"latex": "\\mathbb{Z}/2", "plain": "Z/2"}
    add_entry(
        d,
        level="sheaf",
        target={"p": 4, "q": 2},
        source={"a": 4, "b": 2},
        value={"latex": "\\mathbb{Z}", "plain": "Z"},
    )


AWAY_FROM_6 = {"kind": "inversion", "at": [2, 3]}


def away_from_6(d: dict[str, Any], plain: str, latex: str) -> None:
    """A base `p_geq_5` (2 and 3 inverted, SPEC §13.41) on the classical atlas, with a table at the cell of the integral
    Z/2 of π_5(S^4)."""
    d["vocabularies"]["bases"].append(
        {
            "id": "p_geq_5",
            "label": "p ≥ 5",
            "symbol": "p",
            "properties": [],
            "localization": AWAY_FROM_6,
        }
    )
    d["atlases"][1]["bases"].append("p_geq_5")
    tb = dict(d["tables"][0])
    tb.update(
        id="away",
        base={"id": "p_geq_5"},
        cells=[
            {
                "target": {"n": 4},
                "source": {"i": 5},
                "value": {"latex": latex, "plain": plain},
            }
        ],
    )
    d["tables"].append(tb)


def m_e047(d: dict[str, Any]) -> None:
    # 2 and 3 inverted, and still 3-torsion
    away_from_6(d, "Z/3", "\\mathbb{Z}/3")


def m_w049(d: dict[str, Any]) -> None:
    # the integral Z/2 with 2 and 3 inverted is 0, not Z/5
    away_from_6(d, "Z/5", "\\mathbb{Z}/5")


def m_w068(d: dict[str, Any]) -> None:
    # the integral Z/2 completed at 2 is Z/2, not Z/4
    localized_table(d, "Z/4", "\\mathbb{Z}/4")


def m_e069(d: dict[str, Any]) -> None:
    # the 2-primary part Z/2 of pi_5(S^4) where a rule says 2^0 kills it
    d["rules"].append(
        {
            **d["rules"][0],
            "id": "expo",
            "atlas": "cl",
            "kind": "exponent",
            "where": "n == 4",
            "exponent": {"prime": 2, "power": 0},
            "base": {"id": "integral"},
        }
    )


def m_w066(d: dict[str, Any]) -> None:
    # the family says K^MW_0 = GW, a named sheaf: not comparable with Z
    add_entry(
        d,
        level="sheaf",
        target={"p": 4, "q": 2},
        source={"a": 4, "b": 2},
        value={"latex": "\\mathbb{Z}", "plain": "Z"},
    )


def m_w067(d: dict[str, Any]) -> None:
    entry(d)["value"] = {"latex": "X", "plain": "some group nobody named"}


def m_e053(d: dict[str, Any]) -> None:
    d["vocabularies"]["symbols"] = [
        {"id": "X", "plain": "X_#1", "latex": "X_{#1}", "role": "group"}
    ]


def m_e064(d: dict[str, Any]) -> None:
    entry(d)["base"] = {"id": "C"}
    entry(d)["implications"][0]["at_base"] = "perfect_field"


def m_w052(d: dict[str, Any]) -> None:
    d["families"][0]["where"] = "s > 100"


def m_w065(d: dict[str, Any]) -> None:
    d["tables"][0]["cells"].append(
        {
            "target": {"n": 5},
            "source": {"i": 7},
            "value": {"latex": "\\mathbb{Z}/3", "plain": "Z/3"},
        }
    )
    d["tables"].append(
        {
            **d["tables"][0],
            "id": "tab2",
            "atlas": "cls",
            "cells": [
                {
                    "source": {"k": 2},
                    "value": {"latex": "\\mathbb{Z}/2", "plain": "Z/2"},
                }
            ],
        }
    )


def m_e070(d: dict[str, Any]) -> None:
    entry(d)["lean"]["declaration"] = "AtlasOfSpheres.Unstable.other"


def m_e071(d: dict[str, Any]) -> None:
    # a tracked Lean status, but the value is free text: no statement
    entry(d)["value"] = {"latex": "X", "plain": "some group nobody named"}


def m_e072(d: dict[str, Any]) -> None:
    entry(d)["lean"] = {
        "status": "none",
        "declaration": "AtlasOfSpheres.Unstable.deg",
    }


def m_e080(d: dict[str, Any]) -> None:
    del entry(d)["implications"][0]["at_base"]


def m_e083(d: dict[str, Any]) -> None:
    entry(d)["implications"][0]["via"] = "st"


def m_e084(d: dict[str, Any]) -> None:
    d["map_rules"][0]["property"] = "completion"  # `st` is a suspension


def stable_cell(d: dict[str, Any], k: int, plain: str, latex: str) -> None:
    d["tables"].append(
        {
            **d["tables"][0],
            "id": "stable",
            "atlas": "cls",
            "cells": [
                {"source": {"k": k}, "value": {"latex": latex, "plain": plain}}
            ],
        }
    )


def m_e085(d: dict[str, Any]) -> None:
    # a nonzero suspension into a stem that is 0
    d["map_rules"].append(
        {
            **d["map_rules"][0],
            "id": "nz",
            "where": "k == -1",
            "property": "nonzero",
        }
    )
    stable_cell(d, -1, "0", "0")


def m_w086(d: dict[str, Any]) -> None:
    # an image in 2·B for B = Z/2
    d["map_rules"].append(
        {
            **d["map_rules"][0],
            "id": "img",
            "where": "n == 1 and i == 2",
            "property": "image_in",
            "image_in": {"multiple": 2},
        }
    )
    stable_cell(d, 1, "Z/2", "\\mathbb{Z}/2")


def m_e088(d: dict[str, Any]) -> None:
    # the source a table was transcribed from, said to be second hand
    d["tables"][0]["citations"][0].update(
        {"role": "transcribed_from", "second_hand": True}
    )


def m_e089(d: dict[str, Any]) -> None:
    # citation_checked on a second-hand attribution alone
    d["tables"][0]["citations"][0]["second_hand"] = True


def m_e090(d: dict[str, Any]) -> None:
    # a formalization target naming no atlas item
    d["formalization_targets"] = [{"item": "nowhere", "why": "w"}]


def m_e091(d: dict[str, Any]) -> None:
    # a reference nobody has read, cited as if it had been
    d["references"][0]["not_seen"] = {"wanted": "w"}


def m_e093(d: dict[str, Any]) -> None:
    # a value resting on a machine proof that is only announced, marked citation_checked (SPEC §13.27)
    d["efforts"] = [
        {
            "id": "unaudited_release",
            "kind": "formalization",
            "title": "an unaudited Lean release",
            "system": "lean4_project",
            "status": "announced",
            "what": "w",
            "where": [{"url": "https://example.org/release"}],
            "checked": {"on": "2026-12-07", "by": "test"},
        }
    ]
    entry(d)["status"] = "conditional"
    entry(d)["conditional_on"] = ["unaudited_release"]


def m_e094(d: dict[str, Any]) -> None:
    # an open value bounded nonzero inside a vanishing region (SPEC §2.3.1)
    add_entry(
        d,
        level="sheaf",
        source={"a": 2, "b": 2},
        status="open_unknown",
        value={"latex": "?", "plain": "?", "bounds": {"nonzero": True}},
    )


def m_e104(d: dict[str, Any]) -> None:
    # an order bounded from below above its upper bound (SPEC §2.3.2; the rest in test_order_bounds.py)
    order = {"p": 2, "log_min": 3, "log_max": 2}
    add_entry(
        d,
        atlas="cls",
        level="sections",
        base={"id": "integral"},
        target={},
        source={"k": 1},
        status="open_unknown",
        value={"latex": "?", "plain": "?", "bounds": {"order": order}},
    )


def m_e103(d: dict[str, Any]) -> None:
    # stem 1 has one class on the Adams E_2 page, h1, so its 2-primary part has at most two elements (SPEC §13.38)
    add_entry(
        d,
        atlas="cls",
        level="sections",
        base={"id": "integral"},
        target={},
        source={"k": 1},
        value={"latex": "\\mathbb{Z}/4", "plain": "Z/4"},
    )


def m_w087(d: dict[str, Any]) -> None:
    # a problem whose history goes back in time
    d["problems"] = [
        {
            "id": "pb",
            "title": "a problem",
            "status": "refuted",
            "statement": "s",
            "history": [
                {
                    "date": 2023,
                    "event": "refuted",
                    "ref": "Ref1",
                    "locator": "Thm A",
                },
                {
                    "date": "1984-07",
                    "event": "stated",
                    "ref": "Ref1",
                    "locator": "10.5",
                },
            ],
            "about": [{"atlas": "cls"}],
            "verification": {"level": "unverified"},
        }
    ]


def m_w092(d: dict[str, Any]) -> None:
    # a title with bare TeX (UX review 2026-12-07)
    entry(d)["title"] = "The 1-stem: π_{n+1}(S^n) ≅ Z/2"


def m_e098(d: dict[str, Any]) -> None:
    element_table(d)["element_tables"][0]["elements"][0]["order"] = 4


def m_e099(d: dict[str, Any]) -> None:
    element_table(d)["element_tables"][1]["elements"][2]["detected_by"] = {
        "class": "h1"
    }


def m_e100(d: dict[str, Any]) -> None:
    relation(element_table(d), equals="\\sigma")


def m_e101(d: dict[str, Any]) -> None:
    relation(element_table(d), equals="\\nu")


def m_e102(d: dict[str, Any]) -> None:
    element_table(d)["element_tables"][1]["elements"].append(
        {"name": "\\eta", "source": {"k": 2}, "order": 2}
    )


def m_e105(d: dict[str, Any]) -> None:
    # `cls` is no atlas of compact groups, so it has no group of size 2
    d["real_forms"] = [
        {
            "id": "forms",
            "title": "Forms",
            "status": "proved",
            "citations": [{"ref": d["references"][0]["id"]}],
            "verification": {"level": "unverified"},
            "added": "2026-12-25",
            "forms": [
                {
                    "name": "G",
                    "compact": {"atlas": "cls", "n": 2},
                    "subgroup": "K",
                    "factors": [],
                }
            ],
        }
    ]


def m_e106(d: dict[str, Any]) -> None:
    table = element_table(d)["element_tables"][0]
    e = table["elements"][0]
    n, i = e["target"]["n"], e["source"]["i"]
    table["left_out"] = [{"k": i - n, "n": [n]}]


CASES: dict[str, Callable[[dict[str, Any]], str | None]] = {
    name[2:].upper(): fn
    for name, fn in list(globals().items())
    if name.startswith("m_")
}


# ---- the same codes at their other places: code, what is changed, where the finding points


def sequence_term(d: dict[str, Any], j: int, **kw: Any) -> None:
    terms = d["sequences"][0]["terms"]
    terms[j] = {**terms[j], **kw}


def x_sequence_index(d: dict[str, Any]) -> None:
    sequence(d)
    sequence_term(d, 0, target={"n": "j"})  # no parameter j


def x_sequence_source(d: dict[str, Any]) -> None:
    sequence(d)
    sequence_term(d, 0, source={"i": "i +"})


def x_sequence_cell(d: dict[str, Any]) -> None:
    sequence(d)
    sequence_term(d, 1, source={"k": "i"})  # S^n has pi_i


def x_sheaf_pattern(d: dict[str, Any]) -> None:
    d["vocabularies"]["sheaves"].append(
        {"id": "X", "latex": "X_{#1}", "plain": "X_#1", "indexed": True}
    )


def x_lean_slot(d: dict[str, Any]) -> None:
    d["vocabularies"]["symbols"] = [
        {
            "id": "X",
            "plain": "X_#0",
            "latex": "X_{#0}",
            "role": "group",
            "lean": "X #1",
        }
    ]


def x_base_prime(d: dict[str, Any]) -> None:
    d["vocabularies"]["bases"][2]["localization"] = {
        "kind": "completion",
        "at": 4,
    }


def x_base_parent(d: dict[str, Any]) -> None:
    d["vocabularies"]["bases"][1]["localization"] = {
        "kind": "completion",
        "at": 2,
    }


def x_inverted_not_primes(d: dict[str, Any]) -> None:
    away_from_6(d, "0", "0")
    d["vocabularies"]["bases"][-1]["localization"] = {
        "kind": "inversion",
        "at": [3, 2],
    }


def x_padic_after_text(d: dict[str, Any]) -> None:
    cells = d["tables"][0]["cells"]
    cells[0]["value"] = {"latex": "X", "plain": "some group nobody named"}
    cells[1]["value"] = {"latex": "\\mathbb{Z}_{2}", "plain": "Z_2"}


def x_rational_family(d: dict[str, Any]) -> None:
    d["families"][0].update(
        localization={"kind": "rationalization"},
        value={"latex": "\\mathbb{Z}/@{q}", "plain": "Z/@{q}"},
    )


def x_map_property(d: dict[str, Any]) -> None:
    d["map_rules"][0].update(
        property="nonzero", localization={"kind": "completion", "at": 2}
    )


ELSEWHERE: list[tuple[str, Callable[[dict[str, Any]], None], str]] = [
    ("E050", x_sequence_index, "sequences[seq].terms[0].target.n"),
    ("E050", x_sequence_source, "sequences[seq].terms[0].source.i"),
    ("E025", x_sequence_cell, "sequences[seq].terms[1]"),
    ("E053", x_sheaf_pattern, "vocabularies.sheaves[X]"),
    ("E053", x_lean_slot, "vocabularies.symbols[X].lean"),
    ("E034", x_base_prime, "vocabularies.bases[integral].localization"),
    ("E034", x_base_parent, "vocabularies.bases[C].localization"),
    ("E034", x_inverted_not_primes, "vocabularies.bases[p_geq_5].localization"),
    ("E035", x_padic_after_text, "tables[tab].cells[1].value"),
    ("E037", x_rational_family, "families[line].value"),
    ("E081", x_map_property, "map_rules[freud].localization"),
]


@pytest.mark.parametrize(
    ("code", "change", "where"),
    ELSEWHERE,
    ids=lambda x: getattr(x, "__name__", None),
)
def test_code_at_its_place(
    code: str, change: Callable[[dict[str, Any]], None], where: str
) -> None:
    """The finding points at the place that is wrong, and nothing else is of this code."""
    d = minimal()
    change(d)
    found = [
        (x.code, format_path(d, x.path))
        for x in (schema_findings(d, SCHEMA_JSON) or check_all(d))
    ]
    assert [p for c, p in found if c == code] == [where], found


# ---- a formula that cannot be read, at every place a formula stands


def rule_of(d: dict[str, Any], **kw: Any) -> None:
    """The rule of the fixture as one of another kind."""
    d["rules"][0].update(kw)


def map_rule_into_a_multiple(d: dict[str, Any]) -> None:
    d["map_rules"][0].update(property="image_in", image_in={"multiple": BAD})


BAD = "i +"
FORMULAS: list[tuple[Callable[[dict[str, Any]], None], str]] = [
    (lambda d: d["families"][0].update(where=BAD), "families[line].where"),
    (
        lambda d: d["families"][0]["target"].update(p=BAD),
        "families[line].target.p",
    ),
    (
        lambda d: d["families"][0]["source"].update(b=BAD),
        "families[line].source.b",
    ),
    (
        lambda d: d["families"][0]["value"].update(index=BAD),
        "families[line].value.index",
    ),
    (
        lambda d: d["families"][0].update(
            value={"latex": "\\mathbb{Z}/2", "plain": "Z/@{b +}"}
        ),
        "families[line].value.plain",
    ),
    (lambda d: rule_of(d, where=BAD), "rules[vanish].where"),
    (
        lambda d: rule_of(
            d, kind="exponent", exponent={"prime": 2, "power": BAD}
        ),
        "rules[vanish].exponent.power",
    ),
    (lambda d: d["map_rules"][0].update(where=BAD), "map_rules[freud].where"),
    (map_rule_into_a_multiple, "map_rules[freud].image_in.multiple"),
    (lambda d: sequence(d, where=BAD), "sequences[seq].where"),
    (
        lambda d: d["vocabularies"]["sheaves"][0]["normalize"][1].update(
            when=BAD
        ),
        "vocabularies.sheaves[KMW].normalize[1].when",
    ),
    (
        lambda d: d["vocabularies"]["sheaves"][0].update(
            evaluations=[
                {
                    "base": "C",
                    "when": BAD,
                    "latex": "0",
                    "plain": "0",
                    "citations": [{"ref": "Ref1", "locator": "Thm 1"}],
                    "verification": {"level": "unverified"},
                }
            ]
        ),
        "vocabularies.sheaves[KMW].evaluations[0].when",
    ),
]


@pytest.mark.parametrize(
    ("change", "where"), FORMULAS, ids=[w for _, w in FORMULAS]
)
def test_a_formula_that_cannot_be_read_is_found_where_it_stands(
    change: Callable[[dict[str, Any]], None], where: str
) -> None:
    d = minimal()
    change(d)
    assert not schema_findings(d, SCHEMA_JSON)
    found = [(x.code, format_path(d, x.path)) for x in check_all(d)]
    assert ("E050", where) in found, found


def test_every_code_has_a_case() -> None:
    assert set(CODES) == set(CASES), set(CODES) ^ set(CASES)


def test_minimal_fixture_is_clean(validate_codes: ValidateCodes) -> None:
    assert validate_codes(minimal()) == []


@pytest.mark.parametrize("code", sorted(CASES))
def test_code(code: str, validate_codes: ValidateCodes) -> None:
    d = minimal()
    out = CASES[code](d)
    codes = validate_codes(out if isinstance(out, str) else d)
    assert code in codes, codes


def test_short_summary_with_short_quote_is_clean(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["vocabularies"]["techniques"][0]["summary"] = {
        "text": "A brief account with a “short quotation of six words” and $\\pi_{1,0}$.",
        "citations": [
            {"ref": entry(d)["citations"][0]["ref"], "locator": "Thm 1"}
        ],
        "verification": {
            "level": "citation_checked",
            "by": "claude",
            "date": "2026-12-04",
        },
    }
    assert validate_codes(d) == []


def note(d: dict[str, Any], **kw: Any) -> None:
    n = {
        "id": "why",
        "kind": "numerology",
        "title": "Why",
        "text": "Because $2+2=4$, as “the source says”.",
        "about": [{"atlas": "cls", "source": {"k": 2}}],
        "citations": [
            {"ref": entry(d)["citations"][0]["ref"], "locator": "Thm 1"}
        ],
        "verification": {
            "level": "citation_checked",
            "by": "claude",
            "date": "2026-12-04",
        },
    }
    n.update(kw)
    d["notes"] = [n]


def test_short_note_is_clean(validate_codes: ValidateCodes) -> None:
    d = minimal()
    note(d)
    assert validate_codes(d) == []


@pytest.mark.parametrize(
    "kw, code",
    [
        ({"text": " ".join(["word"] * 161)}, "E046"),
        ({"citations": [{"ref": "Nobody1999", "locator": "Thm 1"}]}, "E014"),
        ({"about": [{"atlas": "nowhere", "source": {"k": 2}}]}, "E023"),
        ({"about": [{"atlas": "cls", "source": {"n": 2}}]}, "E025"),
        (
            {
                "verification": {
                    "level": "citation_checked",
                    "by": None,
                    "date": None,
                }
            },
            "E045",
        ),
    ],
)
def test_bad_note(
    kw: dict[str, Any], code: str, validate_codes: ValidateCodes
) -> None:
    d = minimal()
    note(d, **kw)
    assert code in validate_codes(d)


@pytest.mark.parametrize(
    "words, locator, codes",
    [(120, "Thm 1", []), (121, "Thm 1", ["E046"]), (5, None, ["E046"])],
)
def test_technique_example_is_brief_and_located(
    words: int,
    locator: str | None,
    codes: list[str],
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    cite: dict[str, Any] = {"ref": entry(d)["citations"][0]["ref"]}
    if locator:
        cite["locator"] = locator
    d["vocabularies"]["techniques"][0]["example"] = {
        "text": " ".join(["word"] * words),
        "citations": [cite],
        "verification": {
            "level": "citation_checked",
            "by": "claude",
            "date": "2026-12-23",
        },
    }
    assert validate_codes(d) == codes


def test_default_base_is_a_base_of_its_atlas(
    validate_codes: ValidateCodes,
) -> None:
    """An atlas may open on a base other than its first (motivic stable
    over ℂ, SEO audit 2026-12-07), but only on one of its own."""
    d = minimal()
    d["atlases"][0]["default_base"] = "C"
    assert validate_codes(d) == []
    d["atlases"][0]["default_base"] = "integral"
    assert validate_codes(d) == ["E024"]
