"""SPEC §13.17: efforts (formalizations, computational tools) and formalization targets."""

from __future__ import annotations

from typing import Any

from conftest import ValidateCodes, minimal


def effort(**kw: Any) -> dict[str, Any]:
    e = {
        "id": "brunerie_pi4_s3",
        "kind": "formalization",
        "title": "π₄(S³) ≅ ℤ/2 in Cubical Agda",
        "system": "cubical_agda",
        "status": "project_complete",
        "what": "$\\pi_4(S^3)\\cong\\mathbb{Z}/2$.",
        "where": [{"url": "https://github.com/agda/cubical"}],
        "checked": {"on": "2026-12-05", "by": "test"},
    }
    e.update(kw)
    return e


def test_a_valid_effort_and_target(validate_codes: ValidateCodes) -> None:
    d = minimal()
    item = d["tables"][0]["id"]
    d["efforts"] = [
        effort(about=[item]),
        effort(
            id="bruner_ext",
            kind="tool",
            system="program",
            status="available",
            title="Bruner's Ext programs",
            range="stems ≤ 200 at p = 2",
        ),
    ]
    d["formalization_targets"] = [{"item": item, "why": "mathlib notions only"}]
    assert validate_codes(d) == []


def test_unknown_items_and_duplicates(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["efforts"] = [effort(about=["nowhere"]), effort()]
    d["formalization_targets"] = [{"item": "nowhere", "why": "x"}]
    assert sorted(validate_codes(d)) == ["E020", "E090", "E090"]


def test_kind_and_system_agree(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["efforts"] = [
        effort(kind="tool")
    ]  # a tool must be a `program`, with a tool status
    assert set(validate_codes(d)) == {"E001"}
    d["efforts"] = [effort(system="program")]  # a formalization must not be
    assert validate_codes(d) == ["E001"]


def test_conditional_on_an_effort(validate_codes: ValidateCodes) -> None:
    """SPEC §13.27: a value may rest on a machine effort; while the effort is unfinished the value stays unverified."""
    d = minimal()
    d["efforts"] = [
        effort(id="release", status="announced", system="lean4_project")
    ]
    e = d["entries"][0]
    e["status"] = "conditional"
    e["conditional_on"] = ["release"]
    e["verification"] = {"level": "unverified"}
    assert validate_codes(d) == []
    e["verification"] = {
        "level": "citation_checked",
        "by": "x",
        "date": "2026-12-07",
        "note": "n",
    }
    assert validate_codes(d) == ["E093"]
    d["efforts"][0]["status"] = (
        "project_complete"  # finished: the usual path to citation_checked
    )
    assert validate_codes(d) == []
    e["conditional_on"] = ["nowhere"]
    assert validate_codes(d) == ["E017"]
