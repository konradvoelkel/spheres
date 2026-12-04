"""Citation roles and a table cell's own sources (SPEC §13.10)."""

from __future__ import annotations

import copy
from typing import Any

import deal
import pytest
from atlas import domain
from atlas.model import Atlas
from conftest import ValidateCodes, minimal

ORIGINAL = {
    "ref": "Ref1",
    "locator": "Thm 3",
    "role": "original",
    "second_hand": True,
    "note": "attributed there",
}


def with_cell_citations(
    cits: list[dict[str, Any]], table_cits: list[dict[str, Any]] | None = None
) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    tb = d["tables"][0]
    tb["cells"][1]["citations"] = cits
    if table_cits is not None:
        tb["citations"] = table_cits
    return d


def test_roles_and_cell_citations_are_clean(
    validate_codes: ValidateCodes,
) -> None:
    d = with_cell_citations(
        [ORIGINAL],
        [
            {"ref": "Ref1", "locator": "p. 1", "role": "transcribed_from"},
            {"ref": "Ref1", "locator": "Ch. XIV", "role": "original"},
        ],
    )
    assert validate_codes(d) == []
    # the domain keeps them
    tab = domain.build(d).tables["tab"]
    (c,) = tab.cells[1].citations
    assert (c.role, c.second_hand) == ("original", True)
    assert tab.citations[0].role == "transcribed_from"


@pytest.mark.parametrize(
    ("cits", "code"),
    [
        ([{**ORIGINAL, "ref": "Nope"}], "E014"),
        ([{**ORIGINAL, "role": "first"}], "E001"),
        ([], "E001"),
        ([{**ORIGINAL, "role": "transcribed_from"}], "E088"),
    ],
)
def test_cell_citation_findings(
    cits: list[dict[str, Any]], code: str, validate_codes: ValidateCodes
) -> None:
    assert code in validate_codes(with_cell_citations(cits))


def test_checked_on_second_hand_only(validate_codes: ValidateCodes) -> None:
    d = minimal()
    second = {"ref": "Ref1", "locator": "p. 1", "second_hand": True}
    d["tables"][0]["citations"] = [second]
    assert validate_codes(d) == ["E089"]
    d["tables"][0]["citations"] = [second, {"ref": "Ref1", "locator": "p. 2"}]
    assert validate_codes(d) == []
    d["tables"][0]["citations"] = [second]
    d["tables"][0]["verification"] = {"level": "unverified"}
    assert validate_codes(d) == []


def test_domain_refuses_a_second_hand_transcription() -> None:
    with pytest.raises(deal.InvContractError):
        domain.Citation("Ref1", "p. 1", None, "transcribed_from", True)
    with pytest.raises(deal.InvContractError):
        domain.Citation("Ref1", "p. 1", None, "copied", False)


def test_candidate_and_bundle_carry_the_cell_sources() -> None:
    from build_browser_data import build

    d = with_cell_citations([ORIGINAL])
    A = Atlas(d)
    c0, c1 = A.table_candidates(A.tables["tab"])
    assert "citations" not in c0.to_json()
    assert c1.to_json()["citations"] == [ORIGINAL]
    bundle = build(copy.deepcopy(d), None)
    cl = next(a for a in bundle["atlases"] if a["id"] == "cl")
    cits = [
        c.get("citations")
        for pg in cl["pages"]
        for cell in pg["cells"]
        for c in cell["cands"]
        if c.get("citations")
    ]
    assert cits and cits[0] == [ORIGINAL]
