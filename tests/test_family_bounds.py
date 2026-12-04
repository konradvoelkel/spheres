"""Families whose bounds are templates in their parameters (SPEC §2.3.1)."""

from __future__ import annotations

from typing import Any

from atlas.model import Atlas
from conftest import CHECKED, ValidateCodes, minimal


def image_of_j(**value: Any) -> dict[str, Any]:
    v = {
        "latex": "?",
        "plain": "?",
        "bounds": {
            "contains": ["\\mathbb{Z}/@{adams_m(4*s - 1)}"],
            "note": "the image of $J$, of order @{adams_m(4*s - 1)}",
        },
    }
    v.update(value)
    return {
        "id": "im_j",
        "atlas": "cls",
        "title": "Image of J",
        "params": ["s"],
        "where": "s >= 1",
        "source": {"k": "4*s - 1"},
        "base": {"id": "integral"},
        "level": "sections",
        "status": "open_unknown",
        "value": v,
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 1.5"}],
        "verification": dict(CHECKED),
        "added": "2026-12-04",
    }


def test_bounds_are_filled_per_cell(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["atlases"][2]["display"]["k_max"] = 8
    d["families"].append(image_of_j())
    assert validate_codes(d) == []
    cs = Atlas(d).family_candidates(d["families"][-1])
    assert {c.source["k"]: c.bounds for c in cs} == {
        3: {
            "contains": ["\\mathbb{Z}/24"],
            "note": "the image of $J$, of order 24",
        },
        7: {
            "contains": ["\\mathbb{Z}/240"],
            "note": "the image of $J$, of order 240",
        },
    }


def test_a_bad_template_in_bounds_is_an_expression_error(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["families"].append(
        image_of_j(bounds={"surjects_onto": ["\\mathbb{Z}/@{x + 1}"]})
    )
    assert "E050" in validate_codes(d)


def test_a_function_outside_its_domain_fails_the_expansion(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["families"].append(
        image_of_j(bounds={"contains": ["\\mathbb{Z}/@{adams_m(4*s)}"]})
    )
    assert "E050" in validate_codes(d)


def test_bundle_carries_the_bounds() -> None:
    from build_browser_data import build

    d = minimal()
    d["families"].append(image_of_j())
    b = build(d, None)
    (cls,) = [a for a in b["atlases"] if a["id"] == "cls"]
    (cell,) = [
        c for pg in cls["pages"] for c in pg["cells"] if c["source"] == {"k": 3}
    ]
    assert cell["cands"][0]["bounds"]["contains"] == ["\\mathbb{Z}/24"]
