"""Notes about a sphere (no `source` in `about`): validator, schema and the bundle's sphere links (2026-12-10)."""

from __future__ import annotations

from typing import Any

import pytest
from conftest import ValidateCodes, minimal
from test_codes import note


def sphere_note(about: list[dict[str, Any]]) -> dict[str, Any]:
    d = minimal()
    note(d, about=about)
    return d


def test_sphere_note_is_clean(validate_codes: ValidateCodes) -> None:
    assert (
        validate_codes(sphere_note([{"atlas": "cl", "target": {"n": 3}}])) == []
    )


@pytest.mark.parametrize(
    "about",
    [
        [
            {"atlas": "cl", "target": {"p": 3}}
        ],  # not the target keys of the kind
        [
            {"atlas": "cls", "target": {"n": 3}}
        ],  # a stable atlas has no sphere pages
    ],
)
def test_sphere_note_findings(
    about: list[dict[str, Any]], validate_codes: ValidateCodes
) -> None:
    assert "E025" in validate_codes(sphere_note(about))


def test_about_needs_a_source_or_a_target(
    validate_codes: ValidateCodes,
) -> None:
    assert validate_codes(
        sphere_note([{"atlas": "cl"}])
    )  # schema: neither source nor target


def test_bundle_sphere_links() -> None:
    """S^{7,4} realizes to S^7 (complex) and to S^3 (real) and goes to the sphere spectrum; the étale atlas has no sphere pages."""
    import json
    from pathlib import Path

    p = Path(__file__).resolve().parents[1] / "build" / "atlas-bundle.json"
    if not p.exists():
        pytest.skip("no bundle built")
    links = json.loads(p.read_text())["sphere_links"]
    got = {
        (x["map"], x["from_key"], x["to_key"])
        for x in links
        if x["from"] == "motivic_unstable"
    }
    assert ("complex_unstable", "7-4", "7") in got
    assert ("real_unstable", "7-4", "3") in got
    assert ("stab_motivic", "7-4", None) in got
    assert not [x for x in links if x["to"] == "etale"]
