"""A family's values against the zeros of vanishing rules (E061) and of other families (E062)."""

from __future__ import annotations

from typing import Any

import pytest
from conftest import SCHEMA, ValidateCodes, minimal

RATIONAL = {"kind": "rationalization"}


def rule(where: str, **kw: Any) -> dict[str, Any]:
    d = minimal()
    d["rules"].append(
        {**d["rules"][0], "id": "zero", "where": where, **kw},
    )
    return d


def zero_family(where: str, **kw: Any) -> dict[str, Any]:
    """The fixture's family K^MW_{q-b} on the line a - b = p - q, and a second one that says 0 on a part of it."""
    d = minimal()
    d["families"].append(
        {
            **d["families"][0],
            "id": "zeros",
            "where": f"{d['families'][0]['where']} and {where}",
            "value": {"latex": "0", "plain": "0"},
            **kw,
        }
    )
    return d


def test_a_rule_that_says_0_on_a_family(validate_codes: ValidateCodes) -> None:
    """The gap of 2026-12-24: only entries and table cells were compared with vanishing rules."""
    assert validate_codes(minimal()) == []
    assert validate_codes(rule("m == 0 and q == 1")) == ["E061"]


def test_a_family_that_says_0_on_another(
    validate_codes: ValidateCodes,
) -> None:
    assert validate_codes(zero_family("q == 1")) == ["E062"]


def test_one_shared_base_is_enough(validate_codes: ValidateCodes) -> None:
    # one of the two over C, the other over every perfect field, so also over C
    d = rule("m == 0 and q == 1", base={"id": "C"})
    assert validate_codes(d) == ["E061"]
    d["families"][0]["base"] = {"id": "C"}
    d["rules"][-1]["base"] = {"id": "perfect_field"}
    assert validate_codes(d) == ["E061"]


def test_a_localized_zero_says_nothing_about_the_integral_value(
    validate_codes: ValidateCodes,
) -> None:
    assert (
        validate_codes(rule("m == 0 and q == 1", localization=RATIONAL)) == []
    )
    assert validate_codes(zero_family("q == 1", localization=RATIONAL)) == []


@pytest.mark.parametrize(
    ("value", "status", "codes"),
    [
        ({"latex": "Z/2", "plain": "Z/2"}, "proved", ["E061"]),
        ({"latex": "0", "plain": "0"}, "proved", []),
        # an open value contradicts nothing
        ({"latex": "?", "plain": "?"}, "open_unknown", []),
        # a name in free text may stand for 0 (W067: it is no term)
        ({"latex": "A", "plain": "A_{1}"}, "proved", ["W067"]),
    ],
)
def test_which_values_contradict_0(
    value: dict[str, Any],
    status: str,
    codes: list[str],
    validate_codes: ValidateCodes,
) -> None:
    d = rule("m == 0 and q == 1")
    d["families"][0].update(value=value, status=status)
    assert validate_codes(d) == codes


def test_one_finding_names_both_and_a_cell(tmp_path: Any) -> None:
    import json

    from validate_atlas import validate

    f = tmp_path / "atlas.yaml"
    f.write_text(json.dumps(rule("m == 0 and q == 1")), encoding="utf-8")
    [found] = validate(f, SCHEMA)[0]
    assert "'line'" in found.message and "'zero'" in found.message
    assert "q=1" in found.message and "cell(s)" in found.message
