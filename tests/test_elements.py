"""Element tables and relations (SPEC §13.39): the checks E098 to E102 on the minimal fixture."""

from __future__ import annotations

from typing import Any

import pytest
from atlas.checks_elements import ext_rows
from conftest import ValidateCodes, minimal

VERIFICATION = {"level": "unverified", "note": "a test"}


def element_table(d: dict[str, Any], **kw: Any) -> dict[str, Any]:
    """Two element tables: eta_4 in pi_5(S^4) (the fixture's table says Z/2) and eta, eta^2, nu in the stable stems."""
    common = {
        "base": {"id": "integral"},
        "status": "proved",
        "citations": [{"ref": "Ref1", "locator": "Table 1"}],
        "verification": VERIFICATION,
        "added": "2026-12-21",
    }
    unstable = {
        "id": "els_unstable",
        "atlas": "cl",
        "title": "Elements of the 1-stem",
        **common,
        "elements": [
            {
                "name": "\\eta_4",
                "target": {"n": 4},
                "source": {"i": 5},
                "order": 2,
                "basis": True,
            }
        ],
    }
    stable = {
        "id": "els_stable",
        "atlas": "cls",
        "title": "Elements of the first stems",
        **common,
        "ext": "classical-2",
        "elements": [
            {
                "name": "\\eta",
                "source": {"k": 1},
                "order": 2,
                "filtration": 1,
                "detected_by": {"class": "h1"},
            },
            {
                "name": "\\eta^2",
                "source": {"k": 2},
                "order": 2,
                "filtration": 2,
            },
            {
                "name": "\\nu",
                "source": {"k": 3},
                "order": 24,
                "filtration": 1,
                "detected_by": {"class": "h2"},
            },
        ],
    }
    unstable.update(kw)
    d["element_tables"] = [unstable, stable]
    return d


def relation(d: dict[str, Any], **kw: Any) -> dict[str, Any]:
    r = {
        "id": "eta_squared",
        "atlas": "cls",
        "title": "The square of $\\eta$",
        "base": {"id": "integral"},
        "kind": "product",
        "of": ["\\eta", "\\eta"],
        "equals": "\\eta^2",
        "status": "proved",
        "citations": [{"ref": "Ref1", "locator": "Table 1"}],
        "verification": VERIFICATION,
        "added": "2026-12-21",
    }
    r.update(kw)
    d.setdefault("relations", []).append(r)
    return d


def test_ext_rows_reads_the_classical_table() -> None:
    rows = ext_rows("classical-2")
    assert rows is not None
    assert rows["h1"] == [(1, 1)]
    assert rows["h2"] == [(3, 1)]
    assert ext_rows("no-such-table") is None


def test_elements_and_relations_are_clean(
    validate_codes: ValidateCodes,
) -> None:
    d = relation(element_table(minimal()))
    assert validate_codes(d) == []


@pytest.mark.parametrize(
    ("change", "code"),
    [
        # orders against the cell's value Z/2
        (
            lambda d: d["element_tables"][0]["elements"][0].update(order=4),
            "E098",
        ),
        # h1 is not in stem 3
        (
            lambda d: d["element_tables"][1]["elements"][2].update(
                detected_by={"class": "h1"}
            ),
            "E099",
        ),
        (lambda d: d["element_tables"][1].update(ext="nowhere"), "E099"),
        # a detecting class in an unstable atlas
        (
            lambda d: d["element_tables"][0]["elements"][0].update(
                detected_by={"class": "h1", "ext": "classical-2"}
            ),
            "E099",
        ),
        (lambda d: relation(d, id="r2", equals="\\sigma"), "E100"),
        (lambda d: relation(d, id="r2", equals="\\nu"), "E101"),
        # a product below the filtrations of its factors
        (
            lambda d: d["element_tables"][1]["elements"][1].update(
                filtration=1
            ),
            "E101",
        ),
        (
            lambda d: d["element_tables"][1]["elements"].append(
                {"name": "\\eta", "source": {"k": 2}, "order": 2}
            ),
            "E102",
        ),
        (lambda d: d["element_tables"][0].update(atlas="nowhere"), "E023"),
        (
            lambda d: d["element_tables"][0]["elements"][0].update(
                source={"k": 1}
            ),
            "E025",
        ),
    ],
)
def test_element_findings(
    change: Any, code: str, validate_codes: ValidateCodes
) -> None:
    d = relation(element_table(minimal()))
    change(d)
    assert code in validate_codes(d)


def test_a_toda_bracket_lies_one_stem_up(
    validate_codes: ValidateCodes,
) -> None:
    """<eta, nu, eta> contains nu^2: stem 1 + 3 + 1, one up, is 6 (Toda 1962, Ch. XIV)."""
    d = element_table(minimal())
    d["element_tables"][1]["elements"].append(
        {"name": "\\nu^2", "source": {"k": 6}, "order": 2}
    )
    relation(
        d,
        id="bracket",
        kind="toda_bracket",
        of=["\\eta", "\\nu", "\\eta"],
        equals="\\nu^2",
    )
    assert validate_codes(d) == []
    d["relations"][0]["equals"] = "\\eta^2"
    assert "E101" in validate_codes(d)


def test_a_hidden_extension_by_two(validate_codes: ValidateCodes) -> None:
    d = element_table(minimal())
    d["element_tables"][1]["elements"].append(
        {"name": "2\\nu", "source": {"k": 3}, "order": 12}
    )
    relation(d, kind="hidden_extension", of=["2", "\\nu"], equals="2\\nu")
    assert validate_codes(d) == []


def test_a_cell_left_out_has_no_elements(validate_codes: ValidateCodes) -> None:
    """`left_out` says that the group or its generators are not known (SPEC §13.53)."""
    d = element_table(minimal())
    table = d["element_tables"][0]
    n, i = (
        table["elements"][0][x][y]
        for x, y in (("target", "n"), ("source", "i"))
    )
    table["left_out"] = [{"k": 40, "n": [n]}]
    assert "E106" not in validate_codes(d)
    table["left_out"] = [{"k": i - n, "n": [n]}]
    assert "E106" in validate_codes(d)
