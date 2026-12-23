"""Problems without a cell (SPEC §13.13): schema, checks, contributions, bundle."""

from __future__ import annotations

import copy
from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_plain
from conftest import CHECKED, ValidateCodes, minimal

ROOT = Path(__file__).resolve().parents[1]

PROBLEM: dict[str, Any] = {
    "id": "telescope",
    "title": "The telescope conjecture",
    "status": "refuted",
    "statement": "The $T(n)$-local and $K(n)$-local categories agree.",
    "history": [
        {"date": 1984, "event": "stated", "ref": "Ref1", "locator": "10.5"},
        {
            "date": "1988",
            "event": "proved for n = 1",
            "ref": "Ref1",
            "locator": "Thm 10.12",
            "second_hand": True,
        },
        {
            "date": "2023-10",
            "event": "false for n ≥ 2",
            "ref": "Ref1",
            "locator": "Thm A",
        },
    ],
    "about": [{"atlas": "cls"}, {"atlas": "cls", "source": {"k": 3}}],
    "verification": dict(CHECKED),
    "added": "2026-12-04",
}


def with_problem(**kw: Any) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    p = copy.deepcopy(PROBLEM)
    p.update(kw)
    d["problems"] = [p]
    return d


def test_problem_is_clean(validate_codes: ValidateCodes) -> None:
    assert validate_codes(with_problem()) == []


@pytest.mark.parametrize(
    ("change", "code"),
    [
        ({"status": "solved"}, "E001"),
        ({"history": []}, "E001"),
        (
            {"history": [{"date": 1984, "event": "x", "ref": "Ref1"}]},
            "E001",
        ),
        (
            {
                "history": [
                    {"date": "84", "event": "x", "ref": "Ref1", "locator": "p"}
                ]
            },
            "E001",
        ),
        (
            {
                "history": [
                    {"date": 1984, "event": "x", "ref": "Nope", "locator": "p"}
                ]
            },
            "E014",
        ),
        ({"about": [{"atlas": "nowhere"}]}, "E023"),
        ({"about": [{"atlas": "cls", "source": {"n": 3}}]}, "E025"),
        ({"verification": {"level": "citation_checked"}}, "E045"),
        ({"statement": "word " * 161}, "E046"),
        ({"id": "tab"}, "E020"),  # one namespace with the other items
    ],
)
def test_problem_findings(
    change: dict[str, Any], code: str, validate_codes: ValidateCodes
) -> None:
    assert code in validate_codes(with_problem(**change))


def test_history_out_of_order(validate_codes: ValidateCodes) -> None:
    hist = copy.deepcopy(PROBLEM["history"])
    hist[0]["date"] = "1990-01-02"  # after 1988
    assert validate_codes(with_problem(history=hist)) == ["W087"]
    hist[0]["date"] = "1988"  # the same year is fine
    assert validate_codes(with_problem(history=hist)) == []


def test_contribution_adds_a_problem() -> None:
    import io

    from atlas import contrib
    from ruamel.yaml import YAML

    y = YAML()
    d = minimal()
    buf = io.StringIO()
    y.dump(d, buf)
    item = copy.deepcopy(PROBLEM)
    cbuf = io.StringIO()
    y.dump(
        {
            "changes": [
                {"action": "add", "collection": "problems", "item": item}
            ]
        },
        cbuf,
    )
    res = contrib.apply(
        buf.getvalue(), cbuf.getvalue(), ROOT / "schema" / "atlas.schema.json"
    )
    assert res.applied == [("add", "problems", "telescope")]
    assert [f["code"] for f in res.findings] == []
    # canonical order: problems after notes, keys in their order
    text = res.text
    assert text.index("\nproblems:") > text.index("\nentries:")
    pb = text[text.index("\nproblems:") :]
    assert pb.index("    status: refuted") < pb.index("    statement:")


def test_bundle_carries_problems() -> None:
    from build_browser_data import build

    bundle = build(with_problem(), None)
    assert [p["id"] for p in bundle["problems"]] == ["telescope"]
    assert build(minimal(), None)["problems"] == []


def test_every_unsettled_problem_says_what_is_left() -> None:
    """The table on /open/ has a column for it (Konrad, 2026-12-23); a settled problem has nothing left."""
    atlas = load_plain(ROOT / "data/atlas.yaml")
    for p in atlas["problems"]:
        unsettled = p["status"] in {"open", "partly"}
        assert bool(p.get("remaining")) == unsettled, p["id"]
