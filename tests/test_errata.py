"""Mistakes in the literature (SPEC §13.14): the `errata` collection, its checks, contributions and bundle."""

from __future__ import annotations

import copy
from typing import Any

import pytest
from atlas import domain
from atlas.contrib import ContributionError, apply
from atlas.loader import to_plain, yaml_rt
from conftest import (
    SCHEMA,
    ValidateCodes,
    minimal,
    real_plain,
    small,
    small_text,
)

CHECKED = {"level": "citation_checked", "by": "test", "date": "2026-12-04"}


def erratum(**kw: Any) -> dict[str, Any]:
    e: dict[str, Any] = {
        "id": "typo",
        "kind": "misprint",
        "title": "A misprint in the table",
        "statement": "The table prints $\\mathbb{Z}/4$; the theorem gives $\\mathbb{Z}/2$.",
        "sources": [
            {"ref": "Ref1", "locator": "Table, p. 9", "says": "Z/4"},
            {
                "ref": "Ref1",
                "locator": "Thm 1",
                "says": "Z/2, “with one named generator”",
            },
        ],
        "about": [{"atlas": "cls", "source": {"k": 2}}],
        "resolution": {
            "state": "resolved",
            "basis": "source",
            "text": "The theorem and its proof settle it.",
            "by": [{"ref": "Ref1", "locator": "Thm 1"}],
        },
        "atlas_choice": "The atlas enters the theorem's group.",
        "verification": dict(CHECKED),
        "added": "2026-12-04",
    }
    e.update(kw)
    return e


def with_erratum(**kw: Any) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    d["errata"] = [erratum(**kw)]
    return d


def test_erratum_is_clean(validate_codes: ValidateCodes) -> None:
    assert validate_codes(with_erratum()) == []
    # a cell of a paged atlas with its target, and a whole column of the classical atlas without one
    d = with_erratum(
        about=[
            {
                "atlas": "mot",
                "target": {"p": 3, "q": 2},
                "source": {"a": 3, "b": 2},
            },
            {"atlas": "cl", "source": {"i": 5}},
        ]
    )
    assert validate_codes(d) == []


LONG = "“" + " ".join(["word"] * 16) + "”"


@pytest.mark.parametrize(
    "kw, code",
    [
        ({"kind": "typo"}, "E001"),
        ({"resolution": {"state": "maybe", "text": "t"}}, "E001"),
        ({"sources": []}, "E001"),
        (
            {"sources": [{"ref": "Ref1", "locator": "p. 1"}]},
            "E001",
        ),  # no `says`
        ({"atlas_choice": None}, "E001"),
        (
            {
                "sources": [
                    {"ref": "Nobody1999", "locator": "p. 1", "says": "x"}
                ]
            },
            "E014",
        ),
        (
            {
                "resolution": {
                    "state": "resolved",
                    "basis": "other",
                    "text": "t",
                    "by": [{"ref": "Nobody1999", "locator": "p. 1"}],
                }
            },
            "E014",
        ),
        ({"about": [{"atlas": "nowhere", "source": {"k": 2}}]}, "E023"),
        ({"about": [{"atlas": "cls", "source": {"n": 2}}]}, "E025"),
        ({"about": [{"atlas": "cl", "source": {"n": 2}}]}, "E025"),
        ({"about": [{"atlas": "cls", "source": {"k": 40}}]}, "E032"),
        ({"about": [{"atlas": "cl", "source": {"i": 99}}]}, "E032"),
        (
            {
                "about": [
                    {"atlas": "cl", "target": {"n": 2}, "source": {"i": 30}}
                ]
            },
            "E032",
        ),
        (
            {"sources": [{"ref": "Ref1", "locator": "p. 1", "says": LONG}]},
            "E046",
        ),
        ({"statement": f"It says {LONG}."}, "E046"),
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
        ({"id": "deg"}, "E020"),  # the id of an entry
    ],
)
def test_bad_erratum(
    kw: dict[str, Any], code: str, validate_codes: ValidateCodes
) -> None:
    assert code in validate_codes(with_erratum(**kw))


@pytest.mark.parametrize(
    "kw",
    [
        # a disagreement has two sides
        {
            "kind": "disagreement",
            "sources": [{"ref": "Ref1", "locator": "p. 1", "says": "x"}],
        },
        # resolved: named what settles it
        {
            "resolution": {
                "state": "resolved",
                "basis": "other",
                "text": "settled",
            }
        },
        # ... and on whose word it is settled
        {
            "resolution": {
                "state": "resolved",
                "text": "t",
                "by": [{"ref": "Ref1", "locator": "Thm 1"}],
            }
        },
        # an open one is not settled on anybody's word
        {"resolution": {"state": "open", "basis": "atlas", "text": "t"}},
        # the paper to correct is one of the sources
        {
            "correction": {
                "ref": "Ref2",
                "place": "Table, p. 9",
                "printed": "Z/4",
                "correct": "Z/2",
            }
        },
        # a misprint is settled by the source's own text
        {
            "resolution": {
                "state": "resolved",
                "basis": "other",
                "text": "t",
                "by": [{"ref": "Ref2", "locator": "Thm 9"}],
            },
        },
    ],
)
def test_e048(kw: dict[str, Any], validate_codes: ValidateCodes) -> None:
    d = with_erratum(**kw)
    d["references"].append(
        {
            "id": "Ref2",
            "type": "book",
            "authors": ["B"],
            "title": "U",
            "year": 2001,
        }
    )
    assert "E048" in validate_codes(d)


def test_open_erratum_needs_no_by(validate_codes: ValidateCodes) -> None:
    d = with_erratum(
        kind="disagreement",
        resolution={"state": "open", "text": "Not settled."},
    )
    assert validate_codes(d) == []


def test_didnt_understand(validate_codes: ValidateCodes) -> None:
    # "Didn't understand" (Konrad, 2026-12-07): one source is enough, open until an expert settles the reading
    d = with_erratum(
        kind="unclear",
        sources=[
            {
                "ref": "Ref1",
                "locator": "Thm 2",
                "says": "a range printed as d ≥ 0",
            }
        ],
        resolution={"state": "open", "text": "Two readings; for an expert."},
        verification={"level": "unverified"},
    )
    assert validate_codes(d) == []
    assert domain.build(d).errata["typo"].kind == "unclear"
    # settled later: then it names what settles it, like every erratum
    d["errata"][0]["resolution"] = {"state": "resolved", "text": "Settled."}
    assert "E048" in validate_codes(d)


def test_correction_is_a_line_of_the_table(
    validate_codes: ValidateCodes,
) -> None:
    line = {
        "ref": "Ref1",
        "place": "Table, p. 9",
        "printed": "$\\mathbb{Z}/4$",
        "correct": "$\\mathbb{Z}/2$",
    }
    assert validate_codes(with_erratum(correction=line)) == []
    del line["correct"]
    assert "E001" in validate_codes(with_erratum(correction=line))


def test_domain_carries_errata() -> None:
    d = with_erratum()
    dom = domain.build(d)
    e = dom.errata["typo"]
    assert e.state == "resolved" and e.kind == "misprint"
    assert [c.ref for c in e.sources] == ["Ref1", "Ref1"] and e.sources[
        0
    ].note == "Z/4"
    bad = copy.deepcopy(d)
    bad["errata"][0]["resolution"] = {"state": "resolved", "text": "t"}
    with pytest.raises(Exception, match="resolved without"):
        domain.build(bad)


def test_bundle_carries_errata() -> None:
    from build_browser_data import build

    bundle = build(with_erratum(), None)
    assert [e["id"] for e in bundle["errata"]] == ["typo"]
    assert bundle["counts"]["errata"] == 1
    assert build(minimal(), None)["errata"] == []


# ---- contributions --------------------------------------------------------------------------

ITEM = """\
changes:
  - action: {action}
    collection: errata
    item:
      id: aww_conjecture_5_2_10_subscript
      kind: error
      title: A test erratum
      statement: The source prints $\\pi_n$ where $\\pi_{{n+i}}$ is meant.
      sources:
        - {{ref: AsokWickelgrenWilliams2017, locator: 'Conjecture 5.2.10 (v2, p. 51)', says: '{says}'}}
      resolution: {{state: open, text: Not settled.}}
      atlas_choice: The atlas keeps $i=0$.
      verification: {{level: unverified}}
      added: '2026-12-04'
"""


def atlas_with_the_erratum() -> str:
    """The small atlas with the erratum of ITEM (and its reference, from the real atlas)."""
    d = small()
    d["references"].append(
        next(
            r
            for r in real_plain()["references"]
            if r["id"] == "AsokWickelgrenWilliams2017"
        )
    )
    item = ITEM.format(action="add", says="as printed")
    d["errata"] = [to_plain(yaml_rt().load(item))["changes"][0]["item"]]
    return small_text(d)


def test_contribution_replaces_and_adds_errata() -> None:
    text = atlas_with_the_erratum()
    r = apply(
        text, ITEM.format(action="replace", says="pi_n for all i"), SCHEMA
    )
    assert r.ok, r.errors
    assert r.applied == [
        ("replace", "errata", "aww_conjecture_5_2_10_subscript")
    ]
    after = to_plain(yaml_rt().load(r.text))
    (e,) = [
        x
        for x in after["errata"]
        if x["id"] == "aww_conjecture_5_2_10_subscript"
    ]
    assert e["sources"][0]["says"] == "pi_n for all i"
    assert list(e) == [  # canonical key order
        "id",
        "kind",
        "title",
        "statement",
        "sources",
        "resolution",
        "atlas_choice",
        "verification",
        "added",
    ]
    with pytest.raises(ContributionError, match="already has id"):
        apply(text, ITEM.format(action="add", says="x"), SCHEMA)
    added = apply(
        text,
        ITEM.format(action="add", says="x").replace(
            "id: aww_conjecture_5_2_10_subscript", "id: another_erratum"
        ),
        SCHEMA,
    )
    assert added.ok, added.errors
    after = to_plain(yaml_rt().load(added.text))
    assert [x["id"] for x in after["errata"]][-1] == "another_erratum"


def test_contribution_with_an_unknown_reference_is_reported() -> None:
    text = atlas_with_the_erratum()
    bad = ITEM.format(action="replace", says="x").replace(
        "ref: AsokWickelgrenWilliams2017", "ref: Nobody1999"
    )
    r = apply(text, bad, SCHEMA)
    assert not r.ok and {f["code"] for f in r.errors} == {"E014"}
