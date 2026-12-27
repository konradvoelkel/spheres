"""A contribution that is wrong in its form gets an answer, never an exception: the moderator sees the page of findings, or one
sentence that says why it cannot be applied (`ContributionError`)."""

from __future__ import annotations

import copy
import json
from typing import Any

import pytest
from atlas.contrib import ContributionError, apply
from conftest import SCHEMA, minimal, small_text
from fmt_atlas import entry_key, order_problems

ATLAS = small_text(minimal())
GOOD = {**minimal()["entries"][0], "id": "deg_2", "base": {"id": "C"}}
GOOD["source"] = {"a": 4, "b": 2}
GOOD["implications"] = []
GOOD["lean"] = {"status": "none"}


def contribution(item: Any, collection: str = "entries") -> str:
    # JSON is YAML
    change = {"action": "add", "collection": collection, "item": item}
    return json.dumps({"changes": [change]})


@pytest.mark.parametrize(
    "text",
    [
        "",
        "5",
        "changes: 5",
        "changes: [5]",
        "changes: [{action: add, collection: entries, item: [1]}]",
        "a: 2026-13-40",
        "a: &a [*a]",
        "\t- a: b",
        "[" * 3000,
    ],
)
def test_what_is_no_contribution_is_refused(text: str) -> None:
    with pytest.raises(ContributionError):
        apply(ATLAS, text, SCHEMA)


@pytest.mark.parametrize(
    ("key", "value"),
    [
        ("base", "C"),
        ("base", 5),
        ("target", 5),
        ("target", ["p"]),
        ("target", {"p": None, "q": 2}),
        ("source", {"a": [1], "b": 2}),
        ("source", None),
        ("citations", 5),
        ("value", []),
        ("verification", "unverified"),
        ("lean", []),
    ],
)
def test_a_part_in_the_wrong_form_is_a_finding(key: str, value: Any) -> None:
    r = apply(ATLAS, contribution({**GOOD, key: value}), SCHEMA)
    assert not r.ok
    assert any(f["path"].startswith("entries[deg_2]") for f in r.errors)


def test_a_dissent_entry_with_numbers_for_lists() -> None:
    r = apply(
        ATLAS,
        contribution({"id": "err", "sources": 5, "about": 1.5}, "errata"),
        SCHEMA,
    )
    assert not r.ok


def test_the_stable_group_stands_after_the_numbers() -> None:
    """A size n may be `inf`, beside entries whose n is a number."""
    atlases = ["groups"]
    e = {"atlas": "groups", "source": {"i": 3}, "base": {"id": "integral"}}
    entries = [
        {**copy.deepcopy(e), "id": f"n{n}", "target": {"n": n}}
        for n in (3, 12, "inf")
    ]
    keys = [entry_key(atlases, x) for x in entries]
    assert None not in keys and keys == sorted(keys, key=lambda k: k or ())
    doc: Any = {"atlases": [{"id": "groups"}], "entries": entries}
    assert order_problems(doc) == []
    doc["entries"] = entries[::-1]
    assert len(order_problems(doc)) == 2


def test_the_entry_itself_is_accepted() -> None:
    r = apply(ATLAS, contribution(GOOD), SCHEMA)
    assert r.ok, r.errors


@pytest.mark.parametrize(
    ("plain", "why"),
    [
        ("(Z/2)^999999999", "summands"),
        ("(((Z/2)^100)^100)^100", "summands"),
        ("Z/" + "9" * 40, "factor"),
        ("(" * 200 + "Z" + ")" * 200, "nested"),
        ("Z" + "/2" * 200, "nested"),
        ("Z . " * 200 + "Z", "nested"),
        ("Z + " * 2000 + "Z", "characters"),
    ],
)
def test_a_value_that_would_keep_the_check_busy_is_no_term(
    plain: str, why: str
) -> None:
    item = {**GOOD, "value": {"latex": "x", "plain": plain}}
    r = apply(ATLAS, contribution(item), SCHEMA)
    assert [f["code"] for f in r.findings] == ["W067"], r.findings
    assert why in r.findings[0]["message"]


@pytest.mark.parametrize("where", ["1 % 0", "k % 0 == 0", "adams_m(1) == 2"])
@pytest.mark.parametrize("collection", ["rules", "map_rules", "families"])
def test_a_condition_without_a_value_is_a_finding(
    collection: str, where: str
) -> None:
    item = {**minimal()[collection][0], "id": "another"}
    if collection == "families":
        where = where.replace("k", item["params"][0])
    item["where"] = where
    r = apply(ATLAS, contribution(item, collection), SCHEMA)
    assert "E050" in {f["code"] for f in r.errors}, r.findings


def test_a_family_that_would_search_for_hours_is_a_finding() -> None:
    f = {**minimal()["families"][0], "id": "wide"}
    f["params"] = [*f["params"], *"uvwxyz"]
    r = apply(ATLAS, contribution(f, "families"), SCHEMA)
    assert any("combinations" in e["message"] for e in r.errors), r.findings


def test_an_integer_is_written_as_one() -> None:
    r = apply(
        ATLAS, contribution({**GOOD, "target": {"p": 3.0, "q": 2}}), SCHEMA
    )
    assert [f["code"] for f in r.errors] == ["E001"]
