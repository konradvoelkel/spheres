"""The page /how-known/ (SPEC §9.18a): how scripts/how_known.py sorts a value, and the records in web/content/how-known.json."""

from __future__ import annotations

from typing import Any

import how_known
import pytest
from conftest import real_plain

KNOWN: dict[str, Any] = {
    "works": {
        "Hand": {"program": False, "searched": "all of it"},
        "Machine": {
            "program": True,
            "where": "p. 1",
            "not_at": ["Theorem 1"],
        },
    },
    "items": {
        "checked": {"program": False, "why": "a check"},
        "computed": {"program": True, "why": "Ext"},
    },
    "beside": {"rule": {"works": ["Unread"], "why": "the same theorem"}},
    "examples": {},
}
ITEMS: dict[str, dict[str, Any]] = {
    "table": {
        "citations": [
            {"ref": "Machine", "locator": "p. 9", "role": "confirmation"}
        ]
    },
    "rule": {"citations": [{"ref": "Unread", "locator": "p. 2"}]},
    "argument": {"conclusion": "atlas", "sketch": "An exact sequence."},
    "checked": {"conclusion": "atlas", "sketch": "The program agrees."},
    "computed": {"conclusion": "atlas", "sketch": "By our program."},
    "silent": {"conclusion": "atlas", "sketch": "See `scripts/x.py`."},
}


def value(item: str, *sources: tuple[str, str], **more: Any) -> dict[str, Any]:
    return {
        "origin": {"kind": "table", "id": item},
        "sources": [{"ref": r, "locator": at} for r, at in sources],
        "plain": "Z",
        "localization": None,
        "level": "sections",
        "bases": ["pt"],
        "status": "proved",
        "tex": "Z",
        **more,
    }


HAND, MACHINE, UNREAD = (
    ("Hand", "p. 1"),
    ("Machine", "p. 1"),
    ("Unread", "p. 2"),
)


@pytest.mark.parametrize(
    ("v", "expected"),
    [
        (value("table", MACHINE, lean="A.b"), "lean"),
        (value("table", HAND), "printed"),
        (value("table", HAND, MACHINE), "printed_program"),
        # one work with a program decides, also beside one without a record
        (value("table", UNREAD, MACHINE), "printed_program"),
        (value("table", HAND, UNREAD), "not_recorded"),
        (value("table"), "not_recorded"),
        # the place cited needs no program, or the work only confirms
        (value("table", HAND, ("Machine", "Theorem 1")), "printed"),
        (value("table", HAND, ("Machine", "p. 9")), "printed"),
        # another work cited there has the same statement
        (value("rule", HAND, UNREAD), "printed"),
        (value("argument", HAND), "ours"),
        (value("argument", UNREAD), "not_recorded"),
        (value("checked", HAND), "ours"),
        (value("checked", MACHINE), "ours_from_program"),
        (value("computed", HAND), "ours_program"),
        (value("silent", HAND), "not_recorded"),
        # carried from an item of ours
        (value("table", HAND, root="computed"), "ours_program"),
    ],
)
def test_the_class_of_a_value(v: dict[str, Any], expected: str) -> None:
    assert how_known.class_of(v, ITEMS, KNOWN) == expected


ATLAS = {"id": "a", "levels": ["sections"], "bases": ["pt"]}


def cell(*values: dict[str, Any], shown: int = 0) -> dict[str, Any]:
    return {
        "atlas": "a",
        "id": "1_1",
        "group": "G",
        "url": "u",
        "values": list(values),
        "shown": {"sections": {"pt": {"value": shown}}},
    }


def test_a_cell_counts_once_by_the_way_that_needs_least() -> None:
    by_machine, by_hand = value("table", MACHINE), value("table", HAND)
    other = value("table", HAND, plain="0")
    unknown = value("table", HAND, status="open_unknown")
    cells = [
        cell(by_machine, by_hand),
        cell(by_machine, other),
        cell(unknown),
    ]
    got = how_known.report(cells, [ATLAS], ITEMS, KNOWN)
    counts = got["counts"]["a"]
    assert (counts["printed"], counts["printed_program"]) == (1, 1)
    assert sum(counts.values()) + got["open"]["a"] == len(cells)
    assert got["programs"] == {"Machine": 1}


def test_what_lean_checks_is_counted_apart() -> None:
    def proved(**over: Any) -> dict[str, Any]:
        return {**value("table", HAND), "lean": "a theorem", **over}

    got = how_known.report(
        [
            cell(proved()),
            cell(proved(zero=True, plain="0")),
            cell(proved(zero=True, localization={"kind": "rationalization"})),
        ],
        [ATLAS],
        ITEMS,
        KNOWN,
    )
    assert got["lean"] == {"nonzero": 1, "zero": 1, "localized": 1}


def test_the_records_are_about_the_data() -> None:
    known, plain = how_known.records(), real_plain()
    works = {r["id"] for r in plain["references"]}
    items = {
        x["id"]: x
        for part in (
            "entries",
            "families",
            "tables",
            "rules",
            "map_rules",
            "sequences",
        )
        for x in plain[part]
    }
    assert sorted(set(known["works"]) - works) == []
    for w, r in known["works"].items():
        assert ("where" in r) == r["program"], w
        assert ("searched" in r) != r["program"], w
    cited = {
        (c["ref"], c.get("locator"))
        for x in items.values()
        for c in x.get("citations") or []
    }
    for w, r in known["works"].items():
        for at in r.get("not_at", []):
            assert (w, at) in cited, f"{w}: nothing cites {at}"
    for i, r in known["items"].items():
        assert items[i].get("conclusion") == "atlas", i
        assert r["why"], i
    for i, r in known["beside"].items():
        refs = {c["ref"] for c in items[i]["citations"]}
        assert set(r["works"]) < refs, i
    assert set(known["examples"]) == set(how_known.CLASSES)


def test_a_conclusion_without_its_record_is_named() -> None:
    """The build of the page stops on it (web/site/pages/how-known.mjs)."""
    cells = [cell(value("silent", HAND)), cell(value("checked", HAND))]
    got = how_known.report(cells, [ATLAS], ITEMS, KNOWN)
    assert got["unsorted"] == ["silent"]
