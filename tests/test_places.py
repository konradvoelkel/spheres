"""What the validator says about a wrong name, a wrong cell or a missing word, at every place where one can stand. `test_codes`
has a case for each code; here one code is tried at each of its places, and the finding has to point there."""

from __future__ import annotations

import copy
import json
import re
from typing import Any

import pytest
from atlas.checks import check_all
from atlas.loader import format_path
from conftest import CHECKED, SCHEMA, minimal
from validate_atlas import schema_findings

CITED = {"ref": "Ref1", "locator": "Thm 1"}
SOURCED = {"citations": [CITED], "verification": CHECKED}


def full() -> dict[str, Any]:
    """The minimal fixture with an example of everything that names something else."""
    d = minimal()
    v = d["vocabularies"]
    v["techniques"][0].update(
        references=["Ref1"],
        summary={"text": "Short.", **SOURCED},
        example={"text": "Short.", **SOURCED},
    )
    v["maps"][0].update(SOURCED)
    v["sheaves"][0]["normalize"][0].update(ref="Ref1", locator="p. 1")
    v["sheaves"][1]["evaluations"] = [
        {"base": "C", "latex": "\\mathbb{Z}", "plain": "Z", **SOURCED}
    ]
    tb = d["tables"][0]
    tb["techniques"] = [{"id": "hurewicz", "role": "primary"}]
    tb["cells"][0]["citations"] = [CITED]
    d["entries"][0]["implications"][0]["citations"] = [CITED]
    d["rules"].append(
        {
            **d["rules"][0],
            "id": "hopf",
            "atlas": "cl",
            "title": "Hopf",
            "kind": "isomorphism",
            "where": "i >= 3",
            "between": [{"n": 2}, {"n": 3}],
            "base": {"id": "integral"},
        }
    )
    cell = {"atlas": "cl", "target": {"n": 3}, "source": {"i": 3}}
    d["notes"] = [
        {
            "id": "why",
            "kind": "numerology",
            "title": "Why",
            "text": "Short.",
            "about": [cell],
            **SOURCED,
        }
    ]
    d["problems"] = [
        {
            "id": "prob",
            "title": "Problem",
            "status": "open",
            "statement": "Short.",
            "history": [{"date": "1984", "event": "asked", **CITED}],
            "about": [cell],
            "verification": CHECKED,
        }
    ]
    d["references"].append({**d["references"][0], "id": "Ref2"})
    d["errata"] = [
        {
            "id": "err",
            "kind": "disagreement",
            "title": "Two values",
            "statement": "Short.",
            "sources": [
                {**CITED, "says": "0"},
                {**CITED, "ref": "Ref2", "says": "Z"},
            ],
            "about": [cell],
            "resolution": {
                "state": "resolved",
                "basis": "source",
                "text": "Short.",
                "by": [CITED],
            },
            "atlas_choice": "Short.",
            "verification": CHECKED,
            "added": "2026-12-14",
        }
    ]
    d["efforts"] = [
        {
            "id": "eff",
            "kind": "formalization",
            "title": "Effort",
            "system": "lean4_project",
            "status": "project_in_progress",
            "what": "Short.",
            "where": [{"url": "https://example.org/"}],
            "checked": {"by": "test", "on": "2026-12-14"},
            "about": ["deg"],
            "reference": "Ref1",
        }
    ]
    term = {"atlas": "cl", "source": {"i": "i"}, "map": "f"}
    d["sequences"] = [
        {
            "id": "seq",
            "title": "T",
            "params": ["i"],
            "where": "i < -5",
            "terms": [{**term, "target": {"n": n}} for n in (4, 3, 5)],
            "shift": {"i": -1},
            "base": {"id": "integral"},
            "status": "proved",
            "statement": "s",
            "added": "2026-12-17",
            **SOURCED,
        }
    ]
    # no two places share an object, so that a change at one is a change at one
    out: dict[str, Any] = json.loads(json.dumps(d))
    return out


def put(d: Any, where: str, value: Any) -> None:
    """Set what stands at a place written as in a finding: families[line].base.id (a list by id or number)."""
    steps = re.findall(r"\[([^\]]+)\]|([^.\[]+)", where)
    keys = [a or b for a, b in steps]
    for n, k in enumerate(keys):
        at: Any = k
        if isinstance(d, list):
            ids = [x.get("id") if isinstance(x, dict) else None for x in d]
            at = ids.index(k) if k in ids else int(k)
        if n == len(keys) - 1:
            d[at] = value
        else:
            d = d[at]


def findings(d: dict[str, Any]) -> list[tuple[str, str]]:
    return [(x.code, format_path(d, x.path)) for x in check_all(d)]


NAMES = {
    "E010": [
        "atlases[mot].bases[0]",
        "vocabularies.sheaves[GW].evaluations[0].base",
        "entries[deg].base.id",
        "entries[deg].implications[0].at_base",
        "tables[tab].base.id",
        "families[line].base.id",
        "rules[vanish].base.id",
        "map_rules[freud].base.id",
        "sequences[seq].base.id",
    ],
    "E012": [
        "entries[deg].techniques[0].id",
        "tables[tab].techniques[0].id",
        "families[line].techniques[0].id",
    ],
    "E013": ["vocabularies.techniques[hurewicz].category"],
    "E014": [
        "vocabularies.techniques[hurewicz].references[0]",
        "vocabularies.techniques[hurewicz].summary.citations[0].ref",
        "vocabularies.techniques[hurewicz].example.citations[0].ref",
        "vocabularies.maps[cx].citations[0].ref",
        "vocabularies.sheaves[KMW].normalize[0].ref",
        "vocabularies.sheaves[GW].evaluations[0].citations[0].ref",
        "entries[deg].citations[0].ref",
        "entries[deg].implications[0].citations[0].ref",
        "tables[tab].citations[0].ref",
        "tables[tab].cells[0].citations[0].ref",
        "families[line].citations[0].ref",
        "rules[vanish].citations[0].ref",
        "map_rules[freud].citations[0].ref",
        "sequences[seq].citations[0].ref",
        "notes[why].citations[0].ref",
        "problems[prob].history[0].ref",
        "errata[err].sources[0].ref",
        "errata[err].resolution.by[0].ref",
        "efforts[eff].reference",
    ],
    "E015": ["entries[deg].implications[0].via", "map_rules[freud].map"],
    "E016": [
        "vocabularies.sheaves[KMW].normalize[0].to",
        "entries[deg].value.sheaf",
        "families[line].value.sheaf",
    ],
    "E023": [
        "vocabularies.maps[cx].from",
        "vocabularies.maps[st].to",
        "entries[deg].atlas",
        "tables[tab].atlas",
        "families[line].atlas",
        "rules[vanish].atlas",
        "sequences[seq].terms[1].atlas",
        "notes[why].about[0].atlas",
        "problems[prob].about[0].atlas",
        "errata[err].about[0].atlas",
    ],
    "E090": ["efforts[eff].about[0]"],
}


def test_the_full_fixture_is_clean() -> None:
    d = full()
    assert not schema_findings(d, json.loads(SCHEMA.read_text("utf-8")))
    assert findings(d) == []


@pytest.mark.parametrize(
    ("code", "where"), [(c, w) for c, ws in NAMES.items() for w in ws]
)
def test_an_unknown_name(code: str, where: str) -> None:
    d = full()
    put(d, where, "Nobody")
    # a technique is shown by its id, which is now the unknown one
    where = where.replace("techniques[0].id", "techniques[Nobody].id")
    assert (code, where) in findings(d)


@pytest.mark.parametrize(
    "where",
    [
        "vocabularies.techniques[hurewicz].summary",
        "vocabularies.techniques[hurewicz].example",
        "vocabularies.maps[cx]",
        "vocabularies.sheaves[GW].evaluations[0]",
        "entries[deg]",
        "tables[tab]",
        "families[line]",
        "rules[vanish]",
        "map_rules[freud]",
        "sequences[seq]",
        "notes[why]",
        "problems[prob]",
        "errata[err]",
    ],
)
def test_checked_needs_who_and_when(where: str) -> None:
    """E045 at everything that has a verification."""
    d = full()
    for missing in ("by", "date"):
        put(d, f"{where}.verification", {**CHECKED, missing: None})
        assert ("E045", f"{where}.verification") in findings(d), missing


@pytest.mark.parametrize(
    "where",
    [
        "entries[deg].target",
        "entries[deg].source",
        "tables[tab].cells[0].target",
        "tables[tab].cells[1].source",
        "families[line].target",
        "families[line].source",
        "rules[hopf].between[1]",
        "notes[why].about[0].target",
        "problems[prob].about[0].source",
        "errata[err].about[0].target",
        "atlases[mot].default_target",
    ],
)
def test_indices_of_another_kind(where: str) -> None:
    """E025: the names of a cell's indices are those of its atlas."""
    d = full()
    put(d, where, {"z": 1})
    assert ("E025", where) in findings(d)


@pytest.mark.parametrize(
    "key",
    [
        "entries",
        "tables",
        "families",
        "rules",
        "map_rules",
        "sequences",
        "notes",
        "problems",
        "errata",
        "efforts",
        "references",
        "atlases",
        "vocabularies.bases",
        "vocabularies.requirements",
        "vocabularies.techniques",
        "vocabularies.technique_categories",
        "vocabularies.maps",
        "vocabularies.sheaves",
    ],
)
def test_an_id_given_twice(key: str) -> None:
    """E020, at the second one."""
    d = full()
    at: Any = d
    for k in key.split("."):
        at = at[k]
    at.append(copy.deepcopy(at[0]))
    twice = [p for x in check_all(d) if x.code == "E020" for p in [x.path]]
    assert twice == [(*key.split("."), len(at) - 1, "id")]


@pytest.mark.parametrize(
    "where",
    [
        "errata[err].statement",
        "errata[err].atlas_choice",
        "errata[err].sources[1].says",
        "errata[err].resolution.text",
        "notes[why].text",
        "problems[prob].statement",
        "vocabularies.techniques[hurewicz].summary.text",
        "vocabularies.techniques[hurewicz].example.text",
    ],
)
def test_a_long_quotation(where: str) -> None:
    """E046: at most 15 words in one quotation."""
    d = full()
    put(d, where, "He says “" + " ".join(["word"] * 15) + "”.")
    assert findings(d) == []
    put(d, where, "He says “" + " ".join(["word"] * 16) + "”.")
    assert findings(d) == [("E046", where)]


@pytest.mark.parametrize(
    "where",
    [
        "notes[why].citations[0]",
        "problems[prob].history[0]",
        "vocabularies.techniques[hurewicz].summary.citations[0]",
        "vocabularies.techniques[hurewicz].example.citations[0]",
    ],
)
def test_a_citation_without_its_place(where: str) -> None:
    """E046: beside a text of ours each citation has a locator."""
    d = full()
    put(d, f"{where}.locator", None)
    assert findings(d) == [("E046", where)]


def test_bases_that_specialize_each_other() -> None:
    """E022: also through a third one, and the walk ends when a cycle is above a base, not through it."""
    d = full()
    bases = d["vocabularies"]["bases"]
    for b, parent in (("x", "y"), ("y", "z"), ("z", "x"), ("above", "x")):
        bases.append({**bases[0], "id": b, "label": b, "specializes": [parent]})
    assert [w for c, w in findings(d) if c == "E022"] == [
        f"vocabularies.bases[{b}]" for b in "xyz"
    ]


def test_a_map_over_the_same_base_needs_it_in_the_target() -> None:
    """E024 for `to_base: same`."""
    d = full()
    put(d, "vocabularies.maps[st].to_base", "same")
    assert findings(d) == []
    put(d, "atlases[cls].bases", ["C"])
    assert ("E024", "vocabularies.maps[st].to_base") in findings(d)
