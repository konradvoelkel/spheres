"""One mutation of the minimal fixture per finding code; every code in CODES must be covered."""

from __future__ import annotations

import pytest
from atlas.findings import CODES
from conftest import minimal


def entry(d):
    return d["entries"][0]


def add_entry(d, **kw):
    e = dict(entry(d))
    e.update({"id": "extra", "lean": {"status": "none"}, "implications": []})
    e.update(kw)
    d["entries"].append(e)


def m_e001(d):
    entry(d)["status"] = "maybe"


def m_e002(d):
    return "entries: [ {unclosed"


def m_e010(d):
    entry(d)["base"]["id"] = "nowhere"


def m_e011(d):
    entry(d)["base"]["requires"] = ["bogus"]


def m_e012(d):
    entry(d)["techniques"][0]["id"] = "bogus"


def m_e013(d):
    d["vocabularies"]["techniques"][0]["category"] = "bogus"


def m_e014(d):
    entry(d)["citations"][0]["ref"] = "Nobody1999"


def m_e015(d):
    entry(d)["implications"][0]["via"] = "bogus"


def m_e016(d):
    entry(d)["value"] = {"sheaf": "Bogus"}


def m_e017(d):
    entry(d)["supersedes"] = "ghost"


def m_e018(d):
    entry(d)["derived_from"] = [{"family": "ghost", "via": "other"}]


def m_e020(d):
    d["entries"].append(dict(entry(d)))


def m_e021(d):
    add_entry(
        d,
        source={"a": 4, "b": 3},
        derived_from=[{"entry": "deg", "via": "other"}],
    )
    entry(d)["derived_from"] = [{"entry": "extra", "via": "other"}]


def m_e022(d):
    d["vocabularies"]["bases"][1]["specializes"] = ["ghost"]


def m_e023(d):
    entry(d)["atlas"] = "nowhere"


def m_e024(d):
    entry(d)["base"] = {"id": "integral"}


def m_e025(d):
    entry(d)["target"] = {"n": 3}


def m_e026(d):
    d["vocabularies"]["maps"][0]["kind"] = "fixed_points"


def m_e030(d):
    entry(d)["target"] = {"p": 1, "q": 2}


def m_e031(d):
    entry(d)["group_kind"] = "pointed_set"


def m_e032(d):
    entry(d)["source"] = {"a": 12, "b": 2}


def m_e033(d):
    d["tables"][0]["level"] = "sheaf"


def m_e040(d):
    entry(d)["status"] = "conditional"


def m_e041(d):
    entry(d)["citations"][0]["locator"] = None


def m_e042(d):
    entry(d)["value"] = {"latex": "?", "plain": "?"}


def m_e044(d):
    entry(d)["status"] = "open_unknown"


def m_e045(d):
    entry(d)["verification"] = {
        "level": "citation_checked",
        "by": None,
        "date": None,
    }


def m_e046(d):
    d["vocabularies"]["techniques"][0]["summary"] = {
        "text": "It says “" + " ".join(["word"] * 16) + "”.",
        "citations": [
            {"ref": entry(d)["citations"][0]["ref"], "locator": "Thm 1"}
        ],
        "verification": {"level": "unverified"},
    }


def m_e050(d):
    d["families"][0]["where"] = "__import__('os')"


def m_e060(d):
    add_entry(d)


def m_e061(d):
    add_entry(
        d,
        level="sheaf",
        source={"a": 2, "b": 2},
        value={"latex": "\\mathbb{Z}", "plain": "Z"},
    )


def m_e062(d):
    add_entry(
        d,
        level="sheaf",
        target={"p": 4, "q": 2},
        source={"a": 4, "b": 2},
        value={"latex": "0", "plain": "0"},
    )


def m_w063(d):
    add_entry(
        d,
        level="sheaf",
        target={"p": 4, "q": 2},
        source={"a": 4, "b": 2},
        value={"latex": "\\mathbb{Z}", "plain": "Z"},
    )


def m_e064(d):
    entry(d)["base"] = {"id": "C"}
    entry(d)["implications"][0]["at_base"] = "perfect_field"


def m_w052(d):
    d["families"][0]["where"] = "s > 100"


def m_w065(d):
    d["tables"][0]["cells"].append(
        {
            "target": {"n": 5},
            "source": {"i": 7},
            "value": {"latex": "\\mathbb{Z}/3", "plain": "Z/3"},
        }
    )
    d["tables"].append(
        {
            **d["tables"][0],
            "id": "tab2",
            "atlas": "cls",
            "cells": [
                {
                    "source": {"k": 2},
                    "value": {"latex": "\\mathbb{Z}/2", "plain": "Z/2"},
                }
            ],
        }
    )


def m_e070(d):
    entry(d)["lean"]["declaration"] = "MotivicAtlas.Unstable.other"


def m_e071(d):
    entry(d)["value"] = {"latex": "\\mathbb{Z}", "plain": "Z"}


def m_e072(d):
    entry(d)["lean"] = {
        "status": "none",
        "declaration": "MotivicAtlas.Unstable.deg",
    }


def m_e080(d):
    del entry(d)["implications"][0]["at_base"]


def m_e083(d):
    entry(d)["implications"][0]["via"] = "st"


CASES = {
    name[2:].upper(): fn
    for name, fn in list(globals().items())
    if name.startswith("m_")
}


def test_every_code_has_a_case():
    assert set(CODES) == set(CASES), set(CODES) ^ set(CASES)


def test_minimal_fixture_is_clean(validate_codes):
    assert validate_codes(minimal()) == []


@pytest.mark.parametrize("code", sorted(CASES))
def test_code(code, validate_codes):
    d = minimal()
    out = CASES[code](d)
    codes = validate_codes(out if isinstance(out, str) else d)
    assert code in codes, codes


def test_short_summary_with_short_quote_is_clean(validate_codes):
    d = minimal()
    d["vocabularies"]["techniques"][0]["summary"] = {
        "text": "A brief account with a “short quotation of six words” and $\\pi_{1,0}$.",
        "citations": [
            {"ref": entry(d)["citations"][0]["ref"], "locator": "Thm 1"}
        ],
        "verification": {
            "level": "citation_checked",
            "by": "claude",
            "date": "2026-12-04",
        },
    }
    assert validate_codes(d) == []


def note(d, **kw):
    n = {
        "id": "why",
        "kind": "numerology",
        "title": "Why",
        "text": "Because $2+2=4$, as “the source says”.",
        "about": [{"atlas": "cls", "source": {"k": 2}}],
        "citations": [
            {"ref": entry(d)["citations"][0]["ref"], "locator": "Thm 1"}
        ],
        "verification": {
            "level": "citation_checked",
            "by": "claude",
            "date": "2026-12-04",
        },
    }
    n.update(kw)
    d["notes"] = [n]


def test_short_note_is_clean(validate_codes):
    d = minimal()
    note(d)
    assert validate_codes(d) == []


@pytest.mark.parametrize(
    "kw, code",
    [
        ({"text": " ".join(["word"] * 161)}, "E046"),
        ({"citations": [{"ref": "Nobody1999", "locator": "Thm 1"}]}, "E014"),
        ({"about": [{"atlas": "nowhere", "source": {"k": 2}}]}, "E023"),
        ({"about": [{"atlas": "cls", "source": {"n": 2}}]}, "E025"),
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
    ],
)
def test_bad_note(kw, code, validate_codes):
    d = minimal()
    note(d, **kw)
    assert code in validate_codes(d)
