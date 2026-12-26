"""Contributions cannot carry Lean source, and data text cannot break out of a Lean doc comment.

The Lean build compiles what `scripts/atlas/lean.py` generates, and Lean can run code at build time
(`#eval`, `run_cmd`), so text that a reader contributed must never become Lean source.
"""

from __future__ import annotations

import io
from dataclasses import replace
from typing import Any

import pytest
from atlas import domain, lean
from atlas.contrib import ContributionError, apply
from atlas.loader import to_plain, yaml_rt
from conftest import SCHEMA, small, small_text

HOSTILE = 'run_cmd IO.Process.run {cmd := "true"} -- payload'


# The small atlas (the real one takes ~25 s an apply). Its entry `deg` has no Lean statement; with
# `statement=True` it carries a non-generated one, as two entries of the real atlas do.
STATEMENT = "Nonempty ((UnstablePi ℂ (MotSphere ℂ 3 2) 5 3).sections ≃+ ZMod 2)"


def _atlas(statement: bool = False) -> str:
    d = small()
    if statement:
        d["entries"][0]["lean"]["statement"] = STATEMENT
    return small_text(d)


def _entries(statement: bool = False) -> list[dict[str, Any]]:
    doc = to_plain(yaml_rt().load(_atlas(statement)))
    return list(doc["entries"])


def _contribution(action: str, item: dict[str, Any]) -> str:
    buf = io.StringIO()
    yaml_rt().dump(
        {
            "changes": [
                {"action": action, "collection": "entries", "item": item}
            ]
        },
        buf,
    )
    return buf.getvalue()


def test_a_contribution_cannot_add_a_lean_statement() -> None:
    e = next(
        x for x in _entries() if not (x.get("lean") or {}).get("statement")
    )
    e["lean"] = {**(e.get("lean") or {"status": "stub"}), "statement": HOSTILE}
    with pytest.raises(ContributionError, match="Lean source"):
        apply(_atlas(), _contribution("replace", e), SCHEMA)


def test_a_new_entry_cannot_bring_a_lean_statement() -> None:
    e = next(
        x for x in _entries() if not (x.get("lean") or {}).get("statement")
    )
    e["id"] = "hostile_new_entry"
    e["lean"] = {"status": "stub", "statement": HOSTILE}
    with pytest.raises(ContributionError, match="Lean source"):
        apply(_atlas(), _contribution("add", e), SCHEMA)


def test_a_contribution_may_keep_an_existing_lean_statement() -> None:
    (e,) = [
        x
        for x in _entries(statement=True)
        if (x.get("lean") or {}).get("statement")
    ]
    e["title"] = str(e["title"]) + " (reworded)"
    r = apply(_atlas(statement=True), _contribution("replace", e), SCHEMA)
    assert r.applied == [("replace", "entries", e["id"])]


@pytest.mark.parametrize(
    "text", ["a -/ run_cmd x /-", "/- nested", "ends with -/", "-/-/"]
)
def test_doc_comments_stay_closed(text: str) -> None:
    """Title, base, value and missing notions are the free text of a doc comment."""
    dom = domain.build(small())
    entry = dom.entries["deg"]
    base = replace(dom.bases[entry.base.id], label=text)
    dom = replace(dom, bases={**dom.bases, base.id: base})
    entry = replace(entry, title=text, lean={"mathlib_targets": [text]})
    docs = [
        lean._doc(dom, entry, "table cell", text, "u"),
        lean.entry_block(dom, entry, {}).doc,
    ]
    for doc in docs:
        shown = text.replace("_", "\\_").replace("-/", "- /")
        assert doc.count(shown.replace("/-", "/ -")) >= 2
        body = doc.removeprefix("/--").removesuffix("-/")
        assert "-/" not in body and "/-" not in body


@pytest.mark.parametrize(
    ("text", "shown"),
    [
        ("{lean}`by run_cmd x`", "\\{lean\\}`by run_cmd x`"),
        ("`a``{lean}`x`", "`a``{lean}`x\\`"),
        ("a\n%%%\nx := y\n%%%", "a %%% x := y %%%"),
        ("a\n```lean\nx\n```", "a \\`\\``lean x `\\`\\`"),
        ("$\\pi_4$ and pi_4", "$`\\pi_4` and pi\\_4"),
        ("*bold* [x](y)", "\\*bold\\* \\[x\\](y)"),
    ],
)
def test_free_text_is_no_verso_markup(text: str, shown: str) -> None:
    """The doc comments are Verso, where a role or a metadata block runs Lean code: free text opens neither."""
    assert lean._doc_text(text) == shown
