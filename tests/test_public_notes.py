"""The notes of data/atlas.yaml are public: what was read and where, not how the work went (TODO.md, 2026-12-22)."""

from __future__ import annotations

import re
from collections.abc import Iterator
from typing import Any

from conftest import real_plain

# How the work went, which docs/VERIFICATION.md may say and a note may not: the resolution a page image was read at; who gave
# the word for an entry or owns the copy; a file's hash and its place in a cache of ours; the numbers of tasks, decisions,
# audits and packages of reading.
WORKING_NOTES = re.compile(
    r"""\bdpi\b | Konrad's\ (?:word|request|rule|\w*\ ?copy|\w*\ ?scan|local) | \(Konrad\b | (?<!by\ )\bKonrad,\ 20\d\d | Konrad\ asked
    | \bsha-?256\b | \bliterature\ cache\b | \bcached\ (?:cop(?:y|ies)|text)\b | \bnotes\.md\b | \bWebFetch\b
    | \bTODO\ item\b | \b[dD]ecision\ [A-Z]\d | \b[iI]tem\ [A-Z]\d+\ of\b | \baudit\ point\b
    | \b(?:UX|SEO)\ (?:review|audit|report)\b | \blane-?\ ?[A-Z]\d?\b
    | (?:\(|\bpackages?\ |\bfor\ |\bwith\ |\bas\ )[A-G]-\d\d\b""",
    re.VERBOSE,
)


def test_the_pattern_finds_what_it_is_for() -> None:
    for text in (
        "a scan (Konrad's local copy, sha256 0123456789ab)",
        "searched again (TODO item D14)",
        "in the text (decision A1, 2026-12-08)",
        "Browder read for A-50",
        "read on the page images (A-69): Theorem 2.1",
    ):
        assert WORKING_NOTES.search(text), text
    for text in (
        "the log of docs/VERIFICATION.md names the passages",
        "Corollary A-12 of Adams",
        "Pointed out by Konrad, 2026-12-06.",
    ):
        assert not WORKING_NOTES.search(text), text


def strings(
    node: Any, path: tuple[Any, ...] = ()
) -> Iterator[tuple[tuple[Any, ...], str]]:
    if isinstance(node, dict):
        for k, v in node.items():
            yield from strings(v, (*path, k))
    elif isinstance(node, list):
        for i, v in enumerate(node):
            yield from strings(v, (*path, i))
    elif isinstance(node, str):
        yield path, node


def test_no_working_notes_in_the_data() -> None:
    found = [
        (path, m[0])
        for path, text in strings(real_plain())
        for m in [WORKING_NOTES.search(text)]
        if m
    ]
    assert found == []
