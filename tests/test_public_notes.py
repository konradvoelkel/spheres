"""The notes of data/atlas.yaml are public: what was read and where, not how the work went (TODO.md, 2026-12-22)."""

from __future__ import annotations

import re
from collections.abc import Iterator
from typing import Any

from conftest import real_plain

# the resolution a page image was read at, and who gave the word for an entry: docs/VERIFICATION.md has them
WORKING_NOTES = re.compile(r"\bdpi\b|Konrad's word")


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
