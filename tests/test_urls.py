"""URLs are bare addresses: a remark after the URL ("(README)") made a broken link on /lean/ (2026-12-10).
A remark belongs in the link's `label`, not in its `url`."""

from __future__ import annotations

import json
import re
from collections.abc import Iterator
from pathlib import Path
from typing import Any

from conftest import real_plain

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = json.loads(
    (ROOT / "schema" / "atlas.schema.json").read_text(encoding="utf-8")
)


def _patterns(x: Any) -> Iterator[str]:
    if isinstance(x, dict):
        if isinstance(x.get("pattern"), str):
            yield x["pattern"]
        for v in x.values():
            yield from _patterns(v)
    elif isinstance(x, list):
        for v in x:
            yield from _patterns(v)


def _strings(x: Any, path: str = "") -> Iterator[tuple[str, str]]:
    if isinstance(x, dict):
        for k, v in x.items():
            yield from _strings(v, f"{path}/{k}")
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield from _strings(v, f"{path}/{i}")
    elif isinstance(x, str):
        yield path, x


def test_schema_url_patterns_reject_a_remark_after_the_url() -> None:
    urls = [p for p in _patterns(SCHEMA) if p.startswith("^https://")]
    assert urls, "no URL patterns found in the schema"
    for p in urls:
        assert re.search(p, "https://github.com/a/b"), p
        assert not re.search(p, "https://github.com/a/b (README)"), p


def test_no_url_in_the_data_contains_whitespace() -> None:
    bad = [
        (p, s)
        for p, s in _strings(real_plain())
        if re.match(r"https?://", s) and re.search(r"\s", s)
    ]
    assert not bad, bad
