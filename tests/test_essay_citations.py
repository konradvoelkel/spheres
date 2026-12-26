"""Citations in the essays: a bracket `[@Key, place; @Key, place]` is shown raw if one of its parts does not begin with a key."""

import re
from pathlib import Path

ESSAYS = Path(__file__).parent.parent / "web" / "content" / "essays"


def test_every_part_of_a_citation_begins_with_a_key() -> None:
    bad = [
        f"{path.name}: {bracket}"
        for path in sorted(ESSAYS.glob("*.md"))
        for bracket in re.findall(
            r"\[[^\]\[]*@[A-Z][A-Za-z]+\d{4}[^\]\[]*\]",
            path.read_text(encoding="utf-8"),
        )
        if not all(
            re.match(r"\s*@[A-Z]\w+", part) for part in bracket[1:-1].split(";")
        )
    ]
    assert not bad, bad
