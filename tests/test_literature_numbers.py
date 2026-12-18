"""The literature counts the site shows (scripts/literature_numbers.py) are whole and consistent."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_literature_numbers_consistent() -> None:
    data = json.loads(
        (ROOT / "web" / "literature-numbers.json").read_text(encoding="utf-8")
    )
    assert set(data) == {
        "about",
        "as_of",
        "considered",
        "judged",
        "read",
        "set_aside",
        "no_copy",
    }
    assert 0 < data["read"] <= data["judged"] <= data["considered"]
    assert data["read"] + data["set_aside"] + data["no_copy"] <= data["judged"]
