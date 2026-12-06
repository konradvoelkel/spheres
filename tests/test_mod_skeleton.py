"""The moderator's starting YAML is built as data: submitted text cannot change its structure."""

from __future__ import annotations

import json

from atlas.loader import to_plain, yaml_rt
from conftest import ATLAS

from service.mod import skeleton


def test_submitted_fields_stay_values() -> None:
    hostile = "x}\n      evil: {id: 1\n# '"
    s = {
        "id": 7,
        "atlas": hostile,
        "base": hostile,
        "locator": "p. 3' , ref: Other",
        "proposed_value": "\\mathbb{Z}' }",
        "proposed_status": "proved",
        "target": json.dumps({"p": 3, "q": 2}),
        "source": json.dumps({"a": 4, "b": 0}),
    }
    text = skeleton(s, ATLAS.read_text(encoding="utf-8"))
    doc = to_plain(yaml_rt().load(text))
    item = doc["changes"][0]["item"]
    assert item["atlas"] == hostile and item["base"] == {"id": hostile}
    assert item["citations"] == [
        {"ref": "TODO", "locator": "p. 3' , ref: Other"}
    ]
    assert item["value"] == {"latex": "\\mathbb{Z}' }"}
    assert "evil" not in item and item["target"] == {"p": 3, "q": 2}
