"""The temporary reading list on /contribute/ (scripts/literature/reading_list.py) exports bibliographic data only."""

import json
import sys
from pathlib import Path
from typing import Any, cast

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from literature import reading_list  # noqa: E402
from literature.campaign import Campaign  # noqa: E402

ATLAS = "entries: []\nreferences:\n  - id: Known2001\n    title: A work already in the atlas\n"


class FakeCampaign:
    def __init__(self, papers: list[dict[str, Any]]) -> None:
        self.papers = {p["id"]: p for p in papers}


def paper(pid: str, **kw: Any) -> dict[str, Any]:
    base = {
        "id": pid,
        "title": f"Title of {pid}",
        "authors": ["Ada Example"],
        "year": 2001,
        "depth": 2,
        "state": "triaged",
        "relevance": "low",
        "relevance_reason": "a reason",
        "via": ["cited-by:x", "author:y"],
    }
    return {**base, **kw}


@pytest.fixture
def no_holds(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(reading_list, "held_back", lambda c, p: p.get("lead"))


def test_only_low_triaged_and_unavailable_and_nothing_internal(
    no_holds: None,
) -> None:
    c = FakeCampaign(
        [
            paper("ref-a"),
            paper("ref-seed-own", depth=0),
            paper("ref-high", relevance="high"),
            paper("ref-gone", state="unavailable", relevance="high"),
            paper("ref-led", lead="L001 used"),
            paper("ref-known", title="A work already in the atlas"),
            paper("ref-dup", relevance_reason="duplicate of ref-a"),
            paper(
                "ref-note",
                relevance_reason="homotopy limits (Konrad 2026-12-05: later)",
            ),
        ]
    )
    d = reading_list.build(cast(Campaign, c), ATLAS, "2026-12-07")
    assert [r["id"] for r in d["to_read"]] == ["ref-a", "ref-note"]
    assert [r["id"] for r in d["to_find"]] == ["ref-gone"]
    assert d["to_find"][0]["missing"]
    assert d["to_read"][1]["why"] == "homotopy limits"
    for r in d["to_read"] + d["to_find"]:
        assert set(r) <= set(reading_list.FIELDS)
        assert r["cited_by"] == 1


def test_committed_file_has_only_the_public_fields() -> None:
    f = ROOT / "web" / "contribute" / "reading-list.json"
    if not f.exists():
        pytest.skip("no reading list in this tree")
    d = json.loads(f.read_text(encoding="utf-8"))
    assert set(d) == {"generated", "about", "to_read", "to_find"}
    for r in d["to_read"] + d["to_find"]:
        assert set(r) <= set(reading_list.FIELDS), r
        assert "Konrad" not in r.get("why", "")
