"""scripts/lean_history.py: the graph of the Lean proofs ends at the number of proofs there are."""

from __future__ import annotations

import json

import lean_history as H
import pytest


def test_history_is_current_and_in_order() -> None:
    """On the trunk the last line is the number of proofs. A lane (LANE=1) leaves the file to the integrator, so
    there only its form is checked (lean/README.md, "Working in parallel")."""
    assert H.main(["--check"]) == 0, (
        "stale: uv run python scripts/lean_bookkeeping.py (a lane: check with LANE=1)"
    )
    text = H.HISTORY.read_text(encoding="utf-8")
    rows = json.loads(text)
    assert H.render(rows) == text
    days = [r["date"] for r in rows]
    assert days == sorted(set(days))


def test_one_line_per_day() -> None:
    rows = [{"date": "2026-01-01", "proved": 1, "what": "first"}]
    assert H.updated(rows, 1, "2026-01-02") == rows
    assert H.updated(rows, 2, "2026-01-01") == [{**rows[0], "proved": 2}]
    assert H.updated(rows, 2, "2026-01-02") == [
        *rows,
        {"date": "2026-01-02", "proved": 2},
    ]
    # the label goes to the line that is added or changed, never to one that stays
    assert H.updated(rows, 2, "2026-01-02", "second") == [
        *rows,
        {"date": "2026-01-02", "proved": 2, "what": "second"},
    ]
    # two merges on one day are one point: the label of the day's line is kept, the new one follows it
    assert H.updated(rows, 2, "2026-01-01", "second") == [
        {"date": "2026-01-01", "proved": 2, "what": "first, second"}
    ]
    assert H.updated(
        [{"date": "2026-01-01", "proved": 1}], 2, "2026-01-01", "x"
    ) == [{"date": "2026-01-01", "proved": 2, "what": "x"}]
    assert H.updated(rows, 1, "2026-01-02", "second") == rows
    # a label that would grow past MAX_WHAT keeps the day's own
    long = "x" * H.MAX_WHAT
    assert H.updated(rows, 2, "2026-01-01", long) == [
        {"date": "2026-01-01", "proved": 2, "what": "first"}
    ]


def test_labels_are_short() -> None:
    """The graph on /news/ and /progress/ has room for a few words per step (Konrad, 2026-12-19)."""
    rows = json.loads(H.HISTORY.read_text(encoding="utf-8"))
    assert all(len(r.get("what", "")) <= H.MAX_WHAT for r in rows)
    with pytest.raises(ValueError):
        H.updated(
            rows, rows[-1]["proved"] + 1, "2999-01-01", "x" * (H.MAX_WHAT + 1)
        )


def test_a_lane_does_not_answer_for_the_history(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(H, "proved", lambda lean_dir: -1)
    assert H.main(["--check", "--lane"]) == 0
    monkeypatch.setenv("LANE", "1")
    assert H.main(["--check"]) == 0
    monkeypatch.setenv("LANE", "")
    assert H.main(["--check"]) == 1
