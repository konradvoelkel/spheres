"""scripts/lean_history.py: the graph of the Lean proofs ends at the number of proofs there are."""

from __future__ import annotations

import json

import lean_history as H


def test_history_is_current_and_in_order() -> None:
    assert H.main(["--check"]) == 0, (
        "stale: uv run python scripts/lean_history.py"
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
