"""scripts/status_numbers.py: the numbers in STATUS.md are those of the data."""

from __future__ import annotations

import pytest
import status_numbers as S


def test_status_block_is_current() -> None:
    assert S.main(["--check"]) == 0, (
        "STATUS.md is stale: uv run python scripts/status_numbers.py"
    )


def test_splice_replaces_only_the_block() -> None:
    text = f"intro\n{S.BEGIN}\nold\n{S.END}\noutro\n"
    assert S.splice(text, "new\n") == f"intro\n{S.BEGIN}\nnew\n{S.END}\noutro\n"


def test_missing_markers_fail() -> None:
    with pytest.raises(SystemExit):
        S.splice("no markers\n", "new\n")
