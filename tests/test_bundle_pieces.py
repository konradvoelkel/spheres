"""The bundle is written in pieces (`build_browser_data.json_pieces`), to spare memory: the same text as in one go."""

from __future__ import annotations

import json
from typing import Any

from build_browser_data import json_pieces
from hypothesis import given
from hypothesis import strategies as st

# as in the bundle: words, numbers, null, and dicts whose keys are words or, for the names of rows, numbers
leaves: st.SearchStrategy[Any] = (
    st.none() | st.booleans() | st.integers() | st.text(max_size=5)
)
values: st.SearchStrategy[Any] = st.recursive(
    leaves,
    lambda x: (
        st.lists(x, max_size=4)
        | st.dictionaries(st.text(max_size=3), x, max_size=4)
        | st.dictionaries(st.integers(0, 200), x, max_size=4)
    ),
    max_leaves=20,
)


@given(values, st.integers(0, 6))
def test_the_pieces_are_the_whole(x: Any, depth: int) -> None:
    whole = json.dumps(
        x, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    )
    assert "".join(json_pieces(x, depth)) == whole
