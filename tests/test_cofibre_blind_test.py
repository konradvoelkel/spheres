"""The comparison with the published names, on made-up tables."""

from __future__ import annotations

from typing import Any

import cofibre_blind_test as bt
import pytest

X, Y = (10, 2, 0), (9, 4, 1)


@pytest.mark.parametrize(
    ("detail", "twice", "key"),
    [
        ("d_2(x) = 9.4.1", (), "with the same page and target"),
        ("d_2(x) = 9.4.0*tau^1 + 9.4.1", (), "the same up to tau-multiples"),
        ("d_2(x) = 9.4.0 + 9.4.1", (), "a different target"),
        ("d_2(x) = 9.4.1*tau^1", (), "a different target"),
        ("d_3(x) = 9.5.0", (), "a different page"),
        ("d_3(x) = 9.5.0", ("x",), "another page, but the name has two rows"),
    ],
)
def test_what_counts_as_agreement(
    detail: str, twice: tuple[str, ...], key: str
) -> None:
    diffs: bt.Diffs = {"x": (2, "y", 0)}
    names = {"x": X, "y": Y}
    report: dict[str, Any] = bt.fresh_report(names, diffs)
    ledger: bt.Ledger = {(*X, 0): ("dies", "P", detail)}
    bt.compare(report, ledger, names, {}, diffs, set(), 90, twice)
    keys = [k for k in report if k.startswith("of those, ")]
    found = [k for k in keys if report[k] and "force" not in k]
    assert found == [f"of those, {key}"]
