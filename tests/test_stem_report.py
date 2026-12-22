"""The one-stem report: that it reads the ledger's own narrowed pages, and keeps the two verdicts apart."""

from __future__ import annotations

import stem_report as sr


def test_the_pages_come_from_the_ledger_not_from_every_filtration() -> None:
    """`open_pages` has already dropped the pages whose target cannot lie in ker i. Listing instead every
    nonzero filtration a d_r could reach is nearly vacuous: two dozen per class in stem 91."""
    assert sr.open_pages({"open_pages": "3,6,7,8"}) == [3, 6, 7, 8]
    assert sr.open_pages({"open_pages": "4"}) == [4]
    assert sr.open_pages({"open_pages": ""}) == []
    assert sr.open_pages({}) == []
    # "all" means the rules narrowed nothing, which is not the same as a list of every page
    assert sr.open_pages({"open_pages": "all"}) == []
