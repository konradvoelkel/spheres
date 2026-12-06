"""THIRD_PARTY_NOTICES.md names every locked dependency at its locked version."""

import third_party


def test_the_notices_match_the_lockfiles() -> None:
    assert third_party.check() == []


def test_a_stale_version_is_reported() -> None:
    text = third_party.OUT.read_text(encoding="utf-8")
    stale = text.replace("| `katex` | ", "| `katex` | 0.0.0-", 1)
    have = third_party.pairs_in(stale)
    assert ("katex", third_party.katex_version()) not in have
