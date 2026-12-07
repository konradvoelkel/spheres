"""scripts/check_levels.py: the CI guard that no pull request raises a verification level."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import check_levels as C  # noqa: E402

BASE = """
entries:
  - id: a
    verification: {level: unverified}
  - id: b
    verification: {level: citation_checked, by: x, date: '2026-12-07'}
notes:
  - id: n
    verification: {level: unverified}
"""


def test_unchanged_passes() -> None:
    assert C.risen(C.load(BASE), C.load(BASE)) == []


def test_a_rise_fails() -> None:
    head = BASE.replace(
        "- id: a\n    verification: {level: unverified}",
        "- id: a\n    verification: {level: citation_checked}",
    )
    assert C.risen(C.load(BASE), C.load(head)) == [
        "entries: a: unverified -> citation_checked"
    ]


def test_a_new_item_above_unverified_fails_and_a_fall_passes() -> None:
    head = BASE + "  - id: m\n    verification: {level: citation_checked}\n"
    head = head.replace(
        "level: citation_checked, by: x", "level: unverified, by: x"
    )
    assert C.risen(C.load(BASE), C.load(head)) == [
        "notes: m: unverified -> citation_checked"
    ]


def test_the_same_id_in_another_section_is_another_item() -> None:
    head = (
        BASE
        + "rules:\n  - id: a\n    verification: {level: citation_checked}\n"
    )
    assert C.risen(C.load(BASE), C.load(head)) == [
        "rules: a: unverified -> citation_checked"
    ]


def test_against_head_of_this_repository() -> None:
    p = subprocess.run(
        [sys.executable, "scripts/check_levels.py", "--base", "HEAD"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    # the working tree may carry data edits of a session at work; only the outcome's form is checked here
    assert p.returncode in (0, 1), p.stderr
    assert "check_levels:" in p.stdout
