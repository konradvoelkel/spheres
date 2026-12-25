"""scripts/status_numbers.py: the numbers in STATUS.md and in prose are those of the data and of the Lean files."""

from __future__ import annotations

import re
from pathlib import Path

import pytest
import status_numbers as S
from conftest import real_plain

ROOT = Path(__file__).resolve().parents[1]
PLAIN = real_plain()
NUMBERS = S.lean_numbers(PLAIN, ROOT / "lean")
TABLES = S.lean_tables(PLAIN, ROOT / "lean")


def test_status_block_is_current() -> None:
    """The block of STATUS.md always; the numbers in prose on the trunk, not for a lane (LANE=1)."""
    assert S.main(["--check"]) == 0, (
        "stale: uv run python scripts/status_numbers.py (a lane: check with LANE=1)"
    )


def test_a_lane_answers_for_the_block_alone() -> None:
    assert S.main(["--check", "--lane"]) == 0


def test_splice_replaces_only_the_block() -> None:
    text = f"intro\n{S.BEGIN}\nold\n{S.END}\noutro\n"
    assert S.splice(text, "new\n") == f"intro\n{S.BEGIN}\nnew\n{S.END}\noutro\n"


def test_missing_markers_fail() -> None:
    with pytest.raises(SystemExit):
        S.splice("no markers\n", "new\n")


def test_fill_writes_numbers_and_tables_and_nothing_else() -> None:
    numbers = {"lean.proved": "131", "lean.statements": "3,446"}
    tables = {"lean-by-atlas": "| a | 1 |\n"}
    text = (
        "Of <!--n:lean.statements-->9<!--/n--> statements <!--n:lean.proved-->130<!--/n--> are proved, 130 by hand.\n"
        "<!-- numbers:lean-by-atlas:begin -->\nold\nrows\n<!-- numbers:lean-by-atlas:end -->\nafter\n"
    )
    new = S.fill(text, numbers, tables)
    assert new == (
        "Of <!--n:lean.statements-->3,446<!--/n--> statements <!--n:lean.proved-->131<!--/n--> are proved, 130 by hand.\n"
        "<!-- numbers:lean-by-atlas:begin -->\n| a | 1 |\n<!-- numbers:lean-by-atlas:end -->\nafter\n"
    )
    assert S.fill(new, numbers, tables) == new
    assert S.names_in(text) == [
        "lean.statements",
        "lean.proved",
        "lean-by-atlas",
    ]
    for bad in (
        "<!--n:lean.no_such-->1<!--/n-->",
        "<!-- numbers:no-such:begin -->\n<!-- numbers:no-such:end -->",
    ):
        with pytest.raises(S.UnknownName):
            S.fill(bad, numbers, tables)


def test_the_numbers_add_up() -> None:
    def n(name: str) -> int:
        return int(NUMBERS[name].replace(",", ""))

    atlases = [a["id"] for a in PLAIN["atlases"]]
    # every atlas is in exactly one group of the prose
    grouped = [a for members in S.GROUPS.values() for a in members]
    assert sorted(grouped) == sorted(atlases)
    for what in ("statements", "proved", "unproved", "missing", "open"):
        total = n(f"lean.{what}")
        assert total == sum(n(f"lean.{what}.{a}") for a in atlases)
        assert total == sum(n(f"lean.{what}.{g}") for g in S.GROUPS)
    assert n("lean.statements") == n("lean.proved") + n("lean.unproved")
    assert NUMBERS["lean.statements"] == f"{n('lean.statements'):,}"
    # the cells that state only an order; with a quotient beside it there is a Lean statement
    orders = sum(
        set(c["value"].get("bounds") or {}) - {"note"} == {"order"}
        for t in PLAIN["tables"]
        for c in t["cells"]
    )
    assert n("lean.open") == 6 + orders
    assert 0 < n("lean.completed.items") <= n("lean.completed.statements")
    # the table has a row for every atlas, one for the maps, and the same totals
    rows = TABLES["lean-by-atlas"].splitlines()
    assert len(rows) == 2 + len(atlases) + 2
    assert rows[-1] == (
        f"| **all** | **{NUMBERS['lean.statements']}** | **{NUMBERS['lean.proved']}** |"
    )
    cells = [
        [int(c.strip().replace(",", "")) for c in r.split("|")[2:4]]
        for r in rows[2:-1]
    ]
    assert [sum(col) for col in zip(*cells, strict=True)] == [
        n("lean.statements"),
        n("lean.proved"),
    ]


def test_the_prose_carries_its_numbers_in_markers() -> None:
    """Each file of PROSE marks the numbers it repeats. A count of proofs written by hand beside them would go
    stale without a test noticing; these are the places where one stood until 2026-12-18."""
    marked = {
        rel: set(S.names_in((ROOT / rel).read_text(encoding="utf-8")))
        for rel in S.PROSE
    }
    assert all(marked.values()), marked
    assert {
        "lean.proved",
        "lean.proved.classical",
        "lean.proved.groups",
        "lean.proved.c2",
        "lean.proved.motivic",
    } <= marked["README.md"]
    assert {
        "lean.proved",
        "lean.proved.classical_unstable",
        "lean.proved.classical_stable",
        "lean.proved.groups",
        "lean.proved.c2",
        "lean.proved.motivic",
        "lean.completed.statements",
    } <= marked["STATUS.md"]
    assert {"lean.statements", "lean.proved", "lean.missing.motivic"} <= marked[
        "research/lean-next-steps.md"
    ]
    assert {"lean-by-atlas", "lean.missing", "lean.unproved"} <= marked[
        "research/lean-track-plan.md"
    ]
    for names in marked.values():
        assert names <= set(NUMBERS) | set(TABLES)
    # the sentence of README.md and the line of STATUS.md name the count of proofs only through its marker
    proved = NUMBERS["lean.proved"]
    for rel in ("README.md", "STATUS.md"):
        text = S.INLINE.sub("", (ROOT / rel).read_text(encoding="utf-8"))
        assert not re.search(rf"\b{proved} (are |statements )?proved", text), (
            rel
        )
