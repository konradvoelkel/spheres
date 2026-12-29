"""`lean_weaker` (SPEC §8.3): an item whose Lean statement says less than its text says so."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from conftest import real_plain

ROOT = Path(__file__).resolve().parents[1]
SHAPES = ("nonzero", "contains", "surjects_onto")
# the text claims no more than the statement, or the statement was made faithful
NOTHING_MISSING = {
    "classical_stable_pi_126_theta6",
    "imw_s2_s3_contains_z15",
    "imw_s2_s3_contains_z3",
    "imw_s2_s3_nonvanishing",
    "mahowald_image_of_j_nonvanishing",
}


def items() -> dict[str, dict[str, Any]]:
    d = real_plain()
    return {
        e["id"]: e
        for kind in ("entries", "families", "tables", "rules", "map_rules")
        for e in d[kind]
    }


def bounded(e: dict[str, Any]) -> bool:
    values = [c["value"] for c in e.get("cells", [])] or [e.get("value", {})]
    return any(s in (v.get("bounds") or {}) for v in values for s in SHAPES)


def test_a_bound_says_what_is_missing() -> None:
    shaped = {i for i, e in items().items() if bounded(e)}
    said = {i for i, e in items().items() if "lean_weaker" in e}
    assert shaped >= NOTHING_MISSING
    assert not said & NOTHING_MISSING
    assert shaped - said == NOTHING_MISSING


def test_the_note_reads_as_a_sentence_about_the_statement() -> None:
    for i, e in items().items():
        if "lean_weaker" in e:
            assert e["lean_weaker"].startswith("It "), i
            assert e["lean_weaker"].endswith("."), i


def test_no_weaker_statement_counts_as_a_proof_of_its_item() -> None:
    proved = {
        line.split(".")[0]
        for line in (ROOT / "lean/proved.txt").read_text().split()
    }
    said = {i for i, e in items().items() if "lean_weaker" in e}
    assert said
    assert not said & proved
