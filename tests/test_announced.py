"""Status `announced` (SPEC §2.2.1): stated without a published proof, ranked below proved."""

from __future__ import annotations

from typing import Any

from atlas import domain
from atlas.candidates import STATUS_ORDER, weaker
from atlas.kinds import cell_key
from atlas.model import Atlas
from conftest import ValidateCodes, minimal


def announced_table(d: dict[str, Any], plain: str, latex: str) -> None:
    tb = dict(d["tables"][0])
    tb.update(
        {
            "id": "announcement",
            "status": "announced",
            "cells": [
                {
                    "target": {"n": 4},
                    "source": {"i": 5},
                    "value": {"latex": latex, "plain": plain},
                }
            ],
        }
    )
    d["tables"].append(tb)


def test_announced_ranks_between_proved_and_conditional() -> None:
    assert weaker(STATUS_ORDER, "proved", "announced") == "announced"
    assert weaker(STATUS_ORDER, "announced", "conditional") == "conditional"


def test_announced_beside_proved_is_no_conflict(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    announced_table(d, "Z/2", "\\mathbb{Z}/2")
    assert validate_codes(d) == []
    assert domain.build(d).tables["announcement"].status == "announced"


def test_proved_value_wins_over_the_announced_one() -> None:
    d = minimal()
    announced_table(d, "Z/4", "\\mathbb{Z}/4")
    A = Atlas(d)
    table = A.resolve(A.candidates())
    slot = table[("cl", cell_key({"n": 4}, {"i": 5}), "sections")]
    pick = slot["cands"][slot["pick"]["integral"]]
    assert (pick.origin_id, pick.plain) == ("tab", "Z/2")


def test_announced_value_that_differs_is_reported(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    announced_table(d, "Z/4", "\\mathbb{Z}/4")
    assert validate_codes(d) == ["W043"]


def test_two_announced_values_on_one_cell_conflict(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    announced_table(d, "Z/2", "\\mathbb{Z}/2")
    d["tables"][0]["status"] = "announced"
    assert "E060" in validate_codes(d)


def test_announced_needs_a_locator(validate_codes: ValidateCodes) -> None:
    d = minimal()
    announced_table(d, "Z/2", "\\mathbb{Z}/2")
    d["tables"][-1]["citations"] = [{"ref": "Ref1"}]
    assert "E041" in validate_codes(d)
