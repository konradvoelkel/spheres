"""scripts/stems/hidden_extensions.py on a part of the tables: known extensions in the stems 20 to 23, and Q_2 in stem 57."""

from __future__ import annotations

import csv
from pathlib import Path
from typing import Any

import cofibre_transport as ct
import hidden_extensions as he
import pytest

DATA = Path(__file__).parent / "fixtures/hidden-extensions"


@pytest.fixture(scope="module")
def rows() -> dict[tuple[str, str], dict[str, Any]]:
    boundaries = he.read_boundaries(DATA / "differentials.csv")
    groups = he.read_groups(DATA / "groups.csv", boundaries)
    found = he.forced(
        groups,
        he.read_maps(DATA / "maps.csv"),
        boundaries,
        he.Sphere(DATA / "ledger.csv"),
    )
    return {(str(r["factor"]), str(r["source"])): r for r in found}


def test_known_extensions(rows: dict[tuple[str, str], dict[str, Any]]) -> None:
    """2 on h0h2g, eta on tau h1g and nu on h0^2g: Isaksen-Wang-Xu, arXiv 2001.04511v3, Tables 15, 18, 21."""
    for factor, source, target in (
        ("2", "23.6.0", "23.8.0"),
        ("eta", "21.5.0", "22.7.0"),
        ("nu", "20.6.0", "23.8.0"),
    ):
        row = rows[factor, source]
        assert (row["targets"], row["candidates"], row["condition"]) == (
            target,
            1,
            "",
        )


def test_q2_is_not_permanent(
    rows: dict[tuple[str, str], dict[str, Any]],
) -> None:
    """nu on Q_2 would not be zero, and no class could detect it."""
    row = rows["nu", "57.7.0"]
    assert row["condition"] == "source permanent" and row["candidates"] == 0


def test_group_filtration() -> None:
    """Z/4 with a generator in filtration 1 and its double in filtration 3: the products by h0 do not see it."""
    group = he.Group(
        {
            "stem": "5",
            "weight": "3",
            "exponents": "2",
            "filtered": "1:1;3:2",
            "detected": "0;0",
            "eta": "?",
            "nu": "?",
        },
        {},
    )
    assert group.at == {
        (0,): (10**6, frozenset()),
        (1,): (1, {0}),
        (3,): (1, {0}),
        (2,): (3, {0}),
    }
    assert group.form((2,), 2) == frozenset() and group.form((1,), 2) is None


def test_rule_e_on_q2() -> None:
    """Q_2 is not a permanent cycle, and a class of the ledger that contradicts this is an error."""
    rule = he.Homotopy(DATA / "groups.csv", DATA)
    with (DATA / "ledger.csv").open() as fh:
        out = {
            (
                (int(r["stem"]), int(r["filtration"]), int(r["index"])),
                int(r["tau_power"]),
            ): ct.Verdict(r["status"], r["rule"], r["detail"], r["open_pages"])
            for r in csv.DictReader(fh)
        }
    q2 = (57, 7, 0), 0
    dead, _ = rule.study(out, set())
    assert set(dead) == {q2}
    out[q2] = ct.Verdict("survives", "test")
    with pytest.raises(ArithmeticError):
        rule.study(out, set())
