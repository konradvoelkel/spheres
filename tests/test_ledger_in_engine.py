"""The comparison of the engine with the old ledger, and the columns of the engine's ledger that other programs read."""

from __future__ import annotations

import csv
import subprocess
import sys
from pathlib import Path

import ext_pages
import pytest
import spectra_tables as st
from ledger_in_engine import Row, compare, differential
from spectra_engine import Fact

ROOT = Path(__file__).resolve().parents[1]


def old(status: str, detail: str = "", classical: str = "open") -> Row:
    return {
        "stem": "10",
        "filtration": "2",
        "index": "0",
        "tau_power": "0",
        "status": status,
        "detail": detail,
        "classical": classical,
    }


def new(status: str, pages: str = "", value: str = "") -> list[Row]:
    """The class, and two classes in the degree of its target."""
    out = [("10.2.0", 1, status, pages, value)]
    out += [("9.4.0", 1, "open", "", ""), ("9.4.1", 2, "open", "", "")]
    keys = "class", "vector", "status", "open_pages", "value"
    return [dict(zip(keys, map(str, r), strict=True)) for r in out]


def faults(ledger: Row, classes: list[Row], low: str = "open") -> list[str]:
    engine = [
        {**ledger, "status": "open"},
        {**ledger, "tau_power": "3", "status": low},
    ]
    _, found = compare([ledger], classes, engine, 90)
    return [f.split(":")[0] for f in found]


D = "d_2(x) = 9.4.0 + 9.4.1"


@pytest.mark.parametrize(
    ("ledger", "classes", "wrong"),
    [
        (old("survives"), new("survives"), []),
        (old("open"), new("dies"), []),
        (old("open"), new("open"), []),
        (old("survives"), new("open"), ["lost"]),
        (old("dies"), new("open"), ["lost"]),
        (old("dies"), new("survives"), ["other"]),
        (old("survives"), new("dies"), ["other"]),
        (old("open"), new("open")[1:], ["missing"]),
        (old("dies", D), new("dies", "2", "3"), []),
        (old("dies", D), new("dies", "2", "1 3"), []),
        (old("dies", D), new("dies", "2", "1"), ["page"]),
        (old("dies", D), new("dies", "3", "3"), ["page"]),
        (old("dies", D), new("dies", "2,3", "3"), ["page"]),
        (old("dies", "d_2(x) = 9.4.7"), new("dies", "2", "1"), ["page"]),
        (old("dies", "some d_r with r <= 3"), new("dies", "2", "1"), []),
    ],
)
def test_faults(ledger: Row, classes: list[Row], wrong: list[str]) -> None:
    assert faults(ledger, classes) == wrong


@pytest.mark.parametrize("says", ["survives", "dies"])
def test_the_classical_verdict_is_read_in_the_lowest_weight(says: str) -> None:
    ledger = old("open", classical=says)
    assert faults(ledger, new("open"), says) == []
    assert faults(ledger, new("open")) == ["classical"]


def test_stems_above_the_range_are_left_out() -> None:
    count, found = compare([old("survives")], new("open"), [], 9)
    assert not found and not count["classes"]


def test_the_name_of_a_differential() -> None:
    assert differential("d_3(x) = 9.5.0*tau^2, since") == ("3", ["9.5.0*tau^2"])
    assert differential("d_3(x) is not zero") is None


@pytest.mark.parametrize("status", ["survives", "open"])
def test_the_program_ends_with_an_error(tmp_path: Path, status: str) -> None:
    def write(name: str, rows: list[Row]) -> None:
        with (tmp_path / name).open("w", newline="") as fh:
            w = csv.DictWriter(fh, rows[0].keys())
            w.writeheader()
            w.writerows(rows)

    write("old.csv", [old("survives")])
    write("classes.csv", new(status))
    write("ledger.csv", [old(status)])
    done = subprocess.run(
        [
            *(sys.executable, "scripts/stems/ledger_in_engine.py"),
            *("--ledger", tmp_path / "old.csv", "--engine", tmp_path),
        ],
        cwd=ROOT,
        capture_output=True,
        check=False,
    )
    assert bool(done.returncode) == (status == "open")


@pytest.mark.parametrize(
    ("row", "low", "classical"),
    [
        (("dies", D, "2"), ("dies", "2"), "dies"),
        # the target is tau-torsion, or a shorter differential hits a multiple of it: longer, or none, classically
        (("dies", D, "2"), ("dies", "4"), "open"),
        (("dies", D, "2"), ("survives", ""), "survives"),
        (("dies", D, "2"), ("open", "2"), "open"),
        (("dies", D, "2,3"), ("dies", "2,3"), "open"),
        (("dies", "d_2(x) is not zero", "2"), ("dies", "2"), "open"),
        (("open", "", "2"), ("survives", ""), "survives"),
    ],
)
def test_the_classical_column(
    row: tuple[str, str, str], low: tuple[str, str], classical: str
) -> None:
    detail = row[1] if "," not in row[2] else "on one of these pages"
    assert st.classical_verdict(row[0], detail, row[2], *low) == classical


def fact(k: int, rule: str, args: str, sp: str = "S", *on: int) -> Fact:
    return Fact(k, "life", sp, (1, 1, 1), 1, 2, 0, rule, (args,), on)


def test_what_a_fact_rests_on() -> None:
    facts = [
        fact(1, "axiom", "S"),
        fact(2, "pull", "i"),
        fact(3, "push", "d0", "S", 1),
        fact(4, "axiom", "C2", "C2"),
        fact(5, "page", "S", "S", 2, 3),
        fact(6, "pull", "tau"),
        fact(7, "outside", "homotopy"),
    ]
    e, table = {"ext"}, {"ext", "algnov", "maps"}
    assert st.inputs(facts) == [
        set(),
        e | {"classical"},
        table,
        e | {"classical", "products"},
        e | {"complexes", "orders"},
        table | {"classical", "products"},
        e,
        table | {"groups"},
    ]


def test_the_inputs_are_continued_for_new_facts() -> None:
    facts = [fact(1, "axiom", "S")]
    out = st.inputs(facts)
    facts.append(fact(2, "may", "S", "S", 1))
    assert st.inputs(facts, out) is out
    assert out == st.inputs(facts) == [set(), *[{"ext", "classical"}] * 2]


def test_ext_pages_does_not_read_back_its_own_deaths(tmp_path: Path) -> None:
    path = tmp_path / "ledger.csv"
    path.write_text(
        "stem,filtration,rule,detail,classical\n"
        "64,14,page+C,d_3(x) = 63.17.0*tau^2,dies\n"
        "31,8,page,d_3(x) = 30.11.0,dies\n"
    )
    assert ext_pages.Ledger(path).found == {((31, 8), 3)}
