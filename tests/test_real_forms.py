"""The real forms (SPEC §3.17): the numbers of a form fit together, or E105."""

from copy import deepcopy
from typing import Any

import pytest
from atlas.checks_forms import check_forms, dimension
from atlas.model import Atlas
from conftest import real_plain

Plain = dict[str, Any]


@pytest.fixture(name="data", scope="module")
def _data() -> Plain:
    return real_plain()


def _codes(data: Plain, table: Plain) -> list[str]:
    return [f.code for f in check_forms(Atlas(data), {"real_forms": [table]})]


@pytest.fixture(name="table")
def _table(data: Plain) -> Plain:
    found = next(
        t for t in data["real_forms"] if t["id"] == "exceptional_real_forms"
    )
    return deepcopy(found)


def test_the_forms_are_all_there(data: Plain, table: Plain) -> None:
    """Cartan's list: 1, 2, 4, 3 and 2 non-compact forms; one split form of each type; its rank is that of the group."""
    per: dict[int, int] = {}
    for f in table["forms"]:
        n = f["compact"]["n"]
        per[n] = per.get(n, 0) + 1
    assert per == {2: 1, 4: 2, 6: 4, 7: 3, 8: 2}
    split = [f for f in table["forms"] if f.get("split")]
    assert [f["compact"]["n"] for f in split] == [2, 4, 6, 7, 8]
    assert all(f["real_rank"] == f["compact"]["n"] == f["index"] for f in split)
    assert not _codes(data, table)


def test_dimensions() -> None:
    assert dimension({"atlas": "classical_so", "n": 16}) == 120
    assert dimension({"atlas": "classical_su", "n": 8}) == 63
    assert dimension({"atlas": "classical_sp", "n": 4}) == 36
    assert dimension({"atlas": "classical_so", "n": "p"}) is None


@pytest.mark.parametrize(
    "change",
    [
        {"euclidean": 9},  # does not add up
        {"index": 3},  # not d - dim K
        {"factors": [{"atlas": "classical_sp", "n": 1}]},  # a factor is lost
        {
            "compact": {"atlas": "classical_exceptional", "n": 5}
        },  # no such group
        {"name": "F_{4(4)}"},  # listed twice
    ],
)
def test_wrong_numbers_are_found(
    data: Plain, table: Plain, change: Plain
) -> None:
    table["forms"][0].update(change)
    assert "E105" in _codes(data, table)


def test_unknown_atlas(data: Plain, table: Plain) -> None:
    table["forms"][0]["factors"][0]["atlas"] = "nowhere"
    assert _codes(data, table) and "E105" not in _codes(data, table)
