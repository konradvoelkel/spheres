"""The comparison of our d_2 with the published ones (scripts/tables/ext_d2_compare.py), on an excerpt to stem 40.

The excerpt `fixtures/d2-stems-0-40.json` has the published side (Beauvais-Feisthauer, Chatham, Chua, Zenodo 8021736, CC BY 4.0) and ours, from the
ledger of `cofibre_transport.py`. The whole range needs the data set and the tables of `algnov`, which are not in the repository.
"""

from __future__ import annotations

import json
from pathlib import Path

import ext_d2_compare as D
import pytest

DOC = json.loads(
    (Path(__file__).parent / "fixtures/d2-stems-0-40.json").read_text()
)
Pair = tuple[D.Side, D.Side]


@pytest.fixture
def sides() -> Pair:
    return D.unpack(DOC["ours"], DOC["last"]), D.unpack(
        DOC["published"], DOC["last"]
    )


def test_our_side_is_that_of_the_table_in_the_repository(sides: Pair) -> None:
    dim: dict[tuple[int, int], int] = {}
    for r in D.rows_of(D.TABLE):
        n, f = int(r["stem"]), int(r["filtration"])
        if n <= DOC["last"] and f <= D.TOP and not r["tau_torsion"]:
            dim[n, f] = dim.get((n, f), 0) + 1
    assert dict(sides[0].dim) == dim


def test_the_ranks_agree(sides: Pair) -> None:
    found = D.compare(*sides)
    assert not found["other_dimension"] and not found["other_product_rank"]
    assert not found["different"] and not found["partly_known_different"]
    assert (15, 1) in found["equal_and_not_zero"]  # d_2(h_4) = h_0 h_3^2
    assert len(found["equal"]) == 79


def test_one_change_of_basis_carries_every_d2(sides: Pair) -> None:
    assert D.ChangeOfBasis(*sides).solve() == []


def test_a_changed_differential_is_noticed(sides: Pair) -> None:
    ours, published = sides
    published.d2[17, 4] = {0: 0}  # d_2(e_0) = h_1^2 d_0
    assert (17, 4) in D.compare(ours, published)["different"]
    assert D.ChangeOfBasis(ours, published).solve() != []


def test_what_a_row_of_the_ledger_says() -> None:
    def row(status: str, detail: str = "", pages: str = "") -> dict[str, str]:
        return {"status": status, "detail": detail, "open_pages": pages}

    assert D.ledger_d2(row("survives")) == []
    assert D.ledger_d2(row("dies", "d_2(x) = 14.3.0")) == [(14, 3, 0)]
    assert D.ledger_d2(row("dies", "d_2(x) = 16.6.0*tau^1 + 16.6.1")) == [
        (16, 6, 0),
        (16, 6, 1),
    ]
    assert D.ledger_d2(row("dies", "d_3(x) = 14.6.0")) == []
    no_shorter = "i(x) supports d_{0} of the cofibre, d_{0} and no shorter"
    assert D.ledger_d2(row("dies", no_shorter.replace("{0}", "4"))) == []
    assert D.ledger_d2(row("dies", no_shorter.replace("{0}", "2"))) is None
    some = "i(x) supports d_4 of the cofibre, so some d_r with r <= 4"
    assert D.ledger_d2(row("dies", some)) is None
    assert D.ledger_d2(row("open", pages="3,6")) == []
    assert D.ledger_d2(row("open", pages="2,3")) is None
    assert D.ledger_d2(row("open", pages="all")) is None
    assert D.coefficients("[0, 1]") == 2
