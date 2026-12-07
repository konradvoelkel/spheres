"""Direct-sum rules (SPEC §2.4.2): a cell is the sum of other cells of its atlas."""

from __future__ import annotations

from typing import Any

import pytest
from atlas import domain
from atlas import lean as L
from atlas.model import Atlas
from conftest import CHECKED, ValidateCodes, minimal


def sum_rule(**kw: Any) -> dict[str, Any]:
    """A fixture rule, not mathematics: pi_i(S^4) = pi_{i-1}(S^3) + pi_{i+1}(S^5)."""
    r: dict[str, Any] = {
        "id": "split",
        "atlas": "cl",
        "title": "A splitting",
        "kind": "direct_sum",
        "where": "n == 4",
        "summands": [
            {"target": {"n": "n - 1"}, "source": {"i": "i - 1"}},
            {"target": {"n": 5}, "source": {"i": "i + 1"}},
        ],
        "base": {"id": "integral"},
        "status": "proved",
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 6"}],
        "verification": dict(CHECKED),
        "added": "2026-12-05",
    }
    r.update(kw)
    return r


def cells(d: dict[str, Any], *cs: tuple[int, int, str]) -> None:
    for n, i, plain in cs:
        d["tables"][0]["cells"].append(
            {
                "target": {"n": n},
                "source": {"i": i},
                "value": {"latex": plain, "plain": plain},
            }
        )


def fixture(*cs: tuple[int, int, str], **kw: Any) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    d["rules"].append(sum_rule(**kw))
    cells(d, *cs)
    return d


def test_a_sum_fills_an_empty_cell(validate_codes: ValidateCodes) -> None:
    # pi_3(S^3) = Z is in the fixture: pi_4(S^4) = Z + pi_5(S^5)
    d = fixture((5, 5, "Z/2"))
    assert validate_codes(d) == []
    A = Atlas(d)
    (c,) = [x for x in A.candidates() if x.origin == "rule_sum"]
    assert (c.target, c.source, c.plain, c.bases) == (
        {"n": 4},
        {"i": 4},
        "Z + Z/2",
        ["integral"],
    )
    assert c.status == "proved" and c.verification == "citation_checked"
    table = A.resolve(A.candidates())
    slot = table[c.pos]
    assert slot["cands"][slot["pick"]["integral"]].origin == "rule_sum"


def test_zero_summands_drop_out_and_an_unknown_one_stops_the_sum() -> None:
    A = Atlas(fixture((5, 5, "0")))
    (c,) = [x for x in A.candidates() if x.origin == "rule_sum"]
    assert c.plain == "Z"
    d = fixture((5, 5, "?"))
    d["tables"][0]["status"] = "open_unknown"  # the whole table: nothing to sum
    assert not [x for x in Atlas(d).candidates() if x.origin == "rule_sum"]


def test_a_cell_against_its_sum(validate_codes: ValidateCodes) -> None:
    # pi_5(S^4) = Z/2 in the fixture; its summands pi_4(S^3) and pi_6(S^5)
    assert validate_codes(fixture((3, 4, "Z/2"), (5, 6, "0"))) == []
    assert "W065" in validate_codes(fixture((3, 4, "Z/2"), (5, 6, "Z/3")))
    # a cell with a value is checked, never filled: no candidate beside the table's
    A = Atlas(fixture((3, 4, "Z/2"), (5, 6, "Z/3")))
    assert not [x for x in A.candidates() if x.origin == "rule_sum"]


def test_localized_summands_give_a_localized_sum() -> None:
    d = fixture()
    tb = dict(d["tables"][0])
    tb.update(
        id="two",
        localization={"kind": "completion", "at": 2},
        cells=[
            {
                "target": {"n": 5},
                "source": {"i": 5},
                "value": {"latex": "Z/8", "plain": "Z/8"},
            }
        ],
    )
    d["tables"].append(tb)
    (c,) = [x for x in Atlas(d).candidates() if x.origin == "rule_sum"]
    # the integral Z of pi_3(S^3) arrives 2-completed
    assert (c.plain, c.localization) == (
        "Z_2 + Z/8",
        {"kind": "completion", "at": 2},
    )


@pytest.mark.parametrize(
    "change, code",
    [
        (
            {"summands": [{"target": {"n": 3}, "source": {"i": "j"}}] * 2},
            "E050",
        ),
        ({"summands": [{"source": {"i": 1}}] * 2}, "E050"),  # no target index n
        ({"kind": "vanishing"}, "E050"),  # summands on another kind
        ({"where": "n > 100"}, "W052"),
        ({"summands": [{"target": {"n": 3}, "source": {"i": 3}}]}, "E001"),
    ],
)
def test_bad_direct_sum(
    change: dict[str, Any], code: str, validate_codes: ValidateCodes
) -> None:
    assert code in validate_codes(fixture(**change))


def test_lean_statement_and_the_bundle() -> None:
    from build_browser_data import build

    d = fixture((5, 5, "Z/2"))
    dom = domain.build(d)
    assert len(dom.rules["split"].summands) == 2
    blocks, _ = L.inventory(dom, d)
    (b,) = [x for x in blocks if x.item == "split"]
    # the cell is the product of the summed cells (2026-12-07)
    assert b.statement.startswith(
        "Nonempty (Additive (SpherePi n.toNat i.toNat) ≃+ ("
    )
    assert b.statement.count("SpherePi") == 3
    (rule,) = [r for r in build(d, None)["rules"] if r["id"] == "split"]
    assert rule["cell_count"] == 1
