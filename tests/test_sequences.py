"""Exact sequences between cells (SPEC §13.33): what they force, what they say, what contradicts them."""

from __future__ import annotations

from typing import Any

import pytest
from atlas.checks import check_all
from atlas.kinds import cell_key
from atlas.model import Atlas
from conftest import CHECKED, ValidateCodes, minimal

AT2 = {"kind": "completion", "at": 2}


def with_sequence(
    values: dict[tuple[int, int], str], **kw: Any
) -> dict[str, Any]:
    """The fixture with James's sequence π_i(S^n) → π_{i+1}(S^{n+1}) → π_{i+1}(S^{2n+1}) and these values of
    π_i(S^n), keyed (n, i)."""
    d = minimal()
    d["tables"][0]["cells"] = [
        {
            "target": {"n": n},
            "source": {"i": i},
            "value": {"latex": v.replace("Z", "\\mathbb{Z}"), "plain": v},
        }
        for (n, i), v in values.items()
    ]
    d["map_rules"] = []
    d["sequences"] = [
        {
            "id": "ehp",
            "title": "EHP",
            "params": ["n", "i"],
            "where": "n >= 1 and i >= 1",
            "terms": [
                {
                    "atlas": "cl",
                    "target": {"n": n},
                    "source": {"i": i},
                    "map": m,
                }
                for n, i, m in (
                    ("n", "i", "E"),
                    ("n + 1", "i + 1", "H"),
                    ("2*n + 1", "i + 1", "P"),
                )
            ],
            "shift": {"i": -1},
            "base": {"id": "integral"},
            "status": "proved",
            "statement": "s",
            "citations": [{"ref": "Ref1", "locator": "Thm 4"}],
            "verification": dict(CHECKED),
            "added": "2026-12-17",
            **kw,
        }
    ]
    return d


def value(d: dict[str, Any], n: int, i: int) -> Any:
    """The candidate shown at π_i(S^n)."""
    A = Atlas(d)
    slot = A.resolve(A.candidates()).get(
        ("cl", cell_key({"n": n}, {"i": i}), "sections")
    )
    return slot["cands"][slot["pick"]["integral"]] if slot else None


def said(d: dict[str, Any], n: int, i: int) -> list[str]:
    A = Atlas(d)
    table = A.resolve(A.candidates())
    key = cell_key({"n": n}, {"i": i})
    return [
        x["text"] for _, k, x in A.exact_sequences().says(table) if k == key
    ]


# around n = 2: π_5(S^2) → π_6(S^3) → π_6(S^5) → π_4(S^2) → π_5(S^3) → π_5(S^5) → π_3(S^2) → π_4(S^3) → π_4(S^5)


def test_an_extension_is_not_chosen() -> None:
    d = with_sequence({(2, 4): "Z/2", (5, 5): "Z/2"})
    assert value(d, 3, 5) is None
    assert said(d, 3, 5) == ["the order divides 4"]


def test_a_weaker_neighbour_weakens_the_result() -> None:
    d = with_sequence({(2, 4): "0", (5, 5): "0"}, status="conditional")
    d["tables"][0]["verification"] = {"level": "unverified"}
    c = value(d, 3, 5)
    assert (c.status, c.verification) == ("conditional", "unverified")


@pytest.mark.parametrize(
    "values, text",
    [
        # 0 → π_4(S^2) → ? → π_5(S^5) → π_3(S^2) → 0
        (
            {
                (5, 6): "0",
                (2, 4): "Z/2",
                (5, 5): "Z/8",
                (2, 3): "Z/4",
                (3, 4): "0",
            },
            "the order is 4",
        ),
    ],
)
def test_what_the_neighbours_say(
    values: dict[tuple[int, int], str], text: str
) -> None:
    assert said(with_sequence(values), 3, 5) == [text]


@pytest.mark.parametrize(
    "values, bad",
    [
        ({(2, 4): "Z/2", (3, 5): "Z/4", (5, 5): "Z/2"}, False),
        ({(2, 4): "Z/2", (3, 5): "Z/8", (5, 5): "Z/2"}, True),
    ],
)
def test_a_contradiction_is_an_error(
    values: dict[tuple[int, int], str],
    bad: bool,
    validate_codes: ValidateCodes,
) -> None:
    assert validate_codes(with_sequence(values)) == (["E096"] if bad else [])


@pytest.mark.parametrize(
    "groups, wrong",
    [
        # 0 → π_4(S^2) → π_5(S^3) → π_5(S^5) → 0: each three neighbours are possible, and the whole need not be
        (("Z/2", "Z/4", "Z/2"), ""),
        (("Z/2", "Z/4", "Z/4"), "order"),
        (("Z", "Z^2", "Z"), ""),
        (("Z", "Z", "Z"), "rank"),
        # an open group in between: nothing to add up
        (("Z/2", None, "Z/4"), ""),
    ],
)
def test_a_run_between_two_zeros_cancels(
    groups: tuple[str | None, ...], wrong: str
) -> None:
    cells = {(5, 6): "0", (2, 3): "0"}
    cells |= {
        at: g
        for at, g in zip([(2, 4), (3, 5), (5, 5)], groups, strict=True)
        if g
    }
    d = with_sequence(cells)
    said = [f.message for f in check_all(d) if f.code == "E096"]
    assert (len(said) == 1 and wrong in said[0]) if wrong else said == []


def test_a_sequence_with_too_many_parameters_is_a_finding() -> None:
    d = with_sequence({(2, 4): "Z/2"}, params=[*"niuvwxyz"])
    assert any("combinations" in f.message for f in check_all(d))


def test_a_conjecture_beside_a_proved_value_is_not_read() -> None:
    """The entry with a conjectured value stands before the table's proved one in the cell; the sequence goes past it."""
    around = {(5, 6): "0", (2, 4): "Z/2", (5, 5): "0"}
    d = with_sequence(around)
    guess = {
        **minimal()["entries"][0],
        "id": "a_guess",
        "atlas": "cl",
        "target": {"n": 2},
        "source": {"i": 4},
        "base": {"id": "integral"},
        "status": "conjecture",
        "value": {"latex": "\\mathbb{Z}/3", "plain": "Z/3"},
    }
    del guess["implications"], guess["lean"]
    d["entries"].append(guess)
    assert value(d, 2, 4).origin_id == "a_guess"
    assert value(d, 3, 5).plain == "Z/2"
    # alone, the conjecture forces nothing
    d["tables"][0]["cells"].pop(1)
    assert value(d, 3, 5) is None


def test_the_groups_lie_over_the_same_bases(
    validate_codes: ValidateCodes,
) -> None:
    """E097 where one atlas of a sequence has a base another lacks: the engine asks the first atlas only."""
    d = with_sequence({(3, 3): "Z"})
    d["atlases"].append(
        {**d["atlases"][1], "id": "cl2", "path": "cl2", "label": "second"}
    )
    d["sequences"][0]["terms"][2]["atlas"] = "cl2"
    assert "E097" not in validate_codes(d)
    d["vocabularies"]["bases"].append(
        {
            "id": "special",
            "label": "special",
            "symbol": "",
            "properties": ["integral"],
            "specializes": ["integral"],
        }
    )
    d["atlases"][-1]["bases"] = ["integral", "special"]
    assert "E097" in validate_codes(d)
