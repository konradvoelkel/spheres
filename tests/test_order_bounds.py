"""The order of a group whose structure is not known: `bounds.order` and its check E104 (SPEC §2.3.2)."""

from __future__ import annotations

from typing import Any

import pytest
from atlas.model import Atlas
from conftest import ValidateCodes, minimal, real_plain

Z4 = {"latex": "\\mathbb{Z}/4", "plain": "Z/4"}
Z12 = {"latex": "\\mathbb{Z}/12", "plain": "Z/12"}


def order(lo: int | None, hi: int | None, p: int = 2) -> dict[str, Any]:
    o: dict[str, Any] = {"p": p}
    if lo is not None:
        o["log_min"] = lo
    if hi is not None:
        o["log_max"] = hi
    return {"latex": "?", "plain": "?", "bounds": {"order": o}}


def atlas_with(*values: tuple[dict[str, Any], str]) -> dict[str, Any]:
    """MINIMAL with the base `two_primary` and one item per value, all on stem 3 of the classical stable atlas."""
    d = minimal()
    real = real_plain()
    if "two_primary" not in {b["id"] for b in d["vocabularies"]["bases"]}:
        d["vocabularies"]["bases"].append(
            next(
                b
                for b in real["vocabularies"]["bases"]
                if b["id"] == "two_primary"
            )
        )
        props = d["vocabularies"].get("base_properties")
        if isinstance(props, list) and "two_primary" not in props:
            props.append("two_primary")
    for a in d["atlases"]:
        if a["id"] == "cls":
            a["bases"] = ["integral", "two_primary"]
    like = d["entries"][0]
    for i, (value, base) in enumerate(values):
        e = dict(like)
        e.update(
            id=f"extra_{i}",
            atlas="cls",
            level="sections",
            base={"id": base},
            target={},
            source={"k": 3},
            value=value,
            status="open_unknown" if value["plain"] == "?" else "proved",
            lean={"status": "none"},
            implications=[],
        )
        d["entries"].append(e)
    return d


@pytest.mark.parametrize(
    ("values", "wrong"),
    [
        ([(Z4, "two_primary"), (order(2, 2), "two_primary")], False),
        ([(Z4, "two_primary"), (order(1, 3), "two_primary")], False),
        ([(Z4, "two_primary"), (order(3, 3), "two_primary")], True),
        ([(Z4, "two_primary"), (order(None, 1), "two_primary")], True),
        ([(Z4, "two_primary"), (order(3, None), "two_primary")], True),
        # an integral value against the 2-primary base: only its 2-torsion counts
        ([(Z12, "integral"), (order(2, 2), "two_primary")], False),
        ([(Z12, "integral"), (order(3, 3), "two_primary")], True),
        ([(Z12, "integral"), (order(1, 1, 3), "integral")], False),
        ([(Z12, "integral"), (order(2, 2, 3), "integral")], True),
        # two sources that state an order
        ([(order(2, 4), "integral"), (order(3, 6), "two_primary")], False),
        ([(order(2, 3), "integral"), (order(4, 6), "two_primary")], True),
        # ill-formed
        ([(order(1, 1, 4), "integral")], True),
        ([(order(3, 2), "integral")], True),
        ([(order(1, 1, 3), "two_primary")], True),
    ],
)
def test_e104(
    values: list[tuple[dict[str, Any], str]],
    wrong: bool,
    validate_codes: ValidateCodes,
) -> None:
    codes = validate_codes(atlas_with(*values))
    assert ("E104" in codes) == wrong, codes


def test_the_order_is_of_the_torsion(validate_codes: ValidateCodes) -> None:
    z = {"latex": "\\mathbb{Z}\\oplus\\mathbb{Z}/4", "plain": "Z + Z/4"}
    ok = atlas_with((z, "integral"), (order(2, 2), "integral"))
    assert "E104" not in validate_codes(ok)
    bad = atlas_with((z, "integral"), (order(1, 1), "integral"))
    assert "E104" in validate_codes(bad)


def test_an_order_needs_a_bound(validate_codes: ValidateCodes) -> None:
    assert validate_codes(atlas_with((order(None, None), "integral"))) == [
        "E001"
    ]


def test_the_candidate_and_the_bundle_carry_it() -> None:
    from build_browser_data import build

    d = atlas_with((order(6, 8), "two_primary"))
    (c,) = [c for c in Atlas(d).base_candidates() if c.origin_id == "extra_0"]
    assert c.bounds == {"order": {"p": 2, "log_min": 6, "log_max": 8}}
    cells = [
        cell
        for a in build(d, None)["atlases"]
        if a["id"] == "cls"
        for pg in a["pages"]
        for cell in pg["cells"]
        if cell["source"] == {"k": 3}
    ]
    assert [
        x["bounds"]["order"]
        for x in cells[0]["cands"]
        if x["origin_id"] == "extra_0"
    ] == [{"p": 2, "log_min": 6, "log_max": 8}]


def test_our_narrower_order_beside_the_range_of_a_source(
    validate_codes: ValidateCodes,
) -> None:
    """SPEC §2.3.2: no E060 for an order the atlas concludes inside a source's wider range, and the narrower one is shown."""

    def codes(ours: dict[str, Any], theirs: dict[str, Any]) -> list[str]:
        d = atlas_with((theirs, "two_primary"), (ours, "two_primary"))
        d["entries"][-1]["conclusion"] = "atlas"
        return validate_codes(d)

    assert "E060" not in codes(order(3, 4), order(3, 5))
    assert "E060" in codes(order(3, 5), order(3, 5))  # narrows nothing
    assert "E060" in codes(order(2, 4), order(3, 5))  # not inside
    d = atlas_with((order(3, 5), "two_primary"), (order(3, 4), "two_primary"))
    assert "E060" in validate_codes(d)  # two sources: one supersedes the other
    d["entries"][-1]["conclusion"] = "atlas"
    A = Atlas(d)
    (slot,) = [
        s
        for s in A.resolve(A.base_candidates()).values()
        if any(c.origin_id == "extra_1" for c in s["cands"])
    ]
    assert slot["cands"][slot["pick"]["two_primary"]].origin_id == "extra_1"


def test_an_open_group_with_a_settled_bound() -> None:
    """SPEC §2.3.3: the group is open; `conclusion: atlas` on an open item is about a bound, so there must be one."""
    real = real_plain()
    own = [
        it
        for k in ("entries", "families", "tables")
        for it in real[k]
        if it["status"] == "open_unknown" and it.get("conclusion") == "atlas"
    ]
    assert "classical_stable_pi_105_two_primary_order" in {
        it["id"] for it in own
    }
    settles = {"contains", "surjects_onto", "nonzero", "order"}
    for it in own:
        for v in [it] if "value" in it else it["cells"]:
            assert settles & set(v["value"].get("bounds") or {}), it["id"]


def test_an_order_at_a_prime_that_the_localization_has_lost(
    validate_codes: ValidateCodes,
) -> None:
    """After completion at 2 nothing is left at 3, whether the base or the item itself is completed."""
    for own in (None, {"kind": "completion", "at": 2}):
        base = "integral" if own else "two_primary"
        for p in (2, 3):
            d = atlas_with((order(1, 2, p), base))
            if own:
                d["entries"][-1]["localization"] = own
            assert ("E104" in validate_codes(d)) == (p == 3), (own, p)
