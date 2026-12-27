"""Map rules `nonzero` and `image_in` (SPEC §13.12): checks, edges and Lean."""

from __future__ import annotations

from typing import Any

import pytest
from atlas import domain
from atlas import lean as L
from atlas.model import Atlas
from conftest import CHECKED, ValidateCodes, minimal


def map_rule(prop: str, where: str, **kw: Any) -> dict[str, Any]:
    r = {
        "id": f"st_{prop}",
        "title": f"Suspension, {prop}",
        "map": "st",
        "where": where,
        "property": prop,
        "base": {"id": "integral"},
        "status": "proved",
        "statement": "s",
        "citations": [{"ref": "Ref1", "locator": "Cor 2.3"}],
        "verification": dict(CHECKED),
        "added": "2026-12-04",
    }
    r.update(kw)
    return r


def stable_values(d: dict[str, Any], **cells: str) -> None:
    """A table of the classical stable atlas: k<n> = plain."""
    d["tables"].append(
        {
            **d["tables"][0],
            "id": "stable",
            "atlas": "cls",
            "cells": [
                {
                    "source": {"k": int(k[1:].replace("m", "-"))},
                    "value": {
                        "latex": v.replace("Z", "\\mathbb{Z}"),
                        "plain": v,
                    },
                }
                for k, v in cells.items()
            ],
        }
    )


def test_nonzero_map_between_nonzero_groups_is_clean(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["map_rules"].append(map_rule("nonzero", "k == 1"))
    assert validate_codes(d) == []
    eds = [ed for ed in Atlas(d).edges() if ed["source_cell"][1] == {"i": 5}]
    assert any(p["property"] == "nonzero" for ed in eds for p in ed["props"])


def test_nonzero_map_into_zero(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["map_rules"].append(map_rule("nonzero", "k == -1"))
    stable_values(d, km1="0")
    assert "E085" in validate_codes(d)


def test_nonzero_map_said_to_be_zero_by_an_entry(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["map_rules"].append(map_rule("nonzero", "n == 3 and i == 3"))
    d["entries"].append(
        {
            **d["entries"][0],
            "id": "cl_pi3_s3",
            "atlas": "cl",
            "target": {"n": 3},
            "source": {"i": 3},
            "base": {"id": "integral"},
            "value": {"latex": "\\mathbb{Z}", "plain": "Z"},
            "implications": [{"via": "st", "property": "zero"}],
            "lean": {"status": "none"},
        }
    )
    d["tables"][0]["cells"].pop(0)
    assert "E085" in validate_codes(d)


@pytest.mark.parametrize(
    ("multiple", "where", "stable", "code"),
    [
        (2, "n == 1 and i == 1", {"k0": "Z"}, None),
        ("landweber_b(n)", "n == 1 and i == 1", {"k0": "Z"}, None),
        ("n - 2", "n == 1 and i == 1", {"k0": "Z"}, "E050"),
        (2, "n == 1 and i == 2", {"k1": "Z/2"}, "W086"),
        # freud says the suspension is an isomorphism onto Z at k = 0, n >= 2
        (2, "k == 0 and n >= 2", {"k0": "Z"}, "E085"),
        (1, "k == 0 and n >= 2", {"k0": "Z"}, None),
    ],
)
def test_image_in(
    multiple: int | str,
    where: str,
    stable: dict[str, str],
    code: str | None,
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["map_rules"].append(
        map_rule("image_in", where, image_in={"multiple": multiple})
    )
    stable_values(d, **stable)
    codes = validate_codes(d)
    assert codes == ([code] if code else []), codes


@pytest.mark.parametrize("extra", [{"image_in": {"multiple": 2}}, {}])
def test_image_in_field_goes_with_the_property(
    extra: dict[str, Any], validate_codes: ValidateCodes
) -> None:
    d = minimal()
    r = map_rule("nonzero" if extra else "image_in", "k == 1", **extra)
    d["map_rules"].append(r)
    assert "E050" in validate_codes(d)


def test_lean_statements() -> None:
    d = minimal()
    d["map_rules"] += [
        map_rule("nonzero", "k == 1"),
        map_rule("image_in", "n == 1", image_in={"multiple": "2 * n"}),
        map_rule(
            "image_in",
            "n == 1",
            id="st_landweber",
            image_in={"multiple": "landweber_b(n)"},
        ),
    ]
    # a map without a Lean definition gets no statement, with the reason
    out, skipped = L.inventory(domain.build(d), d)
    assert "st_nonzero" not in {b.key for b in out}
    (sk,) = [s for s in skipped if s.item == "st_nonzero"]
    assert sk.category == "map"
    # under the name of the real stabilization the same rules are stated
    for x in [*d["vocabularies"]["maps"], *d["map_rules"]]:
        for key in ("id", "map"):
            if x.get(key) == "st":
                x[key] = "stab_classical"
    out, skipped = L.inventory(domain.build(d), d)
    st = {b.key: b.statement for b in out}
    assert st["st_nonzero"].endswith(") ≠ 0")
    assert st["st_image_in"].startswith("∀ x : ")
    assert st["st_image_in"].endswith("x = (2 * n : ℤ) • y")
    (sk,) = [s for s in skipped if s.item == "st_landweber"]
    assert sk.category == "expression"


@pytest.mark.parametrize(
    ("prop", "source", "target", "bad"),
    [
        ("surjective", "Z", "Z/24", False),
        ("surjective", "Z", "Z/2 + Z/2", True),
        ("surjective", "Z/2", "Z/4", True),
        ("surjective", "Z/2", "Z", True),
        ("split_surjective", "Z/4 + Z/2", "Z/4", False),
        ("injective", "Z/2", "Z/2 + Z/2", False),
        ("injective", "Z", "Z/24", True),
        # a finite group goes into the torsion
        ("injective", "Z/2", "Z", True),
        ("injective", "Z/2", "Z + Z/12", False),
        ("injective", "Z/4", "Z/2 + Z/2", True),
    ],
)
def test_one_to_one_and_onto(
    prop: str,
    source: str,
    target: str,
    bad: bool,
    validate_codes: ValidateCodes,
) -> None:
    """A rule that says one-to-one or onto fails where the two groups have no such map."""
    d = minimal()
    d["map_rules"].append(map_rule(prop, "n == 2 and i == 6"))
    d["entries"].append(
        {
            **d["entries"][0],
            "id": "cl_pi6_s2",
            "atlas": "cl",
            "target": {"n": 2},
            "source": {"i": 6},
            "base": {"id": "integral"},
            "value": {
                "latex": source.replace("Z", "\\mathbb{Z}"),
                "plain": source,
            },
            "lean": {"status": "none"},
        }
    )
    stable_values(d, k4=target)
    assert ("E085" in validate_codes(d)) is bad


@pytest.mark.parametrize(
    ("where", "target", "bad"),
    [
        # pi_3(S^3) = Z
        ("n == 3 and i == 3", "Z_l", False),
        ("n == 3 and i == 3", "Z", True),
        ("n == 3 and i == 3", "0", True),
        # pi_5(S^4) = Z/2
        ("k == 1", "(Z/2)^_l", False),
        ("k == 1", "Z/2", True),
        ("k == 1", "Z_l", True),
    ],
)
def test_a_completion_holds_the_completed_value(
    where: str, target: str, bad: bool, validate_codes: ValidateCodes
) -> None:
    """W065 for a map rule `completion`: the target is the completion of the source, not the source itself."""
    d = minimal()
    cl = next(a for a in d["atlases"] if a["id"] == "cl")
    d["atlases"].append({**cl, "id": "et", "kind": "etale", "path": "et"})
    st = next(m for m in d["vocabularies"]["maps"] if m["id"] == "st")
    d["vocabularies"]["maps"].append(
        {**st, "id": "compl", "kind": "completion", "to": "et"}
    )
    d["map_rules"].append(map_rule("completion", where, map="compl"))
    cell = {"n": 3}, {"i": 3}
    if where == "k == 1":
        cell = {"n": 4}, {"i": 5}
    d["entries"].append(
        {
            **d["entries"][0],
            "id": "completed",
            "atlas": "et",
            "target": cell[0],
            "source": cell[1],
            "base": {"id": "integral"},
            "value": {
                "latex": target.replace("Z", "\\mathbb{Z}"),
                "plain": target,
            },
            "implications": [],
            "lean": {"status": "none"},
        }
    )
    assert validate_codes(d) == (["W065"] if bad else [])


@pytest.mark.parametrize("to_base", ["integral", "same"])
def test_an_isomorphism_compares_over_the_base_of_the_map(
    to_base: str, validate_codes: ValidateCodes
) -> None:
    d = minimal()
    st = next(m for m in d["vocabularies"]["maps"] if m["id"] == "st")
    st["to_base"] = to_base
    d["map_rules"] = [map_rule("iso", "k == 1")]
    stable_values(d, k1="Z/2")
    assert validate_codes(d) == []
    d["tables"][-1]["cells"][0]["value"] = {
        "latex": "\\mathbb{Z}/3",
        "plain": "Z/3",
    }
    assert validate_codes(d) == ["W065"]
