"""The coefficients view (SPEC §13.15): structured values in the bundle, the characteristic of a
base, the inverted characteristic in W068, and the cases shared with web/assets/coef.js."""

from __future__ import annotations

import json
from typing import Any

import pytest
from atlas import terms as T
from atlas.coefficients import Char, characteristic, fg_form, invert_char
from atlas.model import Atlas
from conftest import ATLAS, ROOT, ValidateCodes, minimal

VOC = T.Vocabulary({})
FIXTURE = json.loads(
    (ROOT / "tests" / "fixtures" / "coefficients.json").read_text("utf-8")
)


def nf(text: str, voc: T.Vocabulary = VOC) -> T.NF:
    return T.normalize(T.parse(text, voc), voc)


@pytest.mark.parametrize("case", FIXTURE["cases"], ids=lambda c: json.dumps(c))
def test_shared_cases(case: dict[str, Any]) -> None:
    """The same answers as coef.js applyCoef + asFg (web/test/coef.test.mjs)."""
    r, t = case["fg"][0], tuple(case["fg"][1])
    n = T.NF(rank=r, torsion=t)
    got: T.NF | None
    if case["coef"] == "Q":
        got = T.rationalize(n)
        assert got is not None
        assert [got.qrank, [], []] == case["expect"]
        return
    if case["coef"] == "comp":
        got = T.localize(n, case["p"])
    elif case["char"] is None:
        got = None
    else:
        exact, at_least = case["char"]
        got = invert_char(n, Char(exact=exact, at_least=at_least))
    out = (
        None
        if got is None
        else [got.rank, sorted(got.torsion), list(got.padic)]
    )
    assert out == case["expect"]


def test_fg_form() -> None:
    assert fg_form(nf("Z/24 + Z")) == [1, [3, 8]]
    assert fg_form(nf("(Z/2)^2")) == [0, [2, 2]]
    assert fg_form(nf("0")) == [0, []]
    assert fg_form(nf("Z_2 + Z/8")) == [0, [8], [2]]
    assert fg_form(nf("?")) is None
    assert fg_form(nf("(Z/12)^_l")) is None  # ℓ-adic: not an integral group
    assert fg_form(nf("Z . Z/2")) is None  # an extension that need not split
    assert fg_form(nf("Q + Q")) == [2, []]  # a rationalized value (SPEC §13.20)
    assert fg_form(nf("Q + Z/2")) is None  # not a rationalized value (E037)
    voc = T.Vocabulary({"GW": T.make_symbol("GW", "GW", r"\GW")})
    assert fg_form(nf("GW + Z", voc)) is None


def test_characteristic() -> None:
    assert characteristic({"characteristic": 0}) == Char(exact=1)
    assert characteristic({"characteristic": 2}) == Char(exact=2)
    assert characteristic({"characteristic": {"at_least": 3}}) == Char(
        at_least=3
    )
    assert characteristic({}) is None
    assert characteristic({"characteristic": 4}) is None  # E034 reports it


def test_bases_of_the_atlas_fix_what_their_properties_say() -> None:
    from ruamel.yaml import YAML

    d = YAML(typ="safe").load(ATLAS.read_text("utf-8"))
    for b in d["vocabularies"]["bases"]:
        ch = characteristic(b)
        props = set(b["properties"])
        if "char_0" in props:
            assert ch == Char(exact=1), b["id"]
        if "char_2" in props:
            assert ch == Char(exact=2), b["id"]
        if "char_odd" in props:
            assert ch is not None and ch.at_least == 3, b["id"]
        if ch is None:
            assert not props & {"char_0", "char_2", "char_odd"}, b["id"]
    by = {b["id"]: characteristic(b) for b in d["vocabularies"]["bases"]}
    assert by["Spec_Z_p"] == Char(at_least=7)  # p > 5
    assert by["perfect_field"] is None and by["Spec_Z"] is None


def test_characteristic_neither_zero_nor_prime(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["vocabularies"]["bases"][1]["characteristic"] = 0
    assert validate_codes(d) == []
    d["vocabularies"]["bases"][1]["characteristic"] = 4
    assert validate_codes(d) == ["E034"]


# ---- W068 for a value with the characteristic inverted --------------------------------------


def with_inverted_entry(
    integral: str, inverted: str, char: Any
) -> dict[str, Any]:
    """An integral table cell and a [1/char] table cell on the same motivic cell over C."""
    d: dict[str, Any] = minimal()
    d["vocabularies"]["bases"][1]["characteristic"] = char
    tb = {
        **d["tables"][0],
        "atlas": "mot",
        "base": {"id": "C"},
        "cells": [
            {
                "target": {"p": 3, "q": 2},
                "source": {"a": 4, "b": 2},
                "value": {"latex": integral, "plain": integral},
            }
        ],
    }
    inv = {
        **tb,
        "id": "tab_inv",
        "localization": {"kind": "inversion", "at": "char"},
        "cells": [
            {**tb["cells"][0], "value": {"latex": inverted, "plain": inverted}}
        ],
    }
    d["tables"] = [d["tables"][0], {**tb, "id": "tab_int"}, inv]
    return d


@pytest.mark.parametrize(
    ("integral", "inverted", "char", "codes"),
    [
        ("Z/24", "Z/24", 0, []),  # characteristic 0: nothing inverted
        ("Z/24", "Z/8", 0, ["W068"]),
        ("Z/24", "Z/3", 2, []),  # the 2-part goes
        ("Z/24", "Z/24", 2, ["W068"]),
        ("Z/8", "Z/4", {"at_least": 3}, ["W068"]),  # an odd p keeps the 2-part
        (
            "Z/24",
            "Z/8",
            {"at_least": 3},
            [],
        ),  # depends on whether p = 3: not compared
    ],
)
def test_w068_with_the_characteristic_inverted(
    integral: str,
    inverted: str,
    char: Any,
    codes: list[str],
    validate_codes: ValidateCodes,
) -> None:
    assert (
        validate_codes(with_inverted_entry(integral, inverted, char)) == codes
    )


def test_no_characteristic_no_comparison(validate_codes: ValidateCodes) -> None:
    d = with_inverted_entry("Z/24", "Z/8", 0)
    del d["vocabularies"]["bases"][1]["characteristic"]
    assert validate_codes(d) == []


# ---- the bundle ----------------------------------------------------------------------------


def test_bundle_ships_the_structured_form_and_resolves_cell_symbols() -> None:
    from build_browser_data import build

    d = minimal()
    d["vocabularies"]["symbols"] = [
        {
            "id": "pi_s",
            "plain": "pi^s_#0",
            "latex": r"\pi^s_{#0}",
            "role": "cell",
            "cell": {"atlas": "cls", "source": {"k": "#0"}},
            "description": "stable stem",
        }
    ]
    d["tables"].append(
        {
            **d["tables"][0],
            "id": "stems",
            "atlas": "cls",
            "cells": [
                {
                    "source": {"k": 3},
                    "value": {"latex": "Z/24", "plain": "Z/24"},
                }
            ],
        }
    )
    d["tables"][0]["cells"].append(
        {
            "target": {"n": 5},
            "source": {"i": 6},
            "value": {"latex": "Z/2 + pi^s_3", "plain": "Z/2 + pi^s_3"},
        }
    )
    A = Atlas(d)
    assert A.symbols["pi_s"]
    bundle = build(d, None)
    cl = next(a for a in bundle["atlases"] if a["id"] == "cl")
    cells = {
        (c["target"]["n"], c["source"]["i"]): c["view"]["sections"].get(
            "integral"
        )
        for pg in cl["pages"]
        for c in pg["cells"]
    }
    assert cells[(3, 3)]["fg"] == [1, []]  # Z
    assert cells[(5, 6)]["fg"] == [0, [2, 3, 8]]  # Z/2 + π^s_3 = Z/2 + Z/24
    mot = next(a for a in bundle["atlases"] if a["id"] == "mot")
    gw = next(
        c["view"]["sections"]["perfect_field"]
        for pg in mot["pages"]
        for c in pg["cells"]
        if c["target"] == {"p": 3, "q": 2} and c["source"] == {"a": 3, "b": 2}
    )
    assert "fg" not in gw  # GW(k): nothing to compute from
