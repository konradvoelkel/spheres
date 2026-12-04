"""Localized values (SPEC §13.11): completed at a prime or with the characteristic inverted."""

from __future__ import annotations

from typing import Any

import pytest
from atlas import domain
from atlas import lean as L
from atlas import terms as T
from atlas.model import Atlas, Candidate
from conftest import ValidateCodes, minimal

VOC = T.Vocabulary({})
AT2 = {"kind": "completion", "at": 2}


def nf(text: str) -> T.NF:
    return T.normalize(T.parse(text, VOC), VOC)


# ---- terms ---------------------------------------------------------------------------------


def test_padic_atom() -> None:
    assert T.parse("Z_2", VOC) == T.PAdic(2)
    assert T.parse("Z_l", VOC) == T.Compl(T.Int())  # the étale ℓ is untouched
    assert T.parse("Z/2", VOC) == T.Quot(T.Int(), 2)
    assert T.parse("Z_3 + Z/9", VOC) == T.Sum((T.PAdic(3), T.Quot(T.Int(), 9)))
    assert T.render_plain(T.PAdic(2), VOC) == "Z_2"
    assert T.render_latex(T.PAdic(2), VOC) == r"\mathbb{Z}_{2}"
    with pytest.raises(T.TermError):
        T.parse("Z_4", VOC)


def test_padic_normal_form() -> None:
    assert nf("Z_2 + Z/8") == T.NF(torsion=(8,), padic=(2,))
    assert not nf("Z_2").zero
    assert nf("Z_2/12") == T.NF(torsion=(4,))  # Z_2 ⊗ Z/12 = Z/4
    assert T.compare(nf("Z_2"), nf("Z")) == "different"


@pytest.mark.parametrize(
    ("integral", "local", "how"),
    [
        ("Z/24", "Z/8", "equal"),  # π^s_3 and its 2-part
        ("Z/24", "Z/4", "different"),
        ("Z/3", "0", "equal"),  # odd torsion vanishes
        ("Z + Z/2", "Z_2 + Z/2", "equal"),
        ("Z", "Z/2", "different"),
    ],
)
def test_completion_at_2(integral: str, local: str, how: str) -> None:
    done = T.localize(nf(integral), 2)
    assert done is not None
    assert T.compare(done, nf(local)) == how


def test_localize_leaves_opaque_parts_undecided() -> None:
    voc = T.Vocabulary({"GW": T.make_symbol("GW", "GW", r"\GW")})
    assert T.localize(T.normalize(T.parse("GW", voc), voc), 2) is None


# ---- resolver ------------------------------------------------------------------------------


def cand(origin: str, plain: str, loc: dict[str, Any] | None) -> Candidate:
    return Candidate(
        atlas="cls",
        target={},
        source={"k": 3},
        level="sections",
        origin=origin,
        origin_id=f"{origin}-{plain}",
        via=None,
        status="proved",
        verification="citation_checked",
        latex=plain,
        plain=plain,
        zero=plain == "0",
        sheaf=None,
        n=None,
        group_kind="abelian",
        bases=["integral"],
        specificity={"integral": 0},
        localization=loc,
    )


def test_integral_beats_localized_whatever_the_origin() -> None:
    local = cand("entry", "Z/8", AT2)
    integral = cand("rule_vanishing", "0", None)  # the lowest-ranked origin
    for order in ([local, integral], [integral, local]):
        slot = next(iter(Atlas.resolve(list(order)).values()))
        assert slot["cands"][slot["pick"]["integral"]] is integral


def test_localized_value_shown_where_nothing_integral() -> None:
    local = cand("entry", "Z/8", AT2)
    slot = next(iter(Atlas.resolve([local]).values()))
    assert slot["cands"][slot["pick"]["integral"]] is local


# ---- validator, candidates, Lean, bundle ---------------------------------------------------


def with_localized_table(plain: str = "Z/2") -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    tb = dict(d["tables"][0])
    tb.update(
        {
            "id": "tab2",
            "localization": {**AT2, "note": "the $H$-nilpotent completion"},
            "cells": [
                {
                    "target": {"n": 4},
                    "source": {"i": 5},
                    "value": {"latex": plain, "plain": plain},
                },
                {
                    "target": {"n": 5},
                    "source": {"i": 5},
                    "value": {"latex": r"\mathbb{Z}_{2}", "plain": "Z_2"},
                },
            ],
        }
    )
    d["tables"].append(tb)
    return d


def test_agreeing_localized_table_is_clean(
    validate_codes: ValidateCodes,
) -> None:
    assert validate_codes(with_localized_table()) == []


def test_localized_base(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["vocabularies"]["bases"].append(
        {
            "id": "two_primary",
            "label": "2-primary",
            "symbol": "2",
            "properties": ["two_primary"],
            "localization": AT2,
        }
    )
    d["atlases"][1]["bases"].append("two_primary")
    d["tables"][0]["base"] = {"id": "two_primary"}
    assert validate_codes(d) == []
    A = Atlas(d)
    assert all(
        c.localization == AT2 for c in A.table_candidates(A.tables["tab"])
    )
    _, skipped = L.blocks(domain.build(d), d)
    assert any(s.startswith("tab: localized") for s in skipped)
    d["tables"][0]["localization"] = AT2  # on the item as well: said twice
    assert "E034" in validate_codes(d)


def test_candidates_and_pick() -> None:
    d = with_localized_table()
    A = Atlas(d)
    tab2 = A.table_candidates(A.tables["tab2"])
    assert tab2[0].to_json()["localization"]["at"] == 2
    table = A.resolve(A.candidates())
    slot = table[tab2[0].pos]
    assert slot["cands"][slot["pick"]["integral"]].origin_id == "tab"
    slot = table[tab2[1].pos]
    assert (
        slot["cands"][slot["pick"]["integral"]].localization
        == tab2[1].localization
    )


def test_lean_skips_localized_items() -> None:
    d = with_localized_table()
    blocks, skipped = L.blocks(domain.build(d), d)
    assert not any("tab2" in b.key for b in blocks)
    assert any(
        s.startswith("tab2: localized (completed at 2)") for s in skipped
    )


def test_bundle_carries_the_localization() -> None:
    from build_browser_data import build

    bundle = build(with_localized_table(), None)
    cl = next(a for a in bundle["atlases"] if a["id"] == "cl")
    locs = [
        c.get("localization")
        for pg in cl["pages"]
        for cell in pg["cells"]
        for c in cell["cands"]
    ]
    assert {
        "kind": "completion",
        "at": 2,
        "note": "the $H$-nilpotent completion",
    } in locs
    assert None in locs


# ---- families against localized values (E062, W063, W068) ----------------------------------

AT5 = {"kind": "completion", "at": 5}


def stable_family_and_table(
    fam_plain: str,
    tab_plain: str,
    fam_loc: dict[str, Any] | None = None,
    tab_loc: dict[str, Any] | None = None,
    status: str = "open_unknown",
) -> dict[str, Any]:
    """A family on the classical stable atlas at k = 3 and a table cell there."""
    d: dict[str, Any] = minimal()
    fam: dict[str, Any] = {
        "id": "fam",
        "atlas": "cls",
        "title": "a family",
        "params": ["m"],
        "where": "m == 3",
        "source": {"k": "m"},
        "base": {"id": "integral"},
        "level": "sections",
        "group_kind": "abelian",
        "status": status,
        "value": {"latex": fam_plain, "plain": fam_plain},
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 1"}],
        "verification": dict(d["tables"][0]["verification"]),
        "added": "2026-12-04",
    }
    if fam_plain == "?":
        fam["value"]["bounds"] = {"contains": [r"\mathbb{Z}/2"]}
    if fam_loc:
        fam["localization"] = fam_loc
    tb = {
        **d["tables"][0],
        "id": "tab5",
        "atlas": "cls",
        "cells": [
            {
                "source": {"k": 3},
                "value": {"latex": tab_plain, "plain": tab_plain},
            }
        ],
    }
    if tab_loc:
        tb["localization"] = tab_loc
    d["families"].append(fam)
    d["tables"].append(tb)
    return d


@pytest.mark.parametrize(
    ("fam", "tab", "fam_loc", "tab_loc", "status", "codes"),
    [
        # A-31: an open integral family ('?', nonzero) against a 5-primary 0 is no contradiction
        ("?", "0", None, AT5, "open_unknown", []),
        # the same 0 without the localization is one
        ("?", "0", None, None, "open_unknown", ["E062"]),
        # an integral value is completed at 5 before it is compared
        ("Z/2", "0", None, AT5, "proved", []),
        ("Z/10", "Z/5", None, AT5, "proved", []),
        ("Z/5", "0", None, AT5, "proved", ["W068"]),
        # the family localized, the table integral
        ("0", "Z/2", AT5, None, "proved", []),
        ("Z/5", "Z/10", AT5, None, "proved", []),
        ("0", "Z/5", AT5, None, "proved", ["W068"]),
        # completed at different primes: nothing to say
        ("0", "Z/5", {"kind": "completion", "at": 2}, AT5, "proved", []),
    ],
)
def test_family_against_a_localized_value(
    fam: str,
    tab: str,
    fam_loc: dict[str, Any] | None,
    tab_loc: dict[str, Any] | None,
    status: str,
    codes: list[str],
    validate_codes: ValidateCodes,
) -> None:
    d = stable_family_and_table(fam, tab, fam_loc, tab_loc, status)
    assert validate_codes(d) == codes


# ---- both values in a cell (Konrad 2026-12-04: "Can we not have both?") ---------------------


def test_ranked_puts_the_pick_first_and_keeps_every_value() -> None:
    from atlas.model import ranked

    local = cand("entry", "Z/8", AT2)
    integral = cand("transport", "pi^s_3 . ?", None)
    slot = next(iter(Atlas.resolve([local, integral]).values()))
    order = ranked(slot["cands"], "integral")
    assert order[0] == slot["pick"]["integral"]
    assert (
        slot["cands"][order[0]] is integral
    )  # integral first, whatever its origin
    assert sorted(order) == [0, 1]  # the localized value is kept, second


def test_bundle_keeps_the_localized_value_beside_the_integral_one() -> None:
    from build_browser_data import build

    bundle = build(with_localized_table(), None)
    cl = next(a for a in bundle["atlases"] if a["id"] == "cl")
    cells = {
        (c["target"]["n"], c["source"]["i"]): c
        for pg in cl["pages"]
        for c in pg["cells"]
    }
    cell = cells[(4, 5)]
    v = cell["view"]["sections"]["integral"]
    assert cell["cands"][v["c"]]["origin_id"] == "tab"
    others = v["others"]
    assert [cell["cands"][o["c"]]["origin_id"] for o in others] == ["tab2"]
    assert cell["cands"][others[0]["c"]]["localization"]["at"] == 2
    assert others[0]["plain"] == "Z/2"
    # a cell with one value has no `others`
    assert "others" not in cells[(3, 3)]["view"]["sections"]["integral"]
