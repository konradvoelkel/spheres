"""Localized values (SPEC §13.11): completed at a prime or with the characteristic inverted."""

from __future__ import annotations

from types import SimpleNamespace
from typing import Any

import pytest
from atlas import domain
from atlas import lean as L
from atlas import terms as T
from atlas.candidates import Candidate
from atlas.coefficients import loc_key, localize_nf
from atlas.model import Atlas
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
    # a classical value completed at 2 is a statement about G ⊗ ℤ_[2] (2026-12-07)
    blocks, _ = L.blocks(domain.build(d), d)
    assert any(
        b.key.startswith("tab.") and "ℤ_[2]" in b.statement for b in blocks
    )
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
    # π_5(S^5) has only its 2-completion in the tables; the suspension brings the whole group from
    # stem 0, and the completed value stays beside it (π_50(S^26), 2026-12-23)
    slot = table[tab2[1].pos]
    whole = slot["cands"][slot["pick"]["integral"]]
    assert (whole.origin, whole.localization) == ("transport", None)
    assert tab2[1].localization in [c.localization for c in slot["cands"]]


def test_a_part_of_a_group_does_not_hide_the_whole_group() -> None:
    from atlas.model import _gives_more

    def gv(localization: dict[str, Any] | None) -> dict[str, Any]:
        return {"cand": SimpleNamespace(localization=localization)}

    whole, at_2, rational = gv(None), gv(AT2), gv(RAT)
    assert _gives_more(whole, at_2) and _gives_more(whole, rational)
    assert _gives_more(at_2, rational) and _gives_more(at_2, None)
    assert not _gives_more(at_2, whole) and not _gives_more(whole, whole)
    assert not _gives_more(at_2, at_2) and not _gives_more(rational, at_2)


def test_lean_states_localized_classical_items() -> None:
    # SPEC §13.11: the cell tensored with ℤ_[p] (classical groups are finitely generated)
    d = with_localized_table()
    blocks, _ = L.blocks(domain.build(d), d)
    tab2 = [b for b in blocks if b.key.startswith("tab2.")]
    assert tab2
    assert all(
        "TensorProduct ℤ (Additive (SpherePi" in b.statement for b in tab2
    )
    assert all(b.statement.count("ℤ_[2]") >= 1 for b in tab2)
    assert all("completed at 2: the cell is `G ⊗ ℤ_[2]`" in b.doc for b in tab2)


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
    from atlas.candidates import ranked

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


# ---- the shared core: localize_nf (SPEC §13.11, §13.19, §13.20) ----------------------------

RAT = {"kind": "rationalization"}


def test_localize_nf() -> None:
    from atlas.coefficients import Char, localize_nf

    n = nf("Z + Z/24")
    assert localize_nf(n, None) == n  # integral to integral: unchanged
    assert localize_nf(n, AT2) == nf("Z_2 + Z/8")
    assert localize_nf(n, RAT) == nf("Q")
    inv = {"kind": "inversion", "at": "char"}
    assert localize_nf(n, inv) is None  # whose characteristic?
    assert localize_nf(n, inv, char=Char(exact=2)) == nf("Z + Z/3")
    assert localize_nf(nf("Z/8"), AT2, AT2) == nf("Z/8")  # already there
    assert localize_nf(nf("Z/8"), RAT, AT2) is None  # from another localization
    assert localize_nf(nf("Z/8"), None, AT2) is None  # never back to integral


# ---- rationalized values (SPEC §13.20) -----------------------------------------------------


def with_rational_table(plain: str) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    tb = dict(d["tables"][0])
    tb.update(
        id="rational",
        localization=RAT,
        cells=[
            {
                "target": {"n": 3},
                "source": {"i": 3},
                "value": {"latex": plain, "plain": plain},
            },
            {
                "target": {"n": 4},
                "source": {"i": 5},
                "value": {"latex": "0", "plain": "0"},
            },
        ],
    )
    d["tables"].append(tb)
    return d


def test_rational_values_agree_with_the_integral_ones(
    validate_codes: ValidateCodes,
) -> None:
    # π_3(S^3) = Z rationalizes to Q, π_5(S^4) = Z/2 to 0
    assert validate_codes(with_rational_table("Q")) == []
    assert "W068" in validate_codes(with_rational_table("Q + Q"))
    assert "W068" in validate_codes(with_rational_table("0"))


def test_rational_value_ranks_below_and_reaches_the_bundle() -> None:
    from build_browser_data import build

    d = with_rational_table("Q")
    A = Atlas(d)
    (q, _) = A.table_candidates(A.tables["rational"])
    assert q.localization == RAT
    table = A.resolve(A.candidates())
    slot = table[q.pos]
    assert slot["cands"][slot["pick"]["integral"]].origin_id == "tab"
    cl = next(a for a in build(d, None)["atlases"] if a["id"] == "cl")
    shown = [
        v
        for pg in cl["pages"]
        for cell in pg["cells"]
        if cell["source"] == {"i": 3} and cell["target"] == {"n": 3}
        for v in [cell["view"]["sections"]["integral"]]
    ]
    (main,) = shown
    (other,) = [o for o in main["others"] if o["plain"] == "Q"]
    assert other["fg"] == [1, []]
    blocks, _ = L.blocks(domain.build(d), d)
    assert any(
        b.key.startswith("rational.") and b.statement.endswith(") ℚ ≃+ ℚ)")
        for b in blocks
    )


# ---- map rules after localization (SPEC §13.19) --------------------------------------------


def completed_suspension(*cells: tuple[int, int, str]) -> dict[str, Any]:
    """The fixture's Freudenthal suspension, as an isomorphism after 2-completion, and cells of S^n."""
    d: dict[str, Any] = minimal()
    d["map_rules"][0]["localization"] = dict(AT2)
    for n, i, plain in cells:
        d["tables"][0]["cells"].append(
            {
                "target": {"n": n},
                "source": {"i": i},
                "value": {"latex": plain, "plain": plain},
            }
        )
    return d


def stable(A: Atlas, k: int) -> list[Candidate]:
    return [
        c for c in A.candidates() if c.atlas == "cls" and c.source == {"k": k}
    ]


def test_a_completed_isomorphism_carries_the_completed_value() -> None:
    A = Atlas(completed_suspension((5, 8, "Z/24"), (5, 7, "GW")))
    (c,) = stable(A, 3)
    assert (c.plain, c.origin, c.localization) == ("Z/8", "transport", AT2)
    assert c.origin_id == "freud"
    assert stable(A, 2) == []  # GW: opaque, nothing carried
    # never an integral value from a completed isomorphism
    assert all(c.localization for c in A.candidates() if c.origin_id == "freud")


def test_a_completed_isomorphism_compares_completed_values(
    validate_codes: ValidateCodes,
) -> None:
    d = completed_suspension((5, 8, "Z/24"))
    d["tables"].append(
        {
            **d["tables"][0],
            "id": "stable",
            "atlas": "cls",
            "cells": [
                {"source": {"k": 3}, "value": {"latex": "Z/8", "plain": "Z/8"}}
            ],
        }
    )
    assert validate_codes(d) == []  # Z/24 and Z/8 agree at 2
    d["tables"][-1]["cells"][0]["value"] = {"latex": "Z/4", "plain": "Z/4"}
    assert "W065" in validate_codes(d)
    d["map_rules"][0].pop(
        "localization"
    )  # integrally, Z/24 against Z/8 differs
    d["tables"][-1]["cells"][0]["value"] = {"latex": "Z/8", "plain": "Z/8"}
    assert "W065" in validate_codes(d)


def test_a_completed_map_rule_without_a_lean_map_has_no_statement() -> None:
    d = completed_suspension()
    blocks, skipped = L.blocks(domain.build(d), d)
    assert not any(b.key == "freud" for b in blocks)
    assert any(
        s.startswith("freud: the map st has no Lean definition")
        for s in skipped
    )


def test_a_completed_implication_is_shown_and_carries(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["entries"][0]["implications"][0]["localization"] = dict(AT2)
    assert validate_codes(d) == []
    d["entries"][0]["implications"][0]["qualifier"] = "after 2-completion"
    assert "E081" in validate_codes(d)  # said twice


def test_a_localized_isomorphism_rule_localizes_what_it_carries() -> None:
    """The latent bug of iso_candidates: a completed rule relabelled an integral value."""
    d = minimal()
    d["rules"].append(
        {
            **d["rules"][0],
            "id": "iso35",
            "atlas": "cl",
            "kind": "isomorphism",
            "where": "i == 3",
            "between": [{"n": 3}, {"n": 4}],
            "base": {"id": "integral"},
            "localization": dict(AT2),
        }
    )
    A = Atlas(d)
    (c,) = [x for x in A.candidates() if x.origin_id == "iso35"]
    assert (c.target, c.plain, c.localization) == ({"n": 4}, "Z_2", AT2)


# ---- fixed primes inverted (SPEC §13.41) -----------------------------------------------------

AWAY_FROM_6 = {"kind": "inversion", "at": [2, 3]}


@pytest.mark.parametrize(
    ("integral", "local"),
    [
        ("Z/720 + Z/6", "Z/5"),  # π₁₈(E₆)
        ("Z/1512", "Z/7"),  # π₂₀(E₆)
        ("Z + Z/2", "Z"),  # π₁₇(E₆): ℤ[1/6] is written Z
        ("Z/12", "0"),
    ],
)
def test_inversion_at_primes(integral: str, local: str) -> None:
    done = localize_nf(nf(integral), AWAY_FROM_6)
    assert done is not None
    assert T.compare(done, nf(local)) == "equal"


def test_inverted_primes_reads_only_increasing_primes() -> None:
    assert T.inverted_primes(AWAY_FROM_6) == (2, 3)
    assert T.inverted_primes({"kind": "inversion", "at": "char"}) is None
    assert T.inverted_primes({"kind": "inversion", "at": [3, 2]}) is None
    assert T.inverted_primes({"kind": "inversion", "at": [2, 4]}) is None
    assert (
        T.invert(nf("Z_2"), (2, 3)) is None
    )  # no p-adic summand in such a value
    assert loc_key(AWAY_FROM_6) == ("inversion", (2, 3), False)


def with_p_geq_5(plain: str, latex: str) -> dict[str, Any]:
    d = minimal()
    d["vocabularies"]["bases"].append(
        {
            "id": "p_geq_5",
            "label": "p ≥ 5",
            "symbol": "p",
            "properties": [],
            "localization": AWAY_FROM_6,
        }
    )
    d["atlases"][1]["bases"].append("p_geq_5")
    tb = dict(d["tables"][0])
    tb.update(
        id="away",
        base={"id": "p_geq_5"},
        cells=[
            {
                "target": {"n": 3},
                "source": {"i": 3},
                "value": {"latex": latex, "plain": plain},
            }
        ],
    )
    d["tables"].append(tb)
    return d


def test_p_geq_5_base(validate_codes: ValidateCodes) -> None:
    d = with_p_geq_5("Z", r"\mathbb{Z}")
    assert (
        validate_codes(d) == []
    )  # agrees with the integral Z of π₃(S³) (W049)
    A = Atlas(d)
    (c,) = A.table_candidates(A.tables["away"])
    assert c.localization == AWAY_FROM_6
    blocks, _ = L.blocks(domain.build(d), d)
    (b,) = [b for b in blocks if b.key.startswith("away.")]
    assert "TensorProduct ℤ" in b.statement
    assert "≃+ (Localization.Away (6 : ℤ))" in b.statement
    assert validate_codes(with_p_geq_5("0", "0")) == ["W049"]


def test_p_geq_5_lean_torsion() -> None:
    d = with_p_geq_5("Z/5", r"\mathbb{Z}/5")
    d["tables"][1]["cells"][0].update(target={"n": 4}, source={"i": 5})
    d["tables"][0]["cells"].pop()  # no integral Z/2 there to disagree with
    blocks, _ = L.blocks(domain.build(d), d)
    (b,) = [b for b in blocks if b.key.startswith("away.")]
    assert b.statement.endswith("(Localization.Away (6 : ℤ)) ≃+ ZMod 5)")


def test_a_second_set_of_inverted_primes_is_one_base_entry(
    validate_codes: ValidateCodes,
) -> None:
    """p_geq_11 (SPEC §13.41): a base with 2, 3, 5, 7 inverted needs no code of its own, in Lean either."""
    d = with_p_geq_5("Z/11", r"\mathbb{Z}/11")
    base = d["vocabularies"]["bases"][-1]
    base.update(
        id="p_geq_11", localization={"kind": "inversion", "at": [2, 3, 5, 7]}
    )
    d["atlases"][1]["bases"][-1] = "p_geq_11"
    d["tables"][1].update(base={"id": "p_geq_11"})
    d["tables"][1]["cells"][0].update(target={"n": 4}, source={"i": 5})
    d["tables"][0]["cells"].pop()
    assert validate_codes(d) == []
    blocks, _ = L.blocks(domain.build(d), d)
    (b,) = [b for b in blocks if b.key.startswith("away.")]
    assert b.statement.endswith("(Localization.Away (210 : ℤ)) ≃+ ZMod 11)")
    d["tables"][1]["cells"][0]["value"] = {
        "latex": r"\mathbb{Z}/35",
        "plain": "Z/35",
    }
    assert validate_codes(d) == ["E047"]
