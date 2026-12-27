"""The Lean track as the site shows it (SPEC §5.5): statements, skips, placeholders, toolchain."""

from __future__ import annotations

import re
import shutil
from pathlib import Path

import pytest
from atlas import domain
from atlas import lean as L
from atlas import lean_report as R
from atlas import lean_terms as LT
from conftest import real_plain

ROOT = Path(__file__).resolve().parents[1]
PLAIN = real_plain()
DOM = domain.build(PLAIN)
CORE = R.notions_text(
    ROOT / "lean"
)  # Core.lean and the interface file of each atlas
PHS = R.core_placeholders(CORE)
REP = R.report(DOM, PLAIN, ROOT / "lean")
BY_KEY = {s["key"]: s for s in REP["statements"]}


def test_the_parser_sees_every_axiom_of_core() -> None:
    axioms = re.findall(
        r"^axiom ([\w']+(?:\.[\w']+)*)", CORE, re.M
    )  # a universe list .{u, v} is not part of the name
    assert [p.name for p in PHS] == axioms
    # digits kept (the audit's old pattern cut `C2Pi` to `C`)
    assert [
        p.name
        for p in R.core_placeholders(
            "/-! ## X -/\n\n/-- A doc. -/\naxiom C2Pi (n : ℕ) : Type\n"
        )
    ] == ["C2Pi"]
    # the unstable C₂ groups (Equivariant.lean) and the stable stems (EquivariantStable.lean) are
    # real definitions since 2026-12-10
    assert "C2Pi" not in axioms
    assert "C2StablePi" not in axioms
    assert all(p.doc and not p.doc.startswith("Placeholder") for p in PHS)
    # the last placeholder, `PiF0KQ`, is a real definition since 2026-12-16 (HermitianKSpectrum.lean)
    assert not PHS


# What `#print axioms` reported for these declarations (build/lean-audit.json, 2026-12-04; the
# classical stable ones since TauCeti, 2026-12-07), without the standard axioms and sorryAx.
@pytest.mark.parametrize(
    ("key", "axioms"),
    [
        (
            "a2_minus_0_line",
            # π_{1+b,b} has degree 1: a sheaf of groups, a real definition since 2026-12-10
            # (`UnstablePiGrp`, MotivicHomotopy.lean); the value is the sheaf on all morphisms, `KMWSm`, a
            # real definition since 2026-12-14 (SmKTheory.lean)
            "",
        ),
        (
            "abh_first_stem_s3",
            # `KMSm` is a real definition since 2026-12-14 (SmKTheory.lean), `GWSheaf` since 2026-12-15
            # (GrothendieckWittHigher.lean)
            "",
        ),
        # the sections of `KM` over the field are a real definition since 2026-12-11 (MilnorKM.lean)
        ("ormsby_padic_milnor_line", ""),
        ("motivic_stable_pi_1_0", ""),
        # π_{b,b} is a sheaf of sets, a real definition since 2026-12-11 (`UnstablePiSet`,
        # MotivicHomotopySet.lean)
        ("morel_vanishing", ""),
        ("gm_pi_0_0", ""),
        ("toda_stable_stems.k3", ""),
        ("toda_unstable_table.n3_i5", ""),
        ("freudenthal_iso", ""),
        ("fixed_points_negative", ""),
        # the stable realizations are real definitions since 2026-12-15 (StableRealization.lean,
        # StableC2Realization.lean)
        ("heller_ormsby_iso", ""),
        ("levine_betti_weight_zero", ""),
        # the unstable realizations are real definitions since 2026-12-15 (RealizationMaps.lean)
        ("afw_real_mw_line", ""),
        ("afh_hopf_quadrics_complex", ""),
    ],
)
def test_needs_matches_print_axioms(key: str, axioms: str) -> None:
    assert BY_KEY[key]["needs"] == sorted(axioms.split())


def test_needs_closes_over_signatures_and_instances() -> None:
    needs = R.Needs(PHS)
    # the sheaves themselves are real definitions (SmoothNisnevich.lean, 2026-12-10)
    assert needs("(KMWSm k 1).sections") == []
    assert needs("(GWSm k).sections") == []
    # over a base that is not a field a definition since 2026-12-15 (GrothendieckWittSheaf.lean)
    assert needs("(GWSmOverRing k).sections") == []
    # `KMW` on the flat morphisms is a real definition since 2026-12-11 (MilnorWittSheaf.lean)
    assert needs("(KMW k 1).sections") == []
    # the stable sheaf is a real definition too (MotivicStable.lean, 2026-12-10)
    assert needs("(StablePi k 1 0).sections") == []
    assert needs("Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2)") == []
    assert (
        needs("IsExtension (ℤ) X (ℤ)") == []
    )  # a definition, not AbSheaf.IsExtension


# the cells and entries that state only the order of a group (`bounds.order`, SPEC §2.3.2): open in Lean. A cell with a quotient
# beside the order has a statement and is not open
ORDER_CELLS = [
    (t["id"], c["value"]["bounds"])
    for t in PLAIN["tables"]
    for c in t["cells"]
    if "order" in (c["value"].get("bounds") or {})
] + [
    (e["id"], e["value"]["bounds"])
    for e in PLAIN["entries"]
    if "order" in ((e.get("value") or {}).get("bounds") or {})
]
ONLY_ORDER = [i for i, b in ORDER_CELLS if set(b) <= {"order", "note"}]
ORDERS = {s["key"] for s in REP["open"] if s["item"] in ONLY_ORDER}


def test_every_order_is_an_open_value() -> None:
    assert set(ONLY_ORDER) == {
        "baer_orders_narrowed_stems_36_50",
        "exact_orders_stems_34_50",
        "baer_orders_stems_33_50",
        "classical_stable_pi_95_two_primary_order",
        "classical_stable_pi_101_two_primary_order",
        "classical_stable_pi_105_two_primary_order",
    }
    assert len(ORDERS) == len(ONLY_ORDER)
    # no cell has a quotient beside the order since 2026-12-26; one that has is stated
    stated = {s["item"] for s in REP["statements"]}
    assert {i for i, _ in ORDER_CELLS} - set(ONLY_ORDER) <= stated


def test_report_counts_agree_with_the_generator() -> None:
    blocks, skipped = L.blocks(DOM, PLAIN)
    sm = REP["summary"]
    assert sm["statements"] == len(blocks) == len(REP["statements"])
    # an open value without a bound is counted as open, not as a missing statement (Konrad, 2026-12-18)
    assert sm["skipped"] == len(REP["skipped"])
    assert sm["open"] == len(REP["open"]) == 6 + len(ORDERS)
    assert sm["skipped"] + sm["open"] == len(skipped)
    assert {s["category"] for s in REP["open"]} == {"open"}
    assert "open" not in sm["skipped_by_category"]
    assert sm["with_placeholders"] + sm["mathlib_only"] == sm["statements"]
    assert sum(sm["by_atlas"].values()) == sum(sm["by_kind"].values())
    assert sum(sm["skipped_by_category"].values()) == sm["skipped"]
    assert set(REP["categories"]) == set(sm["skipped_by_category"])
    assert set(REP["categories"]) <= set(LT.SKIP_CATEGORIES)
    # the committed files are in sync (CI checks it), so every proof is read: `sorry`, or a proof. Which statements
    # have a proof is listed in lean/proved.txt, one key per line (tests/test_lean_bookkeeping.py compares the
    # list with the Lean files and with the audit); the sets of keys that stood here until 2026-12-18 made two
    # branches with a new proof each collide in this file
    edited = [s for s in REP["statements"] if s["proof"] == "edited"]
    assert sm["proof"] == {
        "sorry": sm["statements"] - len(edited),
        "edited": len(edited),
    }
    assert sorted(s["key"] for s in edited) == R.read_proved(ROOT / "lean")
    assert len(BY_KEY) == sm["statements"], "two statements with one key"
    assert not REP["audited"]


def test_statements_name_their_item() -> None:
    kinds = {
        "entry": DOM.entries,
        "table": DOM.tables,
        "family": DOM.families,
        "rule": DOM.rules,
        "map_rule": DOM.map_rules,
    }
    for s in REP["statements"]:
        assert s["item"] in kinds[s["kind"]], s["key"]
        assert s["decl"].endswith("." + s["key"])
        assert s["head"].startswith(f"theorem {s['key']}")
        assert ("cell" in s) == (s["kind"] == "table")
        assert ("doc" in s) != (s["kind"] == "table")
    # the classical atlases are stated on mathlib's and TauCeti's definitions only, the
    # stabilization included (`stabClassical`, SPEC §5.1.1); maps into other atlases are not
    cl = [
        s
        for s in REP["statements"]
        if s["atlas"] in ("classical_unstable", "classical_stable")
        and (s["kind"] != "map_rule" or "stabClassical" in s["head"])
    ]
    assert cl and [s for s in cl if s["needs"]] == []
    assert any("stabClassical" in s["head"] for s in cl)


def test_skips_carry_a_category() -> None:
    sk = {s["key"]: s for s in REP["skipped"]}
    # the six open values without a statement: five items and one table cell (the two contraction families of π_1
    # have bounds, which the generator does not state for a sheaf of groups)
    assert {s["key"] for s in REP["open"]} - ORDERS == {
        "abh_s3_first_stem_desuspends",
        "pi1_s1_gm_contractions_open",
        "pi1_s1_gm_odd_contractions",
        "pi1_s1_gm_open",
        "spec_z_pi_3_2_of_s_3_2",
        "yang_2026_so_28_n11.n11_i28",
    }
    assert "pi1_s1_gm_open" not in sk
    # an open value with a bound has a statement to get: its bound. One bound is not a term the generator reads
    # (Z/2^{ν_2(q^{m+1}-1)}, q the order of the residue field of a p-adic field), and one value is an extension of a
    # known sheaf by an unknown one (?.A.B, Asok–Bachmann–Hopkins 7.2.2 in characteristic 0, 2026-12-21)
    assert sk["ormsby_padic_hz_quotient"]["category"] == "bound"
    assert sorted(
        s["key"] for s in REP["skipped"] if s["category"] == "bound"
    ) == [
        "abh_s2_first_stem_char0",
        "ormsby_padic_hz_quotient",
    ]
    # a map rule after 2-completion is localized (SPEC §13.19); one after (2, η)-completion is
    # still a qualifier in words
    assert sk["dugger_isaksen_iso"]["category"] == "localized"
    assert sk["dugger_isaksen_iso"]["kind"] == "map_rule"
    assert sk["bgi_iso"]["category"] == "qualifier"
    assert sk["rso_second_stem_kernel"]["category"] == "symbol"  # Hmot
    assert sk["rondigs_char2_first_stem"]["category"] == "symbol"  # KQ: 2
    # a bound that names no number is stated when it is uniform in the base (2026-12-18)
    assert "aery_uniform_torsion_bound" not in sk
    # cd k ≤ 2 is rendered since 2026-12-18 (`IsLowDimensional`): no requirement is without a rendering
    assert "oo_low_dim_first_stem_vanishing" not in sk
    assert not any(s["category"] == "requirement" for s in REP["skipped"])
    # F^A1(1) is stated since 2026-12-18: there is a free strongly 𝔸¹-invariant sheaf of groups on 𝔾ₘ (`FA1Gm`)
    assert "pi_1_0_of_s_2_1" not in sk
    # every base of the data has a ring in the placeholders, Spec ℤ and ℤ_(p) included
    assert not any(s["category"] == "base" for s in REP["skipped"])
    keys = {s["key"] for s in REP["statements"]}
    assert {"spec_z_pi_2_2_of_s_3_2", "motivic_stable_pi_0_0_spec_z_p"} <= keys
    # adams_m is rendered (`adamsM`, Core.lean): no classical item is left without a statement
    assert "adams_image_of_j_summand" in keys
    assert not [
        s
        for s in REP["skipped"]
        if s["atlas"] in ("classical_stable", "classical_unstable")
    ]
    # localized classical values, bounds, exponent and direct sum rules are stated (2026-12-07)
    assert {
        "classical_stable_pi_30_two_primary",
        "imw_s2_s3_contains_z15",
        "selick_odd_exponent_s3",
        "hopf_splitting_s4_s8",
        "classical_stable_pi_125_nonzero",  # `nonzero` as `Nontrivial G`
        # localized C₂ groups, 𝐤𝐪, π^s[1/2], π^s[1/p] and bounds of sheaves (2026-12-17)
        "segal_rational_c2_finite",
        "rso_first_stem_kq",
        "bh_eta_periodic_over_r_4n_minus_1",
        "zargar_weight_zero_away_from_p",
        "afw_nu_kernel",
        "rondigs_z_p_first_stem",
    } <= keys


def test_placeholders_are_ranked_with_their_items() -> None:
    rows = REP["placeholders"]
    assert [r["statements"] for r in rows] == sorted(
        (r["statements"] for r in rows), reverse=True
    )
    by = {r["name"]: r for r in rows}
    # StableStem is a real definition since 2026-12-07 (TauCeti), no placeholder
    assert "StableStem" not in by
    # so are the homotopy groups of the completed spheres (BousfieldKan.lean, 2026-12-15): both
    # statements that use them need no placeholder
    assert not {"EtalePi", "EtalePi.group"} & set(by)
    for key in ("bousfield_kan_completion", "etale_s1_aspherical"):
        assert not BY_KEY[key]["needs"]
    # and the homotopy sheaves of the η-periodic sphere (EtaMotivic.lean, 2026-12-15)
    assert "EtaPeriodicPi" not in by
    # the abelian Nisnevich sheaves on smooth schemes and their operations are real definitions
    # (SmoothNisnevich.lean, 2026-12-10)
    assert not {
        "AbSheaf",
        "AbSheaf.Iso",
        "AbSheaf.sections",
        "AbSheaf.sectionsGroup",
        "AbSheaf.sum",
        "AbSheaf.modN",
        "AbSheaf.const",
        "AbSheaf.IsExtension",
        "ZSheaf",
        "ZeroSheaf",
        "GmSheaf",
    } & set(by)
    # the motivic spaces and spheres are real definitions (MotivicSpace.lean, 2026-12-10)
    assert not {"MotSpace", "MotSphere"} & set(by)
    # none is left since 2026-12-16 (`PiF0KQ`, HermitianKSpectrum.lean)
    assert not rows
    assert all(not s["needs"] for s in REP["statements"])
    assert REP["summary"]["with_placeholders"] == 0
    # the C₂ stable stems are a real definition (EquivariantStable.lean): their tables and rules need
    # no placeholder
    assert "C2StablePi" not in by
    c2s = [s for s in REP["statements"] if "/C2Stable/" in s["file"]]
    assert len(c2s) >= 177 and all(not s["needs"] for s in c2s)
    # so is its fixed-point map (EquivariantFixedPoints.lean): its map rules need no placeholder
    maps = {
        s["key"]: s["needs"]
        for s in REP["statements"]
        if s.get("atlas") == "c2_stable" and "/C2Stable/" not in s["file"]
    }
    assert maps == {
        "fixed_points_negative": [],
        "fixed_points_split": [],
        "fixed_points_onto_2w": [],
        "fixed_points_split_2w": [],
    }
    # the unstable C₂ groups (Equivariant.lean) and the stabilization `c2Stab`
    # (EquivariantStable.lean) are real definitions: no unstable C₂ statement needs a placeholder,
    # and `AtlasFun` is gone (2026-12-10)
    assert "C2Pi" not in by
    assert "AtlasFun" not in by
    c2 = [s for s in REP["statements"] if s.get("atlas") == "c2_unstable"]
    assert c2 and all(not s["needs"] for s in c2)


def test_toolchain_is_read_from_the_pins() -> None:
    tc = REP["toolchain"]
    lakefile = (ROOT / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    # TauCeti is pinned to a nightly tag; mathlib comes through its manifest (SPEC §5.4)
    assert f'rev = "{tc["tauceti"]}"' in lakefile
    assert re.fullmatch(r"main-\d{4}-\d{2}-\d{2}", tc["tauceti"])
    assert "mathlib" not in re.findall(r'^name = "(\w+)"', lakefile, re.M)
    assert tc["lean_toolchain"].endswith(tc["lean"])
    assert re.fullmatch(r"[0-9a-f]{40}", tc["mathlib_commit"])
    assert re.fullmatch(r"[0-9a-f]{40}", tc["tauceti_commit"])


def test_audit_and_edited_proofs(tmp_path: Path) -> None:
    shutil.copytree(
        ROOT / "lean",
        tmp_path / "lean",
        ignore=shutil.ignore_patterns(".lake", "AtlasAudit.lean"),
    )
    f = tmp_path / "lean" / "AtlasOfSpheres" / "ClassicalStable" / "Tables.lean"
    text = f.read_text(encoding="utf-8")
    block = re.search(
        r"-- ATLAS-PROOF \(human-owned below this line\)\n  sorry\n-- ATLAS-STUB-END: toda_stable_stems\.k9\n",
        text,
    )
    assert block
    f.write_text(
        text.replace(
            block.group(0), block.group(0).replace("  sorry", "  exact foo")
        ),
        encoding="utf-8",
    )
    audit = {"entries": {"toda_stable_stems.k7": {"classification": "sorry"}}}
    rep = R.report(DOM, PLAIN, tmp_path / "lean", audit)
    by = {s["key"]: s for s in rep["statements"]}
    assert by["toda_stable_stems.k9"]["proof"] == "edited"
    assert by["toda_stable_stems.k9"]["proof_text"] == "  exact foo"
    assert "proof_text" not in by["toda_stable_stems.k7"]
    assert by["toda_stable_stems.k7"]["audit"] == "sorry"
    assert by["toda_stable_stems.k8"]["audit"] is None
    assert rep["audited"] and rep["summary"]["audit"] == {"sorry": 1}
    (tmp_path / "lean" / "AtlasOfSpheres" / "Maps.lean").unlink()
    rep = R.report(DOM, PLAIN, tmp_path / "lean")
    assert {
        s["proof"] for s in rep["statements"] if s["kind"] == "map_rule"
    } == {"missing"}


def test_adapter_declarations_and_what_each_statement_uses() -> None:
    """TauCeti.lean is cut into its named declarations; a statement lists those its text and its
    proof mention, closed under their code (Konrad, 2026-12-07: the page should show what a proof
    rests on, not `by …`)."""
    decls = R.adapter_decls(
        (ROOT / "lean" / R.ADAPTERS[0]).read_text(encoding="utf-8")
    )
    assert {
        "Sphere",
        "Sphere.pt",
        "SpherePi",
        "StableStem",
        "spherePi_one_one",
    } <= set(decls)
    assert decls["Sphere"]["kind"] == "abbrev"
    assert decls["spherePi_one_one"]["text"].startswith("/-- `π₁(S¹) ≅ ℤ`")
    assert (
        "Circle.fundamentalGroupMulEquiv" in decls["spherePi_one_one"]["code"]
    )
    # sections, `variable` and `end` lines are not part of a declaration
    assert all(
        not re.search(r"^(section|end|variable)\b", d["text"], re.M)
        for d in decls.values()
    )
    uses = R.Uses(decls)
    assert uses(
        "theorem x :\n    Nonempty (Additive (SpherePi 1 1) ≃+ ℤ) := by\n  exact spherePi_one_one"
    ) == [
        "Sphere",
        "Sphere.pt",
        "SpherePi",
        "spherePi_one_one",
    ]
    assert uses("MotSphere k 2 1") == []
    rep = R.report(DOM, PLAIN, ROOT / "lean")
    by = {s["key"]: s for s in rep["statements"]}
    s = by["toda_unstable_table.n1_i1"]
    assert (
        s["proof"] == "edited"
        and s["proof_text"].strip() == "exact spherePi_one_one"
    )
    assert "spherePi_one_one" in s["uses"]
    assert set(rep["adapter"]["decls"]) == {
        n for st in rep["statements"] for n in st["uses"]
    }


def test_every_name_of_the_theta6_statement_has_its_definition() -> None:
    """The Adams filtration is defined in a file of its own: the statement links it, with what it is defined
    through, and each name knows its file."""
    by = {s["key"]: s for s in REP["statements"]}
    uses = by["classical_stable_pi_126_theta6"]["uses"]
    new = [
        "IsZeroOnHomology",
        "PiAdamsFiltrationAtLeast",
        "StableStem.AdamsFiltrationAtLeast",
    ]
    assert "StableStem" in uses and uses[-3:] == new
    decls = REP["adapter"]["decls"]
    assert REP["adapter"]["files"] == [f"lean/{f}" for f in R.ADAPTERS]
    assert {decls[n]["file"] for n in new} == {f"lean/{R.ADAPTERS[1]}"}
    assert decls["StableStem"]["file"] == f"lean/{R.ADAPTERS[0]}"


def test_companions_name_atlas_items_and_are_audited(tmp_path: Path) -> None:
    """Companions.lean (SPEC §5.6): each theorem with a `Companion of:` line backs the items it names;
    the line is cut from the text the page shows; helper definitions come along; an unknown id is
    listed, not linked, and the real data has none."""
    comps = {c["name"]: c for c in REP["companions"]}
    assert {"witt_real", "witt_complex", "gw_real", "milnorK_finite"} <= set(
        comps
    )
    gw = comps["gw_real"]
    assert gw["items"] == ["motivic_stable_pi_0_0_r", "morel_stable_zero_line"]
    assert gw["decl"] == "AtlasOfSpheres.Companions.gw_real"
    assert "Companion of" not in gw["text"] and gw["text"].startswith(
        "/-- *GW(ℝ)"
    )
    assert re.search(r"\(Sylvester\).*-/\ntheorem gw_real", gw["text"], re.S)
    assert [u["name"] for u in gw["uses"]] == ["gwNegOne", "gwRealOfInt"]
    # helpers are not companions; every named item has a statement or a skip reason
    assert "gwRealOfInt" not in comps
    known = {s["item"] for s in REP["statements"]} | {
        s["item"] for s in REP["skipped"]
    }
    assert all(i in known for c in comps.values() for i in c["items"])
    assert all(c["unknown"] == [] for c in comps.values())
    assert gw["audit"] is None
    rep = R.report(
        DOM,
        PLAIN,
        ROOT / "lean",
        {
            "entries": {},
            "companions": {
                "gw_real": {"classification": "proved", "axioms": ["propext"]}
            },
        },
    )
    got = {c["name"]: c for c in rep["companions"]}["gw_real"]
    assert got["audit"] == "proved" and got["axioms"] == ["propext"]
    shutil.copytree(
        ROOT / "lean",
        tmp_path / "lean",
        ignore=shutil.ignore_patterns(".lake", "AtlasAudit.lean"),
    )
    f = tmp_path / "lean" / R.COMPANIONS
    f.write_text(
        f.read_text(encoding="utf-8").replace(
            "Companion of: `motivic_stable_pi_0_0_r`,",
            "Companion of: `no_such_item`,",
        ),
        encoding="utf-8",
    )
    got = {
        c["name"]: c
        for c in R.report(DOM, PLAIN, tmp_path / "lean")["companions"]
    }
    assert got["gw_real"]["unknown"] == ["no_such_item"]
    assert got["gw_real"]["items"] == ["morel_stable_zero_line"]
    f.unlink()
    assert R.report(DOM, PLAIN, tmp_path / "lean")["companions"] == []


def test_classical_statements_need_no_placeholder() -> None:
    """The classical atlases are stated on real definitions only (Konrad's first Lean goal,
    2026-12-07); a map rule into another atlas counts for that atlas, so the ℓ-completion
    rule is an étale statement."""
    classical = [
        s
        for s in REP["statements"]
        if s["atlas"] in ("classical_unstable", "classical_stable")
    ]
    assert classical and all(not s["needs"] for s in classical)
    assert BY_KEY["bousfield_kan_completion"]["atlas"] == "etale"
    assert BY_KEY["freudenthal_iso"]["atlas"] == "classical_unstable"


def test_the_site_audit_comes_from_proved_txt_with_or_without_the_lean_audit() -> (
    None
):
    """The marks "proved in Lean" (and the preview images drawn from them) once depended on whether the untracked
    build/lean-audit.json was there and fresh (2026-12-19). Now they come from lean/proved.txt; an audit is only
    compared with it, and a stale one is named, not used."""
    import build_browser_data as B

    recorded = R.audit_from_proved(DOM, PLAIN, ROOT / "lean")
    proved = set(R.read_proved(ROOT / "lean"))
    entries = recorded["entries"]
    assert {
        k for k, v in entries.items() if v["classification"] == "proved"
    } == proved
    assert set(entries) == {s["key"] for s in REP["statements"]}
    assert all(
        v["classification"] == "proved" for v in recorded["companions"].values()
    )
    # the same audit with no Lean audit, with one that agrees, and with a stale one
    assert B.site_audit(PLAIN, ROOT / "lean", None) == recorded
    assert B.site_audit(PLAIN, ROOT / "lean", recorded) == recorded
    key = min(proved)
    stale = {
        "entries": {
            **entries,
            key: {**entries[key], "classification": "sorry"},
        },
        "companions": recorded["companions"],
    }
    assert B.site_audit(PLAIN, ROOT / "lean", stale) == recorded
    assert R.audit_disagreements(stale, recorded) == [
        f"{key}: audit 'sorry', lean/proved.txt 'proved'"
    ]
    # the report the pages are built from counts the proofs of proved.txt
    rep = R.report(DOM, PLAIN, ROOT / "lean", recorded)
    assert rep["audited"]
    assert rep["summary"]["audit"].get("proved", 0) == len(proved)
