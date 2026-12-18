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


def test_report_counts_agree_with_the_generator() -> None:
    blocks, skipped = L.blocks(DOM, PLAIN)
    sm = REP["summary"]
    assert sm["statements"] == len(blocks) == len(REP["statements"])
    # an open value without a bound is counted as open, not as a missing statement (Konrad, 2026-12-18)
    assert sm["skipped"] == len(REP["skipped"])
    assert sm["open"] == len(REP["open"]) == 5
    assert sm["skipped"] + sm["open"] == len(skipped)
    assert {s["category"] for s in REP["open"]} == {"open"}
    assert "open" not in sm["skipped_by_category"]
    assert sm["with_placeholders"] + sm["mathlib_only"] == sm["statements"]
    assert sum(sm["by_atlas"].values()) == sum(sm["by_kind"].values())
    assert sum(sm["skipped_by_category"].values()) == sm["skipped"]
    assert set(REP["categories"]) == set(sm["skipped_by_category"])
    assert set(REP["categories"]) <= set(LT.SKIP_CATEGORIES)
    # the committed files are in sync (CI checks it), so every proof is read: `sorry`, except
    # the classical statements TauCeti proves (2026-12-07), the first C_2 proofs (2026-12-16,
    # lean/AtlasOfSpheres/Theory/Equivariant/EquivariantRange.lean, and E4a, EquivariantTrivialTarget.lean, 2026-12-17), what Freudenthal's theorem gives (2026-12-17,
    # lean/AtlasOfSpheres/Theory/Classical/Freudenthal.lean) and the homotopy sheaves of G_m (2026-12-17,
    # lean/AtlasOfSpheres/Theory/Motivic/MotivicGmValues.lean); the audit checks them
    edited = [s for s in REP["statements"] if s["proof"] == "edited"]
    assert sm["proof"] == {
        "sorry": sm["statements"] - len(edited),
        "edited": len(edited),
    }
    c2 = {
        "c2_fixed_points_below_underlying",
        "c2_fixed_points_trivial_source",
        "c2_fixed_points_underlying_edge",
        "c2_equivariant_degree",
        "c2_freudenthal_edge",
        "c2_freudenthal_iso",
        "c2_sign_suspended_self_maps",
        "c2_stable_negative_vanishing",
        "c2_trivial_target_sign_row",
        "c2_trivial_target_two_sign_row",
        "c2_unstable_sign_target_vanishing",
        "c2_unstable_vanishing",
        "fixed_points_negative",
        "heller_ormsby_rational_c2_zero",
    }
    # the cells of the stable C_2 tables in the stems -1 and -2 (2026-12-18): the fixed-point map is bijective there;
    # and three cells of the stem 0, from unstable values in the stable range and at its edge;
    # and the stems 0 and 1 in weight 3, from the maps out of S^{3 sigma} into a sphere with trivial action
    c2_negative = {
        "araki_iriye_low_stems.s0_w0",
        "araki_iriye_low_stems.s0_w1",
        "araki_iriye_low_stems.s0_w2",
        "araki_iriye_low_stems.s0_w3",
        "araki_iriye_low_stems.s1_w3",
        "araki_iriye_low_stems.sm1_w0",
        "araki_iriye_low_stems.sm1_w1",
        "araki_iriye_low_stems.sm1_w2",
        "araki_iriye_low_stems.sm1_wm1",
        "araki_iriye_low_stems.sm1_wm2",
        "araki_iriye_low_stems.sm1_wm3",
        "araki_iriye_low_stems.sm1_wm4",
        "araki_iriye_low_stems.sm2_w0",
        "araki_iriye_low_stems.sm2_w1",
        "araki_iriye_low_stems.sm2_wm1",
        "araki_iriye_low_stems.sm2_wm2",
        "araki_iriye_low_stems.sm2_wm3",
        "araki_iriye_low_stems.sm2_wm4",
        "araki_iriye_low_stems.sm2_wm5",
        "araki_iriye_more_stems.sm1_wm5",
        "araki_iriye_more_stems.sm2_wm6",
        "araki_iriye_wide_stems.sm1_wm6",
        "araki_iriye_wide_stems.sm1_wm7",
        "araki_iriye_wide_stems.sm1_wm8",
        "araki_iriye_wide_stems.sm2_wm7",
        "araki_iriye_wide_stems.sm2_wm8",
        "araki_iriye_wide_stems.sm2_wm9",
    }
    assert c2_negative == {
        s["key"]
        for s in edited
        if s["atlas"] == "c2_stable" and s["kind"] == "table"
    }
    gm = {
        "gm_discrete_vanishing",
        "gm_higher_contractions",
        "gm_pi_0_0",
        "gm_pi_1_1",
    }
    assert {
        s["key"] for s in edited if not s["atlas"].startswith("classical_")
    } == c2 | c2_negative | gm
    freudenthal = {
        "freudenthal_edge",
        "freudenthal_even_sphere_2n_surjective",
        "freudenthal_iso",
        "serre_rational_stable_q",
        "toda_stable_stems.k0",
    }
    assert freudenthal <= {s["key"] for s in edited}
    # the splitting by the Hopf fibrations (2026-12-17, lean/AtlasOfSpheres/Theory/Classical/HopfSplitting.lean)
    hopf = {"hopf_edge_suspension_iso", "hopf_splitting_s4_s8"}
    assert hopf <= {s["key"] for s in edited}
    # the first stem (2026-12-17, lean/AtlasOfSpheres/Theory/Classical/FirstStem.lean)
    stem_one = {
        "serre_stem_1",
        "toda_unstable_table.n2_i4",
        "toda_unstable_table.n3_i4",
        "toda_unstable_table.n4_i5",
        "toda_unstable_table.n5_i6",
        "toda_unstable_table.n6_i7",
        "toda_unstable_table.n7_i8",
        "toda_unstable_table.n8_i9",
        "toda_1962_unstable_tables.n9_i10",
        "toda_1962_unstable_tables.n10_i11",
        "toda_1962_unstable_tables.n11_i12",
        "toda_stable_stems.k1",
    }
    assert stem_one <= {s["key"] for s in edited}
    # the groups acting on spheres (2026-12-17, lean/AtlasOfSpheres/Theory/Groups/ClassicalGroupsValues.lean)
    # and three cells of SO(5), SO(7), SO(9) from the covering Sp(2) -> SO(5) (2026-12-18, SpinFive.lean),
    # and pi_4(SU(n)) = 0, pi_5(SU(n)) = Z for n = 3, 4 from the Bott map (2026-12-18, BottMap.lean)
    groups = {
        "mimura_toda_1964_su.n3_i4",
        "mimura_toda_1964_su.n4_i4",
        "mimura_toda_1964_su.n3_i5",
        "mimura_toda_1964_su.n4_i5",
        # pi_4(SO(n)) = 0 for n >= 6 by the realification SU(3) -> SO(6) (RealificationSix.lean)
        "mimura_1967_so.n7_i4",
        "mimura_1967_so.n9_i4",
        # and pi_5(SO(6)) = Z: pi_5(SO(5)) -> pi_5(SO(6)) is zero by the same square
        "kervaire_1960_so.n6_i5",
        "kervaire_1960_so.n3_i2",
        "kervaire_1960_so.n3_i4",
        "kervaire_1960_so.n4_i4",
        "kervaire_1960_so.n5_i4",
        "mimura_1967_so.n7_i3",
        "mimura_1967_so.n9_i3",
        "mimura_toda_1964_sp.n2_i4",
        "kervaire_1960_so.n3_i3",
        "kervaire_1960_so.n4_i3",
        "mimura_1967_so.n7_i2",
        "mimura_1967_so.n9_i2",
        "mimura_toda_1964_sp.n2_i3",
        "mimura_toda_1964_su.n3_i3",
        "mimura_toda_1964_su.n4_i3",
        "so2_circle",
        "so2_circle_zero",
        "so4_splitting",
        "so8_splitting",
        "sp1_is_s3",
        # the coverings Sp(1) -> SO(3) and Sp(2) -> SO(5) as one map (SpinCover.lean)
        "spin_cover_sp_iso",
        "stab_so_edge",
        "stab_so_iso",
        "stab_sp_edge",
        "stab_sp_iso",
        "stab_su_edge",
        "stab_su_iso",
        "su2_is_s3",
    }
    assert {
        s["key"]
        for s in edited
        if s["atlas"] in ("classical_su", "classical_so", "classical_sp")
    } == groups
    assert len(edited) == 32 + sum(
        map(len, (freudenthal, hopf, stem_one, groups, c2, c2_negative, gm))
    )
    # classical stable: pi^s_k = 0 for k < 0 (from connectivity, not by definition), pi^s_0, pi^s_1
    assert {s["key"] for s in edited if s["atlas"] == "classical_stable"} == {
        "classical_stable_vanishing",
        "serre_rational_stable_q",
        "toda_stable_stems.k0",
        "toda_stable_stems.k1",
    }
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
    # stabilization included (`stabClassical`, SPEC §5.4); maps into other atlases are not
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
    # the five open values without a bound: four items and one table cell
    assert {s["key"] for s in REP["open"]} == {
        "abh_s3_first_stem_desuspends",
        "pi1_s1_gm_contractions_open",
        "pi1_s1_gm_open",
        "spec_z_pi_3_2_of_s_3_2",
        "yang_2026_so_28_n11.n11_i28",
    }
    assert "pi1_s1_gm_open" not in sk
    # an open value with a bound has a statement to get: its bound. One bound is not a term the generator reads
    # (Z/2^{ν_2(q^{m+1}-1)}, q the order of the residue field of a p-adic field)
    assert sk["ormsby_padic_hz_quotient"]["category"] == "bound"
    assert [s["key"] for s in REP["skipped"] if s["category"] == "bound"] == [
        "ormsby_padic_hz_quotient"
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
    assert sk["pi_1_0_of_s_2_1"]["category"] == "symbol"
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
        (ROOT / "lean" / R.ADAPTER).read_text(encoding="utf-8")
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
        "/-- **GW(ℝ)"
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
            "Companion of: motivic_stable_pi_0_0_r,",
            "Companion of: no_such_item,",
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
