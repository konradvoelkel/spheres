"""Rendering values, cells and conditions as Lean (SPEC §8.4)."""

from __future__ import annotations

import re
from pathlib import Path

import pytest
from atlas import domain
from atlas import lean as L
from atlas import lean_maps as LM
from atlas import lean_terms as LT
from atlas import terms as T
from atlas.kinds import (
    INFTY,
    KINDS,
    MAPS,
    RANKS,
    SINGLE_GROUPS,
    transform,
)
from conftest import real_plain
from hypothesis import given
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parents[1]
PLAIN = real_plain()
DOM = domain.build(PLAIN)
SYMBOLS = {s["id"]: s for s in PLAIN["vocabularies"]["symbols"]}


def ctx(fld: str | None = "k") -> LT.Ctx:
    kinds = {a.id: a.kind for a in DOM.atlases.values()}
    return LT.Ctx(fld, DOM.voc, SYMBOLS, kinds)


@pytest.mark.parametrize(
    ("src", "lean"),
    [
        ("s >= 2 and q >= 1", "s ≥ 2 ∧ q ≥ 1"),
        ("i < 2*n - 1", "i < (2 * n) - 1"),
        ("s >= 3*w - 5 or s <= -1", "s ≥ (3 * w) - 5 ∨ s ≤ -1"),
        ("1 <= n < 4", "1 ≤ n ∧ n < 4"),
        ("not (n == 2)", "¬n = 2"),
        ("w != 0", "w ≠ 0"),
    ],
)
def test_conditions(src: str, lean: str) -> None:
    names = {n: n for n in ("s", "q", "i", "n", "w")}
    assert LT.lean_expr(src, names) == lean


@pytest.mark.parametrize(
    ("plain", "group"),
    [
        ("0", "Unit"),
        ("Z", "ℤ"),
        ("Z/24", "ZMod 24"),
        ("Z + Z/2", "ℤ × ZMod 2"),
        ("(Z/2)^2", "ZMod 2 × ZMod 2"),
        ("(Z + Z/4)/2", "ModN (ℤ × ZMod 4) 2"),
        ("GW", "(GW k).sections"),
        ("K^MW_-2", "(KMW k (-2)).sections"),
        ("pi^s_3", "StableStem 3"),
        ("mu_24", "Additive (rootsOfUnity 24 k)"),
    ],
)
def test_groups(plain: str, group: str) -> None:
    assert LT.group(T.parse(plain, DOM.voc), ctx()) == group


@pytest.mark.parametrize(
    ("plain", "fld", "group"),
    [
        # over a field the sections are those of the definitions on the flat morphisms (WittSheaves.lean)
        ("GW", "ℝ", "(GW ℝ).sections"),
        ("W", "k", "(WittSheaf k).sections"),
        # these definitions need a field: over ℤ_(r) the sections are those of the sheaves over a ring
        (
            "GW",
            "(IntLocalization r)",
            "(GWSmOverRing (IntLocalization r)).sections",
        ),
        (
            "W",
            "(IntLocalization r)",
            "(WittSheafSmOverRing (IntLocalization r)).sections",
        ),
        ("K^MW_2", "ℤ", "(KMWSm ℤ 2).sections"),
    ],
)
def test_sheaf_sections_need_a_field(plain: str, fld: str, group: str) -> None:
    assert LT.group(T.parse(plain, DOM.voc), ctx(fld)) == group


def test_extensions_become_existentials() -> None:
    c = ctx()
    v = domain.Value("", "", T.parse("Z/3 + (Z/2 . Z)", DOM.voc))
    out = LT.iso("G", v, "sections", True, c)
    assert out == (
        "∃ (X1 : Type) (_ : AddCommGroup X1), IsExtension (ZMod 2) X1 (ℤ)"
        " ∧ Nonempty (G ≃+ ZMod 3 × X1)"
    )
    top = domain.Value("", "", T.parse("Z/2 . Z", DOM.voc))
    assert LT.iso("G", top, "sections", False, ctx()) == (
        "IsExtension' (ZMod 2) (G) (ℤ)"
    )


def test_open_and_free_text_values_have_no_statement() -> None:
    for v in (
        domain.Value("?", "?", T.Unknown()),
        domain.Value("x", "x", None),
    ):
        with pytest.raises(LT.Unexpressible):
            LT.iso("G", v, "sections", True, ctx())


def test_bounds_become_injections_and_surjections() -> None:
    # SPEC §3.4: `contains A` is an injection A → G, `surjects_onto A` a surjection G → A
    v = domain.Value(
        "?",
        "?",
        T.Unknown(),
        bounds=(
            ("contains", r"\mathbb{Z}/8\oplus(\mathbb{Z}/3)^{2}"),
            ("surjects_onto", r"\mathbb{Z}/2"),
        ),
    )
    assert LT.iso("G", v, "sections", True, ctx()) == (
        "(∃ f : ZMod 8 × (ZMod 3 × ZMod 3) →+ G, Function.Injective f)"
        " ∧ (∃ f : G →+ ZMod 2, Function.Surjective f)"
    )
    # `nonzero` is `Nontrivial G`; an open value without bounds has no statement
    nz = domain.Value("?", "?", T.Unknown(), bounds=(("nonzero", ""),))
    assert LT.iso("G", nz, "sections", True, ctx()) == "Nontrivial (G)"
    # a templated order in a family reads the parameter
    c = ctx()
    c.env = {"p": "p"}
    one = domain.Value(
        "?", "?", T.Unknown(), bounds=(("contains", r"\mathbb{Z}/@{p}"),)
    )
    assert LT.iso("G", one, "sections", True, c) == (
        "∃ f : ZMod p.toNat →+ G, Function.Injective f"
    )
    # adams_m is `adamsM : ℤ → ℕ` (Core.lean): the slot over ℕ takes it without a hypothesis
    fn = domain.Value(
        "?",
        "?",
        T.Unknown(),
        bounds=(("contains", r"\mathbb{Z}/@{adams_m(p)}"),),
    )
    c = ctx()
    c.env = {"p": "p"}
    assert LT.iso("G", fn, "sections", True, c) == (
        "∃ f : ZMod (adamsM p) →+ G, Function.Injective f"
    )
    assert c.hyps == []
    # two_part is `twoPart : ℤ → ℕ` in the same way
    c = ctx()
    c.env = {"n": "n"}
    tp = domain.Value("", "", T.parse("Z/@{two_part(8*n)}", DOM.voc))
    assert LT.iso("G", tp, "sections", True, c) == (
        "Nonempty (G ≃+ ZMod (twoPart (8 * n)))"
    )
    assert c.hyps == []
    # another function still has no rendering
    lb = domain.Value(
        "?",
        "?",
        T.Unknown(),
        bounds=(("contains", r"\mathbb{Z}/@{landweber_b(p)}"),),
    )
    with pytest.raises(LT.Unexpressible):
        LT.iso("G", lb, "sections", True, c)


def test_bounds_of_sheaves_and_of_half_known_extensions() -> None:
    # at sheaf level a bound is a mono or an epi of sheaves; its LaTeX is read with the vocabulary
    c = ctx()
    c.env = {"n": "n"}
    v = domain.Value(
        "?", "?", T.Unknown(), bounds=(("contains", r"\KM_{@{n+2}}/24"),)
    )
    assert LT.iso("G", v, "sheaf", True, c) == (
        "AbSheaf.Contains (G) (AbSheaf.modN (KMSm k (n + 2)) 24)"
    )
    v = domain.Value(
        "?", "?", T.Unknown(), bounds=(("surjects_onto", r"\GWsh^{2}_{3}"),)
    )
    assert LT.iso("G", v, "sheaf", True, ctx()) == (
        "AbSheaf.SurjectsOnto (G) (GWSheaf k 2 3)"
    )
    nz = domain.Value("?", "?", T.Unknown(), bounds=(("nonzero", ""),))
    assert LT.iso("G", nz, "sheaf", True, ctx()) == (
        "¬ AbSheaf.Iso (G) (ZeroSheaf k)"
    )
    # an extension with one unknown end states the other end, once if the bounds repeat it
    sub = domain.Value(
        "",
        "",
        T.parse("K^M_4/24 . ?", DOM.voc),
        bounds=(("contains", r"\KM_{4}/24"),),
    )
    assert LT.iso("G", sub, "sheaf", True, ctx()) == (
        "AbSheaf.Contains (G) (AbSheaf.modN (KMSm k 4) 24)"
    )
    quot = domain.Value("", "", T.parse("? . Z/2", DOM.voc))
    assert LT.iso("G", quot, "sections", True, ctx()) == (
        "∃ f : G →+ ZMod 2, Function.Surjective f"
    )
    both = domain.Value("", "", T.parse("? . ?", DOM.voc))
    with pytest.raises(LT.Unexpressible):
        LT.iso("G", both, "sections", True, ctx())


def test_every_bound_of_the_data_is_read_back() -> None:
    # not terms: the two rational bounds (K^MW ⊗ ℚ), and a 2-complete one by a quotient of motivic cohomology
    bad = set()
    valued: list[domain.Entry | domain.Family] = [
        *DOM.entries.values(),
        *DOM.families.values(),
    ]
    for it in valued:
        for _, latex in it.value.bounds:
            if latex:
                try:
                    T.parse(LT.bound_plain(latex, DOM.voc), DOM.voc)
                except T.TermError:
                    bad.add(it.id)
    assert bad == {
        "aww_rational_hopf",
        "aww_rational_hopf_real",
        "ormsby_padic_hz_quotient",
    }


def test_kq_needs_two_invertible() -> None:
    c = ctx()
    t = T.parse("pi_{1,0} kq", DOM.voc)
    assert LT.sheaf(t, c) == "PiKQ k 1 0"
    c.half = False
    for read in (LT.sheaf, LT.group):
        with pytest.raises(LT.Unexpressible):
            read(t, c)


@pytest.mark.parametrize(
    ("loc", "plain", "group"),
    [
        (("completion", 2), "Z/8 + Z_2", "ZMod 8 × ℤ_[2]"),
        (("completion", 3), "(Z/3)^2", "ZMod 3 × ZMod 3"),
        (("completion", 5), "Z", "ℤ_[5]"),
        (("rationalization", 0), "Q", "ℚ"),
        (("rationalization", 0), "0", "Unit"),
    ],
)
def test_localized_values(loc: tuple[str, int], plain: str, group: str) -> None:
    c = ctx(None)
    c.loc = loc
    assert LT.group(T.parse(plain, DOM.voc), c) == group


@pytest.mark.parametrize(
    ("loc", "plain"),
    [
        (("completion", 2), "Z/24"),  # not the 2-completed group it names
        (("completion", 2), "Z_3"),
        (("rationalization", 0), "Z/2"),
        (("completion", 2), "pi^s_3"),
        (None, "Q"),
    ],
)
def test_localized_values_that_are_not_the_localized_group(
    loc: tuple[str, int] | None, plain: str
) -> None:
    c = ctx(None)
    c.loc = loc
    with pytest.raises(LT.Unexpressible):
        LT.group(T.parse(plain, DOM.voc), c)


def test_localized_cells_are_tensored() -> None:
    c = ctx(None)
    c.loc = ("completion", 3)
    lhs, comm = LT.cell("classical_stable", "sections", {}, {"k": 110}, c)
    assert LT.localize(lhs, comm, "classical_stable", {"k": 110}, c) == (
        "TensorProduct ℤ (StableStem 110) ℤ_[3]"
    )
    # π_i with a variable i is commutative for i ≥ 2: the hypothesis is an instance
    c = ctx(None)
    c.loc = ("rationalization", 0)
    c.env = {"n": "n", "i": "i"}
    src = {"i": LT.Z("i")}
    lhs, comm = LT.cell(
        "classical_unstable", "sections", {"n": LT.Z("n")}, src, c
    )
    assert not comm
    out = LT.localize(lhs, comm, "classical_unstable", src, c)
    assert out == "TensorProduct ℤ (Additive (SpherePi n.toNat i.toNat)) ℚ"
    assert "[Nontrivial (Fin i.toNat)]" in c.insts
    # π_1 is not commutative as written: no statement
    c = ctx(None)
    c.loc = ("completion", 2)
    lhs, comm = LT.cell("classical_unstable", "sections", {"n": 2}, {"i": 1}, c)
    with pytest.raises(LT.Unexpressible):
        LT.localize(lhs, comm, "classical_unstable", {"i": 1}, c)


def test_localized_items_of_the_classical_and_stable_c2_atlases_are_stated() -> (
    None
):
    blocks, _ = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert by["c2_stable_pi_17_12"].statement.startswith(
        "Nonempty (TensorProduct ℤ (C2StablePi 17 12) ℤ_[2] ≃+ ZMod 2 × "
    )
    assert by["heller_ormsby_rational_c2_zero"].statement == (
        "Nonempty (TensorProduct ℤ (C2StablePi s w) ℚ ≃+ ℚ × ℚ)"
    )
    e = by["classical_stable_pi_30_two_primary"]
    assert (
        e.statement
        == "Nonempty (TensorProduct ℤ (StableStem 30) ℤ_[2] ≃+ ZMod 2)"
    )
    assert "completed at 2: the cell is `G ⊗ ℤ_[2]`" in e.doc
    assert by["serre_rational_stable_q"].statement == (
        "Nonempty (TensorProduct ℤ (StableStem k) ℚ ≃+ ℚ)"
    )
    assert by["selick_odd_exponent_s3"].statement.startswith(
        "∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x : Additive (SpherePi n.toNat i.toNat), "
        "(∃ m : ℕ, p ^ m • x = 0) → p ^ 1 • x = 0"
    )
    assert by["hopf_splitting_s4_s8"].statement.startswith(
        "Nonempty (Additive (SpherePi n.toNat i.toNat) ≃+ "
        "(Additive (SpherePi (Int.toNat (n - 1)) (Int.toNat (i - 1)))) × "
    )
    assert "Nat.Prime (Int.toNat p)" in by["mrw_beta_family_nonzero"].binders


def test_localized_items_elsewhere_stay_unstated() -> None:
    # the motivic groups are not known to be finitely generated, so G ⊗ ℤ_p is not their
    # completion (rationalizing and inverting the characteristic are tensor products, and stated). The
    # stable C₂ groups are finitely generated (Segal 1971), so their localized items are stated.
    # No cell of a group stays out: π₁ of a topological group at 1 is a commutative group in Lean
    # (TopologicalGroupPi.lean), so π₁(E₆) and π₁(E₇) at 2 are tensor products too
    _, skipped = L.inventory(DOM, PLAIN)
    kinds = {a.id: a.kind for a in DOM.atlases.values()}
    loc = [s for s in skipped if s.category == "localized"]
    assert loc
    pi_1 = [s for s in loc if "commutative group" in s.reason]
    assert pi_1 == []
    assert all(
        kinds[s.atlas] not in LT.LOCALIZED_KINDS
        or s.item_kind in ("rule", "map_rule")
        or s in pi_1
        for s in loc
    )


def test_unstable_motivic_items_completed_at_a_prime_are_read_narrowly() -> (
    None
):
    """Decision 32 (open): an item of the motivic unstable atlas completed at p tensors cell and value with ℤ_[p],
    and only for a value that is a finite p-group: then it says what the p-primary part is, and nothing about a
    completion of the sheaf. The doc comment says so."""
    blocks, _ = L.inventory(DOM, PLAIN)
    b = {x.key: x for x in blocks}["pi_6_4_of_s_3_2_three_part"]
    assert b.statement == (
        "AbSheaf.Iso (AbSheaf.tensor (UnstablePi k (MotSphere k 3 2) 6 4) ℤ_[3]) "
        "(AbSheaf.tensor (AbSheaf.const k (ZMod 3)) ℤ_[3])"
    )
    assert "narrow reading" in b.doc and "decision 32 (a)" in b.doc
    c = ctx()
    c.loc, c.tensor = ("completion", 3), True
    for plain in ("Z/3", "0", "Z/9 + Z/3"):
        assert LT._iso_tensor("F", T.parse(plain, DOM.voc), "sheaf", c)
    for plain in ("Z", "Z/6", "Z/3 . Z/3", "Z_3"):
        with pytest.raises(LT.Unexpressible, match="finite 3-group"):
            LT._iso_tensor("F", T.parse(plain, DOM.voc), "sheaf", c)


def test_motivic_items_with_the_characteristic_inverted_or_rationalized() -> (
    None
):
    """Cell and value are tensored with ℤ[1/e] or ℚ: groups on the level of sections, `AbSheaf.tensor` on the
    level of sheaves; 0 stays 0, an extension stays one, and a finite field has odd characteristic."""
    blocks, _skipped = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    away = "(Localization.Away (ringExpChar k : ℤ))"
    b = by["wilson_ostvaer_fq_weight_zero"]
    assert b.statement == (
        f"Nonempty (TensorProduct ℤ ((StablePi k n 0).sections) {away} ≃+ "
        f"TensorProduct ℤ (StableStem n × StableStem (n + 1)) {away})"
    )
    assert "[Fintype k] (hchar : ringChar k ≠ 2)" in b.binders
    assert by["rso_second_stem_vanishing_char_p"].statement == (
        f"Nonempty (TensorProduct ℤ ((StablePi k (w + 2) w).sections) {away} ≃+ Unit)"
    )
    assert by["rso_first_stem_vanishing_char_p"].statement == (
        f"AbSheaf.Iso (AbSheaf.tensor (StablePi k (n + 1) n) {away}) (ZeroSheaf k)"
    )
    assert by["rso_first_stem_char_p"].statement == (
        f"AbSheaf.IsExtension (AbSheaf.tensor (AbSheaf.modN (KMSm k (2 - n)) 24) {away}) "
        f"(AbSheaf.tensor (StablePi k (n + 1) n) {away}) "
        f"(AbSheaf.tensor (PiKQ k (n + 1) n) {away})"
    )
    # vanishing rules, with the characteristic inverted and rationalized
    assert by["oro_vanishing_fq"].statement == (
        f"AbSheaf.Iso (AbSheaf.tensor (StablePi k s w) {away}) (ZeroSheaf k)"
    )
    assert by["oo_rational_vanishing_nonreal"].statement == (
        "Nonempty (TensorProduct ℤ ((StablePi k s w).sections) ℚ ≃+ Unit)"
    )
    # a bound `A ⊗ ℚ` bounds the rationalized cell, not the cell
    st = by["aww_rational_hopf"].statement
    assert st.startswith("AbSheaf.SurjectsOnto (AbSheaf.tensor (UnstablePi k ")
    assert st.endswith("ℚ) (AbSheaf.tensor (KMWSm k ((2 * q) - j)) ℚ)")
    # W[1/2] ⊗ π^s_m and the N-torsion of W
    st = by["bh_eta_periodic_stems_4n"].statement
    assert (
        "AbSheaf.tensor (AbSheaf.tensor (WittSheafSm k) (Localization.Away (2 : ℤ))) "
        "(StableStem (4 * n))" in st
    )
    assert "AbSheaf.torsion (WittSheafSm k) (twoPart (8 * n))" in st
    # a stable motivic item completed at a prime is no tensor product: it is stated on a completion of the sphere
    assert by["quigley_v1_periodic_eta_fq"].statement == (
        "Nontrivial ((CompletedStablePi k S_k ((8 * i) + 1) ((4 * i) + 1)).sections)"
    )
    assert (
        "(S_k : SphereCompletion k 2)"
        in by["quigley_v1_periodic_eta_fq"].binders
    )
    assert by["belmont_isaksen_c_motivic_pi_15_5"].statement == (
        "Nonempty ((CompletedStablePi ℂ S_ℂ 15 5).sections ≃+ ZMod 32 × ZMod 2)"
    )
    assert by["dugger_isaksen_c_motivic_mw_stems_3_4.s0_wm3"].statement == (
        "Nonempty ((CompletedStablePi ℂ S_ℂ 0 (-3)).sections ≃+ ℤ_[2])"
    )
    # a vanishing rule, and a base rule: one completion over each field
    assert by["gheorghe_isaksen_negative_stems"].statement == (
        "Nonempty ((CompletedStablePi ℂ S_ℂ s w).sections ≃+ Unit)"
    )
    rule = by["bbx_alg_closed_char0_from_c"]
    assert rule.statement == (
        "Nonempty ((CompletedStablePi k S_k s w).sections ≃+ (CompletedStablePi ℂ S_ℂ s w).sections)"
    )
    assert rule.binders.endswith(
        "(s w : ℤ) (S_k : SphereCompletion k 2) (S_ℂ : SphereCompletion ℂ 2)"
    )
    # at 2 and η: one completion of that kind over each field, compared; a value other than 0 is not read in it
    rule = by["bbx_alg_closed_eta_from_c"]
    assert rule.statement == (
        "Nonempty ((CompletedStablePi k S_k s w).sections ≃+ (CompletedStablePi ℂ S_ℂ s w).sections)"
    )
    assert rule.binders.endswith(
        "(s w : ℤ) (S_k : SphereCompletionAtPrimeEta k 2) (S_ℂ : SphereCompletionAtPrimeEta ℂ 2)"
    )
    c = ctx()
    c.loc, c.sphere, c.eta = ("completion", 2), True, True
    assert LT.iso("G", domain.Value("0", "0", T.Zero()), "sections", True, c)
    with pytest.raises(LT.Unexpressible, match="prime and η"):
        LT.iso(
            "G",
            domain.Value("Z", "Z", T.parse("Z", DOM.voc)),
            "sections",
            True,
            c,
        )


def test_a_rationalized_vanishing_rule_is_cut_by_the_level_of_its_cells() -> (
    None
):
    """A sheaf of sets has no rationalization, and a sheaf of groups is rationally 0 when it is locally torsion
    (decision 36): the vanishing rule is cut in the data, one rule per range (decision 35 (b)), stated where its
    cells are sheaves of abelian groups and where they are sheaves of groups, and without a statement where they are
    sheaves of pointed sets."""
    blocks, skipped = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    sk = {s.key: s for s in skipped}
    rest = sk["afh_rational_vanishing_above_weight_a_eq_b"]
    assert (rest.item, rest.category) == (
        "afh_rational_vanishing_above_weight_a_eq_b",
        "localized",
    )
    assert not [
        k
        for k in [*by, *sk]
        if k.startswith("afh_rational_vanishing_above_weight.")
    ]
    part = by["afh_rational_vanishing_above_weight"]
    assert "∧ a ≥ b + 2)" in part.binders
    assert part.statement == (
        "AbSheaf.Iso (AbSheaf.tensor (UnstablePi k (MotSphere k p.toNat q.toNat) a.toNat b.toNat) ℚ) (ZeroSheaf k)"
    )
    assert "decision 36" not in part.doc
    grp = by["afh_rational_vanishing_above_weight_a_eq_b_plus_1"]
    assert "∧ a = b + 1)" in grp.binders
    assert grp.statement == (
        "GrpSheaf.IsLocallyTorsion (UnstablePiGrp k (MotSphere k p.toNat q.toNat) a.toNat b.toNat)"
    )
    assert "read as locally torsion" in grp.doc and "(decision 36)" in grp.doc
    # only the value 0, and only rationalized
    c = ctx()
    c.tensor, c.loc = True, ("rationalization", 0)
    cell = "UnstablePiGrp k (MotSphere k 3 2) 4 3"
    assert LT.localize(cell, False, "motivic_unstable", {}, c, "sheaf") == cell
    with pytest.raises(LT.Unexpressible, match="read only as 0"):
        LT.iso(
            cell,
            domain.Value("Z", "Z", T.parse("Z", DOM.voc)),
            "sheaf",
            False,
            c,
        )
    c.loc = ("inversion", 0)
    with pytest.raises(LT.Unexpressible, match="sheaf of abelian groups"):
        LT.localize(cell, False, "motivic_unstable", {}, c, "sheaf")


def test_exceptional_groups_with_a_definition_are_stated() -> None:
    """G₂, F₄, E₆, E₇ and E₈ (ranks 2, 4, 6, 7, 8) are groups of automorphisms in Lean."""
    blocks, skipped = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert (
        by["mimura_1967_exceptional.n2_i3"].statement
        == "Nonempty (Additive (G2Pi 3) ≃+ ℤ)"
    )
    assert (
        by["kachi_mimura_1999_three_primary.n4_i22"].statement
        == "Nonempty (TensorProduct ℤ (Additive (F4Pi 22)) ℤ_[3] ≃+ ZMod 27)"
    )
    for n, name in ((6, "E6Pi"), (7, "E7Pi"), (8, "E8Pi")):
        cells = [
            b
            for b in blocks
            if b.atlas == "classical_exceptional" and f".n{n}_" in b.key
        ]
        assert cells and all(name in b.statement for b in cells)
    assert not {s.key for s in skipped if s.category == "exceptional"}
    # π₁ at a prime is a tensor product: π₁ of a topological group is commutative
    by = {b.key: b for b in blocks}
    assert (
        "TensorProduct ℤ (Additive (E6Pi 1)) ℤ_[2]"
        in by["kachi_1968_e678_two_primary.n6_i1"].statement
    )


def test_complex_realization_of_the_split_groups() -> None:
    """The maps to the compact groups: on the sheaf of groups where a - b may be 1, the rank n / 2 for Sp, no rank for
    G₂; and the kernel wherever the text of a split surjection calls it uniquely divisible."""
    by = {b.key: b.statement for b in L.inventory(DOM, PLAIN)[0]}
    assert (
        by["complex_msp_iso"]
        == "Function.Bijective (motivicComplexSp n.toNat a.toNat b.toNat (by omega))"
    )
    assert (
        by["complex_mexc_g2_iso"]
        == "Function.Bijective (motivicComplexG2Grp a.toNat b.toNat (by omega))"
    )
    sl = by["sl_unstable_betti_divisible"]
    assert (
        "→+ (UnstablePiGrp ℂ (MotSL ℂ n.toNat) a.toNat b.toNat).sections" in sl
    )
    assert (
        "Additive (CompactSpPi (n.toNat / 2) a.toNat)"
        in (by["sp_unstable_betti_divisible"])
    )
    rules = [
        r
        for r in PLAIN["map_rules"]
        if r["property"] == "split_surjective"
        and "uniquely divisible kernel" in r["statement"]
    ]
    assert {r["id"] for r in rules} == LM.DIVISIBLE_KERNEL
    for key in LM.DIVISIBLE_KERNEL:
        assert by[key].endswith(".ker") and "∧ UniquelyDivisible (" in by[key]


def test_the_split_exceptional_groups_are_stated_by_type() -> None:
    """A cell names its group; a rank that is a variable goes into `MotExceptional`, and the statement says that it is
    one of 2, 4, 6, 7, 8, the ranks at which that function means something."""
    blocks = [
        b for b in L.blocks(DOM, PLAIN)[0] if b.atlas == "motivic_exceptional"
    ]
    for n, name in LT.SPLIT_EXCEPTIONAL.items():
        cells = [b for b in blocks if f".n{n}_" in b.key]
        assert cells and all(f"({name} k)" in b.statement for b in cells)
    ranks = [b for b in blocks if "MotExceptional" in b.statement]
    by = {b.key: b for b in ranks}
    all_five = " ∨ ".join(f"n = {n}" for n in LT.SPLIT_EXCEPTIONAL)
    for key in ("mexc_pi1", "mexc_connected", "mexc_pi1_vanishing"):
        assert all_five in by[key].binders
    for b in ranks:
        found = {int(n) for n in re.findall(r"\bn = (\d+)", b.binders)}
        assert found and found <= set(LT.SPLIT_EXCEPTIONAL)


def test_the_split_groups_are_stated_on_their_motivic_spaces() -> None:
    """SLₙ, the symplectic group of matrices of size n, and G₂ (Interface/MotivicGroups.lean); a sheaf of groups in
    degree 1, of abelian groups from degree 2 on."""
    by = {b.key: b.statement for b in L.blocks(DOM, PLAIN)[0]}
    assert by["msl_pi1"].startswith(
        "GrpSheaf.Iso (UnstablePiGrp k (MotSL k n.toNat)"
    )
    assert "UnstablePi k (MotSL k n.toNat)" in by["msl_stable_integers"]
    assert "UnstablePiGrp k (MotSp k n.toNat)" in by["msp_pi1"]
    assert "UnstablePi k (MotG2 k) 6 4" in by["mexc_g2_pi2_weight_4"]
    assert "UnstablePiGrp k (MotSpin k n.toNat)" in by["mspin_pi1"]
    # the stable group is no motivic space in Lean yet
    with pytest.raises(LT.Unexpressible):
        LT.cell("motivic_sl", "sheaf", {"n": INFTY}, {"a": 3, "b": 0}, ctx("k"))


def test_the_groups_with_an_involution_are_stated_on_their_c2_spaces() -> None:
    """SU(n) and Sp(n) (EquivariantGroups.lean), Spin(n) (EquivariantSpin.lean) and the exceptional groups
    (EquivariantExceptional.lean); like the spheres, a cell is a group for a - b ≥ 1, and a zero is one point."""
    blocks, skipped = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert (
        "Nonempty (Additive (C2SpPi n.toNat (Int.toNat (1 + b)) b.toNat) ≃+ ℤ)"
        in by["c2sp_pi1"].statement
    )
    assert "[NeZero (" in by["c2su_pi1"].binders + by["c2su_pi1"].statement
    assert (
        by["c2su_connected"].statement
        == "Subsingleton (C2SUPi n.toNat b.toNat b.toNat)"
    )
    assert "NeZero" not in by["c2su_connected"].binders
    assert (
        by["c2exc_connected"].statement
        == "Subsingleton (C2ExcPi n.toNat b.toNat b.toNat)"
    )
    assert (
        "Additive (C2SpinPi 7 a.toNat b.toNat)"
        in by["c2spin_8_splitting"].statement
    )
    # an exceptional isomorphism is not constructed: that there is one is a part of the statement
    assert by["c2su_in_c2spin_iso"].statement == (
        "∃ e : C2GroupIso (suInvolution n.toNat) (spinInvolution (3 * n.toNat / 2)), "
        "Function.Bijective (e.onPi a.toNat b.toNat)"
    )
    assert by["stab_c2spin_iso"].statement == (
        "Function.Bijective (stabC2Spin n.toNat a.toNat b.toNat)"
    )
    assert not [s for s in skipped if s.atlas.startswith("c2_s")]


def test_an_item_about_the_stable_row_is_stated_on_the_stable_group() -> None:
    """`n >= 1000` is the row n = ∞ (SPEC §2.11), not every large n, at which the item would be false."""
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    rule = by["c2spin_stable_weight_0"]
    assert "1000" not in rule.binders + rule.statement
    assert "(n " not in rule.binders
    assert "Additive (C2SpinStableGroup a.toNat b.toNat)" in rule.statement
    assert rule.statement.count("Additive (SOStablePi a.toNat)") == 2
    left = [b for b in by.values() if "≥ 1000" in b.binders]
    assert not left


def test_a_requirement_without_a_rendering_leaves_no_statement() -> None:
    """A requirement of the base is never dropped: without a Lean rendering the item has no statement. Every
    requirement that an item with a statement names has one since `cd_le_2` (2026-12-18)."""
    with pytest.raises(LT.Unexpressible) as ex:
        L._binders("(k : Type*) [Field k]", ("no_such_requirement",), [], ctx())
    assert ex.value.category == "requirement"
    assert "no_such_requirement" in str(ex.value)
    blocks, skipped = L.inventory(DOM, PLAIN)
    assert not [s for s in skipped if s.category == "requirement"]
    by = {b.key: b for b in blocks}
    # cd k ≤ 2 is `IsLowDimensional k` (Interface/Motivic.lean): TauCeti's cohomological dimension of the
    # absolute Galois group, the supremum over all primes (Konrad, 2026-12-18)
    low = [b for b in blocks if "(hcd2 : IsLowDimensional k)" in b.binders]
    assert {b.key for b in low} == {
        "motivic_stable_pi_0_m1_low_dim",
        "motivic_stable_pi_1_0_low_dim",
        "motivic_stable_pi_1_0_low_dim_2_complete",
        "motivic_stable_pi_1_0_low_dim_3_complete",
        "motivic_stable_pi_1_0_low_dim_char2",
        "motivic_stable_pi_2_1_low_dim",
        "motivic_stable_pi_3_2_low_dim",
        "oo_low_dim_first_stem_vanishing",
        "oo_low_dim_second_stem_vanishing",
    }
    assert by["oo_low_dim_second_stem_vanishing"].binders == (
        "(k : Type*) [Field k] [PerfectField k] (hcd2 : IsLowDimensional k) "
        "(hchar : ringChar k ≠ 2) (w : ℤ) (h : w ≥ 5)"
    )


def test_a_quotient_of_a_symbol_in_a_completed_value() -> None:
    """`A/n` in a value completed at p, n a power of p, is the same group before and after the completion, so the
    symbol `A` is read as it stands; a symbol that stands alone in a completed value has no reading."""
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    assert by["motivic_stable_pi_1_0_low_dim_2_complete"].statement == (
        "IsExtension (ModN ((KM k 2).sections) 8) ((CompletedStablePi k S_k 1 0).sections) "
        "(ModN ((KM k 1).sections) 2 × ZMod 2)"
    )
    assert by["motivic_stable_pi_1_0_low_dim_3_complete"].statement == (
        "Nonempty ((CompletedStablePi k S_k 1 0).sections ≃+ ModN ((KM k 2).sections) 3)"
    )
    voc = DOM.voc
    c = ctx()
    c.loc = ("completion", 2)
    assert LT.group(T.parse("K^M_2/8", voc), c) == "ModN ((KM k 2).sections) 8"
    assert c.loc == ("completion", 2)
    for value in ("K^M_2", "K^M_2/3", "K^M_2/24"):
        with pytest.raises(LT.Unexpressible) as ex:
            LT.group(T.parse(value, voc), c)
        assert ex.value.category == "localized"


def test_the_cokernels_of_the_first_unstable_groups() -> None:
    """𝐒, 𝐓, 𝐓', 𝐃 and 𝐃' are cokernels of π(G) → π(G/H) (FirstUnstableSheaves.lean), 𝐒 only for even and 𝐓 only
    for odd index; the ones with a second index are contracted."""
    blocks, _ = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    odd = by["msl_first_unstable_odd"]
    assert "(AsokFaselS k (n + 1))" in odd.statement
    assert "n % 2 = 1" in odd.binders
    even = by["msl_first_unstable_even_contracted"]
    assert (
        "(AbSheaf.contracted (AsokFaselT k (n + 1)) b.toNat)" in even.statement
    )
    assert "n % 2 = 0" in even.binders
    used = {b.key for b in blocks if "AsokFaselS k" in b.statement}
    assert used == {
        "msl_first_unstable_odd",
        "msl_first_unstable_odd_contracted",
        "mexc_g2_pi2",
        "mexc_g2_pi2_weight_1",
    }
    assert by["mexc_e_pi3"].statement == (
        "IsUnitCokernelFour k (UnstablePi k (MotExceptional k n.toNat) 3 0)"
    )


def test_the_cokernel_of_milnor_in_quillen_k_theory() -> None:
    """𝐊^ind is Quillen K-theory modulo the products of units (UnitSymbols.lean)."""
    blocks, _ = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert by["mspin_pi2"].statement == (
        "AbSheaf.Iso (UnstablePi k (MotSpin k n.toNat) 2 0) (KIndSheaf k 3)"
    )
    assert by["mexc_g2_pi2"].statement == (
        "AbSheaf.IsExtension (AbSheaf.modN (AsokFaselS k 4) 3) "
        "(UnstablePi k (MotG2 k) 2 0) (KIndSheaf k 3)"
    )
    low = by["msl_second_unstable_low_3_mod_4_not_3"]
    assert "(KIndSheaf k ((n + 1) - b))" in low.statement
    assert len([b for b in blocks if "KIndSheaf k" in b.statement]) == 30


def test_the_sheaves_of_motivic_cohomology() -> None:
    """𝐇^{s,w} by Grayson's complexes (GraysonComplex.lean): a sheaf for every (s, w), a group over the base field."""
    blocks, _ = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert by["mexc_e_low_degrees"].statement == (
        "AbSheaf.Iso (UnstablePi k (MotExceptional k n.toNat) i.toNat 0) (HSheaf k (3 - i) 2)"
    )
    assert by["mexc_e7_pi5"].statement == (
        "AbSheaf.IsExtension (KMWSm k 6) "
        "(UnstablePi k (MotExceptional k n.toNat) 5 0) (HSheaf k (-2) 2)"
    )
    assert (
        "(HModSheaf k 3 2 3)" in by["msl_away_from_2_char0.n3_a4_b1"].statement
    )
    kernel = by["rso_second_stem_kernel"].statement
    assert "ModN (MotivicCohomologyGroup k (1 - w) (2 - w)) 24" in kernel
    names = ("HSheaf k", "HModSheaf k", "MotivicCohomologyGroup k")
    used = [b for b in blocks if any(n in b.statement for n in names)]
    assert len(used) == 130 + 2  # and the two of the test below


def test_rational_and_completed_values_that_are_symbols() -> None:
    """K-theory in one Adams weight is rational motivic cohomology by the vocabulary; ℚ needs no tensor product; the
    completed value is lim A/2ⁿ, since a uniquely divisible part of A would survive in A ⊗ ℤ₂ (SPEC §2.8)."""
    blocks, skipped = L.blocks(DOM, PLAIN)
    by = {b.key: b.statement for b in blocks}
    assert by["dfjk_rational_stems_fields"] == (
        "Nonempty (TensorProduct ℤ ((StablePi k (m + w) w).sections) ℚ ≃+ TensorProduct ℤ "
        "(MotivicCohomologyGroup k (2 * (-w) - (m - w)) (-w)) ℚ)"
    )
    assert by["dfjk_rational_stems_spec_z"].endswith("ℚ ≃+ ℚ)")
    assert by["ormsby_padic_stem_minus_two"].endswith(
        "≃+ AdicCompletion (Ideal.span {(2 : ℤ)}) (MotivicCohomologyGroup k 2 (m + 2)))"
    )
    # 𝐤𝐪 where 2 is not invertible stays without a statement
    assert {str(s).split(":")[0] for s in skipped if "pi_kq" in str(s)} == {
        "rondigs_spec_z_first_stem",
        "rondigs_char2_first_stem",
    }


def test_the_witt_sheaf_in_characteristic_two() -> None:
    by = {b.key: b.statement for b in L.blocks(DOM, PLAIN)[0]}
    assert by["rondigs_eta_periodic_char2"] == (
        "AbSheaf.Iso (EtaPeriodicPi k m) (BilinearWittSheaf k)"
    )
    used = [k for k, s in by.items() if "BilinearWittSheaf" in s]
    assert used == ["rondigs_eta_periodic_char2"]


def test_the_free_sheaf_of_groups_on_a_smash_power() -> None:
    """Du's 𝐏_n: the universal property, the abelianization and the nilpotence class of one and the same cell."""
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    cell = "(UnstablePiGrp k (MotSphere k (Int.toNat (1 + i)) i.toNat) 1 0)"
    for key in ("pi1_s1_gm_even", "pi1_s1_gm_odd"):
        assert by[key].statement == (
            f"(∃ F : FA1GmSmash k i.toNat, GrpSheaf.Iso {cell} F.obj) ∧ "
            f"GrpSheaf.HasAbelianization {cell} (KMWSm k i) ∧ "
            f"GrpSheaf.HasClass {cell} (if i % 2 = 0 then 2 else 3)"
        )


def test_the_free_strongly_a1_invariant_sheaf_of_groups() -> None:
    """`F^A1(1)` is a structure with the universal property, not a sheaf with a name: the cell is the sheaf of
    groups of one, and that one exists is a part of the statement. Only for the index 1, and only for a cell
    that is stated as a sheaf of groups."""
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    assert by["pi_1_0_of_s_2_1"].statement == (
        "∃ F : FA1Gm k, GrpSheaf.Iso (UnstablePiGrp k (MotSphere k 2 1) 1 0) F.obj"
    )
    grp = "UnstablePiGrp k (MotSphere k 2 1) 1 0"

    def value(plain: str) -> domain.Value:
        return domain.Value("", plain, T.parse(plain, DOM.voc))

    assert LT.iso(grp, value("F^A1(1)"), "sheaf", False, ctx()).startswith(
        "∃ F : FA1Gm k, "
    )
    for lhs, plain, level in (
        (grp, "F^A1(2)", "sheaf"),
        (grp, "F^A1(1)", "sections"),
        ("UnstablePiSet k (MotSphere k 1 1) 1 1", "F^A1(1)", "sheaf"),
        ("UnstablePi k (MotSphere k 2 1) 3 0", "F^A1(1)", "sheaf"),
    ):
        with pytest.raises(LT.Unexpressible) as ex:
            LT.iso(lhs, value(plain), level, False, ctx())
        assert ex.value.category == "symbol", (lhs, plain, level)
    # inside a sum the symbol is read as a sheaf with a name, which it is not
    with pytest.raises(LT.Unexpressible) as ex:
        LT.iso(grp, value("F^A1(1)+Z"), "sheaf", False, ctx())
    assert ex.value.category == "symbol"
    # a localized item: sheaves of groups have no localization in Lean
    c = ctx()
    c.loc = ("completion", 2)
    with pytest.raises(LT.Unexpressible) as ex:
        LT.iso(grp, value("F^A1(1)"), "sheaf", False, c)
    assert ex.value.category == "localized"


def test_pi_0_is_not_a_group() -> None:
    with pytest.raises(LT.Unexpressible):
        LT.cell("classical_unstable", "sections", {"n": 2}, {"i": 0}, ctx(None))


@pytest.mark.parametrize(("map_kind", "fk"), sorted(MAPS))
def test_affine_reproduces_the_map(map_kind: str, fk: str) -> None:
    tk = MAPS[(map_kind, fk)][0]
    # maps of single groups have no formula in n; the stable J-homomorphism starts from n = ∞ alone
    # that of Sp halves the size of the matrices, which is not affine
    if (
        (map_kind, fk) in SINGLE_GROUPS
        or map_kind == "stable_j_homomorphism"
        or (map_kind in ("complex_betti", "c2_betti") and fk == "motivic_sp")
        # and the fixed points of Sp(n) have no map to SU(n) in degree 1
        or (map_kind, fk) == ("fixed_points", "c2_sp")
    ):
        with pytest.raises(LT.Unexpressible):
            LM.affine(map_kind, fk, tk)
        return
    tt, ss = LM.affine(map_kind, fk, tk)
    names = [*KINDS[fk].target, *KINDS[fk].source]

    @given(
        st.lists(st.integers(-20, 20), min_size=len(names), max_size=len(names))
    )
    def run(vals: list[int]) -> None:
        env = dict(zip(names, vals, strict=True))
        t = {n: env[n] for n in KINDS[fk].target}
        s = {n: env[n] for n in KINDS[fk].source}
        out = transform(map_kind, fk, tk, t, s)
        assert out is not None
        for want, got in ((out[0], tt), (out[1], ss)):
            for n, x in want.items():
                expr = got[n].replace("*", " * ")
                assert eval(expr, {}, dict(env)) == x  # our own output

    run()


@pytest.mark.parametrize(("map_kind", "fk"), sorted(RANKS))
def test_a_map_of_single_groups_is_the_line_through_them(
    map_kind: str, fk: str
) -> None:
    tk = MAPS[(map_kind, fk)][0]
    if map_kind == "inclusion" and fk in ("motivic_sl", "c2_su"):
        # SL₂ = Spin₃ and SL₄ = Spin₆, SU(2) and SU(4) with their involutions: 3 and 6 are not on a line through integers; the map has no Lean term
        with pytest.raises(LT.Unexpressible):
            LM.affine(map_kind, fk, tk, single=True)
        return
    tt, ss = LM.affine(map_kind, fk, tk, single=True)
    assert ss == {n: n for n in KINDS[fk].source}
    for n, m in RANKS[(map_kind, fk)].items():
        assert eval(tt["n"], {}, {"n": n}) == m  # our own output


def test_the_spin_coverings_are_stated_on_their_groups() -> None:
    by = {b.key: b for b in L.blocks(DOM, PLAIN)[0]}
    rule = by["spin_cover_sp_iso"]
    assert "(n = 1 ∨ n = 2)" in rule.binders
    assert (
        "spinCoverSp n.toNat (Int.toNat (2 * n + 1)) i.toNat (by omega)"
        in rule.statement
    )
    # SU(4) → SO(6): one group, the index of the target is the line through its one point
    rule = by["spin_cover_su_iso"]
    assert "n = 4 ∧ i ≥ 2" in rule.binders
    assert rule.statement == (
        "Function.Bijective (spinCoverSU n.toNat (Int.toNat (n + 2)) i.toNat (by omega))"
    )


def test_g2_in_spin7_is_stated_after_the_tensor_product() -> None:
    """`g2InSpin7` (G2Spin7.lean) is the map of `g2_in_spin7` between the cells of G₂ and SO(7) in the same degree;
    its one rule holds at 2, between finitely generated groups: the map tensored with ℤ_2."""
    assert LM.map_term(
        "g2_in_spin7", "Additive (G2Pi i.toNat)", "Additive (SOPi 7 i.toNat)"
    ) == ("g2InSpin7 i.toNat")
    with pytest.raises(LT.Unexpressible):
        LM.map_term("g2_in_spin7", "Additive (G2Pi 5)", "Additive (SOPi 7 6)")
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    rule = by["g2_spin7_injective_at_2"]
    assert "[Nontrivial (Fin i.toNat)]" in rule.binders
    assert rule.statement == (
        "Function.Injective (localizedHom ℤ_[2] (g2InSpin7 i.toNat))"
    )


def test_every_bound_variable_has_its_own_name() -> None:
    """The sheaves and groups in the middle of extensions: a name bound twice would hide the first one."""
    twice = []
    for b in L.inventory(DOM, PLAIN)[0]:
        names = re.findall(r"\((X\d+) : ", b.statement)
        if len(names) != len(set(names)):
            twice.append(b.key)
    assert twice == []
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    nested = by["msp_third_unstable_even_w1"].statement
    assert nested.startswith("∃ (X1 : AbSheaf k) (X2 : AbSheaf k), ")
    assert "AbSheaf.IsExtension (X1) X2 " in nested


def test_fixed_primes_inverted_on_a_motivic_atlas() -> None:
    """F[1/N] is F ⊗ ℤ[1/N] for every sheaf of abelian groups (SPEC §8.3); an extension inside the value is a
    sheaf between the localized ends."""
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    away = "(Localization.Away (3 : ℤ))"
    assert by["mexc_g2_pi3_away_from_3"].statement == (
        "AbSheaf.Iso (AbSheaf.tensor (UnstablePi k (MotG2 k) (Int.toNat (3 + b)) b.toNat) "
        f"{away}) (AbSheaf.tensor (FundamentalIdealPow k (Int.toNat (5 - b))) {away})"
    )
    assert by["mexc_g2_pi4_weight_4"].statement == (
        "∃ (X1 : AbSheaf k), AbSheaf.IsExtension "
        f"(AbSheaf.tensor (AbSheaf.modN (KMSm k 1) 2) {away}) X1 "
        f"(AbSheaf.tensor (AbSheaf.const k (ZMod 2)) {away}) ∧ AbSheaf.IsExtension "
        f"(AbSheaf.tensor (AbSheaf.modN (KMSm k 3) 2) {away}) "
        f"(AbSheaf.tensor (UnstablePi k (MotG2 k) 8 4) {away}) (X1)"
    )


def test_the_order_of_a_two_primary_group_is_stated() -> None:
    """`bounds.order` (SPEC §3.5) on an item completed at 2: the number of elements of G ⊗ ℤ_[2]. Beside another
    bound both are stated; an infinite cell, another prime and an integral item have no such statement."""
    by = {b.key: b.statement for b in L.inventory(DOM, PLAIN)[0]}
    assert by["classical_stable_pi_95_two_primary_order"] == (
        "Nat.card (TensorProduct ℤ (StableStem 95) ℤ_[2]) = 2 ^ 16"
    )
    assert by["baer_orders_stems_33_50.n10_i51"] == (
        "∃ e : ℕ, 8 ≤ e ∧ e ≤ 9 ∧"
        " Nat.card (TensorProduct ℤ (Additive (SpherePi 10 51)) ℤ_[2]) = 2 ^ e"
    )
    both = by["classical_stable_pi_96_two_primary_order"]
    assert "Function.Injective f) ∧ (Nat.card (" in both
    sphere = "TensorProduct ℤ (Additive (SpherePi {} {})) ℤ_[2]"
    good = LT._order_statement(
        sphere.format(3, 5), (2, 1, None), "sections", ctx()
    )
    assert good.startswith("∃ e : ℕ, 1 ≤ e ∧ Nat.card")
    for lhs, p in (
        (sphere.format(4, 7), 2),  # ℤ ⊕ ℤ/12
        (sphere.format(4, 4), 2),
        ("TensorProduct ℤ (StableStem 0) ℤ_[2]", 2),
        (sphere.format(3, 5), 3),
        ("Additive (SpherePi 3 5)", 2),
    ):
        with pytest.raises(LT.Unexpressible):
            LT._order_statement(lhs, (p, 1, 1), "sections", ctx())


def test_a_direct_sum_of_sheaves_is_stated_at_every_level() -> None:
    by = {b.key: b.statement for b in L.inventory(DOM, PLAIN)[0]}
    # degree 0 and higher: sets, groups, abelian groups
    spin = by["mspin_4_splitting"]
    assert spin.startswith("(SetSheaf.Iso (UnstablePiSet k (MotSpin k n.toNat)")
    assert "(∀ _ : b.toNat + 1 ≤ a.toNat, GrpSheaf.Iso " in spin
    assert "(∀ _ : b.toNat + 2 ≤ a.toNat, AbSheaf.Iso " in spin
    # the second summand has the degree a - b - 1, so for a - b = 2 it is a sheaf of groups
    hopf = by["hopf_split_s_4_2"]
    assert "SetSheaf" not in hopf
    assert hopf.startswith("(GrpSheaf.Iso (UnstablePiGrp k ")
    assert "∀ _ : b.toNat + 2 ≤ (Int.toNat (a - 1)), AbSheaf.Iso" in hopf
    # abelian throughout
    assert by["hopf_split_s_8_4"].startswith("AbSheaf.Iso (UnstablePi k ")


def test_bounds_of_sheaves_of_groups_and_extensions_in_a_bound() -> None:
    by = {b.key: b.statement for b in L.inventory(DOM, PLAIN)[0]}
    assert by["pi1_s1_gm_contractions_open"].startswith(
        "GrpSheaf.SurjectsOnto (UnstablePiGrp k "
    )
    assert by["abh_s2_first_stem_char0"].startswith(
        "(∃ (X1 : AbSheaf k), AbSheaf.IsExtension (AbSheaf.modN (KMSm k "
    )
    with pytest.raises(LT.Unexpressible):
        LT._bound_statement(
            "contains", "UnstablePiGrp k X 3 2", "ZSheaf k", "sheaf", ctx("k")
        )
    assert (
        "(c2FixedPointsHom p.toNat q.toNat a.toNat b.toNat).comp g"
        in by["c2_fixed_points_split_below_target"]
    )
    # Lean proves a - b ≥ 1 from the hypotheses; it is no further assumption
    assert by["c2_fixed_points_split_below_target"].startswith(
        "haveI : NeZero (a.toNat - b.toNat) := ⟨by omega⟩; "
    )


def test_the_residue_field_of_a_p_adic_field_in_a_bound() -> None:
    """q is the number of elements of the residue field (choice C10 of research/lean-plan.md)."""
    by = {b.key: b for b in L.inventory(DOM, PLAIN)[0]}
    assert (
        "ZMod (twoPart ((residueOrder p k : ℤ) ^ (Int.toNat (m + 1)) - 1))"
        in by["ormsby_padic_hz_quotient"].statement
    )


def test_every_item_kind_renders() -> None:
    blocks, skipped = L.blocks(DOM, PLAIN)
    keys = {b.key for b in blocks}
    assert {"morel_line", "morel_vanishing", "freudenthal_iso"} <= keys
    assert len(blocks) >= 190
    assert all(":" in s for s in skipped)


@pytest.mark.parametrize(
    ("plain", "group"),
    [
        ("Z_l", "ℤ_[ℓ]"),
        ("(Z/12)^_l", "TensorProduct ℤ (ZMod 12) ℤ_[ℓ]"),
        (
            "Z_l + ((Z/2)^2)^_l",
            "ℤ_[ℓ] × (TensorProduct ℤ (ZMod 2 × ZMod 2) ℤ_[ℓ])",
        ),
    ],
)
def test_completions_need_and_use_l(plain: str, group: str) -> None:
    t = T.parse(plain, DOM.voc)
    c = ctx(None)
    c.ell = "ℓ"
    assert LT.group(t, c) == group
    with pytest.raises(LT.Unexpressible):  # no ℓ bound: no statement
        LT.group(t, ctx(None))


def test_the_completion_map_rule_binds_l() -> None:
    blocks, _ = L.blocks(DOM, PLAIN)
    b = next(b for b in blocks if b.key == "bousfield_kan_completion")
    assert b.binders.startswith("(ℓ : ℕ) [Fact ℓ.Prime] (n i : ℤ)")
    assert "[Nontrivial (Fin i.toNat)]" in b.binders  # π_i abelian
    assert b.statement.startswith(
        "∃ e : TensorProduct ℤ (Additive (SpherePi n.toNat i.toNat)) ℤ_[ℓ]"
        " ≃+ EtalePi ℓ n.toNat i.toNat,"
    )
    f = next(b for b in blocks if b.key == "etale_s1_aspherical")
    assert f.binders.startswith("(ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)")
    assert f.statement == "Nonempty (EtalePi ℓ 1 i.toNat ≃+ Unit)"


@pytest.mark.parametrize(
    ("hyps", "kept"),
    [
        (["n ≥ 1", "1 ≤ n", "0 ≤ i"], ["n ≥ 1", "0 ≤ i"]),
        (["i ≥ 2", "0 ≤ i"], ["i ≥ 2"]),
        (["0 ≤ i", "i ≥ 2"], ["i ≥ 2"]),
        (["n > 0", "1 ≤ n"], ["n > 0"]),
        (["0 ≤ 2 * n", "n ≥ 4", "0 ≤ 2 * n"], ["0 ≤ 2 * n", "n ≥ 4"]),
        (["n % 2 = 1", "n ≥ 3"], ["n % 2 = 1", "n ≥ 3"]),
    ],
)
def test_hypotheses_without_repeats(hyps: list[str], kept: list[str]) -> None:
    assert L._dedupe_hyps(hyps) == kept


def test_map_rule_docs_and_binders_read_well() -> None:
    blocks, _ = L.blocks(DOM, PLAIN)
    b = next(b for b in blocks if b.key == "bousfield_kan_completion")
    assert "(h : n ≥ 1) (h1 : 0 ≤ i)" in b.binders  # not also 1 ≤ n
    assert "completion for completion" not in b.doc
    assert b.doc.startswith(
        "/-- Atlas map rule `bousfield_kan_completion`: $`\\ell`-completion"
    )


def test_c2_unstable_cells_are_real_groups_for_a_minus_b_at_least_one() -> None:
    # π^{C₂}_{a,b}(S^{p,q}) = π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂}) (Equivariant.lean)
    c = ctx(None)
    g, comm = LT.cell(
        "c2_unstable", "sections", {"p": 4, "q": 1}, {"a": 3, "b": 1}, c
    )
    assert (g, comm) == ("Additive (C2Pi 4 1 3 1)", True)
    assert not c.insts
    g, comm = LT.cell(
        "c2_unstable", "sections", {"p": 4, "q": 1}, {"a": 3, "b": 2}, c
    )
    assert not comm  # π_1 of the mapping space
    with pytest.raises(LT.Unexpressible):  # a = b: a pointed set
        LT.cell(
            "c2_unstable", "sections", {"p": 2, "q": 1}, {"a": 1, "b": 1}, c
        )
    c = ctx(None)
    g, _ = LT.cell(
        "c2_unstable",
        "sections",
        {"p": LT.Z("p"), "q": 1},
        {"a": LT.Z("p"), "b": 1},
        c,
    )
    assert g == "Additive (C2Pi p.toNat 1 p.toNat 1)"
    assert c.insts == ["[NeZero (p.toNat - 1)]"]


def test_c2_unstable_zero_is_a_subsingleton_and_maps_are_functions() -> None:
    blocks, _ = L.blocks(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    v = by["c2_unstable_vanishing"]
    assert v.statement == "Subsingleton (C2Pi p.toNat q.toNat a.toNat b.toNat)"
    assert "NeZero" not in v.binders  # holds for a = b too
    f = by["c2_fixed_points_below_underlying"]
    assert f.statement == (
        "Function.Bijective (c2FixedPoints p.toNat q.toNat a.toNat b.toNat)"
    )
    assert "NeZero" not in f.binders
    s = by["c2_freudenthal_iso"]
    assert s.statement == (
        "Function.Bijective (c2Stab p.toNat q.toNat a.toNat b.toNat (-p + a) (-q + b)"
        " (by omega) (by omega) (by omega) (by omega))"
    )
    assert (
        s.atlas == "c2_unstable"
    )  # both ends real definitions: the rule counts for its source
    # every map is a real definition since 2026-12-15
    assert all("AtlasMap" not in b.statement for b in blocks)


def test_maps_out_of_the_groups_with_an_involution_are_functions() -> None:
    # EquivariantGroupsMaps.lean: fixed points into SO(n) and SU(n), first columns into representation spheres
    blocks, _ = L.blocks(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    nab = "n.toNat a.toNat b.toNat"
    for key, statement in {
        "c2su_fixed_iso": f"Function.Bijective (c2SUFixed {nab})",
        "c2su_fixed_onto": f"Function.Surjective (c2SUFixed {nab})",
        "c2sp_fixed_iso": f"Function.Bijective (c2SpFixed {nab})",
        "eval_c2su_iso": "Function.Bijective (c2EvalSU n.toNat (Int.toNat (2 * n - 1))"
        " a.toNat b.toNat (by omega) (by omega))",
        "eval_c2sp_iso": "Function.Bijective (c2EvalSp n.toNat (Int.toNat (4 * n - 1))"
        " (Int.toNat (2 * n)) a.toNat b.toNat (by omega) (by omega) (by omega))",
    }.items():
        assert by[key].statement == statement
        assert "NeZero" not in by[key].binders  # they hold for a = b too


def test_maps_into_the_stable_split_groups_are_functions_on_sets() -> None:
    # MotivicStableGroups.lean; also for a - b ≥ 2, where the source is a sheaf of abelian groups
    blocks, _ = L.blocks(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    kab = "a.toNat b.toNat (by omega)"
    for key, statement in {
        "stab_msl_iso": f"Function.Bijective (stabMotSL k n.toNat {kab})",
        "stab_msl_edge": f"Function.Surjective (stabMotSL k n.toNat {kab})",
        "stab_msp_iso": f"Function.Bijective (stabMotSp k n.toNat {kab})",
        "stab_msp_edge": f"Function.Surjective (stabMotSp k n.toNat {kab})",
        "stab_mspin_iso": f"Function.Bijective (stabMotSpin k n.toNat {kab})",
        "stab_mspin_edge": f"Function.Surjective (stabMotSpin k n.toNat {kab})",
        "stab_mspin_pi2": f"Function.Bijective (stabMotSpin k n.toNat {kab})",
    }.items():
        assert by[key].statement == statement
    # Spin_n is in the atlas from n = 3 on
    assert "3 ≤ n" in by["stab_mspin_iso"].binders


def test_maps_between_split_groups() -> None:
    # Interface/MotivicGroups.lean; a map out of one group only has no variable for its number
    blocks, _ = L.blocks(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    kab = "a.toNat b.toNat (by omega)"
    for key, statement in {
        "msl_in_mspin_iso": f"Function.Bijective (motSLInSpin k n.toNat {kab} (by omega))",
        "msp_in_mspin_iso": f"Function.Bijective (motSpInSpin k {kab})",
        "mg2_in_mspin_iso": f"Function.Bijective (motG2InSpin k {kab})",
        "mg2_in_mspin_onto": f"Function.Surjective (motG2InSpin k {kab})",
    }.items():
        assert by[key].statement == statement
    assert "(n a b : ℤ) (h : n = 2 ∨ n = 4)" in by["msl_in_mspin_iso"].binders
    for key in ("msp_in_mspin_iso", "mg2_in_mspin_iso", "mg2_in_mspin_onto"):
        assert "(a b : ℤ)" in by[key].binders
        assert not re.search(r"\bn\b", by[key].binders)


def test_evaluations_of_split_groups_name_the_sphere_up_to_equivalence() -> (
    None
):
    # the target is 𝔸ⁿ ∖ 0 or a quadric; the statement says that some identification with S^{p,q} exists
    blocks, _ = L.blocks(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    sl = by["eval_msl_2_iso"].statement
    assert sl == (
        "∃ e : PiZigzag (MotPunctured k (⟨0, by omega⟩ : Fin n.toNat))"
        " (MotSphere k (Int.toNat (2 * n - 1)) n.toNat), Function.Bijective"
        " (e.onSections a.toNat b.toNat (by omega) ∘ evalMotSL k n.toNat a.toNat b.toNat (by omega) (by omega))"
    )
    assert "evalMotSp k n.toNat" in by["eval_msp_2_iso"].statement
    spin = by["eval_mspin_split"]
    assert "(h : n = 4 ∨ n = 8)" in spin.binders
    assert "(MotSphere k (Int.toNat (n - 1)) (n.toNat / 2))" in spin.statement
    assert "MotSpinEvalSplits k n.toNat" in spin.statement


def test_motivic_unstable_cells_take_the_level_of_their_degree() -> None:
    # π_{a,b} is abelian for a - b ≥ 2, a sheaf of groups for a - b = 1, of sets for a = b (Core.lean)
    def lvl(
        a: LT.Ix, b: LT.Ix, facts: list[str] | None = None
    ) -> tuple[str, bool]:
        c = ctx()
        c.facts = facts or []
        return LT.cell(
            "motivic_unstable", "sheaf", {"p": 3, "q": 2}, {"a": a, "b": b}, c
        )

    assert lvl(5, 3) == ("UnstablePi k (MotSphere k 3 2) 5 3", True)
    assert lvl(3, 2) == ("UnstablePiGrp k (MotSphere k 3 2) 3 2", False)
    assert lvl(2, 2) == ("UnstablePiSet k (MotSphere k 3 2) 2 2", False)
    # symbolic: the least degree over the instances that the hypotheses allow
    assert lvl(LT.Z("s + b"), LT.Z("b"), ["s ≥ 2 ∧ b ≥ 0"])[0].startswith(
        "UnstablePi "
    )
    assert lvl(LT.Z("1 + b"), LT.Z("b"), ["b ≥ 0"])[0].startswith(
        "UnstablePiGrp "
    )
    assert lvl(
        LT.Z("a"), LT.Z("b"), ["(a - 3) - (b - 2) < 0 ∨ a = b", "b ≤ a"]
    )[0].startswith("UnstablePiSet ")


def test_degree_floor() -> None:
    assert LT.degree_floor(7, 3, []) == 4
    assert (
        LT.degree_floor(LT.Z("a"), LT.Z("b"), ["a - b = 3 ∧ b ≤ 4", "0 ≤ b"])
        == 3
    )
    assert LT.degree_floor(LT.Z("q - 1"), LT.Z("0"), ["q ≥ 2"]) == 1
    assert (
        LT.degree_floor(LT.Z("a"), LT.Z("b"), ["a ≠ a"]) is None
    )  # no instance in the box
    assert (
        LT.degree_floor(LT.Z("adamsM n"), LT.Z("0"), []) is None
    )  # not read off


def test_motivic_cells_below_the_abelian_level_compare_with_underlying_sheaves() -> (
    None
):
    blocks, _ = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert by["a2_minus_0_line"].statement.startswith(
        "GrpSheaf.Iso (UnstablePiGrp k (MotSphere k 3 2) (Int.toNat (1 + b)) b.toNat) (AbSheaf.toGrp "
    )
    assert by["morel_vanishing"].statement == (
        "SetSheaf.Iso (UnstablePiSet k (MotSphere k p.toNat q.toNat) a.toNat b.toNat)"
        " (AbSheaf.toSet (ZeroSheaf k))"
    )
    # the stabilization and the complex realization out of a cell that can be a sheaf of sets are the
    # functions `motivicStabSet` (MotivicStabilizationSet.lean) and `motivicComplexSet`
    # (ComplexRealizationSet.lean)
    assert by["abh_p1_freudenthal_iso"].statement.startswith(
        "Function.Bijective (motivicStabSet k "
    )
    assert by["abh_quadrics_complex_realization_onto"].statement.startswith(
        "Function.Surjective (motivicComplexSet "
    )


def test_eta_periodization_after_completion_is_eta() -> None:
    # §4.10: on a region closed under (s, w) ↦ (s + 1, w + 1) the periodization is an isomorphism exactly
    # when η is; stated on every 2-completion of the sphere (`completedEta`, Interface/Motivic.lean)
    blocks, _ = L.inventory(DOM, PLAIN)
    eta = {b.key: b for b in blocks}["gheorghe_isaksen_eta_local"]
    assert eta.statement == "Function.Bijective (completedEta ℂ S_ℂ s w)"
    assert "(S_ℂ : SphereCompletion ℂ 2)" in eta.binders


def test_the_stable_fixed_point_map_is_the_real_one() -> None:
    # EquivariantFixedPoints.lean: `c2StableFixedPoints s w : C2StablePi s w →+ StableStem (s - w)`;
    # a target written otherwise is reached by the cast of stems
    assert (
        LM.map_term(
            "fixed_points_c2_stable", "C2StablePi s w", "StableStem (s - w)"
        )
        == "c2StableFixedPoints s w"
    )
    assert (
        LM.map_term(
            "fixed_points_c2_stable",
            "C2StablePi (s + 1) w",
            "StableStem (-w + s + 1)",
        )
        == "(StableStem.castHom (k' := (-w + s + 1)) (by omega)).comp"
        " (c2StableFixedPoints (s + 1) w)"
    )
    with pytest.raises(ValueError):
        LM.map_term("fixed_points_c2_stable", "C2Pi p q a b", "StableStem s")


def test_the_argument_of_a_function_is_parenthesized_as_a_whole() -> None:
    """Found 2026-12-17 by a property test: `(a * b) + (c * d)` begins and ends with a parenthesis and was taken for one
    parenthesized argument, so `adamsM (a * b) + (c * d)` read as `adamsM (a * b)` plus something."""
    names = {n: n for n in "abcd"}
    assert (
        LT.lean_expr("adams_m(a*b + c*d)", names)
        == "adamsM ((a * b) + (c * d)) : ℤ"
    )
    assert LT.lean_expr("adams_m(a*b)", names) == "adamsM (a * b) : ℤ"
    assert LT.paren_arg("(x)") == "(x)"


def test_naive_milnor_witt_k_theory_of_a_ring_is_stated() -> None:
    """`KMW_naive` is the degree-n part of the Milnor–Witt presentation over the base ring (MilnorWitt.lean)."""
    blocks, skipped = L.inventory(DOM, PLAIN)
    by = {b.key: b for b in blocks}
    assert (
        "≃+ ↥(MilnorWittK.degree (IntLocalization r) (-w))"
        in by["rondigs_z_p_zero_line"].statement
    )
    assert not [s for s in skipped if "KMW_naive" in s.reason]


def test_a_uniform_bound_quantifies_the_base_after_the_number() -> None:
    """`bound: unnamed` over a family of bases: one N for all of them, depending on the indices only."""
    blocks, _ = L.inventory(DOM, PLAIN)
    (b,) = [x for x in blocks if x.key == "aery_uniform_torsion_bound"]
    assert "k" not in b.binders.split()
    assert "(k : " not in b.binders
    assert b.statement.startswith(
        "∃ N : ℕ, 0 < N ∧ ∀ (k : Type*) [Field k] [PerfectField k], N • "
    )
    assert b.statement.endswith(
        "(AbSheaf.tensor (StablePi k s w) (Localization.Away (ringExpChar k : ℤ))) = 0"
    )


def test_realization_of_completed_spheres() -> None:
    """A map rule of Betti realization "after completion at p" is stated on completions of both spheres: there is a
    map that the completed motivic sphere induces, and each one has the property. At (2, η) the motivic side is
    completed at η too; the C₂ side is the 2-completion."""
    by = {b.key: b.statement for b in L.inventory(DOM, PLAIN)[0]}
    iso = by["dugger_isaksen_iso"]
    assert iso.startswith(
        "∀ (C : SphereCompletion ℝ 2) (Z : CircleSpectrum true)"
    )
    assert "CircleSpectrum.IsSphereCompletionAt 2 f" in iso
    assert "(∃ g, IsCompletedC2Stable C f s w g)" in iso
    assert iso.endswith("Function.Bijective g")
    assert by["bgi_inj"].startswith("∀ (C : SphereCompletionAtPrimeEta ℝ 2)")
    assert by["bgi_inj"].endswith("Function.Injective g")
    over_c = by["gheorghe_isaksen_tau_local_betti"]
    assert over_c.startswith(
        "∀ (C : SphereCompletion ℂ 2) (Y : ClassicalSpectrum)"
    )
    assert "IsCompletedComplexStable C f s w g" in over_c


def test_the_summand_k_low_is_a_bound_sheaf() -> None:
    """𝐊^low has no definition: the statement binds a sheaf with the property the atlas's sheaf has (`IsKLow`), with
    the index of the value, and the item says that it says less."""
    by = {b.key: b.statement for b in L.inventory(DOM, PLAIN)[0]}
    s = by["msl_third_unstable_low_4_mod_8"]
    assert "(D1 : AbSheaf k)" in s and "IsKLow k ((n + 2) - b) D1" in s
    assert s.rstrip(")").endswith("(D1")


def test_the_motivic_spectra_of_an_item_are_the_ones_it_fixes() -> None:
    """A rule names its spectrum only in its hypotheses; an item about both has no statement."""
    assert LT.fixed_spectrum("e", ["e = 1", "s - w < 0"]) == 1
    assert LT.fixed_spectrum("e", ["e = 2 ∧ s % 2 = 0"]) == 2
    assert LT.fixed_spectrum("e", ["e ≥ 1", "e ≤ 2"]) is None
    assert LT.fixed_spectrum("e", ["s ≥ 0"]) is None
