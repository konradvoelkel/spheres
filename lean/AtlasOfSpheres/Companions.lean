import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature
import TauCeti.LinearAlgebra.QuadraticForm.Witt.SepClosed
import TauCeti.FieldTheory.MilnorK.FiniteField

/-!
# Companions: the values of motivic statements, on TauCeti's definitions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data (SPEC §5.6).
A motivic statement of the atlas is stated against
placeholders (`Core.lean`), because neither mathlib nor TauCeti has 𝔸¹-homotopy theory. Its value,
though, is often a group that TauCeti does define over a field: the Grothendieck–Witt ring, the Witt
ring, Milnor K-theory. A *companion* states that group, on TauCeti's definitions and without any
placeholder, and proves what the atlas says it is.

A companion does not prove the atlas statement, and never changes its proof status. It proves that
the value the statement names is the group the atlas writes down. Each companion's doc string
ends with a line `Companion of: id, id, …` naming the atlas items it backs; the site reads that
line (`scripts/atlas/lean_report.py`) and shows the companion on those items' pages.

TauCeti declarations used (keep this list current when the pin moves):
`TauCeti.WittGrothendieckRing`, `TauCeti.WittGrothendieckRing.rank`,
`TauCeti.WittGrothendieckRing.signature`, `TauCeti.toWittGrothendieck`,
`TauCeti.exists_eq_sub_toWittGrothendieck`, `TauCeti.RegularFormClass.eq_sigPos_nsmul_add_sigNeg_nsmul`,
`TauCeti.WittRing`, `TauCeti.WittRing.equivInt`, `TauCeti.WittRing.equivZModTwoOfIsSepClosed`,
`TauCeti.MilnorK.degree`, `TauCeti.MilnorK.finiteField_vanishing`.
-/

namespace AtlasOfSpheres.Companions

open TauCeti

/-! ## Witt rings -/

/-- **W(ℝ) ≅ ℤ**, by the signature: TauCeti's `WittRing.equivInt` for real closed fields. The value of
the η-periodic stem 0 over ℝ. (Not of `or_eta_periodic_witt`: its hypothesis fails over ℝ, where `-1`
is no sum of squares.)
Companion of: bh_eta_periodic_stem_0 -/
theorem witt_real : Nonempty (WittRing ℝ ≃+* ℤ) :=
  ⟨WittRing.equivInt⟩

/-- **W(ℂ) ≅ ℤ/2**, by the rank modulo 2: TauCeti's `WittRing.equivZModTwoOfIsSepClosed`. The value of
the η-periodic stem 0, and of the Witt groups in the η-periodic range, over ℂ.
Companion of: bh_eta_periodic_stem_0, or_eta_periodic_witt -/
theorem witt_complex : Nonempty (WittRing ℂ ≃+* ZMod 2) :=
  ⟨WittRing.equivZModTwoOfIsSepClosed⟩

/-! ## The Grothendieck–Witt ring of ℝ -/

/-- The class `⟨-1⟩` of the negative unit line in `GW(ℝ)`. -/
noncomputable def gwNegOne : WittGrothendieckRing ℝ :=
  toWittGrothendieck (Quotient.mk (regularFormSetoid ℝ) ⟨1, fun _ => (-1 : ℝˣ)⟩)

/-- `(a, b) ↦ a⟨1⟩ + b⟨-1⟩`, the map that `gw_real` shows to be an isomorphism. -/
noncomputable def gwRealOfInt : ℤ × ℤ →+ WittGrothendieckRing ℝ where
  toFun p := p.1 • (1 : WittGrothendieckRing ℝ) + p.2 • gwNegOne
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_zsmul]; abel

/-- **GW(ℝ) ≅ ℤ²**: a virtual real quadratic form is determined by its numbers of positive and
negative squares (Sylvester), and every pair of integers occurs. As a group; the ring is `ℤ[C₂]`.
Companion of: motivic_stable_pi_0_0_r, morel_stable_zero_line -/
theorem gw_real : Nonempty (WittGrothendieckRing ℝ ≃+ ℤ × ℤ) := by
  have hrank : ∀ p : ℤ × ℤ, WittGrothendieckRing.rank (gwRealOfInt p) = p.1 + p.2 := by
    intro p
    simp [gwRealOfInt, gwNegOne]
  have hsig : ∀ p : ℤ × ℤ, WittGrothendieckRing.signature (gwRealOfInt p) = p.1 - p.2 := by
    intro p
    simp [gwRealOfInt, gwNegOne, WittGrothendieckRing.signature_toWittGrothendieck,
      sub_eq_add_neg]
  have inj : Function.Injective gwRealOfInt := by
    intro p q h
    have h1 := hrank p ▸ hrank q ▸ congrArg WittGrothendieckRing.rank h
    have h2 := hsig p ▸ hsig q ▸ congrArg WittGrothendieckRing.signature h
    ext <;> omega
  have hof : ∀ x : RegularFormClass ℝ, ∃ p, gwRealOfInt p = toWittGrothendieck x := by
    intro x
    refine ⟨((x.sigPos : ℤ), (x.sigNeg : ℤ)), ?_⟩
    conv_rhs => rw [RegularFormClass.eq_sigPos_nsmul_add_sigNeg_nsmul x]
    simp [gwRealOfInt, gwNegOne]
  have surj : Function.Surjective gwRealOfInt := by
    intro z
    obtain ⟨x, y, rfl⟩ := exists_eq_sub_toWittGrothendieck z
    obtain ⟨p, hp⟩ := hof x
    obtain ⟨q, hq⟩ := hof y
    exact ⟨p - q, by rw [map_sub, hp, hq]⟩
  exact ⟨(AddEquiv.ofBijective gwRealOfInt ⟨inj, surj⟩).symm⟩

/-! ## Milnor K-theory of finite fields -/

/-- **K₂ᴹ(𝔽_q) = 0**, and Kₙᴹ(𝔽_q) = 0 for every n ≥ 2, over every finite field (Steinberg; Milnor,
Cor. 9.13): TauCeti's `MilnorK.finiteField_vanishing`. Over a finite field this is the Milnor part of Morel's
π₋ₙ,₋ₙ(𝟙) ≅ Kₙᴹᵂ; the Witt part `Iⁿ(𝔽_q)` also vanishes for n ≥ 2, but that is not stated here.
Companion of: morel_stable_zero_line, morel_stable_zero_line_sheaf -/
theorem milnorK_finite (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 2 ≤ n) :
    ∀ x : MilnorK.degree F n, x = 0 :=
  have := MilnorK.finiteField_vanishing F n hn
  fun x => Subsingleton.elim x 0

end AtlasOfSpheres.Companions
