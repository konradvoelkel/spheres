import AtlasOfSpheres.MilnorWittExactSequence
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Integral

/-!
# Morel's axiom (B4): the residue of the special fibre against the residue of a point

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's axiom (B4) (*`𝔸¹`-algebraic topology over a field*, manuscript, p. 50), in the form of
Theorem 2.27 (p. 77). `v` is a discrete valuation of `F` with uniformizer `ϖ`, `O` its valuation
ring, `κ` its residue field, `P ∈ O[T]` a primitive irreducible polynomial (here: `P ≠ 0` mod `ϖ`
and `P` is a constant times the monic irreducible `Pm ∈ F[T]`), `Q ∈ κ[T]` monic irreducible.
Morel defines `∂_Q^{ϖ,P} : M(F[T]/P) → M(κ[T]/Q)` by the two exact rows of (HA) and the residue
`∂_{v[T]}^ϖ : M(F(T)) → M(κ(T))` between them (diagram (1.3)). The statements here are about the
classes `x` of `F(T)` whose residues vanish away from `P`; with (HA) every class of `F[T]/P` is the
residue of such an `x`, so they say:

* (i) if `Q ∤ P̄` then `∂_Q^{ϖ,P} = 0`;
* (ii) if `P̄ = Q R` with `Q ∤ R`, then `∂_Q^{ϖ,P} = -⟨-R̄⟩ ∂_Q^ϖ`, where `∂_Q^ϖ` is the residue of
  the discrete valuation ring `(O[T]/P)_Q`, with uniformizer `ϖ`.

Morel prints `\bar{P'}/Q'` for `R̄`; `R̄` is the image of `R` in `κ[T]/Q`.

The two valuations (that of `v[T]` on `F(T)`, and that of `(O[T]/P)_Q` on `F[T]/P`) are described
by one notion of mine, `IsLift`: a valuation `u` of a field `L` with a map `ev : O[T] → L` into its
valuation ring, `ev ϖ` of order one, and an embedding `ι` of the residue field of `u` into a field
`K` that sends `ev a` to `red a`. (B4) is stated for every such `(u, ι)`; `exists_isLift` shows
that they exist.

This file **states** (B4) (`ResidueTheory.B4`). It is proved for Milnor–Witt and Milnor
K-theory in `MilnorWittB4.lean`.
-/

universe u

open TauCeti Polynomial

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Lifts: valuations described by a map from a ring -/

section Lift

variable {R L K : Type*} [CommRing R] [Field L] [Field K]

/-- The valuation `u` of `L` and the embedding `ι` of its residue field into `K` **lift** the two
maps `ev : R → L` and `red : R → K`: `ev` lands in the valuation ring, `ev ϖ` has order one, and
`ι (ev a mod u) = red a`. -/
structure IsLift (ev : R →+* L) (red : R →+* K) (ϖ : R) (u : Valuation L ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+* K) : Prop where
  ord_eq_one : u.ord (ev ϖ) = 1
  le_one : ∀ a, u (ev a) ≤ 1
  map_residue : ∀ a, ι (IsLocalRing.residue u.valuationSubring ⟨ev a, le_one a⟩) = red a

namespace IsLift

variable {ev : R →+* L} {red : R →+* K} {ϖ : R} {u : Valuation L ℤᵐ⁰}
  {ι : IsLocalRing.ResidueField u.valuationSubring →+* K} (h : IsLift ev red ϖ u ι)

include h

theorem ev_uniformizer_ne_zero : ev ϖ ≠ 0 := fun h0 ↦ by
  have := h.ord_eq_one
  rw [h0, Valuation.ord_zero] at this
  exact zero_ne_one this

/-- `ev ϖ` as a unit of `L`. -/
def uniformizer : Lˣ := Units.mk0 (ev ϖ) h.ev_uniformizer_ne_zero

theorem ord_uniformizer : u.ord (h.uniformizer : L) = 1 := h.ord_eq_one

theorem coe_uniformizer : (h.uniformizer : L) = ev ϖ := rfl

/-- An element whose reduction is not zero is a unit for `u`. -/
theorem valuation_ev_eq_one {a : R} (ha : red a ≠ 0) : u (ev a) = 1 := by
  refine le_antisymm (h.le_one a) (not_lt.1 fun hlt ↦ ha ?_)
  rw [← h.map_residue a, (IsLocalRing.residue_eq_zero_iff _).2, map_zero]
  rwa [Valuation.mem_maximalIdeal_iff]

theorem ev_ne_zero {a : R} (ha : red a ≠ 0) : ev a ≠ 0 := fun h0 ↦ by
  have := h.valuation_ev_eq_one ha
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem ord_ev_eq_zero {a : R} (ha : red a ≠ 0) : u.ord (ev a) = 0 := by
  rw [Valuation.ord_def, h.valuation_ev_eq_one ha, WithZero.log_one, neg_zero]

theorem valuation_ev_lt_one {a : R} (ha : red a = 0) : u (ev a) < 1 := by
  rw [← h.map_residue a, map_eq_zero, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff] at ha
  exact ha

theorem ord_ev_nonneg {a : R} (ha : ev a ≠ 0) : 0 ≤ u.ord (ev a) :=
  (le_one_iff_zero_le_ord u ha).1 (h.le_one a)

variable (hmax : ∀ a, red a = 0 → ∃ s b, red s ≠ 0 ∧ ev s * ev a = ev ϖ * ev b)

include hmax

/-- `ev a = ϖ^k ev a' / ev b'` with `a'`, `b'` of non-zero reduction, and `k` the order. -/
theorem exists_ev_eq {a : R} (ha : ev a ≠ 0) :
    ∃ (k : ℕ) (a' b' : R), red a' ≠ 0 ∧ red b' ≠ 0 ∧ ev a * ev b' = ev ϖ ^ k * ev a' ∧
      u.ord (ev a) = k := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (h.ord_ev_nonneg ha)
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hred : red a = 0
    · obtain ⟨s, c, hs, hsc⟩ := hmax a hred
      have hs0 := h.ev_ne_zero hs
      have hc : ev c ≠ 0 := fun h0 ↦ mul_ne_zero hs0 ha (by rw [hsc, h0, mul_zero])
      have hord : u.ord (ev a) = 1 + u.ord (ev c) := by
        have := congrArg u.ord hsc
        rwa [Valuation.ord_mul u (u.ne_zero_iff.2 hs0) (u.ne_zero_iff.2 ha),
          Valuation.ord_mul u (u.ne_zero_iff.2 h.ev_uniformizer_ne_zero) (u.ne_zero_iff.2 hc),
          h.ord_ev_eq_zero hs, zero_add, h.ord_eq_one] at this
      have h0 := h.ord_ev_nonneg hc
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
      obtain ⟨k, a', b', ha', hb', e, ek⟩ := ih m (by omega) hc hm
      refine ⟨k + 1, a', b' * s, ha', by rw [map_mul]; exact mul_ne_zero hb' hs, ?_, by
        rw [hord, ek]; push_cast; ring⟩
      rw [map_mul, pow_succ]
      linear_combination ev b' * hsc + ev ϖ * e
    · refine ⟨0, a, 1, hred, by rw [map_one]; exact one_ne_zero, by
        rw [map_one, mul_one, pow_zero, one_mul], by rw [h.ord_ev_eq_zero hred, Nat.cast_zero]⟩

variable (hfrac : ∀ r : L, ∃ a b, ev b ≠ 0 ∧ r = ev a / ev b)

include hfrac

/-- Every element of `L` is `ϖ^k ev a / ev b` with `a`, `b` of non-zero reduction, `k` its
order. -/
theorem exists_eq {r : L} (hr : r ≠ 0) : ∃ a b : R, red a ≠ 0 ∧ red b ≠ 0 ∧
    r = ev ϖ ^ u.ord r * (ev a / ev b) := by
  obtain ⟨a, b, hb, rfl⟩ := hfrac r
  have ha : ev a ≠ 0 := fun h0 ↦ hr (by rw [h0, zero_div])
  obtain ⟨k, a₁, b₁, ha₁, hb₁, e₁, o₁⟩ := h.exists_ev_eq hmax ha
  obtain ⟨l, a₂, b₂, ha₂, hb₂, e₂, o₂⟩ := h.exists_ev_eq hmax hb
  have hb₁' := h.ev_ne_zero hb₁
  have hb₂' := h.ev_ne_zero hb₂
  have ha₂' := h.ev_ne_zero ha₂
  have hπ := h.ev_uniformizer_ne_zero
  refine ⟨a₁ * b₂, b₁ * a₂, by rw [map_mul]; exact mul_ne_zero ha₁ hb₂,
    by rw [map_mul]; exact mul_ne_zero hb₁ ha₂, ?_⟩
  rw [ord_div u ha hb, o₁, o₂, zpow_sub₀ hπ, zpow_natCast, zpow_natCast, map_mul, map_mul,
    div_mul_div_comm, div_eq_div_iff hb (mul_ne_zero (pow_ne_zero _ hπ)
      (mul_ne_zero hb₁' ha₂'))]
  linear_combination (ev ϖ ^ l * ev a₂) * e₁ - (ev ϖ ^ k * ev a₁) * e₂

/-- Two maps of the residue field that agree on the reductions of `ev a` are equal. -/
theorem ringHom_ext {M : Type*} [Field M]
    {f g : IsLocalRing.ResidueField u.valuationSubring →+* M}
    (hfg : ∀ a, f (IsLocalRing.residue u.valuationSubring ⟨ev a, h.le_one a⟩) =
      g (IsLocalRing.residue u.valuationSubring ⟨ev a, h.le_one a⟩)) : f = g := by
  refine RingHom.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  by_cases hx : IsLocalRing.residue u.valuationSubring x = 0
  · rw [hx, map_zero, map_zero]
  have hlt : ¬ u (x : L) < 1 := fun hlt ↦
    hx ((IsLocalRing.residue_eq_zero_iff _).2 (by rwa [Valuation.mem_maximalIdeal_iff]))
  have hx0 : (x : L) ≠ 0 := fun h0 ↦ hlt (by rw [h0, map_zero]; exact zero_lt_one)
  have hord : u.ord (x : L) = 0 := by
    have h1 : u (x : L) = 1 := le_antisymm x.2 (not_lt.1 hlt)
    rw [Valuation.ord_def, h1, WithZero.log_one, neg_zero]
  obtain ⟨a, b, ha, hb, e⟩ := h.exists_eq hmax hfrac hx0
  rw [hord, zpow_zero, one_mul] at e
  have e' : x * ⟨ev b, h.le_one b⟩ = ⟨ev a, h.le_one a⟩ := Subtype.ext
    ((eq_div_iff (h.ev_ne_zero hb)).1 e)
  have e'' := congrArg (IsLocalRing.residue u.valuationSubring) e'
  rw [map_mul] at e''
  have hb0 : g (IsLocalRing.residue u.valuationSubring ⟨ev b, h.le_one b⟩) ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact fun h0 ↦ hb (by rw [← h.map_residue b, h0, map_zero])
  have h1 := congrArg f e''
  rw [map_mul, hfg, hfg, ← congrArg g e'', map_mul] at h1
  exact mul_right_cancel₀ hb0 h1

end IsLift

/-- **Lifts exist**: for `R` noetherian, `L` the fraction field of `ev R`, and `ker red` generated
by `ϖ` after localizing at it. The valuation ring is that localization. -/
theorem exists_isLift [IsNoetherianRing R] (ev : R →+* L) (red : R →+* K) (ϖ : R)
    (hker : ∀ a, ev a = 0 → red a = 0) (hϖ : ev ϖ ≠ 0) (hϖred : red ϖ = 0)
    (hfrac : ∀ r : L, ∃ a b, ev b ≠ 0 ∧ r = ev a / ev b)
    (hmax : ∀ a, red a = 0 → ∃ s b, red s ≠ 0 ∧ ev s * ev a = ev ϖ * ev b) :
    ∃ (u : Valuation L ℤᵐ⁰) (ι : IsLocalRing.ResidueField u.valuationSubring →+* K),
      IsLift ev red ϖ u ι := by
  classical
  have : IsNoetherianRing ev.range :=
    isNoetherianRing_of_surjective R _ ev.rangeRestrict ev.rangeRestrict_surjective
  have hk : RingHom.ker ev.rangeRestrict ≤ RingHom.ker red := fun a ha ↦
    RingHom.mem_ker.2 (hker a (congrArg Subtype.val (RingHom.mem_ker.1 ha)))
  set red' : ev.range →+* K := ev.rangeRestrict.liftOfSurjective ev.rangeRestrict_surjective
    ⟨red, hk⟩ with hred'
  have hr : ∀ a, red' (ev.rangeRestrict a) = red a := fun a ↦
    ev.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨red, hk⟩ a
  set 𝔮 : Ideal ev.range := RingHom.ker red' with h𝔮
  have : 𝔮.IsPrime := RingHom.ker_isPrime red'
  have h0 : ∀ s : 𝔮.primeCompl, IsUnit (ev.range.subtype s.1) := fun s ↦
    isUnit_iff_ne_zero.2 fun h ↦ s.2 (by
      rw [show s.1 = 0 from Subtype.ext h]
      exact zero_mem 𝔮)
  let f : Localization.AtPrime 𝔮 →+* L := IsLocalization.lift h0
  let := f.toAlgebra
  have hf : ∀ b, algebraMap (Localization.AtPrime 𝔮) L
      (algebraMap ev.range (Localization.AtPrime 𝔮) b) = (b : L) := fun b ↦
    IsLocalization.lift_eq h0 b
  have hinj : Function.Injective (algebraMap (Localization.AtPrime 𝔮) L) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl x
    change f _ = 0 at hx
    rw [IsLocalization.lift_mk'_spec, mul_zero] at hx
    rw [show a = 0 from Subtype.ext hx]
    exact IsLocalization.mk'_zero _
  have : IsDomain (Localization.AtPrime 𝔮) := hinj.isDomain _
  have : IsNoetherianRing (Localization.AtPrime 𝔮) :=
    IsLocalization.isNoetherianRing 𝔮.primeCompl _ inferInstance
  have : IsFractionRing (Localization.AtPrime 𝔮) L := by
    have : FaithfulSMul (Localization.AtPrime 𝔮) L :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    refine IsFractionRing.of_field _ _ fun z ↦ ?_
    obtain ⟨a, b, -, rfl⟩ := hfrac z
    exact ⟨algebraMap ev.range _ (ev.rangeRestrict a), algebraMap ev.range _ (ev.rangeRestrict b),
      by rw [hf, hf]; rfl⟩
  set ϖ' : Localization.AtPrime 𝔮 := algebraMap ev.range _ (ev.rangeRestrict ϖ) with hϖ'
  have hunit : ∀ s : ev.range, red' s ≠ 0 →
      IsUnit (algebraMap ev.range (Localization.AtPrime 𝔮) s) := fun s hs ↦
    IsLocalization.map_units (Localization.AtPrime 𝔮) (⟨s, hs⟩ : 𝔮.primeCompl)
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮) = Ideal.span {ϖ'} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔮 (Localization.AtPrime 𝔮)]
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_) ?_
    · obtain ⟨a, rfl⟩ := ev.rangeRestrict_surjective a
      rw [h𝔮, RingHom.mem_ker, hr] at ha
      obtain ⟨s, b, hs, e⟩ := hmax a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      have hs' := hunit (ev.rangeRestrict s) (by rwa [hr])
      refine (IsUnit.dvd_mul_left hs').1 ⟨algebraMap ev.range _ (ev.rangeRestrict b), ?_⟩
      simp only [hϖ', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      change ev (s * a) = ev (ϖ * b)
      rw [map_mul, map_mul, e]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ (by rw [h𝔮, RingHom.mem_ker, hr, hϖred])
  have hϖ0 : ϖ' ≠ 0 := fun h ↦ hϖ (by
    have := congrArg (algebraMap (Localization.AtPrime 𝔮) L) h
    rwa [map_zero, hϖ', hf] at this)
  have hfield : ¬ IsField (Localization.AtPrime 𝔮) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact hϖ0
  have hpr : (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮)).IsPrincipal := by
    rw [hm]
    exact ⟨⟨ϖ', rfl⟩⟩
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔮) :=
    ((IsDiscreteValuationRing.TFAE _ hfield).out 5 1).1 hpr
  set P := IsDiscreteValuationRing.maximalIdeal (Localization.AtPrime 𝔮) with hP
  set w : Valuation L ℤᵐ⁰ := P.valuation L with hw
  have hle : ∀ x : Localization.AtPrime 𝔮, w (algebraMap _ L x) ≤ 1 := fun x ↦
    P.valuation_le_one x
  have hev : ∀ a, algebraMap (Localization.AtPrime 𝔮) L
      (algebraMap ev.range _ (ev.rangeRestrict a)) = ev a := fun a ↦ hf _
  -- the valuation ring of `w` is the localization
  let e₀ : Localization.AtPrime 𝔮 →+* w.valuationSubring :=
    (algebraMap (Localization.AtPrime 𝔮) L).codRestrict w.valuationSubring.toSubring hle
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun x ↦ ?_⟩
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (A := Localization.AtPrime 𝔮) (K := L) (x := (x : L)) x.2
    exact ⟨a, Subtype.ext ha⟩
  set e := RingEquiv.ofBijective e₀ he₀ with he
  have h1 : ∀ s : 𝔮.primeCompl, IsUnit (red' s.1) := fun s ↦ isUnit_iff_ne_zero.2 fun h ↦ s.2 h
  set ψ : Localization.AtPrime 𝔮 →+* K := IsLocalization.lift h1 with hψ
  set φ : w.valuationSubring →+* K := ψ.comp e.symm.toRingHom with hφ
  have : IsLocalHom φ := ⟨fun x hx ↦ by
    have key : ∀ y, ψ y ≠ 0 → IsUnit y := fun y hy ↦ by
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl y
      refine (IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime 𝔮) 𝔮 a s).2
        fun ha ↦ hy ?_
      rw [hψ, IsLocalization.lift_mk', RingHom.mem_ker.1 ha, zero_mul]
    have := (key (e.symm x) hx.ne_zero).map e
    rwa [e.apply_symm_apply] at this⟩
  have hev' : ∀ a, w (ev a) ≤ 1 := fun a ↦ hev a ▸ hle _
  refine ⟨w, IsLocalRing.ResidueField.lift φ, ?_, hev', fun a ↦ ?_⟩
  · rw [Valuation.ord_def, ← hev ϖ, hw, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton P hϖ0 (show P.asIdeal = _ from hm),
      WithZero.log_exp, neg_neg]
  · rw [IsLocalRing.ResidueField.lift_residue_apply]
    have : (⟨ev a, hev' a⟩ : w.valuationSubring) =
        e (algebraMap ev.range _ (ev.rangeRestrict a)) := Subtype.ext (hev a).symm
    rw [this, hφ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      e.symm_apply_apply, hψ, IsLocalization.lift_eq, hr]

end Lift

/-! ### The valuation ring, and the two lifts of (B4) -/

section Data

variable {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)

/-- A valuation with an element of order one has a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_ord_eq_one {ϖ : v.valuationSubring}
    (hϖ : v.ord (ϖ : F) = 1) : IsDiscreteValuationRing v.valuationSubring := by
  have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ by
    rw [h, Valuation.ord_zero] at hϖ
    exact zero_ne_one hϖ
  have hunit : ∀ x : v.valuationSubring, (x : F) ≠ 0 → v.ord (x : F) = 0 → IsUnit x := by
    intro x hx h
    have h1 : v (x : F) = 1 := by
      rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 hx), h, neg_zero, WithZero.exp_zero]
    refine IsUnit.of_mul_eq_one (a := x) ⟨(x : F)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hx))
    change v (x : F)⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  have hirr : Irreducible ϖ := by
    refine ⟨fun h ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨y, hy⟩ := h.exists_right_inv
      have hy' : (ϖ : F) * (y : F) = 1 := congrArg Subtype.val hy
      have hy0 : (y : F) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hy'; exact zero_ne_one hy'
      have := congrArg v.ord hy'
      rw [Valuation.ord_mul v (v.ne_zero_iff.2 hϖ0) (v.ne_zero_iff.2 hy0), hϖ, Valuation.ord_one]
        at this
      have := (le_one_iff_zero_le_ord v hy0).1 y.2
      omega
    · have hab' : (ϖ : F) = (a : F) * b := congrArg Subtype.val hab
      have ha : (a : F) ≠ 0 := fun h ↦ hϖ0 (by rw [hab', h, zero_mul])
      have hb : (b : F) ≠ 0 := fun h ↦ hϖ0 (by rw [hab', h, mul_zero])
      have := congrArg v.ord hab'
      rw [Valuation.ord_mul v (v.ne_zero_iff.2 ha) (v.ne_zero_iff.2 hb), hϖ] at this
      have ha' := (le_one_iff_zero_le_ord v ha).1 a.2
      have hb' := (le_one_iff_zero_le_ord v hb).1 b.2
      rcases (show v.ord (a : F) = 0 ∨ v.ord (b : F) = 0 by omega) with h | h
      exacts [Or.inl (hunit a ha h), Or.inr (hunit b hb h)]
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖ, hirr, fun {x} hx ↦ ?_⟩
  have hx0 : (x : F) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((le_one_iff_zero_le_ord v hx0).1 x.2)
  have hpow : (ϖ : F) ^ n ≠ 0 := pow_ne_zero _ hϖ0
  have hq0 : (x : F) / (ϖ : F) ^ n ≠ 0 := div_ne_zero hx0 hpow
  have hq : v.ord ((x : F) / (ϖ : F) ^ n) = 0 := by
    rw [ord_div v hx0 hpow, Valuation.ord_pow, hϖ, hn]
    simp
  have hq1 : v ((x : F) / (ϖ : F) ^ n) ≤ 1 := (le_one_iff_zero_le_ord v hq0).2 hq.ge
  obtain ⟨y, hy⟩ := hunit ⟨_, hq1⟩ hq0 hq
  refine ⟨n, y, Subtype.ext ?_⟩
  change (ϖ : F) ^ n * ((y : v.valuationSubring) : F) = x
  rw [hy]
  exact mul_div_cancel₀ _ hpow

/-- The reduction `O[T] → κ[T]`. -/
abbrev resPoly : v.valuationSubring[X] →+* (IsLocalRing.ResidueField v.valuationSubring)[X] :=
  mapRingHom (IsLocalRing.residue v.valuationSubring)

/-- The inclusion `O[T] → F[T]`. -/
abbrev fracPoly : v.valuationSubring[X] →+* F[X] :=
  mapRingHom (algebraMap v.valuationSubring F)

theorem fracPoly_injective : Function.Injective (fracPoly v) :=
  map_injective _ (IsFractionRing.injective v.valuationSubring F)

theorem resPoly_surjective : Function.Surjective (resPoly v) :=
  map_surjective _ IsLocalRing.residue_surjective

/-- `O[T] → F(T)`, the map for the valuation `v[T]`. -/
def gaussEv : v.valuationSubring[X] →+* RatFunc F :=
  (algebraMap F[X] (RatFunc F)).comp (fracPoly v)

/-- `O[T] → κ(T)`. -/
def gaussRed : v.valuationSubring[X] →+* RatFunc (IsLocalRing.ResidueField v.valuationSubring) :=
  (algebraMap _ _).comp (resPoly v)

/-- `O[T] → F[T]/P`. -/
def pointEv (Pm : MonicIrreducible F) :
    v.valuationSubring[X] →+* IsLocalRing.ResidueField Pm.valuation.valuationSubring :=
  Pm.residueHom.comp (fracPoly v)

/-- `O[T] → κ[T]/Q`. -/
def pointRed (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) :
    v.valuationSubring[X] →+* IsLocalRing.ResidueField Q.valuation.valuationSubring :=
  Q.residueHom.comp (resPoly v)

variable {v} {ϖ : v.valuationSubring} (hϖ : v.ord (ϖ : F) = 1)

include hϖ

/-- `ϖ` divides `a ∈ O[T]` exactly when `a` vanishes mod `ϖ`. -/
theorem C_uniformizer_dvd_iff (a : v.valuationSubring[X]) : C ϖ ∣ a ↔ resPoly v a = 0 := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hirr : Irreducible ϖ := by
    have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ by
      rw [h, Valuation.ord_zero] at hϖ
      exact zero_ne_one hϖ
    refine IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ
      (fun h ↦ hϖ0 (by rw [h]; rfl)) ?_
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [Ideal.mem_span_singleton]
      rcases eq_or_ne (x : F) 0 with h0 | h0
      · rw [show x = 0 from Subtype.ext h0]
        exact dvd_zero _
      have hlt := (Valuation.mem_maximalIdeal_iff F v).1 hx
      have hord : 0 < v.ord (x : F) := by
        rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 h0), ← WithZero.exp_zero,
          WithZero.exp_lt_exp] at hlt
        omega
      have hq : v ((x : F) / (ϖ : F)) ≤ 1 := by
        refine (le_one_iff_zero_le_ord v (div_ne_zero h0 hϖ0)).2 ?_
        rw [ord_div v h0 hϖ0, hϖ]
        omega
      exact ⟨⟨_, hq⟩, Subtype.ext (mul_div_cancel₀ _ hϖ0).symm⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine (Valuation.mem_maximalIdeal_iff F v).2 ?_
      rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 hϖ0), hϖ, ← WithZero.exp_zero,
        WithZero.exp_lt_exp]
      omega
  have hm : ∀ b : v.valuationSubring, ϖ ∣ b ↔ IsLocalRing.residue v.valuationSubring b = 0 := by
    intro b
    rw [IsLocalRing.residue_eq_zero_iff, hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have e : ∀ i, ϖ ∣ a.coeff i ↔ (resPoly v a).coeff i = 0 := fun i ↦ by
    rw [hm, coe_mapRingHom, coeff_map]
  rw [C_dvd_iff_dvd_coeff]
  refine ⟨fun h ↦ ?_, fun h i ↦ (e i).2 (by rw [h, coeff_zero])⟩
  ext i
  rw [(e i).1 (h i), coeff_zero]

omit hϖ in
/-- Clearing denominators: `d f ∈ O[T]` for some `d ≠ 0`. -/
theorem exists_fracPoly_eq (f : F[X]) : ∃ (a : v.valuationSubring[X]) (d : v.valuationSubring),
    (d : F) ≠ 0 ∧ fracPoly v a = C (d : F) * f := by
  obtain ⟨d, hd, h⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors v.valuationSubring) f
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors v.valuationSubring) f, d,
    fun h0 ↦ nonZeroDivisors.ne_zero hd (Subtype.ext h0), ?_⟩
  rw [coe_mapRingHom, h, Algebra.smul_def]
  rfl

/-- **Gauss's lemma** over `O`: `P` with `P ≠ 0` mod `ϖ` divides `a` in `O[T]` if `d a = P b`. -/
theorem dvd_of_C_mul_eq {P a b : v.valuationSubring[X]} (hP : resPoly v P ≠ 0)
    {d : v.valuationSubring} (hd : d ≠ 0) (h : C d * a = P * b) : P ∣ a := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hϖ0 : ϖ ≠ 0 := fun h ↦ by
    rw [h] at hϖ
    change v.ord (0 : F) = 1 at hϖ
    rw [Valuation.ord_zero] at hϖ
    exact zero_ne_one hϖ
  have hirr : Irreducible ϖ := by
    refine ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
    · have h1 := (C_uniformizer_dvd_iff hϖ 1).1 (isUnit_C.2 hu).dvd
      rw [map_one] at h1
      exact one_ne_zero h1
    · by_contra hc
      rw [not_or] at hc
      have hx : ϖ ∣ x := by
        refine C_dvd_iff_dvd_coeff ϖ (C x) |>.1 ((C_uniformizer_dvd_iff hϖ _).2 ?_) 0 |>.trans ?_
        · rw [coe_mapRingHom, map_C, (IsLocalRing.residue_eq_zero_iff x).2 hc.1, map_zero]
        · rw [coeff_C_zero]
      have hy : ϖ ∣ y := by
        refine C_dvd_iff_dvd_coeff ϖ (C y) |>.1 ((C_uniformizer_dvd_iff hϖ _).2 ?_) 0 |>.trans ?_
        · rw [coe_mapRingHom, map_C, (IsLocalRing.residue_eq_zero_iff y).2 hc.2, map_zero]
        · rw [coeff_C_zero]
      have h2 : ϖ * ϖ ∣ ϖ * 1 := by
        rw [mul_one]
        conv_rhs => rw [hxy]
        exact mul_dvd_mul hx hy
      have h3 := (C_uniformizer_dvd_iff hϖ (C 1)).1
        (by rw [map_one]; exact (isUnit_C.2 (isUnit_of_dvd_one
          ((mul_dvd_mul_iff_left hϖ0).1 h2))).dvd)
      rw [map_one, map_one] at h3
      exact one_ne_zero h3
  obtain ⟨k, c, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hirr
  induction k generalizing b with
  | zero =>
    rw [pow_zero, mul_one] at h
    refine ⟨C ((c⁻¹ : v.valuationSubringˣ) : v.valuationSubring) * b, ?_⟩
    have := congrArg (C ((c⁻¹ : v.valuationSubringˣ) : v.valuationSubring) * ·) h
    simp only [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at this
    rw [this]
    ring
  | succ k ih =>
    have hb : C ϖ ∣ b := by
      refine (C_uniformizer_dvd_iff hϖ _).2 ((mul_eq_zero.1 ?_).resolve_left hP)
      rw [← map_mul, ← h, ← (C_uniformizer_dvd_iff hϖ _), pow_succ, ← mul_assoc, C_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨b', rfl⟩ := hb
    refine ih (b := b') (mul_ne_zero c.ne_zero (pow_ne_zero _ hϖ0)) ?_
    refine mul_left_cancel₀ (C_ne_zero.2 hϖ0) ?_
    rw [pow_succ] at h
    simp only [C_mul] at h ⊢
    linear_combination h

/-! ### The lift for `v[T]` -/

/-- **The valuation `v[T]`** of `F(T)`, with its residue field in `κ(T)`: it exists. -/
theorem exists_isLift_gauss : ∃ (u : Valuation (RatFunc F) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring)),
    IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hinj : Function.Injective (gaussEv v) :=
    (RatFunc.algebraMap_injective F).comp (fracPoly_injective v)
  have hϖ0 : ϖ ≠ 0 := fun h ↦ by
    rw [h] at hϖ
    change v.ord (0 : F) = 1 at hϖ
    rw [Valuation.ord_zero] at hϖ
    exact zero_ne_one hϖ
  have hres : IsLocalRing.residue v.valuationSubring ϖ = 0 := by
    have := (C_uniformizer_dvd_iff hϖ (C ϖ)).1 dvd_rfl
    rwa [coe_mapRingHom, map_C, C_eq_zero] at this
  refine exists_isLift (gaussEv v) (gaussRed v) (C ϖ) (fun a ha ↦ ?_)
    ((map_ne_zero_iff _ hinj).2 (C_ne_zero.2 hϖ0)) ?_ (fun r ↦ ?_) fun a ha ↦ ?_
  · rw [(map_eq_zero_iff _ hinj).1 ha, map_zero]
  · change algebraMap _ _ (resPoly v (C ϖ)) = 0
    rw [coe_mapRingHom, map_C, hres, map_zero, map_zero]
  · obtain ⟨a, d, hd, ha⟩ := exists_fracPoly_eq (v := v) r.num
    obtain ⟨b, e, he, hb⟩ := exists_fracPoly_eq (v := v) r.denom
    have hed : ∀ x : v.valuationSubring, fracPoly v (C x) = C (x : F) := fun x ↦ by
      rw [coe_mapRingHom, map_C]
      rfl
    have h1 : fracPoly v (a * C e) = C ((d : F) * e) * r.num := by
      rw [map_mul, ha, hed, C_mul]
      ring
    have h2 : fracPoly v (b * C d) = C ((d : F) * e) * r.denom := by
      rw [map_mul, hb, hed, C_mul]
      ring
    have hc : algebraMap F[X] (RatFunc F) (C ((d : F) * e)) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 (C_ne_zero.2 (mul_ne_zero hd he))
    have hden := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 r.denom_ne_zero
    refine ⟨a * C e, b * C d, ?_, ?_⟩
    · change algebraMap _ _ (fracPoly v (b * C d)) ≠ 0
      rw [h2, map_mul]
      exact mul_ne_zero hc hden
    · change r = algebraMap _ _ (fracPoly v (a * C e)) / algebraMap _ _ (fracPoly v (b * C d))
      rw [h1, h2, map_mul (algebraMap F[X] (RatFunc F)) _ r.num,
        map_mul (algebraMap F[X] (RatFunc F)) _ r.denom, mul_div_mul_left _ _ hc,
        RatFunc.num_div_denom]
  · change algebraMap _ _ (resPoly v a) = 0 at ha
    rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      ← C_uniformizer_dvd_iff hϖ] at ha
    obtain ⟨b, rfl⟩ := ha
    refine ⟨1, b, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul, map_mul]⟩

omit hϖ in
/-- In `O[T]`, a multiple of `ϖ` is one in the form that `IsLift` asks for. -/
theorem hmax_gauss (hϖ : v.ord (ϖ : F) = 1) (a : v.valuationSubring[X]) (ha : gaussRed v a = 0) :
    ∃ s b, gaussRed v s ≠ 0 ∧ gaussEv v s * gaussEv v a = gaussEv v (C ϖ) * gaussEv v b := by
  change algebraMap _ _ (resPoly v a) = 0 at ha
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective _), ← C_uniformizer_dvd_iff hϖ] at ha
  obtain ⟨b, rfl⟩ := ha
  exact ⟨1, b, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul, map_mul]⟩

omit hϖ in
theorem hfrac_gauss (r : RatFunc F) : ∃ a b : v.valuationSubring[X],
    gaussEv v b ≠ 0 ∧ r = gaussEv v a / gaussEv v b := by
  obtain ⟨a, d, hd, ha⟩ := exists_fracPoly_eq (v := v) r.num
  obtain ⟨b, e, he, hb⟩ := exists_fracPoly_eq (v := v) r.denom
  have hed : ∀ x : v.valuationSubring, fracPoly v (C x) = C (x : F) := fun x ↦ by
    rw [coe_mapRingHom, map_C]
    rfl
  have h1 : fracPoly v (a * C e) = C ((d : F) * e) * r.num := by
    rw [map_mul, ha, hed, C_mul]
    ring
  have h2 : fracPoly v (b * C d) = C ((d : F) * e) * r.denom := by
    rw [map_mul, hb, hed, C_mul]
    ring
  have hc : algebraMap F[X] (RatFunc F) (C ((d : F) * e)) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 (C_ne_zero.2 (mul_ne_zero hd he))
  have hden := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 r.denom_ne_zero
  refine ⟨a * C e, b * C d, ?_, ?_⟩
  · change algebraMap _ _ (fracPoly v (b * C d)) ≠ 0
    rw [h2, map_mul]
    exact mul_ne_zero hc hden
  · change r = algebraMap _ _ (fracPoly v (a * C e)) / algebraMap _ _ (fracPoly v (b * C d))
    rw [h1, h2, map_mul (algebraMap F[X] (RatFunc F)) _ r.num,
        map_mul (algebraMap F[X] (RatFunc F)) _ r.denom, mul_div_mul_left _ _ hc,
        RatFunc.num_div_denom]

/-! ### The lift for a point of the divisor of `P` -/

section Point

variable {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}
  (hP : fracPoly v P = C c * Pm.1) (hprim : resPoly v P ≠ 0)

include hP hprim

omit hϖ in
theorem leading_ne_zero : c ≠ 0 := fun h ↦ by
  rw [h, map_zero, zero_mul] at hP
  rw [(map_eq_zero_iff _ (fracPoly_injective v)).1 hP, map_zero] at hprim
  exact hprim rfl

omit hϖ in
theorem natDegree_eq_of_fracPoly : P.natDegree = Pm.1.natDegree := by
  have := congrArg natDegree hP
  rwa [coe_mapRingHom, natDegree_map_eq_of_injective (IsFractionRing.injective _ F),
    natDegree_C_mul (leading_ne_zero hP hprim)] at this

omit hϖ hprim in
theorem pointEv_primitive : pointEv v Pm P = 0 := by
  change Pm.residueHom (fracPoly v P) = 0
  rw [hP, map_mul, (Pm.residueHom_eq_zero_iff (Pm : F[X])).2 dvd_rfl, mul_zero]

omit hϖ in
/-- `P` has order one at the point `Pm` of the generic fibre. -/
theorem ord_gaussEv_primitive : Pm.valuation.ord (gaussEv v P) = 1 := by
  have hc := leading_ne_zero hP hprim
  have hC : algebraMap F[X] (RatFunc F) (C c) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 (C_ne_zero.2 hc)
  change Pm.valuation.ord (algebraMap F[X] (RatFunc F) (fracPoly v P)) = 1
  have h0 : Pm.valuation.ord (algebraMap F[X] (RatFunc F) (C c)) = 0 :=
    Pm.ord_algebraMap_eq_zero (Pm.not_dvd_of_natDegree_lt (C_ne_zero.2 hc)
      (by rw [natDegree_C]; exact Pm.natDegree_pos))
  have h1 : Pm.valuation.ord (algebraMap F[X] (RatFunc F) Pm.1) = 1 := Pm.ord_unit
  rw [hP, map_mul, Valuation.ord_mul _ (Pm.valuation.ne_zero_iff.2 hC)
    (Pm.valuation.ne_zero_iff.2 (show algebraMap F[X] (RatFunc F) Pm.1 ≠ 0 from Pm.unit.ne_zero)),
    h0, h1, zero_add]

/-- **The kernel of `O[T] → F[T]/P` is `(P)`.** -/
theorem dvd_of_pointEv_eq_zero {a : v.valuationSubring[X]} (ha : pointEv v Pm a = 0) : P ∣ a := by
  change Pm.residueHom (fracPoly v a) = 0 at ha
  obtain ⟨h, hh⟩ := (Pm.residueHom_eq_zero_iff _).1 ha
  have hc := leading_ne_zero hP hprim
  obtain ⟨b, d, hd, hb⟩ := exists_fracPoly_eq (v := v) (C c⁻¹ * h)
  refine dvd_of_C_mul_eq hϖ hprim (b := b) (d := d) (fun h0 ↦ hd (by rw [h0]; rfl))
    (fracPoly_injective v ?_)
  have e : fracPoly v (C d) = C (d : F) := by
    rw [coe_mapRingHom, map_C]
    rfl
  rw [map_mul, map_mul, e, hh, hP, hb]
  have : C c * C c⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  linear_combination -(C (d : F) * (Pm : F[X]) * h) * this

omit hϖ hP hprim in
theorem pointEv_C (x : v.valuationSubring) (hx : (x : F) ≠ 0) : pointEv v Pm (C x) ≠ 0 := by
  change Pm.residueHom (fracPoly v (C x)) ≠ 0
  have e : fracPoly v (C x) = C (x : F) := by
    rw [coe_mapRingHom, map_C]
    rfl
  rw [e, Ne, Pm.residueHom_eq_zero_iff]
  exact Pm.not_dvd_of_natDegree_lt (C_ne_zero.2 hx) (by rw [natDegree_C]; exact Pm.natDegree_pos)

omit hϖ hP hprim in
theorem hfrac_point (r : IsLocalRing.ResidueField Pm.valuation.valuationSubring) :
    ∃ a b : v.valuationSubring[X], pointEv v Pm b ≠ 0 ∧ r = pointEv v Pm a / pointEv v Pm b := by
  obtain ⟨f, rfl⟩ := Pm.residueHom_surjective r
  obtain ⟨a, d, hd, ha⟩ := exists_fracPoly_eq (v := v) f
  have h := pointEv_C (Pm := Pm) d hd
  refine ⟨a, C d, h, (eq_div_iff h).2 ?_⟩
  change _ * Pm.residueHom (fracPoly v (C d)) = Pm.residueHom (fracPoly v a)
  have e : fracPoly v (C d) = C (d : F) := by
    rw [coe_mapRingHom, map_C]
    rfl
  rw [ha, e, map_mul, mul_comm]

variable {Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)}
  {R : (IsLocalRing.ResidueField v.valuationSubring)[X]}
  (hPQ : resPoly v P = Q.1 * R) (hQR : ¬ Q.1 ∣ R)

include hPQ hQR

omit hϖ hP hprim hQR in
theorem hker_point {a : v.valuationSubring[X]} (ha : P ∣ a) : pointRed v Q a = 0 := by
  obtain ⟨b, rfl⟩ := ha
  change Q.residueHom (resPoly v (P * b)) = 0
  rw [map_mul, hPQ, map_mul, map_mul, (Q.residueHom_eq_zero_iff (Q : _[X])).2 dvd_rfl, zero_mul,
    zero_mul]

omit hprim in
theorem hmax_point (a : v.valuationSubring[X]) (ha : pointRed v Q a = 0) :
    ∃ s b, pointRed v Q s ≠ 0 ∧ pointEv v Pm s * pointEv v Pm a =
      pointEv v Pm (C ϖ) * pointEv v Pm b := by
  change Q.residueHom (resPoly v a) = 0 at ha
  rw [Q.residueHom_eq_zero_iff] at ha
  obtain ⟨a₁, ha₁⟩ := ha
  obtain ⟨s, hs⟩ := resPoly_surjective v R
  obtain ⟨b₁, hb₁⟩ := resPoly_surjective v a₁
  have h0 : resPoly v (s * a - b₁ * P) = 0 := by
    rw [map_sub, map_mul, map_mul, hs, ha₁, hb₁, hPQ]
    ring
  obtain ⟨b, hb⟩ := (C_uniformizer_dvd_iff hϖ _).2 h0
  refine ⟨s, b, ?_, ?_⟩
  · change Q.residueHom (resPoly v s) ≠ 0
    rwa [hs, Ne, Q.residueHom_eq_zero_iff]
  · have := congrArg (pointEv v Pm) hb
    rwa [map_sub, map_mul, map_mul, map_mul, pointEv_primitive hP, mul_zero,
      sub_zero] at this

/-- **The point `Q` of the divisor of `P`**, a simple zero of `P` mod `ϖ`: the local ring
`(O[T]/P)_Q` is a discrete valuation ring with uniformizer `ϖ`, fraction field `F[T]/P` and residue
field `κ[T]/Q`. -/
theorem exists_isLift_point : ∃
    (w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField w.valuationSubring →+*
      IsLocalRing.ResidueField Q.valuation.valuationSubring),
    IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ι := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ by
    rw [h, Valuation.ord_zero] at hϖ
    exact zero_ne_one hϖ
  refine exists_isLift (pointEv v Pm) (pointRed v Q) (C ϖ)
    (fun a ha ↦ hker_point hPQ (dvd_of_pointEv_eq_zero hϖ hP hprim ha))
    (pointEv_C ϖ hϖ0) ?_ hfrac_point (hmax_point hϖ hP hPQ hQR)
  change Q.residueHom (resPoly v (C ϖ)) = 0
  rw [(C_uniformizer_dvd_iff hϖ _).1 dvd_rfl, map_zero]

end Point

end Data

/-! ### The statement -/

namespace ResidueTheory

variable (T : ResidueTheory.{u}) {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)

/-- **`∂_Q ∘ ∂_{v[T]}`** on the classes of `F(T)`: the residue at `v[T]` (given by a lift `(u, ι)`,
uniformizer `ϖ`), followed by the residue at the closed point `Q` of `κ(T)`. -/
def gaussBoundary {ϖ : v.valuationSubring} {u : Valuation (RatFunc F) ℤᵐ⁰}
    {ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
    (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) {k m n : ℤ}
    (h₁ : m + 1 = n) (h₂ : k + 1 = m) :
    T.obj (RatFunc F) n →+ T.obj (IsLocalRing.ResidueField Q.valuation.valuationSubring) k :=
  (T.residue Q.valuation Q.unit Q.ord_unit h₂).comp
    ((T.map ι m).comp (T.residue u hu.uniformizer hu.ord_uniformizer h₁))

/-- **Morel's axiom (B4)** for the valuation `v` (Theorem 2.27): see the head of the file. -/
structure B4At : Prop where
  /-- (i): `∂_Q^{ϖ,P} = 0` if `Q` does not divide `P` mod `ϖ`. -/
  boundary_eq_zero : ∀ (ϖ : v.valuationSubring) (P : v.valuationSubring[X])
    (Pm : MonicIrreducible F) (c : F), v.ord (ϖ : F) = 1 → fracPoly v P = C c * Pm.1 →
    resPoly v P ≠ 0 → ∀ (u : Valuation (RatFunc F) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring))
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
    (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)), ¬ Q.1 ∣ resPoly v P →
    ∀ (k m n : ℤ) (h₁ : m + 1 = n) (h₂ : k + 1 = m) (x : T.obj (RatFunc F) n),
    (∀ P' : MonicIrreducible F, P' ≠ Pm → T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) →
    T.gaussBoundary v hu Q h₁ h₂ x = 0
  /-- (ii): `∂_Q^{ϖ,P} = -⟨-R̄⟩ ∂_Q^ϖ` if `P = Q R` mod `ϖ` with `Q ∤ R`. -/
  boundary_eq_neg : ∀ (ϖ : v.valuationSubring) (P : v.valuationSubring[X])
    (Pm : MonicIrreducible F) (c : F), v.ord (ϖ : F) = 1 → fracPoly v P = C c * Pm.1 →
    resPoly v P ≠ 0 → ∀ (u : Valuation (RatFunc F) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring))
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
    (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
    (R : (IsLocalRing.ResidueField v.valuationSubring)[X]), resPoly v P = Q.1 * R → ¬ Q.1 ∣ R →
    ∀ (w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰)
    (ιw : IsLocalRing.ResidueField w.valuationSubring →+*
      IsLocalRing.ResidueField Q.valuation.valuationSubring)
    (hw : IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ιw)
    (a : (IsLocalRing.ResidueField Q.valuation.valuationSubring)ˣ),
    (a : IsLocalRing.ResidueField Q.valuation.valuationSubring) = Q.residueHom R →
    ∀ (p : (RatFunc F)ˣ) (hp : Pm.valuation.ord (p : RatFunc F) = 1),
    (p : RatFunc F) = gaussEv v P →
    ∀ (k m n : ℤ) (h₁ : m + 1 = n) (h₂ : k + 1 = m) (x : T.obj (RatFunc F) n),
    (∀ P' : MonicIrreducible F, P' ≠ Pm → T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) →
    T.gaussBoundary v hu Q h₁ h₂ x =
      -T.act (-a) (T.map ιw k (T.residue w hw.uniformizer hw.ord_uniformizer h₂
        (T.residue Pm.valuation p hp h₁ x)))

/-- **Morel's axiom (B4)**: for every discrete valuation of every field. -/
def B4 : Prop := ∀ (F : Type u) [Field F] (v : Valuation F ℤᵐ⁰), T.B4At v

end ResidueTheory

end AtlasOfSpheres

end
