import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittExactSequence
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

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

## Generality

`IsLift` and its lemmas are about any ring `R` with maps into fields `L` and `K` and any valuation
of `L`; the polynomial lemmas are about any discrete valuation of any field `F`. The statement
`ResidueTheory.B4` is for any `ResidueTheory`; the atlas uses it for Milnor–Witt and Milnor
K-theory.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: axiom (B4), p. 50; Theorem 2.27, p. 77;
diagram (1.3). The notion `IsLift` and the proofs are ours.
-/

universe u

open TauCeti Polynomial

open scoped WithZero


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

/-- The uniformizer `ϖ` of a lift has non-zero image `ev ϖ`. -/
theorem ev_uniformizer_ne_zero : ev ϖ ≠ 0 := fun h0 ↦ by
  have := h.ord_eq_one
  rw [h0, Valuation.ord_zero] at this
  exact zero_ne_one this

/-- `ev ϖ` as a unit of `L`. -/
def uniformizer : Lˣ := Units.mk0 (ev ϖ) h.ev_uniformizer_ne_zero

/-- The uniformizer `ev ϖ` of a lift has order one for `u`. -/
theorem ord_uniformizer : u.ord (h.uniformizer : L) = 1 := h.ord_eq_one

/-- The uniformizer of a lift, as an element of `L`, is `ev ϖ`. -/
theorem coe_uniformizer : (h.uniformizer : L) = ev ϖ := rfl

/-- An element whose reduction is not zero is a unit for `u`. -/
theorem valuation_ev_eq_one {a : R} (ha : red a ≠ 0) : u (ev a) = 1 := by
  refine le_antisymm (h.le_one a) (not_lt.1 fun hlt ↦ ha ?_)
  rw [← h.map_residue a, (IsLocalRing.residue_eq_zero_iff _).2, map_zero]
  rwa [Valuation.mem_maximalIdeal_iff]

/-- An element with non-zero reduction has non-zero image under `ev`. -/
theorem ev_ne_zero {a : R} (ha : red a ≠ 0) : ev a ≠ 0 := fun h0 ↦ by
  have := h.valuation_ev_eq_one ha
  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- An element with non-zero reduction has order zero for `u`. -/
theorem ord_ev_eq_zero {a : R} (ha : red a ≠ 0) : u.ord (ev a) = 0 :=
  Valuation.ord_eq_zero_of_eq_one (h.valuation_ev_eq_one ha)

/-- An element with zero reduction has value less than one for `u`. -/
theorem valuation_ev_lt_one {a : R} (ha : red a = 0) : u (ev a) < 1 := by
  rw [← h.map_residue a, map_eq_zero, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff] at ha
  exact ha

/-- A non-zero value `ev a` has non-negative order. -/
theorem ord_ev_nonneg {a : R} (ha : ev a ≠ 0) : 0 ≤ u.ord (ev a) :=
  (Valuation.le_one_iff_zero_le_ord u ha).1 (h.le_one a)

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
  rw [Valuation.ord_div u ha hb, o₁, o₂, zpow_sub₀ hπ, zpow_natCast, zpow_natCast, map_mul, map_mul,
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
  have hord : u.ord (x : L) = 0 :=
    Valuation.ord_eq_zero_of_eq_one (le_antisymm x.property (not_lt.1 hlt))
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

/-- **Lifts over a discrete valuation ring** `A` with fraction field `L`: the valuation of `A`,
and its residue field mapped to `K` by `φ`. -/
theorem exists_isLift_of_isDiscreteValuationRing {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra A L] [IsFractionRing A L] (φ : A →+* K) [IsLocalHom φ]
    (f : R →+* A) {ϖ : R} (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {f ϖ}) :
    ∃ (u : Valuation L ℤᵐ⁰) (ι : IsLocalRing.ResidueField u.valuationSubring →+* K),
      IsLift ((algebraMap A L).comp f) (φ.comp f) ϖ u ι := by
  set P := IsDiscreteValuationRing.maximalIdeal A
  let e := IsDiscreteValuationRing.equivValuationSubring (A := A) (K := L)
  have hϖ0 : f ϖ ≠ 0 := fun h ↦ IsDiscreteValuationRing.not_a_field A (by rw [hϖ, h]; simp)
  have : IsLocalHom (φ.comp e.symm.toRingHom) :=
    ⟨fun y hy ↦ (MulEquiv.isUnit_map e.symm).1 (isUnit_of_map_unit φ _ hy)⟩
  refine ⟨P.valuation L, IsLocalRing.ResidueField.lift (φ.comp e.symm.toRingHom), ?_,
    fun a ↦ P.valuation_le_one _, fun a ↦ ?_⟩
  · rw [RingHom.comp_apply, Valuation.ord_def,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton P hϖ0 hϖ, WithZero.log_exp, neg_neg]
  · rw [IsLocalRing.ResidueField.lift_residue_apply]
    exact congrArg φ (e.symm_apply_apply (f a))

/-- If `ker red` is generated by `ϖ` up to elements that `red` does not kill, `ϖ` generates the
maximal ideal of the localization there. -/
theorem maximalIdeal_localization_ker (red : R →+* K) [(RingHom.ker red).IsPrime] {ϖ : R}
    (hϖ : red ϖ = 0) (hmax : ∀ a, red a = 0 → ∃ s b, red s ≠ 0 ∧ s * a = ϖ * b) :
    IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker red)) =
      Ideal.span {algebraMap R _ ϖ} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker red)]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_) ?_
  · obtain ⟨s, b, hs, e⟩ := hmax a ha
    have hs' : IsUnit (algebraMap R (Localization.AtPrime (RingHom.ker red)) s) :=
      IsLocalization.map_units _ (⟨s, hs⟩ : (RingHom.ker red).primeCompl)
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← hs'.dvd_mul_left, ← map_mul, e, map_mul]
    exact dvd_mul_right _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hϖ

/-- Lifts exist if `L` is the fraction field of `R`. -/
theorem exists_isLift_of_isFractionRing [IsDomain R] [IsNoetherianRing R] [Algebra R L]
    [IsFractionRing R L] (red : R →+* K) {ϖ : R} (hϖ0 : ϖ ≠ 0) (hϖ : red ϖ = 0)
    (hmax : ∀ a, red a = 0 → ∃ s b, red s ≠ 0 ∧ s * a = ϖ * b) :
    ∃ (u : Valuation L ℤᵐ⁰) (ι : IsLocalRing.ResidueField u.valuationSubring →+* K),
      IsLift (algebraMap R L) red ϖ u ι := by
  have : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  set M := (RingHom.ker red).primeCompl
  set A := Localization.AtPrime (RingHom.ker red)
  have hM : M ≤ nonZeroDivisors R := (RingHom.ker red).primeCompl_le_nonZeroDivisors
  let : Algebra A L := IsLocalization.localizationAlgebraOfSubmonoidLe A L M (nonZeroDivisors R) hM
  have : IsScalarTower R A L :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A L M (nonZeroDivisors R) hM
  have : IsDomain A := IsLocalization.isDomain_localization hM
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing M A inferInstance
  have : IsFractionRing A L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M A L
  have hm : IsLocalRing.maximalIdeal A = Ideal.span {algebraMap R A ϖ} :=
    maximalIdeal_localization_ker red hϖ hmax
  have hfield : ¬ IsField A := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (IsLocalization.injective A hM)).2 hϖ0
  have hprinc : (IsLocalRing.maximalIdeal A).IsPrincipal := ⟨_, hm⟩
  have : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hfield).out 5 1).1 hprinc
  -- `red` extends to the localization
  have hunit : ∀ s : M, IsUnit (red s) := fun s ↦ isUnit_iff_ne_zero.2 s.property
  let φ : A →+* K := IsLocalization.lift hunit
  have : IsLocalHom φ := ⟨fun y hy ↦ by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    refine (IsLocalization.AtPrime.isUnit_mk'_iff A (RingHom.ker red) a s).2 fun ha ↦
      hy.ne_zero ?_
    rw [IsLocalization.lift_mk', RingHom.mem_ker.1 ha, zero_mul]⟩
  have h := exists_isLift_of_isDiscreteValuationRing (L := L) φ (algebraMap R A) hm
  rwa [← IsScalarTower.algebraMap_eq, IsLocalization.lift_comp] at h

/-- **Lifts exist**: for `R` noetherian, `L` the fraction field of `ev R`, and `ker red` generated
by `ϖ` after localizing at it. The valuation ring is that localization. -/
theorem exists_isLift [IsNoetherianRing R] (ev : R →+* L) (red : R →+* K) (ϖ : R)
    (hker : ∀ a, ev a = 0 → red a = 0) (hϖ : ev ϖ ≠ 0) (hϖred : red ϖ = 0)
    (hfrac : ∀ r : L, ∃ a b, ev b ≠ 0 ∧ r = ev a / ev b)
    (hmax : ∀ a, red a = 0 → ∃ s b, red s ≠ 0 ∧ ev s * ev a = ev ϖ * ev b) :
    ∃ (u : Valuation L ℤᵐ⁰) (ι : IsLocalRing.ResidueField u.valuationSubring →+* K),
      IsLift ev red ϖ u ι := by
  have : IsNoetherianRing ev.range :=
    isNoetherianRing_of_surjective R _ ev.rangeRestrict ev.rangeRestrict_surjective
  have : IsFractionRing ev.range L := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := hfrac z
    exact ⟨ev.rangeRestrict a, ev.rangeRestrict b, rfl⟩
  have hk : RingHom.ker ev.rangeRestrict ≤ RingHom.ker red := fun a ha ↦
    RingHom.mem_ker.2 (hker a (congrArg Subtype.val (RingHom.mem_ker.1 ha)))
  let red' : ev.range →+* K :=
    ev.rangeRestrict.liftOfSurjective ev.rangeRestrict_surjective ⟨red, hk⟩
  have hr : ∀ a, red' (ev.rangeRestrict a) = red a :=
    ev.rangeRestrict.liftOfRightInverse_comp_apply _ _ ⟨red, hk⟩
  obtain ⟨u, ι, h⟩ := exists_isLift_of_isFractionRing (L := L) red' (ϖ := ev.rangeRestrict ϖ)
    (fun h ↦ hϖ (congrArg Subtype.val h)) (by rw [hr, hϖred]) fun a ha ↦ by
      obtain ⟨a, rfl⟩ := ev.rangeRestrict_surjective a
      obtain ⟨s, b, hs, e⟩ := hmax a (by rwa [hr] at ha)
      exact ⟨ev.rangeRestrict s, ev.rangeRestrict b, by rwa [hr],
        Subtype.ext e⟩
  exact ⟨u, ι, h.ord_eq_one, fun a ↦ h.le_one (ev.rangeRestrict a),
    fun a ↦ (h.map_residue _).trans (hr a)⟩

end Lift

/-! ### The valuation ring, and the two lifts of (B4) -/

section Data

variable {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)

/-- An element of order one has the value `exp (-1)`. -/
theorem map_eq_exp_neg_one_of_ord_eq_one {x : F} (hx : v.ord x = 1) :
    v x = WithZero.exp (-1) := by
  rw [← hx]
  exact v.valuation_eq_exp_neg_ord (v.valuation_ne_zero_of_ord_ne_zero (hx ▸ one_ne_zero))

variable {v} in
/-- An element of order one in the valuation ring is non-zero. -/
theorem uniformizer_ne_zero {ϖ : v.valuationSubring} (hϖ : v.ord (ϖ : F) = 1) : ϖ ≠ 0 :=
  fun h ↦ by simp [h] at hϖ

variable {v} in
/-- `uniformizer_ne_zero` in the field `F`. -/
theorem coe_uniformizer_ne_zero {ϖ : v.valuationSubring} (hϖ : v.ord (ϖ : F) = 1) :
    (ϖ : F) ≠ 0 :=
  fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)

/-- A valuation with an element of order one has a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_ord_eq_one {ϖ : v.valuationSubring}
    (hϖ : v.ord (ϖ : F) = 1) : IsDiscreteValuationRing v.valuationSubring :=
  v.valuationSubring_isDiscreteValuationRing_of_surjective
    (v.surjective_of_map_eq_exp_neg_one (map_eq_exp_neg_one_of_ord_eq_one v hϖ))

/-- An element of order one generates the maximal ideal of the valuation ring. -/
theorem maximalIdeal_eq_span_of_ord_eq_one {ϖ : v.valuationSubring} (hϖ : v.ord (ϖ : F) = 1) :
    IsLocalRing.maximalIdeal v.valuationSubring = Ideal.span {ϖ} :=
  v.maximalIdeal_eq_span_of_map_eq_exp_neg_one (map_eq_exp_neg_one_of_ord_eq_one v hϖ)

/-- An element of order one is irreducible in the valuation ring. -/
theorem irreducible_of_ord_eq_one {ϖ : v.valuationSubring} (hϖ : v.ord (ϖ : F) = 1) :
    Irreducible ϖ :=
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ (uniformizer_ne_zero hϖ)
    (maximalIdeal_eq_span_of_ord_eq_one v hϖ)

/-- The reduction `O[T] → κ[T]`. -/
abbrev resPoly : v.valuationSubring[X] →+* (IsLocalRing.ResidueField v.valuationSubring)[X] :=
  mapRingHom (IsLocalRing.residue v.valuationSubring)

/-- The inclusion `O[T] → F[T]`. -/
abbrev fracPoly : v.valuationSubring[X] →+* F[X] :=
  mapRingHom (algebraMap v.valuationSubring F)

/-- The inclusion `O[T] → F[T]` is injective. -/
theorem fracPoly_injective : Function.Injective (fracPoly v) :=
  map_injective _ (IsFractionRing.injective v.valuationSubring F)

/-- The reduction `O[T] → κ[T]` is surjective. -/
theorem resPoly_surjective : Function.Surjective (resPoly v) :=
  map_surjective _ IsLocalRing.residue_surjective

/-- `O[T] → F(T)`, the map for the valuation `v[T]`. -/
def gaussEv : v.valuationSubring[X] →+* RatFunc F :=
  (algebraMap F[X] (RatFunc F)).comp (fracPoly v)

/-- The map `O[T] → F(T)` is injective. -/
theorem gaussEv_injective : Function.Injective (gaussEv v) :=
  (RatFunc.algebraMap_injective F).comp (fracPoly_injective v)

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

variable {v}

/-- The inclusion `O[T] → F[T]` sends the constant `a` to the constant `a`. -/
theorem fracPoly_C (a : v.valuationSubring) : fracPoly v (C a) = C (a : F) := by
  rw [coe_mapRingHom, map_C]
  rfl

/-- The reduction `O[T] → κ[T]` sends the constant `a` to its residue. -/
theorem resPoly_C (a : v.valuationSubring) :
    resPoly v (C a) = C (IsLocalRing.residue v.valuationSubring a) := by
  rw [coe_mapRingHom, map_C]

/-- The map `O[T] → F(T)` sends the constant `a` to the constant `a`. -/
theorem gaussEv_C (a : v.valuationSubring) : gaussEv v (C a) = RatFunc.C (a : F) := by
  change algebraMap F[X] (RatFunc F) (fracPoly v (C a)) = _
  rw [fracPoly_C, RatFunc.algebraMap_C]

/-- The map `O[T] → κ(T)` sends the constant `a` to the constant given by its residue. -/
theorem gaussRed_C (a : v.valuationSubring) :
    gaussRed v (C a) = RatFunc.C (IsLocalRing.residue v.valuationSubring a) := by
  change algebraMap _ _ (resPoly v (C a)) = _
  rw [resPoly_C, RatFunc.algebraMap_C]

variable {ϖ : v.valuationSubring} (hϖ : v.ord (ϖ : F) = 1)

include hϖ

/-- `ϖ` divides `a ∈ O[T]` exactly when `a` vanishes mod `ϖ`. -/
theorem C_uniformizer_dvd_iff (a : v.valuationSubring[X]) : C ϖ ∣ a ↔ resPoly v a = 0 := by
  rw [← RingHom.mem_ker, ker_mapRingHom, IsLocalRing.ker_residue,
    maximalIdeal_eq_span_of_ord_eq_one v hϖ, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]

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

omit hϖ in
/-- A polynomial of degree less than that of `Pm` does not vanish in `F[T]/Pm`. -/
theorem pointEv_ne_zero_of_natDegree_lt {Pm : MonicIrreducible F} {G : v.valuationSubring[X]}
    (hG : G ≠ 0) (h : G.natDegree < Pm.val.natDegree) : pointEv v Pm G ≠ 0 := fun h0 ↦
  Pm.not_dvd_of_natDegree_lt ((map_ne_zero_iff _ (fracPoly_injective v)).2 hG)
    (natDegree_map_le.trans_lt h) ((Pm.residueHom_eq_zero_iff _).1 h0)

/-- **Gauss's lemma** over `O`: `P` with `P ≠ 0` mod `ϖ` divides `a` in `O[T]` if `d a = P b`. -/
theorem dvd_of_C_mul_eq {P a b : v.valuationSubring[X]} (hP : resPoly v P ≠ 0)
    {d : v.valuationSubring} (hd : d ≠ 0) (h : C d * a = P * b) : P ∣ a := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  obtain ⟨k, c, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd
    (irreducible_of_ord_eq_one v hϖ)
  have hp : Prime (C ϖ : v.valuationSubring[X]) :=
    prime_C_iff.2 (irreducible_of_ord_eq_one v hϖ).prime
  rw [C_mul, C_pow] at h
  obtain ⟨b', rfl⟩ := hp.pow_dvd_of_dvd_mul_left k (mt (C_uniformizer_dvd_iff hϖ P).1 hP)
    (h ▸ (dvd_mul_left _ _).mul_right _)
  refine (isUnit_C.2 c.isUnit).dvd_mul_left.1 ⟨b', mul_left_cancel₀ (pow_ne_zero k hp.ne_zero) ?_⟩
  linear_combination h

/-! ### The lift for `v[T]` -/

omit hϖ in
/-- In `O[T]`, a multiple of `ϖ` is one in the form that `IsLift` asks for. -/
theorem hmax_gauss (hϖ : v.ord (ϖ : F) = 1) (a : v.valuationSubring[X]) (ha : gaussRed v a = 0) :
    ∃ s b, gaussRed v s ≠ 0 ∧ gaussEv v s * gaussEv v a = gaussEv v (C ϖ) * gaussEv v b := by
  change algebraMap _ _ (resPoly v a) = 0 at ha
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective _), ← C_uniformizer_dvd_iff hϖ] at ha
  obtain ⟨b, rfl⟩ := ha
  exact ⟨1, b, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul, map_mul]⟩

omit hϖ in
/-- Every element of `F(T)` is a quotient `gaussEv a / gaussEv b` with `b ≠ 0`. -/
theorem hfrac_gauss (r : RatFunc F) : ∃ a b : v.valuationSubring[X],
    gaussEv v b ≠ 0 ∧ r = gaussEv v a / gaussEv v b := by
  obtain ⟨a, d, hd, ha⟩ := exists_fracPoly_eq (v := v) r.num
  obtain ⟨b, e, he, hb⟩ := exists_fracPoly_eq (v := v) r.denom
  have h1 : fracPoly v (a * C e) = C ((d : F) * e) * r.num := by
    rw [map_mul, ha, fracPoly_C, C_mul]
    ring
  have h2 : fracPoly v (b * C d) = C ((d : F) * e) * r.denom := by
    rw [map_mul, hb, fracPoly_C, C_mul]
    ring
  have hc : algebraMap F[X] (RatFunc F) (C ((d : F) * e)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.2 (mul_ne_zero hd he))
  have hden := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  refine ⟨a * C e, b * C d, ?_, ?_⟩
  · change algebraMap _ _ (fracPoly v (b * C d)) ≠ 0
    rw [h2, map_mul]
    exact mul_ne_zero hc hden
  · change r = algebraMap _ _ (fracPoly v (a * C e)) / algebraMap _ _ (fracPoly v (b * C d))
    rw [h1, h2, map_mul (algebraMap F[X] (RatFunc F)) _ r.num,
        map_mul (algebraMap F[X] (RatFunc F)) _ r.denom, mul_div_mul_left _ _ hc,
        RatFunc.num_div_denom]

/-- **The valuation `v[T]`** of `F(T)`, with its residue field in `κ(T)`: it exists. -/
theorem exists_isLift_gauss : ∃ (u : Valuation (RatFunc F) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring)),
    IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hinj := gaussEv_injective v
  refine exists_isLift (gaussEv v) (gaussRed v) (C ϖ)
    (fun a ha ↦ by rw [(map_eq_zero_iff _ hinj).1 ha, map_zero])
    ((map_ne_zero_iff _ hinj).2 (C_ne_zero.2 (uniformizer_ne_zero hϖ))) ?_ hfrac_gauss
    (hmax_gauss hϖ)
  change algebraMap _ _ (resPoly v (C ϖ)) = 0
  rw [(C_uniformizer_dvd_iff hϖ _).1 dvd_rfl, map_zero]

omit hϖ in
/-- The residue field of `v[T]` is `κ(v)(T)`: `ι` is onto. -/
theorem IsLift.gauss_surjective {u : Valuation (RatFunc F) ℤᵐ⁰}
    {ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι) : Function.Surjective ι := by
  intro z
  have hred : ∀ p : (IsLocalRing.ResidueField v.valuationSubring)[X],
      algebraMap _ (RatFunc _) p ∈ ι.fieldRange := fun p ↦ by
    obtain ⟨a, rfl⟩ := resPoly_surjective v p
    exact ⟨_, hu.map_residue a⟩
  change z ∈ ι.fieldRange
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hred _) (hred _)

/-! ### The lift for a point of the divisor of `P` -/

section Point

variable {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}
  (hP : fracPoly v P = C c * Pm.val) (hprim : resPoly v P ≠ 0)

include hP hprim

omit hϖ in
/-- The constant `c` with `P = c · Pm` over `F` is non-zero. -/
theorem leading_ne_zero : c ≠ 0 := fun h ↦ by
  rw [h, map_zero, zero_mul] at hP
  rw [(map_eq_zero_iff _ (fracPoly_injective v)).1 hP, map_zero] at hprim
  exact hprim rfl

omit hϖ in
/-- `P` and `Pm` have the same degree. -/
theorem natDegree_eq_of_fracPoly : P.natDegree = Pm.val.natDegree := by
  have := congrArg natDegree hP
  rwa [coe_mapRingHom, natDegree_map_eq_of_injective (IsFractionRing.injective _ F),
    natDegree_C_mul (leading_ne_zero hP hprim)] at this

omit hϖ hprim in
/-- `P` maps to zero in `F[T]/Pm`. -/
theorem pointEv_primitive : pointEv v Pm P = 0 := by
  change Pm.residueHom (fracPoly v P) = 0
  rw [hP, map_mul, (Pm.residueHom_eq_zero_iff (Pm : F[X])).2 dvd_rfl, mul_zero]

omit hϖ in
/-- `P` has order one at the point `Pm` of the generic fibre. -/
theorem ord_gaussEv_primitive : Pm.valuation.ord (gaussEv v P) = 1 := by
  have hc := leading_ne_zero hP hprim
  have hC : algebraMap F[X] (RatFunc F) (C c) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (C_ne_zero.2 hc)
  change Pm.valuation.ord (algebraMap F[X] (RatFunc F) (fracPoly v P)) = 1
  have h0 : Pm.valuation.ord (algebraMap F[X] (RatFunc F) (C c)) = 0 := by
    rw [RatFunc.algebraMap_C]
    exact Valuation.ord_eq_zero_of_eq_one (Pm.valuation_C hc)
  have h1 : Pm.valuation.ord (algebraMap F[X] (RatFunc F) Pm.val) = 1 := Pm.ord_unit
  rw [hP, map_mul, Valuation.ord_mul _ (Pm.valuation.ne_zero_iff.2 hC)
    (Pm.valuation.ne_zero_iff.2 (show algebraMap F[X] (RatFunc F) Pm.val ≠ 0 from Pm.unit.ne_zero)),
    h0, h1, zero_add]

/-- **The kernel of `O[T] → F[T]/P` is `(P)`.** -/
theorem dvd_of_pointEv_eq_zero {a : v.valuationSubring[X]} (ha : pointEv v Pm a = 0) : P ∣ a := by
  change Pm.residueHom (fracPoly v a) = 0 at ha
  obtain ⟨h, hh⟩ := (Pm.residueHom_eq_zero_iff _).1 ha
  have hc := leading_ne_zero hP hprim
  obtain ⟨b, d, hd, hb⟩ := exists_fracPoly_eq (v := v) (C c⁻¹ * h)
  refine dvd_of_C_mul_eq hϖ hprim (b := b) (d := d) (fun h0 ↦ hd (by rw [h0]; rfl))
    (fracPoly_injective v ?_)
  rw [map_mul, map_mul, fracPoly_C, hh, hP, hb]
  have : C c * C c⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  linear_combination -(C (d : F) * (Pm : F[X]) * h) * this

omit hϖ hP hprim in
/-- A non-zero constant of `O` stays non-zero in `F[T]/Pm`. -/
theorem pointEv_C (x : v.valuationSubring) (hx : (x : F) ≠ 0) : pointEv v Pm (C x) ≠ 0 := by
  change Pm.residueHom (fracPoly v (C x)) ≠ 0
  rw [fracPoly_C, Ne, Pm.residueHom_eq_zero_iff]
  exact Pm.not_dvd_of_natDegree_lt (C_ne_zero.2 hx) (by rw [natDegree_C]; exact Pm.natDegree_pos)

omit hϖ hP hprim in
/-- Every element of `F[T]/Pm` is a quotient of images of elements of `O[T]`. -/
theorem hfrac_point (r : IsLocalRing.ResidueField Pm.valuation.valuationSubring) :
    ∃ a b : v.valuationSubring[X], pointEv v Pm b ≠ 0 ∧ r = pointEv v Pm a / pointEv v Pm b := by
  obtain ⟨f, rfl⟩ := Pm.residueHom_surjective r
  obtain ⟨a, d, hd, ha⟩ := exists_fracPoly_eq (v := v) f
  have h := pointEv_C (Pm := Pm) d hd
  refine ⟨a, C d, h, (eq_div_iff h).2 ?_⟩
  change _ * Pm.residueHom (fracPoly v (C d)) = Pm.residueHom (fracPoly v a)
  rw [ha, fracPoly_C, map_mul, mul_comm]

variable {Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)}
  {R : (IsLocalRing.ResidueField v.valuationSubring)[X]}
  (hPQ : resPoly v P = Q.val * R) (hQR : ¬ Q.val ∣ R)

include hPQ hQR

omit hϖ hP hprim hQR in
/-- A multiple of `P` has zero image in `κ[T]/Q`. -/
theorem hker_point {a : v.valuationSubring[X]} (ha : P ∣ a) : pointRed v Q a = 0 := by
  obtain ⟨b, rfl⟩ := ha
  change Q.residueHom (resPoly v (P * b)) = 0
  rw [map_mul, hPQ, map_mul, map_mul, (Q.residueHom_eq_zero_iff (Q : _[X])).2 dvd_rfl, zero_mul,
    zero_mul]

omit hprim in
/-- An element of `O[T]` with zero image in `κ[T]/Q` is `ϖ`-divisible after multiplication by an
element of non-zero image: the hypothesis `hmax` of `IsLift` for the lift at the point. -/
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
  have hϖ0 := coe_uniformizer_ne_zero hϖ
  refine exists_isLift (pointEv v Pm) (pointRed v Q) (C ϖ)
    (fun a ha ↦ hker_point hPQ (dvd_of_pointEv_eq_zero hϖ hP hprim ha))
    (pointEv_C ϖ hϖ0) ?_ hfrac_point (hmax_point hϖ hP hPQ hQR)
  change Q.residueHom (resPoly v (C ϖ)) = 0
  rw [(C_uniformizer_dvd_iff hϖ _).1 dvd_rfl, map_zero]

omit hϖ hP hprim hPQ hQR in
/-- The residue field of the point `Q` of the divisor of `P` is `κ[T]/Q`: `ι` is onto. -/
theorem IsLift.point_surjective
    {w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰}
    {ι : IsLocalRing.ResidueField w.valuationSubring →+*
      IsLocalRing.ResidueField Q.valuation.valuationSubring}
    (hw : IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ι) : Function.Surjective ι := by
  intro y
  obtain ⟨f, rfl⟩ := Q.residueHom_surjective y
  obtain ⟨b, rfl⟩ := resPoly_surjective v f
  exact ⟨_, hw.map_residue b⟩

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
    (Pm : MonicIrreducible F) (c : F), v.ord (ϖ : F) = 1 → fracPoly v P = C c * Pm.val →
    resPoly v P ≠ 0 → ∀ (u : Valuation (RatFunc F) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring))
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
    (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)), ¬ Q.val ∣ resPoly v P →
    ∀ (k m n : ℤ) (h₁ : m + 1 = n) (h₂ : k + 1 = m) (x : T.obj (RatFunc F) n),
    (∀ P' : MonicIrreducible F, P' ≠ Pm → T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) →
    T.gaussBoundary v hu Q h₁ h₂ x = 0
  /-- (ii): `∂_Q^{ϖ,P} = -⟨-R̄⟩ ∂_Q^ϖ` if `P = Q R` mod `ϖ` with `Q ∤ R`. -/
  boundary_eq_neg : ∀ (ϖ : v.valuationSubring) (P : v.valuationSubring[X])
    (Pm : MonicIrreducible F) (c : F), v.ord (ϖ : F) = 1 → fracPoly v P = C c * Pm.val →
    resPoly v P ≠ 0 → ∀ (u : Valuation (RatFunc F) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring))
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
    (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
    (R : (IsLocalRing.ResidueField v.valuationSubring)[X]), resPoly v P = Q.val * R → ¬ Q.val ∣ R →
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
