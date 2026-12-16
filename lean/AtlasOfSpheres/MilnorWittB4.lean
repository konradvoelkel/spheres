import AtlasOfSpheres.MorelB4Generation
import AtlasOfSpheres.MorelB4Reduction
import AtlasOfSpheres.MilnorExactSequenceHA
import AtlasOfSpheres.MilnorWittToMilnor

/-!
# Axiom (B4) for Milnor–Witt and Milnor K-theory (Morel, Theorem 2.27)

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`milnorWittResidueTheory.B4` is **Morel's Theorem 2.27** (*`𝔸¹`-algebraic topology over a
field*, manuscript, p. 77) for every discrete valuation of every field, in every characteristic;
`milnorResidueTheory.B4` follows from it through `K^{MW}_* → K^M_*`, the quotient by `η`
(Lemma 2.32 and Example 2.33, p. 84). Both are theorems; the property is `ResidueTheory.B4` of
`MorelB4.lean`.

The proof for an infinite residue field follows Morel's pp. 78–80: induction on `deg P`,
generators of `K^{MW}_*(F[T]/P)` (Lemma 2.28), and a computation of the residues of
`[P] [G₂] ⋯` and `[P] [ϖ] [G₂] ⋯`. Where he finds a correction term in the filtration `L_{d-1}`,
the term here is any family of classes with the right residues, by (HA). The reduction to infinite
residue fields is `MorelB4Reduction.lean`.
-/

universe u

open TauCeti Polynomial

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

namespace MilnorWittK

/-! ### The computation of `∂_Q ∘ ∂_{v[T]}` -/

section Boundary

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  {u : Valuation (RatFunc F) ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
  (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))

/-- `∂_Q ∘ ∂_{v[T]}` on `K^{MW}_*(F(T))`, all degrees at once. -/
def mwBoundary : MilnorWittK (RatFunc F) →+
    MilnorWittK (IsLocalRing.ResidueField Q.valuation.valuationSubring) :=
  (morelResidue Q.valuation Q.unit Q.ord_unit).comp
    ((map ι).toAddMonoidHom.comp (morelResidue u hu.uniformizer hu.ord_uniformizer))

theorem mwBoundary_apply (x : MilnorWittK (RatFunc F)) :
    mwBoundary hu Q x = morelResidue Q.valuation Q.unit Q.ord_unit
      (map ι (morelResidue u hu.uniformizer hu.ord_uniformizer x)) :=
  rfl

/-- The symbols of the polynomials of degree less than `d` that `Q` does not divide, in
`F(T)`. -/
def gaussUnits (d : ℕ) : Set (RatFunc F)ˣ :=
  {g | ∃ G : v.valuationSubring[X], G.natDegree < d ∧ ¬ Q.1 ∣ resPoly v G ∧
    (g : RatFunc F) = gaussEv v G}

/-- The same polynomials in `F[T]/P`. -/
def pointUnits (Pm : MonicIrreducible F) (d : ℕ) :
    Set (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ :=
  {z | ∃ G : v.valuationSubring[X], G.natDegree < d ∧ ¬ Q.1 ∣ resPoly v G ∧
    (z : IsLocalRing.ResidueField Pm.valuation.valuationSubring) = pointEv v Pm G}

/-- The points of the generic fibre of degree less than `d` whose closure misses `Q`. -/
def IsGood (d : ℕ) (P' : MonicIrreducible F) : Prop :=
  ∃ (P'' : v.valuationSubring[X]) (c : F), fracPoly v P'' = C c * P'.1 ∧ resPoly v P'' ≠ 0 ∧
    P''.natDegree < d ∧ ¬ Q.1 ∣ resPoly v P''

/-- A constant unit of `F(T)`. -/
private theorem ord_algebraMap_C_eq_zero (P' : MonicIrreducible F) {a : F} (ha : a ≠ 0) :
    P'.valuation.ord (algebraMap F[X] (RatFunc F) (C a)) = 0 :=
  P'.ord_algebraMap_eq_zero (P'.not_dvd_of_natDegree_lt (C_ne_zero.2 ha)
    (by rw [natDegree_C]; exact P'.natDegree_pos))

variable (hϖ : v.ord (ϖ : F) = 1)

include hϖ

/-- At a point that is not good, the polynomials of `gaussUnits` are units. -/
theorem ord_eq_zero_of_not_isGood {d : ℕ} {P' : MonicIrreducible F} (h : ¬ IsGood Q d P')
    {g : (RatFunc F)ˣ} (hg : g ∈ gaussUnits Q d) : P'.valuation.ord (g : RatFunc F) = 0 := by
  obtain ⟨G, hGd, hQG, e⟩ := hg
  have hG : resPoly v G ≠ 0 := fun h0 ↦ hQG (by rw [h0]; exact dvd_zero _)
  rw [e]
  refine P'.ord_algebraMap_eq_zero (p := fracPoly v G) fun hd ↦ h ?_
  -- the primitive polynomial of `P'`
  obtain ⟨a, d₀, hd₀, ha⟩ := exists_fracPoly_eq (v := v) P'.1
  have ha0 : a ≠ 0 := fun h0 ↦ mul_ne_zero (C_ne_zero.2 hd₀) P'.2.2.ne_zero
    (by rw [← ha, h0, map_zero])
  obtain ⟨k, P'', hP'', -, ek⟩ := exists_eq_C_pow_mul hϖ ha0
  have hϖ0 : (ϖ : F) ≠ 0 := fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0)
  set c : F := ((ϖ : F) ^ k)⁻¹ * d₀ with hc
  have hfr : fracPoly v P'' = C c * P'.1 := by
    have h1 : fracPoly v a = C ((ϖ : F) ^ k) * fracPoly v P'' := by
      rw [ek, map_mul, map_pow]
      rw [coe_mapRingHom, Polynomial.map_C, ← C_pow]
      rfl
    have h2 : (C ((ϖ : F) ^ k) : F[X]) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ hϖ0)
    refine mul_left_cancel₀ h2 ?_
    rw [← h1, ha, hc, ← mul_assoc, ← C_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hϖ0)]
  have hdvd : P'' ∣ G := by
    obtain ⟨h₀, hh⟩ := hd
    obtain ⟨b, e₀, he₀, hb⟩ := exists_fracPoly_eq (v := v) (C c⁻¹ * h₀)
    have hc0 := leading_ne_zero hfr hP''
    refine dvd_of_C_mul_eq hϖ hP'' (b := b) (d := e₀) (fun h0 ↦ he₀ (by rw [h0]; rfl))
      (fracPoly_injective v ?_)
    have e₁ : fracPoly v (C e₀) = C (e₀ : F) := by
      rw [coe_mapRingHom, Polynomial.map_C]
      rfl
    rw [map_mul, map_mul, e₁, hh, hfr, hb]
    have : C c * C c⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
    linear_combination -(C (e₀ : F) * (P' : F[X]) * h₀) * this
  refine ⟨P'', c, hfr, hP'', ?_, fun hQ ↦ hQG (hQ.trans (_root_.map_dvd (resPoly v) hdvd))⟩
  rw [natDegree_eq_of_fracPoly hfr hP'']
  have h0 : fracPoly v G ≠ 0 := (map_ne_zero_iff _ (fracPoly_injective v)).2
    fun h0 ↦ hG (by rw [h0, map_zero])
  exact lt_of_le_of_lt ((natDegree_le_of_dvd hd h0).trans natDegree_map_le) hGd

/-- The induction hypothesis of Theorem 2.27: (i) for the points of degree less than `d`. -/
def VanishesBelow (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι) (d : ℕ) : Prop :=
  ∀ P' : MonicIrreducible F, IsGood Q d P' → ∀ x : MilnorWittK (RatFunc F),
    (∀ R : MonicIrreducible F, R ≠ P' → morelResidue R.valuation R.unit R.ord_unit x = 0) →
    mwBoundary hu Q x = 0

omit hϖ in
/-- `∂_Q ∘ ∂_{v[T]}` vanishes on the constants. -/
theorem mwBoundary_map_C (hϖ : v.ord (ϖ : F) = 1) (x : MilnorWittK F) :
    mwBoundary hu Q (map RatFunc.C x) = 0 := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hϖ0 : (ϖ : F) ≠ 0 := fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0)
  set π : Fˣ := Units.mk0 (ϖ : F) hϖ0 with hπ
  set A : Set Fˣ := {a | v.ord (a : F) = 0} with hA
  have h1 : (-1 : Fˣ) ∈ A := by
    change v.ord ((-1 : Fˣ) : F) = 0
    rw [Units.val_neg, v.ord_neg, Units.val_one, v.ord_one]
  have hgen : Subgroup.closure (insert π A) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun a ↦ ?_
    have h : a * (π ^ v.ord (a : F))⁻¹ ∈ A := by
      change v.ord ((a * (π ^ v.ord (a : F))⁻¹ : Fˣ) : F) = 0
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
        Valuation.ord_mul v (v.ne_zero_iff.2 a.ne_zero)
          (v.ne_zero_iff.2 (inv_ne_zero (zpow_ne_zero _ π.ne_zero))), Valuation.ord_inv,
        Valuation.ord_zpow, show v.ord (π : F) = 1 from hϖ, mul_one, add_neg_cancel]
    have := mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem π h))
      (zpow_mem (Subgroup.subset_closure (Set.mem_insert π A)) (v.ord (a : F)))
    rwa [inv_mul_cancel_right] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_add_sym_mul h1 hgen x
  -- constant units of `O` are units for `v[T]`, with residues in the constants of `κ(T)`
  set B : Set (RatFunc F)ˣ := Units.map (RatFunc.C (K := F) : F →* RatFunc F) '' A with hB
  have hmapC : ∀ y ∈ symSubring A, map RatFunc.C y ∈ symSubring B := fun y hy ↦ by
    have key : symSubring A ≤ (symSubring B).comap (map RatFunc.C) := by
      refine Subring.closure_le.2 (Set.insert_subset ?_ ?_)
      · change map RatFunc.C (eta F) ∈ symSubring B
        rw [map_eta]
        exact eta_mem_symSubring B
      · rintro _ ⟨c, hc, rfl⟩
        change map RatFunc.C (sym c) ∈ symSubring B
        rw [map_sym]
        exact sym_mem_symSubring (Set.mem_image_of_mem _ hc)
    exact key hy
  have hBc : ∀ g ∈ B, ∃ c : v.valuationSubring, (g : RatFunc F) = gaussEv v (C c) ∧
      IsLocalRing.residue v.valuationSubring c ≠ 0 := by
    rintro _ ⟨c, hc, rfl⟩
    have h1 : v (c : F) = 1 := by
      rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 c.ne_zero), hc, neg_zero,
        WithZero.exp_zero]
    refine ⟨⟨c, h1.le⟩, ?_, fun h0 ↦ ?_⟩
    · change RatFunc.C (c : F) = algebraMap F[X] (RatFunc F) (fracPoly v (C ⟨(c : F), h1.le⟩))
      rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
      rfl
    · rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h0
      exact h0.ne h1
  have hred : ∀ c : v.valuationSubring, gaussRed v (C c) =
      RatFunc.C (IsLocalRing.residue v.valuationSubring c) := fun c ↦ by
    change algebraMap _ _ (resPoly v (C c)) = _
    rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
  have hBu : ∀ g ∈ B, u.ord (g : RatFunc F) = 0 := fun g hg ↦ by
    obtain ⟨c, e, hc⟩ := hBc g hg
    rw [e]
    exact hu.ord_ev_eq_zero (by rw [hred]; exact (_root_.map_ne_zero _).2 hc)
  set D : Set (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ :=
    {z | Q.valuation.ord (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = 0} with hD
  have hsp : ∀ y ∈ symSubring B, map ι
      (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer y) ∈ symSubring D := by
    intro y hy
    have key : symSubring B ≤ (symSubring D).comap ((map ι).comp
        (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer)) := by
      refine Subring.closure_le.2 (Set.insert_subset ?_ ?_)
      · change map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (eta _)) ∈
          symSubring D
        rw [milnorWittSpecialization_apply, milnorWittTheta_eta, SerreExt.fst_C, map_eta]
        exact eta_mem_symSubring D
      · rintro _ ⟨g, hg, rfl⟩
        change map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (sym g)) ∈
          symSubring D
        rw [milnorWittSpecialization_apply,
          milnorWittTheta_sym_of_ord_eq_zero _ _ _ (hBu g hg), SerreExt.fst_C, map_sym]
        refine sym_mem_symSubring ?_
        obtain ⟨c, e, hc⟩ := hBc g hg
        have hc' : RatFunc.C (IsLocalRing.residue v.valuationSubring c) ≠ 0 :=
          (_root_.map_ne_zero _).2 hc
        have key : ι (u.unitPartResidue hu.uniformizer hu.ord_uniformizer g) =
            RatFunc.C (IsLocalRing.residue v.valuationSubring c) := by
          rw [coe_unitPartResidue_of_ord_eq_zero u _ _ (hBu g hg) ⟨gaussEv v (C c), hu.le_one _⟩
            e.symm, hu.map_residue, hred]
        change Q.valuation.ord (ι (u.unitPartResidue hu.uniformizer hu.ord_uniformizer g)) = 0
        rw [key, ← RatFunc.algebraMap_C]
        exact ord_algebraMap_C_eq_zero Q hc
    exact key hy
  have hDu : ∀ z ∈ D, Q.valuation.ord (z : RatFunc _) = 0 := fun _ h ↦ h
  have hb' := hmapC b hb
  have e₁ : morelResidue u hu.uniformizer hu.ord_uniformizer (map RatFunc.C a) = 0 :=
    morelResidue_eq_zero_of_mem_symSubring _ _ _ hBu (hmapC a ha)
  have e₂ : morelResidue u hu.uniformizer hu.ord_uniformizer (map RatFunc.C (sym π * b)) =
      milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (map RatFunc.C b) := by
    have hg : Units.map (RatFunc.C (K := F) : F →* RatFunc F) π = hu.uniformizer := by
      refine Units.ext ?_
      change RatFunc.C (ϖ : F) = algebraMap F[X] (RatFunc F) (fracPoly v (C ϖ))
      rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
      rfl
    rw [map_mul, map_sym, hg]
    exact morelResidue_sym_mul_of_mem_symSubring _ _ _ hBu hb'
  rw [mwBoundary_apply, map_add, map_add, e₁, e₂, zero_add]
  exact morelResidue_eq_zero_of_mem_symSubring _ _ _ hDu (hsp _ hb')

/-- With (HA): `∂_Q ∘ ∂_{v[T]}` vanishes on the classes whose residues vanish at the points that
are not good. -/
theorem mwBoundary_eq_zero_of_isGood {d : ℕ} (ih : VanishesBelow Q hu d)
    {x : MilnorWittK (RatFunc F)}
    (hx : ∀ R : MonicIrreducible F, ¬ IsGood Q d R →
      morelResidue R.valuation R.unit R.ord_unit x = 0) : mwBoundary hu Q x = 0 := by
  classical
  have hfin := finite_setOf_morelResidue_ne_zero x
  -- a class with the residue of `x` at one point only
  have hone : ∀ P' : MonicIrreducible F, ∃ z : MilnorWittK (RatFunc F),
      morelResidue P'.valuation P'.unit P'.ord_unit z =
        morelResidue P'.valuation P'.unit P'.ord_unit x ∧
      ∀ R : MonicIrreducible F, R ≠ P' → morelResidue R.valuation R.unit R.ord_unit z = 0 := by
    intro P'
    obtain ⟨z, hz⟩ := exists_forall_morelResidue_eq
      (fun R : MonicIrreducible F ↦
        if R = P' then morelResidue R.valuation R.unit R.ord_unit x else 0)
      ((Set.finite_singleton P').subset fun R hR ↦ by
        by_contra hc
        exact hR (ite_eq_right hc))
    exact ⟨z, by rw [hz, ite_eq_left rfl], fun R hR ↦ by rw [hz, ite_eq_right hR]⟩
  choose z hz hz0 using hone
  set S := hfin.toFinset with hS
  have hres : ∀ R : MonicIrreducible F, morelResidue R.valuation R.unit R.ord_unit
      (x - ∑ P' ∈ S, z P') = 0 := fun R ↦ by
    rw [map_sub, map_sum]
    by_cases hR : R ∈ S
    · rw [Finset.sum_eq_single_of_mem R hR fun P' _ hP' ↦ hz0 P' R hP'.symm, hz, sub_self]
    · have h0 : morelResidue R.valuation R.unit R.ord_unit x = 0 := by
        by_contra h
        exact hR (hfin.mem_toFinset.2 h)
      rw [h0, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun P' hP' ↦ hz0 P' R fun e ↦ hR (e ▸ hP')
  obtain ⟨c, hc⟩ := mem_range_map_C_of_forall_morelResidue_eq_zero hres
  have e : x = map RatFunc.C c + ∑ P' ∈ S, z P' := by rw [hc, sub_add_cancel]
  rw [e, map_add, mwBoundary_map_C hu Q hϖ, zero_add, map_sum]
  refine Finset.sum_eq_zero fun P' hP' ↦ ih P' ?_ _ (hz0 P')
  by_contra h
  exact hfin.mem_toFinset.1 hP' (hx P' h)

variable [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
  {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}
  (hP : fracPoly v P = C c * Pm.1) (hprim : resPoly v P ≠ 0)

include hP hprim

/-- **The computation of Theorem 2.27.** A map `Ψ` that has the values of `∂_Q ∘ ∂_{v[T]}` on the
classes `[P] b` and `[P] [ϖ] b`, `b` symbols of low degree, computes it on every class whose
residues vanish away from `P`. -/
theorem mwBoundary_eq_apply (hcase : ¬ Q.1 ∣ resPoly v P ∨
      ∃ R, resPoly v P = Q.1 * R ∧ ¬ Q.1 ∣ R)
    (ih : VanishesBelow Q hu P.natDegree)
    (p : (RatFunc F)ˣ) (hp : Pm.valuation.ord (p : RatFunc F) = 1)
    (hpP : (p : RatFunc F) = gaussEv v P)
    (Ψ : MilnorWittK (IsLocalRing.ResidueField Pm.valuation.valuationSubring) →+
      MilnorWittK (IsLocalRing.ResidueField Q.valuation.valuationSubring))
    (π : (RatFunc F)ˣ) (hπ : (π : RatFunc F) = RatFunc.C (ϖ : F))
    (π' : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ)
    (hπ' : (π' : IsLocalRing.ResidueField Pm.valuation.valuationSubring) = pointEv v Pm (C ϖ))
    (H₁ : ∀ b ∈ symSubring (gaussUnits Q P.natDegree), mwBoundary hu Q (sym p * b) =
      Ψ (milnorWittSpecialization Pm.valuation p hp b))
    (H₂ : ∀ b ∈ symSubring (gaussUnits Q P.natDegree), mwBoundary hu Q (sym p * (sym π * b)) =
      Ψ (sym π' * milnorWittSpecialization Pm.valuation p hp b))
    (x : MilnorWittK (RatFunc F))
    (hx : ∀ R : MonicIrreducible F, R ≠ Pm → morelResidue R.valuation R.unit R.ord_unit x = 0) :
    mwBoundary hu Q x = Ψ (morelResidue Pm.valuation p hp x) := by
  classical
  set d := P.natDegree with hdP
  have hPm : d = Pm.1.natDegree := natDegree_eq_of_fracPoly hP hprim
  have hd : 0 < d := hPm ▸ Pm.natDegree_pos
  have hQ : 0 < Q.1.natDegree := Q.natDegree_pos
  have hϖ0 : (ϖ : F) ≠ 0 := fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0)
  have hQconst : ∀ a : v.valuationSubring, IsUnit a → ¬ Q.1 ∣ resPoly v (C a) := fun a ha h ↦ by
    rw [coe_mapRingHom, Polynomial.map_C] at h
    have h0 : C (IsLocalRing.residue v.valuationSubring a) ≠ 0 :=
      C_ne_zero.2 (ha.map _).ne_zero
    have := natDegree_le_of_dvd h h0
    rw [natDegree_C] at this
    omega
  have hPmP : ¬ IsGood Q d Pm := fun ⟨P'', c', h1, h2, h3, _⟩ ↦ by
    rw [natDegree_eq_of_fracPoly h1 h2, ← hPm] at h3
    exact lt_irrefl _ h3
  -- the units at `Pm`
  have hGne : ∀ G : v.valuationSubring[X], ¬ Q.1 ∣ resPoly v G → G ≠ 0 := fun G h h0 ↦
    h (by rw [h0, map_zero]; exact dvd_zero _)
  have hPmev : ∀ G : v.valuationSubring[X], G.natDegree < d → ¬ Q.1 ∣ resPoly v G →
      Pm.valuation.ord (gaussEv v G) = 0 := fun G hGd hQG ↦ by
    refine Pm.ord_algebraMap_eq_zero (p := fracPoly v G) (Pm.not_dvd_of_natDegree_lt
      ((map_ne_zero_iff _ (fracPoly_injective v)).2 (hGne G hQG)) ?_)
    exact lt_of_le_of_lt natDegree_map_le (hPm ▸ hGd)
  have hA : ∀ g ∈ gaussUnits Q d, Pm.valuation.ord (g : RatFunc F) = 0 := by
    rintro g ⟨G, hGd, hQG, e⟩
    rw [e]
    exact hPmev G hGd hQG
  have hπR : ∀ R : MonicIrreducible F, R.valuation.ord (π : RatFunc F) = 0 := fun R ↦ by
    rw [hπ, ← RatFunc.algebraMap_C]
    exact ord_algebraMap_C_eq_zero R hϖ0
  -- the specialization at `Pm` of the symbols
  set sP := milnorWittSpecialization Pm.valuation p hp with hsP
  have hspec : ∀ (g : (RatFunc F)ˣ) (G : v.valuationSubring[X]), (g : RatFunc F) = gaussEv v G →
      Pm.valuation.ord (g : RatFunc F) = 0 →
      ∀ z : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ,
      (z : IsLocalRing.ResidueField Pm.valuation.valuationSubring) = pointEv v Pm G →
      sP (sym g) = sym z := fun g G e h0 z hz ↦
    milnorWittSpecialization_sym_of_coe Pm.valuation p hp
      ⟨gaussEv v G, Pm.valuation_algebraMap_le_one (fracPoly v G)⟩ e.symm h0 z hz
  have hsπ : sP (sym π) = sym π' := by
    refine hspec π (C ϖ) ?_ (hπR Pm) π' hπ'
    rw [hπ]
    change _ = algebraMap F[X] (RatFunc F) (fracPoly v (C ϖ))
    rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
    rfl
  have himage : symSubring (pointUnits Q Pm d) ≤ (symSubring (gaussUnits Q d)).map sP := by
    refine Subring.closure_le.2 (Set.insert_subset
      ⟨eta _, eta_mem_symSubring _, ?_⟩ ?_)
    · rw [hsP, milnorWittSpecialization_apply, milnorWittTheta_eta, SerreExt.fst_C]
    · rintro _ ⟨z, ⟨G, hGd, hQG, e⟩, rfl⟩
      have hg : gaussEv v G ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2
        ((map_ne_zero_iff _ (fracPoly_injective v)).2 (hGne G hQG))
      refine ⟨sym (Units.mk0 _ hg), sym_mem_symSubring ⟨G, hGd, hQG, rfl⟩, ?_⟩
      exact hspec (Units.mk0 (gaussEv v G) hg) G rfl (hPmev G hGd hQG) z e
  -- generators of `K^{MW}_*(F[T]/P)`
  have h1 : (-1 : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ) ∈
      pointUnits Q Pm d := by
    refine ⟨C (-1), by rwa [natDegree_C], hQconst _ isUnit_one.neg, ?_⟩
    rw [map_neg, map_one, map_neg, map_one, Units.val_neg, Units.val_one]
  have hgen : Subgroup.closure (insert π' (pointUnits Q Pm d)) = ⊤ := by
    rw [← closure_lowUnits_eq_top hϖ hP hprim Q hcase]
    refine congrArg _ (Set.ext fun z ↦ ?_)
    rw [Set.mem_insert_iff, or_comm]
    exact or_congr Iff.rfl ⟨fun h ↦ by rw [h]; exact hπ',
      fun h ↦ Units.ext (h.trans hπ'.symm)⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, hy⟩ := exists_eq_add_sym_mul h1 hgen
    (morelResidue Pm.valuation p hp x)
  obtain ⟨a, ha, rfl⟩ := himage ha₀
  obtain ⟨b, hb, rfl⟩ := himage hb₀
  set x₀ := sym p * a + sym p * (sym π * b) with hx₀
  have hmem : ∀ {y : MilnorWittK (RatFunc F)}, y ∈ symSubring (gaussUnits Q d) →
      y ∈ symSubring (insert π (gaussUnits Q d)) := fun h ↦
    symSubring_mono (Set.subset_insert _ _) h
  have hπb : sym π * b ∈ symSubring (insert π (gaussUnits Q d)) :=
    mul_mem (sym_mem_symSubring (Set.mem_insert _ _)) (hmem hb)
  have hA' : ∀ g ∈ insert π (gaussUnits Q d), Pm.valuation.ord (g : RatFunc F) = 0 := by
    intro g hg
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    exacts [hπR Pm, hA g hg]
  have hres : morelResidue Pm.valuation p hp x₀ = morelResidue Pm.valuation p hp x := by
    have e₁ := morelResidue_sym_mul_of_mem_symSubring Pm.valuation p hp hA ha
    have e₂ := morelResidue_sym_mul_of_mem_symSubring Pm.valuation p hp hA' hπb
    rw [hy, hx₀, map_add, e₁, e₂, ← hsP, map_mul, hsπ]
  have hΦ : mwBoundary hu Q x₀ = Ψ (morelResidue Pm.valuation p hp x) := by
    rw [hy, hx₀, map_add, map_add, H₁ a ha, H₂ b hb]
  -- the other residues of `x₀` are at good points
  have hbad : ∀ R : MonicIrreducible F, R ≠ Pm → ¬ IsGood Q d R →
      morelResidue R.valuation R.unit R.ord_unit x₀ = 0 := fun R hR hR' ↦ by
    have hRp : R.valuation.ord (p : RatFunc F) = 0 := by
      have hc := leading_ne_zero hP hprim
      rw [hpP]
      change R.valuation.ord (algebraMap F[X] (RatFunc F) (fracPoly v P)) = 0
      have h1 : algebraMap F[X] (RatFunc F) (C c) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 (C_ne_zero.2 hc)
      have h2 : algebraMap F[X] (RatFunc F) Pm.1 ≠ 0 := Pm.unit.ne_zero
      rw [hP, map_mul, Valuation.ord_mul _ (R.valuation.ne_zero_iff.2 h1)
        (R.valuation.ne_zero_iff.2 h2), ord_algebraMap_C_eq_zero R hc, zero_add]
      exact R.ord_unit_of_ne hR.symm
    set B := insert p (insert π (gaussUnits Q d)) with hB
    have hBo : ∀ g ∈ B, R.valuation.ord (g : RatFunc F) = 0 := by
      intro g hg
      rcases Set.mem_insert_iff.1 hg with rfl | hg
      · exact hRp
      rcases Set.mem_insert_iff.1 hg with rfl | hg
      exacts [hπR R, ord_eq_zero_of_not_isGood Q hϖ hR' hg]
    have hsub : gaussUnits Q d ⊆ B := fun g hg ↦
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
    have hpB : sym p ∈ symSubring B := sym_mem_symSubring (Set.mem_insert _ _)
    refine morelResidue_eq_zero_of_mem_symSubring _ _ _ hBo (add_mem
      (mul_mem hpB (symSubring_mono hsub ha)) (mul_mem hpB (mul_mem
        (sym_mem_symSubring (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (symSubring_mono hsub hb))))
  -- correct `x₀` away from `P`
  obtain ⟨x₁, hx₁⟩ := exists_forall_morelResidue_eq
    (fun R : MonicIrreducible F ↦
      if R = Pm then 0 else morelResidue R.valuation R.unit R.ord_unit x₀)
    ((finite_setOf_morelResidue_ne_zero x₀).subset fun R hR h0 ↦ hR (by
      split
      exacts [rfl, h0]))
  have hx₁0 : mwBoundary hu Q x₁ = 0 := by
    refine mwBoundary_eq_zero_of_isGood hu Q hϖ ih fun R hR ↦ ?_
    rw [hx₁]
    split
    · rfl
    · rename_i h
      exact hbad R h hR
  have hdiff : mwBoundary hu Q (x - (x₀ - x₁)) = 0 := by
    refine mwBoundary_eq_zero_of_isGood hu Q hϖ ih fun R _ ↦ ?_
    rw [map_sub, map_sub, hx₁]
    split
    · rename_i h
      subst R
      rw [sub_zero]
      have h0 : morelResidue Pm.valuation p hp (x - x₀) = 0 := by
        rw [map_sub, hres, sub_self]
      rw [morelResidue_eq_zero_iff] at h0
      have h0' := (morelResidue_eq_zero_iff _ _ _ _).2
        (milnorWittResidue_eq_zero_of_milnorWittResidue_eq_zero Pm.valuation p Pm.unit hp
          Pm.ord_unit h0)
      rwa [map_sub] at h0'
    · rename_i h
      rw [hx R h, sub_self, sub_zero]
  rw [map_sub, map_sub, hx₁0, sub_zero, sub_eq_zero] at hdiff
  rw [hdiff, hΦ]

end Boundary

/-! ### The induction -/

section Theorem

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  {u : Valuation (RatFunc F) ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
  (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))

private theorem gaussRed_ne_zero {G : v.valuationSubring[X]} (h : resPoly v G ≠ 0) :
    gaussRed v G ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 h

private theorem resPoly_ne_zero_of_not_dvd {G : v.valuationSubring[X]}
    (h : ¬ Q.1 ∣ resPoly v G) : resPoly v G ≠ 0 :=
  fun h0 ↦ h (by rw [h0]; exact dvd_zero _)

include hu

theorem ord_eq_zero_of_mem_gaussUnits {d : ℕ} {g : (RatFunc F)ˣ} (hg : g ∈ gaussUnits Q d) :
    u.ord (g : RatFunc F) = 0 := by
  obtain ⟨G, -, hQG, e⟩ := hg
  rw [e]
  exact hu.ord_ev_eq_zero (gaussRed_ne_zero (resPoly_ne_zero_of_not_dvd Q hQG))

/-- The specialization of the symbol of a primitive polynomial at `v[T]` is the symbol of its
reduction. -/
theorem map_specialization_sym_gauss (g : (RatFunc F)ˣ) (G : v.valuationSubring[X])
    (e : (g : RatFunc F) = gaussEv v G) (hG : resPoly v G ≠ 0)
    (z : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ)
    (hz : (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v G) :
    map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (sym g)) = sym z := by
  have h0 : u.ord (g : RatFunc F) = 0 := by
    rw [e]
    exact hu.ord_ev_eq_zero (gaussRed_ne_zero hG)
  rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero _ _ _ h0,
    SerreExt.fst_C, map_sym]
  refine congrArg sym (Units.ext ?_)
  change ι (u.unitPartResidue hu.uniformizer hu.ord_uniformizer g) = z
  rw [coe_unitPartResidue_of_ord_eq_zero u _ _ h0 ⟨gaussEv v G, hu.le_one _⟩ e.symm,
    hu.map_residue, hz]

theorem map_specialization_mem_symSubring {d : ℕ}
    {D : Set (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ}
    (hD : ∀ (z : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ)
      (G : v.valuationSubring[X]), ¬ Q.1 ∣ resPoly v G →
      (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v G → z ∈ D)
    {b : MilnorWittK (RatFunc F)} (hb : b ∈ symSubring (gaussUnits Q d)) :
    map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer b) ∈ symSubring D := by
  have key : symSubring (gaussUnits Q d) ≤ (symSubring D).comap ((map ι).comp
      (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer)) := by
    refine Subring.closure_le.2 (Set.insert_subset ?_ ?_)
    · change map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (eta _)) ∈
        symSubring D
      rw [milnorWittSpecialization_apply, milnorWittTheta_eta, SerreExt.fst_C, map_eta]
      exact eta_mem_symSubring D
    · rintro _ ⟨g, ⟨G, -, hQG, e⟩, rfl⟩
      change map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (sym g)) ∈
        symSubring D
      have hG := resPoly_ne_zero_of_not_dvd Q hQG
      rw [map_specialization_sym_gauss hu g G e hG (Units.mk0 _ (gaussRed_ne_zero hG)) rfl]
      exact sym_mem_symSubring (hD _ G hQG rfl)
  exact key hb

variable {P : v.valuationSubring[X]} {Pm : MonicIrreducible F}
  {w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰}
  {ιw : IsLocalRing.ResidueField w.valuationSubring →+*
    IsLocalRing.ResidueField Q.valuation.valuationSubring}
  (hw : IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ιw)

include hw

omit hu in
private theorem ord_eq_zero_of_mem_pointUnits {d : ℕ}
    {z : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ}
    (hz : z ∈ pointUnits Q Pm d) : w.ord (z : _) = 0 := by
  obtain ⟨G, -, hQG, e⟩ := hz
  rw [e]
  refine hw.ord_ev_eq_zero fun h ↦ hQG ?_
  exact (Q.residueHom_eq_zero_iff _).1 h

/-- The two ways from `F(T)` to `κ(Q)` agree on symbols of low degree. -/
theorem map_specialization_specialization (hPm : P.natDegree = Pm.1.natDegree)
    (p : (RatFunc F)ˣ) (hp : Pm.valuation.ord (p : RatFunc F) = 1)
    {b : MilnorWittK (RatFunc F)} (hb : b ∈ symSubring (gaussUnits Q P.natDegree)) :
    milnorWittSpecialization Pm.valuation p hp b ∈ symSubring (pointUnits Q Pm P.natDegree) ∧
    map ιw (milnorWittSpecialization w hw.uniformizer hw.ord_uniformizer
        (milnorWittSpecialization Pm.valuation p hp b)) =
      milnorWittSpecialization Q.valuation Q.unit Q.ord_unit
        (map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer b)) := by
  set sP := milnorWittSpecialization Pm.valuation p hp with hsP
  set sw := milnorWittSpecialization w hw.uniformizer hw.ord_uniformizer with hsw
  set su := milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer with hsu
  set sQ := milnorWittSpecialization Q.valuation Q.unit Q.ord_unit with hsQ
  have heta : ∀ {L : Type u} [Field L] (w' : Valuation L ℤᵐ⁰) (t : Lˣ)
      (ht : w'.ord (t : L) = 1), milnorWittSpecialization w' t ht (eta L) = eta _ := by
    intro L _ w' t ht
    rw [milnorWittSpecialization_apply, milnorWittTheta_eta, SerreExt.fst_C]
  have key : symSubring (gaussUnits Q P.natDegree) ≤
      (symSubring (pointUnits Q Pm P.natDegree)).comap sP ⊓
        ((map ιw).comp (sw.comp sP)).eqLocus (sQ.comp ((map ι).comp su)) := by
    refine Subring.closure_le.2 (Set.insert_subset ⟨?_, ?_⟩ ?_)
    · change sP (eta _) ∈ symSubring (pointUnits Q Pm P.natDegree)
      rw [hsP, heta]
      exact eta_mem_symSubring _
    · change map ιw (sw (sP (eta _))) = sQ (map ι (su (eta _)))
      rw [hsP, hsw, hsu, hsQ, heta, heta, heta, map_eta, map_eta, heta]
    · rintro _ ⟨g, ⟨G, hGd, hQG, e⟩, rfl⟩
      have hG := resPoly_ne_zero_of_not_dvd Q hQG
      have hG0 : G ≠ 0 := fun h ↦ hG (by rw [h, map_zero])
      have hg0 : Pm.valuation.ord (g : RatFunc F) = 0 := by
        rw [e]
        refine Pm.ord_algebraMap_eq_zero (p := fracPoly v G) (Pm.not_dvd_of_natDegree_lt
          ((map_ne_zero_iff _ (fracPoly_injective v)).2 hG0) ?_)
        exact lt_of_le_of_lt natDegree_map_le (hPm ▸ hGd)
      have hred : pointRed v Q G ≠ 0 := fun h ↦ hQG ((Q.residueHom_eq_zero_iff _).1 h)
      have hev : pointEv v Pm G ≠ 0 := fun h ↦ by
        refine hred ?_
        have := hw.map_residue G
        rw [← this]
        have e0 : (⟨pointEv v Pm G, hw.le_one G⟩ : w.valuationSubring) = 0 := Subtype.ext h
        rw [e0, map_zero, map_zero]
      set z := Units.mk0 _ hev with hz
      have h1 : sP (sym g) = sym z := milnorWittSpecialization_sym_of_coe Pm.valuation p hp
        ⟨gaussEv v G, Pm.valuation_algebraMap_le_one (fracPoly v G)⟩ e.symm hg0 z rfl
      have hzw : w.ord (z : IsLocalRing.ResidueField Pm.valuation.valuationSubring) = 0 :=
        hw.ord_ev_eq_zero hred
      have h2 : map ιw (sw (sym z)) = sym (Units.mk0 _ hred) := by
        rw [hsw, milnorWittSpecialization_apply,
          milnorWittTheta_sym_of_ord_eq_zero _ _ _ hzw, SerreExt.fst_C, map_sym]
        refine congrArg sym (Units.ext ?_)
        change ιw (w.unitPartResidue hw.uniformizer hw.ord_uniformizer z) = pointRed v Q G
        rw [coe_unitPartResidue_of_ord_eq_zero w _ _ hzw ⟨pointEv v Pm G, hw.le_one _⟩ rfl,
          hw.map_residue]
      have h3 := map_specialization_sym_gauss hu g G e hG
        (Units.mk0 _ (gaussRed_ne_zero hG)) rfl
      have h4 : sQ (sym (Units.mk0 _ (gaussRed_ne_zero hG))) = sym (Units.mk0 _ hred) := by
        have h0 : Q.valuation.ord (gaussRed v G) = 0 :=
          Q.ord_algebraMap_eq_zero (p := resPoly v G) hQG
        have hx : Q.valuation (gaussRed v G) ≤ 1 := Q.valuation_algebraMap_le_one (resPoly v G)
        have e4 : ((Units.mk0 _ hred :
              (IsLocalRing.ResidueField Q.valuation.valuationSubring)ˣ) :
              IsLocalRing.ResidueField Q.valuation.valuationSubring) =
            IsLocalRing.residue Q.valuation.valuationSubring ⟨gaussRed v G, hx⟩ := rfl
        rw [hsQ]
        exact milnorWittSpecialization_sym_of_coe Q.valuation Q.unit Q.ord_unit
          (a := Units.mk0 _ (gaussRed_ne_zero hG)) ⟨gaussRed v G, hx⟩ rfl h0 _ e4
      refine ⟨?_, ?_⟩
      · change sP (sym g) ∈ symSubring (pointUnits Q Pm P.natDegree)
        rw [h1]
        exact sym_mem_symSubring ⟨G, hGd, hQG, rfl⟩
      · change map ιw (sw (sP (sym g))) = sQ (map ι (su (sym g)))
        rw [h1, h2, h3, h4]
  exact key hb

end Theorem

section Theorem

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  (hϖ : v.ord (ϖ : F) = 1)
  {u : Valuation (RatFunc F) ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
  (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
  {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}
  (hP : fracPoly v P = C c * Pm.1) (hprim : resPoly v P ≠ 0)
  (p : (RatFunc F)ˣ) (hpP : (p : RatFunc F) = gaussEv v P)

include hpP hprim

omit hϖ in
/-- `∂_Q ∘ ∂_{v[T]}` of `[P] b` vanishes, and of `[P] [ϖ] b` it is the residue at `Q` of
`ε [P̄] b̄`. -/
theorem mwBoundary_sym_mul {d : ℕ} {b : MilnorWittK (RatFunc F)}
    (hb : b ∈ symSubring (gaussUnits Q d)) :
    mwBoundary hu Q (sym p * b) = 0 ∧
      ∀ pbar : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ,
        (pbar : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v P →
        mwBoundary hu Q (sym p * (sym hu.uniformizer * b)) =
          morelResidue Q.valuation Q.unit Q.ord_unit (eps _ * (sym pbar *
            map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer b))) := by
  set B := insert p (insert (-1) (gaussUnits Q d)) with hB
  have hpu : u.ord (p : RatFunc F) = 0 := by
    rw [hpP]
    exact hu.ord_ev_eq_zero (gaussRed_ne_zero hprim)
  have hBu : ∀ g ∈ B, u.ord (g : RatFunc F) = 0 := by
    intro g hg
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · exact hpu
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · rw [Units.val_neg, u.ord_neg, Units.val_one, u.ord_one]
    · exact ord_eq_zero_of_mem_gaussUnits hu Q hg
  have hpB : sym p ∈ symSubring B := sym_mem_symSubring (Set.mem_insert _ _)
  have hbB : b ∈ symSubring B :=
    symSubring_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) hb
  refine ⟨?_, fun pbar hpbar ↦ ?_⟩
  · rw [mwBoundary_apply, morelResidue_eq_zero_of_mem_symSubring u _ _ hBu (mul_mem hpB hbB),
      map_zero, map_zero]
  have heps : eps (RatFunc F) ∈ symSubring B := by
    refine neg_mem (form_mem_of_sym_mem (eta_mem_symSubring B) ?_)
    exact sym_mem_symSubring (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have e : sym p * (sym hu.uniformizer * b) =
      sym hu.uniformizer * (eps _ * (sym p * b)) := by
    have hc : ∀ x : MilnorWittK (RatFunc F), x * eps _ = eps _ * x := fun x ↦ by
      rw [eps, mul_neg, neg_mul, form_mul_comm]
    rw [← mul_assoc, sym_mul_sym_comm p hu.uniformizer, ← hc (sym hu.uniformizer * sym p),
      mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, hc (sym p), mul_assoc]
  have hx : eps _ * (sym p * b) ∈ symSubring B := mul_mem heps (mul_mem hpB hbB)
  rw [mwBoundary_apply, e, morelResidue_sym_mul_of_mem_symSubring u _ _ hBu hx]
  have h1 : milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (eps _) = eps _ := by
    rw [eps, map_neg, milnorWittSpecialization_apply, milnorWittTheta_form_neg_one,
      SerreExt.fst_C, eps]
  have h2 := map_specialization_sym_gauss hu p P hpP hprim pbar hpbar
  have h3 : map ι (eps (IsLocalRing.ResidueField u.valuationSubring)) = eps _ := by
    rw [eps, map_neg, map_form, eps]
    congr 2
    exact Units.ext (by simp)
  refine congrArg _ ?_
  rw [map_mul (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer),
    map_mul (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer), map_mul (map ι),
    map_mul (map ι), h1, h2, h3]

end Theorem

section Theorem

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  (hϖ : v.ord (ϖ : F) = 1)
  {u : Valuation (RatFunc F) ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
  (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
  [Infinite (IsLocalRing.ResidueField v.valuationSubring)]

include hϖ

omit hϖ [Infinite (IsLocalRing.ResidueField v.valuationSubring)] in
/-- The units of `κ(v)(T)` at `Q` contain `-1`, so `ε` is a class of their symbols. -/
private theorem eps_mem_units :
    eps (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) ∈
      symSubring {z : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ |
        Q.valuation.ord (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = 0} := by
  refine eps_mem_symSubring ?_
  change Q.valuation.ord ((-1 : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ) :
    RatFunc _) = 0
  rw [Units.val_neg, Q.valuation.ord_neg, Units.val_one, Q.valuation.ord_one]

/-- **Theorem 2.27 (i)**, for the points of degree less than `d`. -/
theorem vanishesBelow (d : ℕ) : VanishesBelow Q hu d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rintro P' ⟨P, c, hP, hprim, hPd, hQP⟩ x hx
  have hne : gaussEv v P ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2
    ((map_ne_zero_iff _ (fracPoly_injective v)).2 fun h ↦ hprim (by rw [h, map_zero]))
  set p : (RatFunc F)ˣ := Units.mk0 _ hne with hp'
  have hpP : (p : RatFunc F) = gaussEv v P := rfl
  have hp : P'.valuation.ord (p : RatFunc F) = 1 := ord_gaussEv_primitive hP hprim
  have hϖ0 : (ϖ : F) ≠ 0 := fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0)
  set π' := Units.mk0 _ (pointEv_C (Pm := P') ϖ hϖ0)
  set D : Set (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ :=
    {z | Q.valuation.ord (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = 0} with hD
  have hDu : ∀ z ∈ D, Q.valuation.ord (z : RatFunc _) = 0 := fun _ h ↦ h
  refine (mwBoundary_eq_apply hu Q hϖ hP hprim (Or.inl hQP) (ih _ hPd) p hp hpP 0
    hu.uniformizer ?_ π' rfl (fun b hb ↦ ?_) (fun b hb ↦ ?_) x hx).trans rfl
  · rw [hu.coe_uniformizer]
    change algebraMap F[X] (RatFunc F) (fracPoly v (C ϖ)) = _
    rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
    rfl
  · exact (mwBoundary_sym_mul hu Q hprim p hpP hb).1
  · have hQPne := gaussRed_ne_zero hprim
    have hpbar : Units.mk0 _ hQPne ∈ D := Q.ord_algebraMap_eq_zero (p := resPoly v P) hQP
    rw [(mwBoundary_sym_mul hu Q hprim p hpP hb).2 (Units.mk0 _ hQPne) rfl]
    refine morelResidue_eq_zero_of_mem_symSubring _ _ _ hDu (mul_mem (eps_mem_units Q)
      (mul_mem (sym_mem_symSubring hpbar) (map_specialization_mem_symSubring hu Q
        (fun z G hQG e ↦ ?_) hb)))
    change Q.valuation.ord (z : RatFunc _) = 0
    rw [e]
    exact Q.ord_algebraMap_eq_zero (p := resPoly v G) hQG

variable {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}
  (hP : fracPoly v P = C c * Pm.1) (hprim : resPoly v P ≠ 0)

include hP hprim

/-- **Theorem 2.27 (i)**: `∂_Q ∘ ∂_{v[T]}` vanishes on the classes supported at `P` if `Q` does
not divide `P` mod `ϖ`. -/
theorem mwBoundary_eq_zero (hQP : ¬ Q.1 ∣ resPoly v P) (x : MilnorWittK (RatFunc F))
    (hx : ∀ R : MonicIrreducible F, R ≠ Pm → morelResidue R.valuation R.unit R.ord_unit x = 0) :
    mwBoundary hu Q x = 0 :=
  vanishesBelow hϖ hu Q (P.natDegree + 1) Pm ⟨P, c, hP, hprim, Nat.lt_succ_self _, hQP⟩ x hx

/-- **Theorem 2.27 (ii)**: if `P = Q R` mod `ϖ` with `Q ∤ R`, then on the classes supported at
`P`, `∂_Q ∘ ∂_{v[T]} = -⟨-R̄⟩ ∂_Q^ϖ ∘ ∂_P`. -/
theorem mwBoundary_eq_neg {R : (IsLocalRing.ResidueField v.valuationSubring)[X]}
    (hPQ : resPoly v P = Q.1 * R) (hQR : ¬ Q.1 ∣ R)
    {w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰}
    {ιw : IsLocalRing.ResidueField w.valuationSubring →+*
      IsLocalRing.ResidueField Q.valuation.valuationSubring}
    (hw : IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ιw)
    (a : (IsLocalRing.ResidueField Q.valuation.valuationSubring)ˣ)
    (ha : (a : IsLocalRing.ResidueField Q.valuation.valuationSubring) = Q.residueHom R)
    (p : (RatFunc F)ˣ) (hp : Pm.valuation.ord (p : RatFunc F) = 1)
    (hpP : (p : RatFunc F) = gaussEv v P) (x : MilnorWittK (RatFunc F))
    (hx : ∀ R : MonicIrreducible F, R ≠ Pm → morelResidue R.valuation R.unit R.ord_unit x = 0) :
    mwBoundary hu Q x = -(form (-a) * map ιw (morelResidue w hw.uniformizer hw.ord_uniformizer
      (morelResidue Pm.valuation p hp x))) := by
  set Ψ : MilnorWittK (IsLocalRing.ResidueField Pm.valuation.valuationSubring) →+
      MilnorWittK (IsLocalRing.ResidueField Q.valuation.valuationSubring) :=
    -((AddMonoidHom.mulLeft (form (-a))).comp
      ((map ιw).toAddMonoidHom.comp (morelResidue w hw.uniformizer hw.ord_uniformizer)))
    with hΨ
  have hΨa : ∀ y, Ψ y =
      -(form (-a) * map ιw (morelResidue w hw.uniformizer hw.ord_uniformizer y)) := fun _ ↦ rfl
  have hPm : P.natDegree = Pm.1.natDegree := natDegree_eq_of_fracPoly hP hprim
  have hwu : ∀ z ∈ pointUnits Q Pm P.natDegree, w.ord (z : _) = 0 := fun _ hz ↦
    ord_eq_zero_of_mem_pointUnits Q hw hz
  refine (mwBoundary_eq_apply hu Q hϖ hP hprim (Or.inr ⟨R, hPQ, hQR⟩) (vanishesBelow hϖ hu Q _)
    p hp hpP Ψ hu.uniformizer ?_ hw.uniformizer hw.coe_uniformizer
    (fun b hb ↦ ?_) (fun b hb ↦ ?_) x hx).trans (hΨa _)
  · rw [hu.coe_uniformizer]
    change algebraMap F[X] (RatFunc F) (fracPoly v (C ϖ)) = _
    rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
    rfl
  · obtain ⟨hs, -⟩ := map_specialization_specialization hu Q hw hPm p hp hb
    rw [(mwBoundary_sym_mul hu Q hprim p hpP hb).1, hΨa,
      morelResidue_eq_zero_of_mem_symSubring w _ _ hwu hs, map_zero, mul_zero, neg_zero]
  · obtain ⟨hs, hcomp⟩ := map_specialization_specialization hu Q hw hPm p hp hb
    rw [hΨa, morelResidue_sym_mul_of_mem_symSubring w _ _ hwu hs, hcomp]
    set D : Set (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ :=
      {z | Q.valuation.ord (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = 0}
      with hD
    have hDu : ∀ z ∈ D, Q.valuation.ord (z : RatFunc _) = 0 := fun _ h ↦ h
    have hR0 : R ≠ 0 := fun h ↦ hQR (h ▸ dvd_zero _)
    have hr : algebraMap (IsLocalRing.ResidueField v.valuationSubring)[X]
        (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) R ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hR0
    set r := Units.mk0 _ hr with hr'
    have hrD : r ∈ D := Q.ord_algebraMap_eq_zero (p := R) hQR
    have hpbar : ((r * Q.unit : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ) :
        RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v P := by
      change _ = algebraMap (IsLocalRing.ResidueField v.valuationSubring)[X] _ (resPoly v P)
      rw [hPQ, map_mul, mul_comm, Units.val_mul]
      rfl
    rw [(mwBoundary_sym_mul hu Q hprim p hpP hb).2 (r * Q.unit) hpbar]
    set β := map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer b) with hβ'
    have hβ : β ∈ symSubring D := map_specialization_mem_symSubring hu Q (fun z G hQG e ↦ by
      change Q.valuation.ord (z : RatFunc _) = 0
      rw [e]
      exact Q.ord_algebraMap_eq_zero (p := resPoly v G) hQG) hb
    have heps := eps_mem_units Q
    have hform : form r ∈ symSubring D :=
      form_mem_of_sym_mem (eta_mem_symSubring D) (sym_mem_symSubring hrD)
    have hc : ∀ y : MilnorWittK (RatFunc (IsLocalRing.ResidueField v.valuationSubring)),
        eps _ * y = y * eps _ := fun y ↦ by
      rw [eps, neg_mul, mul_neg, form_mul_comm]
    have e : eps (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) * (sym (r * Q.unit) * β) =
        eps _ * (sym r * β) + sym Q.unit * (eps _ * (form r * β)) := by
      rw [sym_mul_eq_add_form_mul, add_mul, mul_add, form_mul_comm r (sym Q.unit), mul_assoc,
        ← mul_assoc (eps _) (sym Q.unit), hc (sym Q.unit), mul_assoc]
    have h0 : morelResidue Q.valuation Q.unit Q.ord_unit (eps _ * (sym r * β)) = 0 :=
      morelResidue_eq_zero_of_mem_symSubring _ _ _ hDu
        (mul_mem heps (mul_mem (sym_mem_symSubring hrD) hβ))
    rw [e, map_add, h0, zero_add,
      morelResidue_sym_mul_of_mem_symSubring Q.valuation Q.unit Q.ord_unit hDu
        (mul_mem heps (mul_mem hform hβ))]
    set sQ := milnorWittSpecialization Q.valuation Q.unit Q.ord_unit with hsQ
    have h1 : sQ (eps _) = eps _ := by
      rw [hsQ, eps, map_neg, milnorWittSpecialization_apply, milnorWittTheta_form_neg_one,
        SerreExt.fst_C, eps]
    have h2 : sQ (sym r) = sym a := by
      have hx : Q.valuation (r : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) ≤ 1 :=
        Q.valuation_algebraMap_le_one R
      exact milnorWittSpecialization_sym_of_coe Q.valuation Q.unit Q.ord_unit (a := r)
        ⟨_, hx⟩ rfl hrD a ha
    have h3 : sQ (form r) = form a := by
      rw [form, map_add, map_one, map_mul, h2, hsQ, milnorWittSpecialization_apply,
        milnorWittTheta_eta, SerreExt.fst_C, form]
    have h4 : eps (IsLocalRing.ResidueField Q.valuation.valuationSubring) * form a =
        -form (-a) := by
      rw [eps, neg_mul, ← form_mul, neg_one_mul]
    rw [map_mul sQ, map_mul sQ, h1, h3, ← mul_assoc, h4, neg_mul]

end Theorem

end MilnorWittK

/-! ### The axiom -/

open MilnorWittK

/-- Theorem 2.27 for an infinite residue field. -/
private theorem milnorWittResidueTheory.b4At {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)] :
    milnorWittResidueTheory.{u}.B4At v := by
  constructor
  · intro ϖ P Pm c hϖ hP hprim u ι hu Q hQP k m n h₁ h₂ x hx
    refine Subtype.ext ?_
    change mwBoundary hu Q (x : MilnorWittK.degree (RatFunc F) n).1 = 0
    exact mwBoundary_eq_zero hϖ hu Q hP hprim hQP _ fun P' hP' ↦
      congrArg Subtype.val (hx P' hP')
  · intro ϖ P Pm c hϖ hP hprim u ι hu Q R hPQ hQR w ιw hw a ha p hp hpP k m n h₁ h₂ x hx
    refine Subtype.ext ?_
    change mwBoundary hu Q (x : MilnorWittK.degree (RatFunc F) n).1 =
      -(MilnorWittK.form (-a) * MilnorWittK.map ιw (morelResidue w hw.uniformizer
        hw.ord_uniformizer (morelResidue Pm.valuation p hp
          (x : MilnorWittK.degree (RatFunc F) n).1)))
    exact mwBoundary_eq_neg hϖ hu Q hP hprim hPQ hQR hw a ha p hp hpP _ fun P' hP' ↦
      congrArg Subtype.val (hx P' hP')

/-- **Morel's Theorem 2.27**: Milnor–Witt K-theory satisfies axiom (B4), for every discrete
valuation of every field. -/
theorem milnorWittResidueTheory.B4 : milnorWittResidueTheory.{u}.B4 :=
  ResidueTheory.B4_of_infinite _ milnorWittResidueTheory.HA fun _ _ v _ ↦
    milnorWittResidueTheory.b4At v

/-! ### Milnor K-theory -/

/-- `K^{MW}_n → K^M_n`, for every integer `n`. -/
def milnorWittToMilnorDegree (F : Type u) [Field F] (n : ℤ) :
    MilnorWittK.degree F n →+ milnorDegree F n where
  toFun x := ⟨MilnorWittK.toMilnor F x, by
    cases n with
    | ofNat k => exact MilnorWittK.toMilnor_mem_degree x.2
    | negSucc k =>
      exact (MilnorWittK.toMilnor_eq_zero_of_mem_degree (Int.negSucc_lt_zero k) x.2) ▸
        zero_mem _⟩
  map_zero' := Subtype.ext (map_zero (MilnorWittK.toMilnor F))
  map_add' _ _ := Subtype.ext (map_add (MilnorWittK.toMilnor F) _ _)

theorem milnorWittToMilnorDegree_surjective (F : Type u) [Field F] (n : ℤ) :
    Function.Surjective (milnorWittToMilnorDegree F n) := by
  rintro ⟨y, hy⟩
  cases n with
  | ofNat k =>
    obtain ⟨x, hx, e⟩ := MilnorWittK.exists_toMilnor_eq_of_mem_degree hy
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  | negSucc k =>
    exact ⟨0, Subtype.ext ((map_zero (MilnorWittK.toMilnor F)).trans
      ((AddSubgroup.mem_bot.1 hy).symm))⟩

/-- The morphism `K^{MW}_* → K^M_*` commutes with the residues of the two theories. -/
theorem toMilnor_morelResidue {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n : ℤ} (h : m + 1 = n) {x : MilnorWittK F}
    (hx : x ∈ MilnorWittK.degree F n) :
    MilnorWittK.toMilnor _ (morelResidue v t ht x) =
      (m.negOnePow : ℤ) • v.milnorResidue t ht (MilnorWittK.toMilnor F x) := by
  rw [morelResidue_apply, MilnorWittK.toMilnor_twist, toMilnor_milnorWittResidue]
  have hmem : MilnorWittK.toMilnor F x ∈ milnorDegree F n :=
    (milnorWittToMilnorDegree F n ⟨x, hx⟩).2
  have key := negOnePow_smul_milnorResidue_mem v t ht h hmem
  set y := v.milnorResidue t ht (MilnorWittK.toMilnor F x) with hy
  have hsq : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have e : y = (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • y) := by rw [smul_smul, hsq, one_smul]
  cases m with
  | ofNat k =>
    have hk : y ∈ MilnorK.degree (IsLocalRing.ResidueField v.valuationSubring) k := by
      rw [e]
      exact zsmul_mem (K := (milnorDegree _ (Int.ofNat k))) key _
    rw [MilnorK.involute_of_mem_degree hk, zsmul_eq_mul, Int.ofNat_eq_natCast,
      Int.coe_negOnePow_natCast]
    norm_cast
  | negSucc k =>
    have h0 : y = 0 := by rw [e, AddSubgroup.mem_bot.1 key, smul_zero]
    rw [h0, map_zero, smul_zero]

/-- Milnor K-theory satisfies axiom (B4): it is the quotient of `K^{MW}_*` by `η` (Morel,
Lemma 2.32 and Example 2.33). -/
theorem milnorResidueTheory.B4 : milnorResidueTheory.{u}.B4 := by
  refine ResidueTheory.B4.of_surjective milnorWittResidueTheory.B4 milnorWittResidueTheory.HA
    milnorResidueTheory.HA (fun F _ n ↦ milnorWittToMilnorDegree F n)
    (fun F _ n ↦ milnorWittToMilnorDegree_surjective F n) ?_ ?_ ?_
  · intro F E _ _ φ n x
    exact Subtype.ext (MilnorWittK.toMilnor_map φ (x : MilnorWittK.degree F n).1)
  · intro F _ n a x
    refine Subtype.ext ?_
    change MilnorWittK.toMilnor F (MilnorWittK.form a * (x : MilnorWittK.degree F n).1) =
      MilnorWittK.toMilnor F (x : MilnorWittK.degree F n).1
    rw [map_mul, MilnorWittK.toMilnor_form, one_mul]
  · intro F _ v t ht m n h x
    exact Subtype.ext (toMilnor_morelResidue v t ht h (x : MilnorWittK.degree F n).2)

end AtlasOfSpheres

end
