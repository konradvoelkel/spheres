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

/-! ### Symbols at `v[T]` -/

/-- **The specialization at a lift** sends the symbol of `ev a` to the symbol of `red a`. -/
theorem map_milnorWittSpecialization_sym_of_isLift {R L K : Type*} [CommRing R] [Field L] [Field K]
    {ev : R →+* L} {red : R →+* K} {ϖ : R} {u : Valuation L ℤᵐ⁰}
    {ι : IsLocalRing.ResidueField u.valuationSubring →+* K} (h : IsLift ev red ϖ u ι)
    {g : Lˣ} {a : R} (hg : (g : L) = ev a) {z : Kˣ} (hz : (z : K) = red a) :
    map ι (milnorWittSpecialization u h.uniformizer h.ord_uniformizer (sym g)) = sym z := by
  have h0 : u.ord (g : L) = 0 := hg ▸ h.ord_ev_eq_zero (hz ▸ z.ne_zero)
  rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero _ _ _ h0,
    SerreExt.fst_C, map_sym]
  refine congrArg sym (Units.ext ?_)
  change ι (u.unitPartResidue h.uniformizer h.ord_uniformizer g) = z
  rw [coe_unitPartResidue_of_ord_eq_zero u _ _ h0 ⟨ev a, h.le_one _⟩ hg.symm, h.map_residue, hz]

section GaussUnits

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
  fun h0 ↦ h (h0 ▸ dvd_zero _)

private theorem ne_zero_of_not_dvd_resPoly {G : v.valuationSubring[X]}
    (h : ¬ Q.1 ∣ resPoly v G) : G ≠ 0 :=
  fun h0 ↦ resPoly_ne_zero_of_not_dvd Q h (by rw [h0, map_zero])

/-- No point of `κ[T]` divides the reduction of a unit of `O`. -/
private theorem not_dvd_resPoly_C {a : v.valuationSubring} (ha : IsUnit a) :
    ¬ Q.1 ∣ resPoly v (C a) := by
  rw [resPoly_C]
  exact Q.not_dvd_of_natDegree_lt (C_ne_zero.2 (ha.map _).ne_zero)
    (by rw [natDegree_C]; exact Q.natDegree_pos)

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

include hu

theorem ord_eq_zero_of_mem_gaussUnits {d : ℕ} {g : (RatFunc F)ˣ} (hg : g ∈ gaussUnits Q d) :
    u.ord (g : RatFunc F) = 0 := by
  obtain ⟨G, -, hQG, e⟩ := hg
  rw [e]
  exact hu.ord_ev_eq_zero (gaussRed_ne_zero (resPoly_ne_zero_of_not_dvd Q hQG))

/-- The specialization of the symbol of a primitive polynomial at `v[T]` is the symbol of its
reduction. -/
theorem map_specialization_sym_gauss (g : (RatFunc F)ˣ) (G : v.valuationSubring[X])
    (e : (g : RatFunc F) = gaussEv v G) (_hG : resPoly v G ≠ 0)
    (z : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ)
    (hz : (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v G) :
    map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (sym g)) = sym z :=
  map_milnorWittSpecialization_sym_of_isLift hu e hz

theorem map_specialization_mem_symSubring {d : ℕ}
    {D : Set (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ}
    (hD : ∀ (z : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ)
      (G : v.valuationSubring[X]), ¬ Q.1 ∣ resPoly v G →
      (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v G → z ∈ D)
    {b : MilnorWittK (RatFunc F)} (hb : b ∈ symSubring (gaussUnits Q d)) :
    map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer b) ∈ symSubring D := by
  refine map_mem_symSubring
    ((map ι).comp (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer)) ?_ ?_ hb
  · rw [RingHom.comp_apply, milnorWittSpecialization_eta, map_eta]
  · rintro g ⟨G, -, hQG, e⟩
    have hG := resPoly_ne_zero_of_not_dvd Q hQG
    rw [RingHom.comp_apply,
      map_specialization_sym_gauss hu g G e hG (Units.mk0 _ (gaussRed_ne_zero hG)) rfl]
    exact sym_mem_symSubring (hD _ G hQG rfl)

end GaussUnits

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

/-- The points of the generic fibre of degree less than `d` whose closure misses `Q`. -/
def IsGood (d : ℕ) (P' : MonicIrreducible F) : Prop :=
  ∃ (P'' : v.valuationSubring[X]) (c : F), fracPoly v P'' = C c * P'.1 ∧ resPoly v P'' ≠ 0 ∧
    P''.natDegree < d ∧ ¬ Q.1 ∣ resPoly v P''

variable (hϖ : v.ord (ϖ : F) = 1)

include hϖ

/-- At a point that is not good, the polynomials of `gaussUnits` are units. -/
theorem ord_eq_zero_of_not_isGood {d : ℕ} {P' : MonicIrreducible F} (h : ¬ IsGood Q d P')
    {g : (RatFunc F)ˣ} (hg : g ∈ gaussUnits Q d) : P'.valuation.ord (g : RatFunc F) = 0 := by
  obtain ⟨G, hGd, hQG, e⟩ := hg
  have hG0 : G ≠ 0 := ne_zero_of_not_dvd_resPoly Q hQG
  rw [e]
  refine P'.ord_algebraMap_eq_zero (p := fracPoly v G) fun hd ↦ h ?_
  -- the primitive polynomial of `P'`
  obtain ⟨a, d₀, hd₀, ha⟩ := exists_fracPoly_eq (v := v) P'.1
  have ha0 : a ≠ 0 := fun h0 ↦ mul_ne_zero (C_ne_zero.2 hd₀) P'.2.2.ne_zero
    (by rw [← ha, h0, map_zero])
  obtain ⟨k, P'', hP'', -, ek⟩ := exists_eq_C_pow_mul hϖ ha0
  have hϖk : (ϖ : F) ^ k ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0)
  set c : F := ((ϖ : F) ^ k)⁻¹ * d₀ with hc
  have hfr : fracPoly v P'' = C c * P'.1 := by
    refine mul_left_cancel₀ (C_ne_zero.2 hϖk) ?_
    rw [← mul_assoc, ← C_mul, hc, mul_inv_cancel_left₀ hϖk, ← ha, ek, map_mul, ← C_pow,
      fracPoly_C]
    rfl
  have hdvd : P'' ∣ G :=
    dvd_of_pointEv_eq_zero hϖ hfr hP'' ((P'.residueHom_eq_zero_iff _).2 hd)
  refine ⟨P'', c, hfr, hP'', ?_, fun hQ ↦ hQG (hQ.trans (_root_.map_dvd (resPoly v) hdvd))⟩
  exact (natDegree_le_of_dvd hdvd hG0).trans_lt hGd

/-- The induction hypothesis of Theorem 2.27: (i) for the points of degree less than `d`. -/
def VanishesBelow (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι) (d : ℕ) : Prop :=
  ∀ P' : MonicIrreducible F, IsGood Q d P' → ∀ x : MilnorWittK (RatFunc F),
    (∀ R : MonicIrreducible F, R ≠ P' → morelResidue R.valuation R.unit R.ord_unit x = 0) →
    mwBoundary hu Q x = 0

omit hϖ in
/-- A constant unit of `F(T)` of order zero comes from a constant of `O` that is a unit. -/
private theorem exists_C_eq_gaussEv_C {c : Fˣ} (hc : v.ord (c : F) = 0) :
    ∃ c₀ : v.valuationSubring, RatFunc.C (c : F) = gaussEv v (C c₀) ∧ IsUnit c₀ := by
  let c₀ : v.valuationSubring := ⟨c, (Valuation.eq_one_of_ord_eq_zero c.ne_zero hc).le⟩
  exact ⟨c₀, (gaussEv_C c₀).symm, (v.isUnit_iff_ord_eq_zero (x := c₀) c.ne_zero).2 hc⟩

omit hϖ in
/-- `∂_Q ∘ ∂_{v[T]}` vanishes on the constants. -/
theorem mwBoundary_map_C (hϖ : v.ord (ϖ : F) = 1) (x : MilnorWittK F) :
    mwBoundary hu Q (map RatFunc.C x) = 0 := by
  have hϖ0 : (ϖ : F) ≠ 0 := fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0)
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    exists_eq_add_sym_mul_of_ord_eq_one v (π := Units.mk0 (ϖ : F) hϖ0) hϖ x
  -- constant units of `O` are units for `v[T]`, with residues in the constants of `κ(T)`
  have hB : ∀ y ∈ symSubring {c : Fˣ | v.ord (c : F) = 0},
      map RatFunc.C y ∈ symSubring {g : (RatFunc F)ˣ | u.ord (g : RatFunc F) = 0} := fun y hy ↦ by
    refine map_mem_symSubring (map RatFunc.C) (map_eta _) (fun c hc ↦ ?_) hy
    obtain ⟨c₀, e, h0⟩ := exists_C_eq_gaussEv_C hc
    rw [map_sym]
    refine sym_mem_symSubring (show u.ord (RatFunc.C (c : F)) = 0 from ?_)
    rw [e]
    exact hu.ord_ev_eq_zero
      (gaussRed_ne_zero (resPoly_ne_zero_of_not_dvd Q (not_dvd_resPoly_C Q h0)))
  have hD : ∀ y ∈ symSubring {c : Fˣ | v.ord (c : F) = 0},
      map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer (map RatFunc.C y)) ∈
        symSubring {z : (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ |
          Q.valuation.ord (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = 0} :=
      fun y hy ↦ by
    refine map_mem_symSubring ((map ι).comp ((milnorWittSpecialization u hu.uniformizer
      hu.ord_uniformizer).comp (map RatFunc.C))) ?_ (fun c hc ↦ ?_) hy
    · rw [RingHom.comp_apply, RingHom.comp_apply, map_eta, milnorWittSpecialization_eta, map_eta]
    · obtain ⟨c₀, e, h0⟩ := exists_C_eq_gaussEv_C hc
      have hQ := not_dvd_resPoly_C Q h0
      have hG := resPoly_ne_zero_of_not_dvd Q hQ
      rw [RingHom.comp_apply, RingHom.comp_apply, map_sym,
        map_specialization_sym_gauss hu _ _ e hG (Units.mk0 _ (gaussRed_ne_zero hG)) rfl]
      exact sym_mem_symSubring (Q.ord_algebraMap_eq_zero (p := resPoly v (C c₀)) hQ)
  have hπ : Units.map (RatFunc.C (K := F) : F →* RatFunc F) (Units.mk0 (ϖ : F) hϖ0) =
      hu.uniformizer := Units.ext (gaussEv_C ϖ).symm
  rw [mwBoundary_apply, map_add (map RatFunc.C), map_mul (map RatFunc.C), map_sym, hπ, map_add,
    morelResidue_eq_zero_of_mem_symSubring u _ _ (fun _ h ↦ h) (hB a ha), zero_add,
    morelResidue_sym_mul_of_mem_symSubring u _ _ (fun _ h ↦ h) (hB b hb)]
  exact morelResidue_eq_zero_of_mem_symSubring _ _ _ (fun _ h ↦ h) (hD b hb)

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

section Point

variable {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}

omit hϖ in
/-- A polynomial over `O` of degree less than that of a point is a unit there. -/
private theorem ord_gaussEv_eq_zero_of_natDegree_lt {G : v.valuationSubring[X]} (hG : G ≠ 0)
    (h : G.natDegree < Pm.1.natDegree) : Pm.valuation.ord (gaussEv v G) = 0 :=
  Pm.ord_algebraMap_eq_zero (p := fracPoly v G) (Pm.not_dvd_of_natDegree_lt
    ((map_ne_zero_iff _ (fracPoly_injective v)).2 hG) (natDegree_map_le.trans_lt h))

omit hϖ in
/-- The specialization at a point of the generic fibre sends the symbol of `G(T)` to that of
`G(t)`. -/
private theorem specialization_sym_gaussEv {p : (RatFunc F)ˣ}
    (hp : Pm.valuation.ord (p : RatFunc F) = 1) {g : (RatFunc F)ˣ} {G : v.valuationSubring[X]}
    (e : (g : RatFunc F) = gaussEv v G) (h0 : Pm.valuation.ord (g : RatFunc F) = 0)
    {z : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ}
    (hz : (z : IsLocalRing.ResidueField Pm.valuation.valuationSubring) = pointEv v Pm G) :
    milnorWittSpecialization Pm.valuation p hp (sym g) = sym z :=
  milnorWittSpecialization_sym_of_coe Pm.valuation p hp
    ⟨gaussEv v G, Pm.valuation_algebraMap_le_one (fracPoly v G)⟩ e.symm h0 z hz

omit hϖ in
/-- Every class of symbols of low degree in `F[T]/P` is the specialization of one in `F(T)`. -/
private theorem exists_specialization_eq {d : ℕ} (hd : d ≤ Pm.1.natDegree) {p : (RatFunc F)ˣ}
    (hp : Pm.valuation.ord (p : RatFunc F) = 1)
    {y : MilnorWittK (IsLocalRing.ResidueField Pm.valuation.valuationSubring)}
    (hy : y ∈ symSubring (pointUnits Q Pm d)) :
    ∃ x ∈ symSubring (gaussUnits Q d), milnorWittSpecialization Pm.valuation p hp x = y := by
  refine exists_mem_symSubring_map_eq _ (milnorWittSpecialization_eta ..) ?_ hy
  rintro z ⟨G, hGd, hQG, e⟩
  have hG := ne_zero_of_not_dvd_resPoly Q hQG
  have hg : gaussEv v G ≠ 0 := (map_ne_zero_iff _ (gaussEv_injective v)).2 hG
  obtain ⟨g, hg⟩ : ∃ g : (RatFunc F)ˣ, (g : RatFunc F) = gaussEv v G := ⟨Units.mk0 _ hg, rfl⟩
  refine ⟨sym g, sym_mem_symSubring ⟨G, hGd, hQG, hg⟩, specialization_sym_gaussEv hp hg ?_ e⟩
  rw [hg]
  exact ord_gaussEv_eq_zero_of_natDegree_lt hG (hGd.trans_le hd)

omit hϖ in
/-- The specialization at `P` sends the symbols of low degree to such symbols. -/
private theorem specialization_mem_symSubring {d : ℕ} (hd : d ≤ Pm.1.natDegree) {p : (RatFunc F)ˣ}
    (hp : Pm.valuation.ord (p : RatFunc F) = 1) {b : MilnorWittK (RatFunc F)}
    (hb : b ∈ symSubring (gaussUnits Q d)) :
    milnorWittSpecialization Pm.valuation p hp b ∈ symSubring (pointUnits Q Pm d) := by
  refine map_mem_symSubring _ (milnorWittSpecialization_eta ..) ?_ hb
  rintro g ⟨G, hGd, hQG, e⟩
  have hG := ne_zero_of_not_dvd_resPoly Q hQG
  have hGm := hGd.trans_le hd
  have hz : pointEv v Pm G ≠ 0 := fun h ↦ Pm.not_dvd_of_natDegree_lt
    ((map_ne_zero_iff _ (fracPoly_injective v)).2 hG) (natDegree_map_le.trans_lt hGm)
      ((Pm.residueHom_eq_zero_iff _).1 h)
  rw [specialization_sym_gaussEv hp e (e ▸ ord_gaussEv_eq_zero_of_natDegree_lt hG hGm)
    (Units.val_mk0 hz)]
  exact sym_mem_symSubring ⟨G, hGd, hQG, rfl⟩

omit hϖ in
/-- `P` is not a good point for its own degree. -/
private theorem not_isGood_self : ¬ IsGood Q Pm.1.natDegree Pm := fun ⟨_, _, h1, h2, h3, _⟩ ↦
  h3.ne (natDegree_eq_of_fracPoly h1 h2)

variable (hP : fracPoly v P = C c * Pm.1) (hprim : resPoly v P ≠ 0)

include hP hprim

omit hϖ in
/-- `P` is a unit at the other points of the generic fibre. -/
private theorem ord_gaussEv_primitive_of_ne {R : MonicIrreducible F} (hR : R ≠ Pm) :
    R.valuation.ord (gaussEv v P) = 0 := by
  refine R.ord_algebraMap_eq_zero (p := fracPoly v P) fun h ↦ hR ?_
  rw [hP, (isUnit_C.2 (leading_ne_zero hP hprim).isUnit).dvd_mul_left] at h
  exact MonicIrreducible.eq_of_dvd h

/-- The classes `[P] b`, `b` symbols of low degree and of `ϖ`, have no residues at the points that
are neither good nor `P`. -/
private theorem morelResidue_sym_mul_eq_zero_of_not_isGood {d : ℕ} {R : MonicIrreducible F}
    (hR : R ≠ Pm) (hR' : ¬ IsGood Q d R) {p π : (RatFunc F)ˣ} (hpP : (p : RatFunc F) = gaussEv v P)
    (hπ : R.valuation.ord (π : RatFunc F) = 0) {b : MilnorWittK (RatFunc F)}
    (hb : b ∈ symSubring (insert π (gaussUnits Q d))) :
    morelResidue R.valuation R.unit R.ord_unit (sym p * b) = 0 := by
  refine morelResidue_eq_zero_of_mem_symSubring (A := insert p (insert π (gaussUnits Q d))) _ _ _
    ?_ (mul_mem (sym_mem_symSubring (Set.mem_insert _ _))
      (symSubring_mono (Set.subset_insert _ _) hb))
  rintro g (rfl | rfl | hg)
  · exact hpP ▸ ord_gaussEv_primitive_of_ne hP hprim hR
  · exact hπ
  · exact ord_eq_zero_of_not_isGood Q hϖ hR' hg

end Point

variable [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
  {P : v.valuationSubring[X]} {Pm : MonicIrreducible F} {c : F}
  (hP : fracPoly v P = C c * Pm.1) (hprim : resPoly v P ≠ 0)

include hP hprim

/-- Generators of `(F[T]/P)ˣ`: `ϖ` and the polynomials of low degree that `Q` does not divide. -/
private theorem closure_insert_pointUnits (hcase : ¬ Q.1 ∣ resPoly v P ∨
      ∃ R, resPoly v P = Q.1 * R ∧ ¬ Q.1 ∣ R)
    {π' : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ}
    (hπ' : (π' : IsLocalRing.ResidueField Pm.valuation.valuationSubring) = pointEv v Pm (C ϖ)) :
    Subgroup.closure (insert π' (pointUnits Q Pm P.natDegree)) = ⊤ := by
  rw [← closure_lowUnits_eq_top hϖ hP hprim Q hcase]
  refine congrArg _ (Set.ext fun z ↦ ?_)
  rw [Set.mem_insert_iff, or_comm]
  exact or_congr Iff.rfl ⟨fun h ↦ h ▸ hπ', fun h ↦ Units.ext (h.trans hπ'.symm)⟩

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
  have hPm : P.natDegree = Pm.1.natDegree := natDegree_eq_of_fracPoly hP hprim
  have hπR (R : MonicIrreducible F) : R.valuation.ord (π : RatFunc F) = 0 := by
    rw [hπ]
    exact Valuation.ord_eq_zero_of_eq_one
      (R.valuation_C fun h0 ↦ uniformizer_ne_zero hϖ (Subtype.ext h0))
  -- write the residue of `x` at `P` as `s(a) + [ϖ] s(b)`
  have h1 : (-1 : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ) ∈
      pointUnits Q Pm P.natDegree := by
    refine ⟨C (-1), by rw [natDegree_C, hPm]; exact Pm.natDegree_pos,
      not_dvd_resPoly_C Q isUnit_one.neg, ?_⟩
    rw [map_neg, map_one, map_neg, map_one, Units.val_neg, Units.val_one]
  obtain ⟨a₀, ha₀, b₀, hb₀, hy⟩ := exists_eq_add_sym_mul h1
    (closure_insert_pointUnits Q hϖ hP hprim hcase hπ') (morelResidue Pm.valuation p hp x)
  obtain ⟨a, ha, rfl⟩ := exists_specialization_eq Q hPm.le hp ha₀
  obtain ⟨b, hb, rfl⟩ := exists_specialization_eq Q hPm.le hp hb₀
  -- the class `[P] (a + [ϖ] b)` has the residue of `x` at `P`, and the value wanted
  set y := a + sym π * b with hy'
  have hmem : y ∈ symSubring (insert π (gaussUnits Q P.natDegree)) :=
    add_mem (symSubring_mono (Set.subset_insert _ _) ha)
      (mul_mem (sym_mem_symSubring (Set.mem_insert _ _))
        (symSubring_mono (Set.subset_insert _ _) hb))
  have hres : morelResidue Pm.valuation p hp (sym p * y) = morelResidue Pm.valuation p hp x := by
    rw [morelResidue_sym_mul_of_mem_symSubring Pm.valuation p hp ?_ hmem, hy, hy', map_add,
      map_mul, specialization_sym_gaussEv hp (hπ.trans (gaussEv_C ϖ).symm) (hπR Pm) hπ']
    rintro g (rfl | ⟨G, hGd, hQG, e⟩)
    · exact hπR Pm
    · exact e ▸ ord_gaussEv_eq_zero_of_natDegree_lt (ne_zero_of_not_dvd_resPoly Q hQG) (hPm ▸ hGd)
  have hval : mwBoundary hu Q (sym p * y) = Ψ (morelResidue Pm.valuation p hp x) := by
    rw [hy, hy', mul_add, map_add, map_add, H₁ a ha, H₂ b hb]
  -- the difference has residues at good points only
  rw [← hval, ← sub_eq_zero, ← map_sub]
  refine mwBoundary_eq_zero_of_isGood hu Q hϖ ih fun R hR ↦ ?_
  rcases eq_or_ne R Pm with rfl | hne
  · refine (morelResidue_eq_zero_iff _ _ _ _).2
      (milnorWittResidue_eq_zero_of_milnorWittResidue_eq_zero R.valuation p R.unit hp R.ord_unit
        ((morelResidue_eq_zero_iff _ _ _ _).1 ?_))
    rw [map_sub, hres, sub_self]
  · rw [map_sub, hx R hne, zero_sub, neg_eq_zero]
    exact morelResidue_sym_mul_eq_zero_of_not_isGood Q hϖ hP hprim hne hR hpP (hπR R) hmem

end Boundary

/-! ### The induction -/

section Theorem

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  {u : Valuation (RatFunc F) ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
  (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
  {P : v.valuationSubring[X]} {Pm : MonicIrreducible F}
  {w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰}
  {ιw : IsLocalRing.ResidueField w.valuationSubring →+*
    IsLocalRing.ResidueField Q.valuation.valuationSubring}
  (hw : IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ιw)

include hw

private theorem ord_eq_zero_of_mem_pointUnits {d : ℕ}
    {z : (IsLocalRing.ResidueField Pm.valuation.valuationSubring)ˣ}
    (hz : z ∈ pointUnits Q Pm d) : w.ord (z : _) = 0 := by
  obtain ⟨G, -, hQG, e⟩ := hz
  rw [e]
  exact hw.ord_ev_eq_zero fun h ↦ hQG ((Q.residueHom_eq_zero_iff _).1 h)

include hu

/-- The two ways from `F(T)` to `κ(Q)` agree on symbols of low degree. -/
theorem map_specialization_specialization (hPm : P.natDegree = Pm.1.natDegree)
    (p : (RatFunc F)ˣ) (hp : Pm.valuation.ord (p : RatFunc F) = 1)
    {b : MilnorWittK (RatFunc F)} (hb : b ∈ symSubring (gaussUnits Q P.natDegree)) :
    milnorWittSpecialization Pm.valuation p hp b ∈ symSubring (pointUnits Q Pm P.natDegree) ∧
    map ιw (milnorWittSpecialization w hw.uniformizer hw.ord_uniformizer
        (milnorWittSpecialization Pm.valuation p hp b)) =
      milnorWittSpecialization Q.valuation Q.unit Q.ord_unit
        (map ι (milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer b)) := by
  refine ⟨specialization_mem_symSubring Q hPm.le hp hb, ?_⟩
  set sP := milnorWittSpecialization Pm.valuation p hp with hsP
  set sw := milnorWittSpecialization w hw.uniformizer hw.ord_uniformizer with hsw
  set su := milnorWittSpecialization u hu.uniformizer hu.ord_uniformizer with hsu
  set sQ := milnorWittSpecialization Q.valuation Q.unit Q.ord_unit with hsQ
  refine (Subring.closure_le (t := ((map ιw).comp (sw.comp sP)).eqLocus
    (sQ.comp ((map ι).comp su)))).2 (Set.insert_subset ?_ ?_) hb
  · change map ιw (sw (sP (eta _))) = sQ (map ι (su (eta _)))
    simp only [hsP, hsw, hsu, hsQ, milnorWittSpecialization_eta, map_eta]
  · rintro _ ⟨g, ⟨G, hGd, hQG, e⟩, rfl⟩
    change map ιw (sw (sP (sym g))) = sQ (map ι (su (sym g)))
    have hG := resPoly_ne_zero_of_not_dvd Q hQG
    have hg0 : Pm.valuation.ord (g : RatFunc F) = 0 :=
      e ▸ ord_gaussEv_eq_zero_of_natDegree_lt (ne_zero_of_not_dvd_resPoly Q hQG) (hPm ▸ hGd)
    have hred : pointRed v Q G ≠ 0 := fun h ↦ hQG ((Q.residueHom_eq_zero_iff _).1 h)
    rw [specialization_sym_gaussEv hp e hg0 (Units.val_mk0 (hw.ev_ne_zero hred)),
      map_milnorWittSpecialization_sym_of_isLift hw (Units.val_mk0 _) (Units.val_mk0 hred),
      map_specialization_sym_gauss hu g G e hG (Units.mk0 _ (gaussRed_ne_zero hG)) rfl]
    exact (milnorWittSpecialization_sym_of_coe Q.valuation Q.unit Q.ord_unit
      (a := Units.mk0 _ (gaussRed_ne_zero hG))
      ⟨gaussRed v G, Q.valuation_algebraMap_le_one (resPoly v G)⟩ rfl
      (Q.ord_algebraMap_eq_zero (p := resPoly v G) hQG) _ rfl).symm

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
  have heps : eps (RatFunc F) ∈ symSubring B :=
    eps_mem_symSubring (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have e : sym p * (sym hu.uniformizer * b) =
      sym hu.uniformizer * (eps _ * (sym p * b)) := by
    rw [← mul_assoc, sym_mul_sym_comm, eps_mul_comm, mul_assoc, mul_assoc, ← mul_assoc (sym p),
      ← eps_mul_comm, mul_assoc]
  have hx : eps _ * (sym p * b) ∈ symSubring B := mul_mem heps (mul_mem hpB hbB)
  rw [mwBoundary_apply, e, morelResidue_sym_mul_of_mem_symSubring u _ _ hBu hx]
  simp only [map_mul, milnorWittSpecialization_eps, map_eps,
    map_specialization_sym_gauss hu p P hpP hprim pbar hpbar]

end Theorem

section Theorem

/-- `∂(ε [r t] β) = -⟨-r̄⟩ s(β)` for a unit `r`, the uniformizer `t` and a class `β` of symbols of
units. -/
theorem morelResidue_eps_mul_sym_mul {L : Type*} [Field L] (w : Valuation L ℤᵐ⁰) (t : Lˣ)
    (ht : w.ord (t : L) = 1) {r : Lˣ} (hr : w.ord (r : L) = 0)
    {a : (IsLocalRing.ResidueField w.valuationSubring)ˣ}
    (ha : milnorWittSpecialization w t ht (sym r) = sym a) {β : MilnorWittK L}
    (hβ : β ∈ symSubring {u : Lˣ | w.ord (u : L) = 0}) :
    morelResidue w t ht (eps L * (sym (r * t) * β)) =
      -(form (-a) * milnorWittSpecialization w t ht β) := by
  have heps : eps L ∈ symSubring {u : Lˣ | w.ord (u : L) = 0} := eps_mem_symSubring (by
    rw [Set.mem_ofPred_eq, Units.val_neg, w.ord_neg, Units.val_one, w.ord_one])
  have hsym : sym r ∈ symSubring {u : Lˣ | w.ord (u : L) = 0} := sym_mem_symSubring hr
  have hform := form_mem_of_sym_mem (eta_mem_symSubring _) hsym
  have e : eps L * (sym (r * t) * β) = eps L * (sym r * β) + sym t * (eps L * (form r * β)) := by
    rw [sym_mul_eq_add_form_mul, add_mul, mul_add, form_mul_comm r (sym t), mul_assoc,
      ← mul_assoc (eps L) (sym t), eps_mul_comm (sym t), mul_assoc]
  have hs : milnorWittSpecialization w t ht (form r) = form a := by
    rw [form, map_add, map_one, map_mul, ha, milnorWittSpecialization_eta, form]
  rw [e, map_add, morelResidue_eq_zero_of_mem_symSubring w t ht (fun _ h ↦ h)
      (mul_mem heps (mul_mem hsym hβ)), zero_add,
    morelResidue_sym_mul_of_mem_symSubring w t ht (fun _ h ↦ h)
      (mul_mem heps (mul_mem hform hβ)), map_mul, map_mul, milnorWittSpecialization_eps, hs,
    ← mul_assoc, eps, neg_mul, ← form_mul, neg_one_mul, neg_mul]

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
        Q.valuation.ord (z : RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = 0} :=
  eps_mem_symSubring (by
    rw [Set.mem_ofPred_eq, Units.val_neg, Q.valuation.ord_neg, Units.val_one, Q.valuation.ord_one])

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
  · exact gaussEv_C ϖ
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
  · exact gaussEv_C ϖ
  · obtain ⟨hs, -⟩ := map_specialization_specialization hu Q hw hPm p hp hb
    rw [(mwBoundary_sym_mul hu Q hprim p hpP hb).1, hΨa,
      morelResidue_eq_zero_of_mem_symSubring w _ _ hwu hs, map_zero, mul_zero, neg_zero]
  · obtain ⟨hs, hcomp⟩ := map_specialization_specialization hu Q hw hPm p hp hb
    have hr : algebraMap (IsLocalRing.ResidueField v.valuationSubring)[X]
        (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) R ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 fun h ↦ hQR (h ▸ dvd_zero _)
    have hr0 : Q.valuation.ord (Units.mk0 _ hr : RatFunc _) = 0 := Q.ord_algebraMap_eq_zero hQR
    have hpbar : ((Units.mk0 _ hr * Q.unit :
        (RatFunc (IsLocalRing.ResidueField v.valuationSubring))ˣ) :
          RatFunc (IsLocalRing.ResidueField v.valuationSubring)) = gaussRed v P := by
      change _ = algebraMap (IsLocalRing.ResidueField v.valuationSubring)[X] _ (resPoly v P)
      rw [hPQ, map_mul, mul_comm, Units.val_mul]
      rfl
    rw [hΨa, morelResidue_sym_mul_of_mem_symSubring w _ _ hwu hs, hcomp,
      (mwBoundary_sym_mul hu Q hprim p hpP hb).2 _ hpbar]
    exact morelResidue_eps_mul_sym_mul Q.valuation Q.unit Q.ord_unit hr0
      (milnorWittSpecialization_sym_of_coe Q.valuation Q.unit Q.ord_unit
        ⟨_, Q.valuation_algebraMap_le_one R⟩ rfl hr0 a ha)
      (map_specialization_mem_symSubring hu Q (fun z G hQG e ↦
        (congrArg Q.valuation.ord e).trans
          (Q.ord_algebraMap_eq_zero (p := resPoly v G) hQG)) hb)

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
