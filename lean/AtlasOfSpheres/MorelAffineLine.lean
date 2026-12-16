import AtlasOfSpheres.MorelB4Generation
import AtlasOfSpheres.MorelLocalComplex
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# The affine line over a discrete valuation ring: Morel's diagram (1.3) and Lemma 1.39

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript, pp. 50–52, for a `ResidueTheory` with
(HA) and (B4). `v` is a discrete valuation of `F` with uniformizer `ϖ` and valuation ring `O`,
`(u, ι)` a lift for the valuation `v[T]` of `F(T)` (`exists_isLift_gauss`), `Q` a monic irreducible
polynomial over `κ(v)`: a closed point of the special fibre of `𝔸¹_O`.

* `pointBoundary`: Morel's `∂_Q^{ϖ,P}`, defined by the diagram (1.3); `gaussBoundary_eq_sum` is its
  commutativity, with the rows given by (HA).
* `Meets Q P`: `Q` lies on the closure of the point `P` of the generic fibre.
  `pointBoundary_eq_zero` and `pointBoundary_surjective` are what (B4) (i) and (ii) give.
* `exists_forall_residue_eq`: the exactness of (1.4).
* `exists_forall_residue_eq_of_meets`: **Lemma 1.39**.

The local ring of `𝔸¹_O` at `Q`, Corollary 1.40 and Lemma 1.43 are in `MorelAffineLocal.lean`.
-/

universe u

open TauCeti Polynomial

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### Monic irreducible polynomials -/

namespace MonicIrreducible

variable {F : Type*} [Field F] (P : MonicIrreducible F)

theorem valuation_C {a : F} (ha : a ≠ 0) : P.valuation (RatFunc.C a) = 1 := by
  rw [← RatFunc.algebraMap_C]
  exact P.valuation_algebraMap_eq_one (P.not_dvd_of_natDegree_lt (C_ne_zero.2 ha)
    (by rw [natDegree_C]; exact P.natDegree_pos))

theorem ord_C (a : Fˣ) : P.valuation.ord (RatFunc.C (a : F)) = 0 := by
  rw [Valuation.ord_def, P.valuation_C a.ne_zero, WithZero.log_one, neg_zero]

theorem eq_of_dvd {P Q : MonicIrreducible F} (h : (P : F[X]) ∣ Q.1) : P = Q :=
  Subtype.ext (eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 h))

/-- A point is determined by its valuation. -/
theorem valuation_injective :
    Function.Injective (valuation : MonicIrreducible F → Valuation (RatFunc F) ℤᵐ⁰) := by
  intro P Q h
  refine (eq_of_dvd ((Q.valuation_algebraMap_lt_one_iff _).1 ?_)).symm
  rw [← h]
  exact (P.valuation_algebraMap_lt_one_iff _).2 dvd_rfl

/-- Only finitely many points lie on the zeros of a polynomial `q ≠ 0`. -/
theorem finite_setOf_dvd {q : F[X]} (hq : q ≠ 0) :
    {P : MonicIrreducible F | (P : F[X]) ∣ q}.Finite := by
  have h0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hq
  refine (finite_setOf_ord_ne_zero (Units.mk0 _ h0)).subset fun P hP ho ↦ ?_
  have h1 := (P.valuation_algebraMap_lt_one_iff q).2 hP
  change P.valuation.ord (algebraMap F[X] (RatFunc F) q) = 0 at ho
  rw [Valuation.valuation_eq_exp_neg_ord _ (P.valuation.ne_zero_iff.2 h0), ho, neg_zero,
    WithZero.exp_zero] at h1
  exact lt_irrefl _ h1

end MonicIrreducible

/-! ### Primitive models of the points of the generic fibre -/

section Models

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  (hϖ : v.ord (ϖ : F) = 1)

omit hϖ in
theorem fracPoly_C (a : v.valuationSubring) : fracPoly v (C a) = C (a : F) := by
  rw [coe_mapRingHom, map_C]
  rfl

omit hϖ in
theorem gaussEv_C (a : v.valuationSubring) : gaussEv v (C a) = RatFunc.C (a : F) := by
  change algebraMap F[X] (RatFunc F) (fracPoly v (C a)) = _
  rw [fracPoly_C, RatFunc.algebraMap_C]

include hϖ

/-- Every point of the generic fibre has a primitive equation over `O`. -/
theorem exists_primitive (Pm : MonicIrreducible F) :
    ∃ (P : v.valuationSubring[X]) (c : F), fracPoly v P = C c * Pm.1 ∧ resPoly v P ≠ 0 := by
  obtain ⟨a, d, hd, ha⟩ := exists_fracPoly_eq (v := v) Pm.1
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact mul_ne_zero (C_ne_zero.2 hd) Pm.2.2.ne_zero ha.symm
  obtain ⟨k, P, hP, -, e⟩ := exists_eq_C_pow_mul hϖ ha0
  have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)
  refine ⟨P, ((ϖ : F) ^ k)⁻¹ * d, ?_, hP⟩
  rw [e, map_mul, map_pow, fracPoly_C] at ha
  have h1 : C (((ϖ : F) ^ k)⁻¹) * C (ϖ : F) ^ k = 1 := by
    rw [← C_pow, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), C_1]
  rw [C_mul, mul_assoc, ← ha, ← mul_assoc, h1, one_mul]

omit hϖ in
/-- **`Q` lies on the closure of the point `Pm`**: `Q` divides the reduction of a primitive
equation of `Pm`. -/
def Meets (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
    (Pm : MonicIrreducible F) : Prop :=
  ∃ (P : v.valuationSubring[X]) (c : F),
    fracPoly v P = C c * Pm.1 ∧ resPoly v P ≠ 0 ∧ Q.1 ∣ resPoly v P

variable {Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)}
  {Pm : MonicIrreducible F}

/-- `Meets` may be tested on any primitive equation. -/
theorem meets_iff {P : v.valuationSubring[X]} {c : F} (hP : fracPoly v P = C c * Pm.1)
    (hprim : resPoly v P ≠ 0) : Meets Q Pm ↔ Q.1 ∣ resPoly v P := by
  refine ⟨fun ⟨P', c', hP', hprim', h⟩ ↦ h.trans ?_, fun h ↦ ⟨P, c, hP, hprim, h⟩⟩
  exact _root_.map_dvd (resPoly v)
    (dvd_of_pointEv_eq_zero hϖ hP' hprim' (pointEv_primitive hP))

omit hϖ in
/-- A monic lift of `Q`. -/
theorem exists_monic_lift (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ G : v.valuationSubring[X], G.Monic ∧ resPoly v G = Q.1 := by
  have h : Q.1 ∈ lifts (IsLocalRing.residue v.valuationSubring) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n ↦ IsLocalRing.residue_surjective _
  obtain ⟨G, hG, -, hm⟩ := lifts_and_natDegree_eq_and_monic h Q.2.1
  exact ⟨G, hm, hG⟩

/-- **A point of the generic fibre through `Q` that is unramified there**: the equation is a
monic lift of `Q`. -/
theorem exists_point_over (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ (Pm : MonicIrreducible F) (P : v.valuationSubring[X]),
      fracPoly v P = C (1 : F) * Pm.1 ∧ resPoly v P = Q.1 := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  obtain ⟨G, hm, hG⟩ := exists_monic_lift Q
  have hirr : Irreducible G :=
    Polynomial.Monic.irreducible_of_irreducible_map (IsLocalRing.residue v.valuationSubring) G hm
      (show Irreducible (G.map (IsLocalRing.residue v.valuationSubring)) by
        rw [← coe_mapRingHom, hG]
        exact Q.2.2)
  have hirr' : Irreducible (fracPoly v G) :=
    (hm.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  refine ⟨⟨fracPoly v G, hm.map _, hirr'⟩, G, ?_, hG⟩
  rw [C_1, one_mul]

end Models

/-! ### The diagram (1.3) -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- A class of `F(T)` has residues at only finitely many points of the line ((B1)). -/
theorem finite_setOf_residue_ne_zero {F : Type u} [Field F] {m n : ℤ} (h : m + 1 = n)
    (x : T.obj (RatFunc F) n) :
    {P : MonicIrreducible F | T.residue P.valuation P.unit P.ord_unit h x ≠ 0}.Finite :=
  T.finite_residue_ne_zero (fun P : MonicIrreducible F ↦ P.valuation) (fun P ↦ P.unit)
    (fun P ↦ P.ord_unit) (fun f ↦ MonicIrreducible.finite_setOf_ord_ne_zero f) h x

/-- Constants have no residue at the points of the line. -/
theorem residue_map_C {F : Type u} [Field F] (P : MonicIrreducible F) {m n : ℤ} (h : m + 1 = n)
    (a : T.obj F n) : T.residue P.valuation P.unit P.ord_unit h (T.map RatFunc.C n a) = 0 :=
  T.residue_map_eq_zero_of_trivial RatFunc.C P.valuation P.ord_C P.unit P.ord_unit h a

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  (hϖ : v.ord (ϖ : F) = 1) {u : Valuation (RatFunc F) ℤᵐ⁰}
  {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)

include hu

include hϖ

/-- The square of (1.3) on the left: on constants, `∂_{v[T]}` is `∂_v`. -/
theorem map_residue_gauss_C {m n : ℤ} (h : m + 1 = n) (a : T.obj F n) (t : Fˣ)
    (ht : v.ord (t : F) = 1) (htϖ : (t : F) = ϖ) :
    T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h (T.map RatFunc.C n a)) =
      T.map RatFunc.C m (T.residue v t ht h a) := by
  have hC : ∀ r : F, u.ord (RatFunc.C r) = (1 : ℕ) * v.ord r := by
    intro r
    rw [Nat.cast_one, one_mul]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    set r' : Fˣ := Units.mk0 r hr
    have e := v.eq_zpow_mul_unitPart t ht r'
    set w : Fˣ := (v.unitPart t ht r' : Fˣ) with hw
    have hw0 : v.ord (w : F) = 0 :=
      (v.mem_unitGroup_iff_ord_eq_zero _).1 (v.unitPart t ht r').2
    have hwO : v (w : F) ≤ 1 := (Valuation.le_one_iff_zero_le_ord v w.ne_zero).2 hw0.ge
    have huw : u.ord (RatFunc.C (w : F)) = 0 := by
      have hres : gaussRed v (C ⟨(w : F), hwO⟩) ≠ 0 := by
        intro h0
        change algebraMap _ _ (resPoly v (C ⟨(w : F), hwO⟩)) = 0 at h0
        rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective _), ← C_uniformizer_dvd_iff hϖ,
          C_dvd_iff_dvd_coeff] at h0
        have h1 := h0 0
        rw [coeff_C_zero] at h1
        obtain ⟨b, hb⟩ := h1
        have hb' : (w : F) = ϖ * (b : F) := congrArg Subtype.val hb
        have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)
        have hb0 : (b : F) ≠ 0 := fun h ↦ w.ne_zero (by rw [hb', h, mul_zero])
        rw [hb', Valuation.ord_mul v (v.ne_zero_iff.2 hϖ0) (v.ne_zero_iff.2 hb0), hϖ] at hw0
        have := (Valuation.le_one_iff_zero_le_ord v hb0).1 b.2
        omega
      have h1 := hu.ord_ev_eq_zero hres
      rwa [gaussEv_C] at h1
    have huϖ : u.ord (RatFunc.C (ϖ : F)) = 1 := by
      have h1 := hu.ord_eq_one
      rwa [gaussEv_C] at h1
    have hϖ0 : (RatFunc.C (ϖ : F) : RatFunc F) ≠ 0 :=
      (_root_.map_ne_zero _).2 fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)
    have hwC : (RatFunc.C (w : F) : RatFunc F) ≠ 0 := (_root_.map_ne_zero _).2 w.ne_zero
    have er : r = (t : F) ^ v.ord r * (w : F) := by
      have := congrArg (fun z : Fˣ ↦ (z : F)) e
      simpa [r'] using this
    conv_lhs => rw [er]
    rw [htϖ, map_mul, map_zpow₀, Valuation.ord_mul u (u.ne_zero_iff.2 (zpow_ne_zero _ hϖ0))
      (u.ne_zero_iff.2 hwC), Valuation.ord_zpow, huϖ, huw, mul_one, add_zero]
  obtain ⟨κf, hκ, hB⟩ := T.residue_map RatFunc.C v u t ht hu.uniformizer hu.ord_uniformizer 1
    one_pos hC h
  have hs : Units.map (RatFunc.C : F →+* RatFunc F) t = hu.uniformizer := Units.ext (by
    change RatFunc.C (t : F) = gaussEv v (C ϖ)
    rw [gaussEv_C, htϖ])
  have hcomp : ι.comp κf = RatFunc.C := RingHom.ext fun r ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have h1 := hκ x ⟨gaussEv v (C x), hu.le_one _⟩ (gaussEv_C x)
    rw [RingHom.comp_apply, h1, hu.map_residue]
    change algebraMap _ _ (resPoly v (C x)) = _
    rw [coe_mapRingHom, map_C, RatFunc.algebraMap_C]
  rw [hB a, Finset.sum_range_one, pow_zero, T.act_one, hs, Valuation.unitPartResidue_self,
    T.act_one, T.map_map, hcomp]

variable (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) {k m n : ℤ}
  (h₁ : m + 1 = n) (h₂ : k + 1 = m)

/-- `∂_Q ∘ ∂_{v[T]}` vanishes on constants. -/
theorem gaussBoundary_C (a : T.obj F n) :
    T.gaussBoundary v hu Q h₁ h₂ (T.map RatFunc.C n a) = 0 := by
  have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)
  change T.residue Q.valuation Q.unit Q.ord_unit h₂
    (T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h₁ (T.map RatFunc.C n a))) = 0
  rw [T.map_residue_gauss_C hϖ hu h₁ a (Units.mk0 _ hϖ0) hϖ rfl, T.residue_map_C]

variable (hHA : T.HA)

include hHA

/-- `∂_Q ∘ ∂_{v[T]}` vanishes on the classes without residues on the generic fibre. -/
theorem gaussBoundary_eq_zero_of_residue {x : T.obj (RatFunc F) n}
    (hx : ∀ P : MonicIrreducible F, T.residue P.valuation P.unit P.ord_unit h₁ x = 0) :
    T.gaussBoundary v hu Q h₁ h₂ x = 0 := by
  obtain ⟨a, rfl⟩ := hHA.exact F h₁ x hx
  exact T.gaussBoundary_C hϖ hu Q h₁ h₂ a

omit hu hϖ in
open Classical in
/-- A class with a given residue at one point and none elsewhere. -/
theorem exists_residue_single (h₁ : m + 1 = n) (Pm : MonicIrreducible F)
    (y : T.obj (IsLocalRing.ResidueField Pm.valuation.valuationSubring) m) :
    ∃ x : T.obj (RatFunc F) n, T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x = y ∧
      ∀ P' : MonicIrreducible F, P' ≠ Pm →
        T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0 := by
  obtain ⟨x, hx⟩ := hHA.surjective F h₁ (Pi.single (M := fun P : MonicIrreducible F ↦
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m) Pm y)
    ((Set.finite_singleton Pm).subset fun P hP ↦ by
      by_contra h
      exact hP (Pi.single_eq_of_ne h _))
  exact ⟨x, (hx Pm).trans (Pi.single_eq_same _ _),
    fun P hP ↦ (hx P).trans (Pi.single_eq_of_ne hP _)⟩

/-- **Morel's `∂_Q^{ϖ,P}`** (diagram (1.3)): `∂_Q ∘ ∂_{v[T]}` of a class of `F(T)` with the given
residue at `P` and none at the other points of the generic fibre. -/
def pointBoundary (Pm : MonicIrreducible F) :
    T.obj (IsLocalRing.ResidueField Pm.valuation.valuationSubring) m →+
      T.obj (IsLocalRing.ResidueField Q.valuation.valuationSubring) k :=
  AddMonoidHom.mk'
    (fun y ↦ T.gaussBoundary v hu Q h₁ h₂ (T.exists_residue_single hHA h₁ Pm y).choose)
    fun a b ↦ by
      obtain ⟨ha, ha'⟩ := (T.exists_residue_single hHA h₁ Pm a).choose_spec
      obtain ⟨hb, hb'⟩ := (T.exists_residue_single hHA h₁ Pm b).choose_spec
      obtain ⟨hc, hc'⟩ := (T.exists_residue_single hHA h₁ Pm (a + b)).choose_spec
      have h0 := T.gaussBoundary_eq_zero_of_residue hϖ hu Q h₁ h₂ hHA
        (x := (T.exists_residue_single hHA h₁ Pm (a + b)).choose -
          (T.exists_residue_single hHA h₁ Pm a).choose -
          (T.exists_residue_single hHA h₁ Pm b).choose) fun P ↦ by
        rcases eq_or_ne P Pm with rfl | hP
        · rw [map_sub, map_sub, hc, ha, hb, add_sub_cancel_left, sub_self]
        · rw [map_sub, map_sub, hc' P hP, ha' P hP, hb' P hP, sub_zero, sub_zero]
      rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h0
      exact h0

theorem pointBoundary_residue (Pm : MonicIrreducible F) {x : T.obj (RatFunc F) n}
    (hx : ∀ P' : MonicIrreducible F, P' ≠ Pm →
      T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) :
    T.pointBoundary hϖ hu Q h₁ h₂ hHA Pm
      (T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x) = T.gaussBoundary v hu Q h₁ h₂ x := by
  obtain ⟨ha, ha'⟩ := (T.exists_residue_single hHA h₁ Pm
    (T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x)).choose_spec
  refine sub_eq_zero.1 ?_
  change T.gaussBoundary v hu Q h₁ h₂ _ - T.gaussBoundary v hu Q h₁ h₂ x = 0
  rw [← map_sub]
  refine T.gaussBoundary_eq_zero_of_residue hϖ hu Q h₁ h₂ hHA fun P ↦ ?_
  rcases eq_or_ne P Pm with rfl | hP
  · rw [map_sub, ha, sub_self]
  · rw [map_sub, ha' P hP, hx P hP, sub_zero]

open Classical in
/-- `Σ_P ∂_Q^{ϖ,P}`, the right vertical map of (1.3) at the point `Q`. -/
def pointBoundarySum : (Π₀ P : MonicIrreducible F,
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m) →+
    T.obj (IsLocalRing.ResidueField Q.valuation.valuationSubring) k :=
  DFinsupp.sumAddHom fun P ↦ T.pointBoundary hϖ hu Q h₁ h₂ hHA P

open Classical in
theorem pointBoundarySum_single (Pm : MonicIrreducible F)
    (y : T.obj (IsLocalRing.ResidueField Pm.valuation.valuationSubring) m) :
    T.pointBoundarySum hϖ hu Q h₁ h₂ hHA (DFinsupp.single Pm y) =
      T.pointBoundary hϖ hu Q h₁ h₂ hHA Pm y :=
  DFinsupp.sumAddHom_single _ _ _

/-- **The diagram (1.3) commutes**: `∂_Q ∘ ∂_{v[T]} = Σ_P ∂_Q^{ϖ,P} ∘ ∂_P`. -/
theorem gaussBoundary_eq_sum (r : Π₀ P : MonicIrreducible F,
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m)
    (x : T.obj (RatFunc F) n)
    (hx : ∀ P : MonicIrreducible F, T.residue P.valuation P.unit P.ord_unit h₁ x = r P) :
    T.gaussBoundary v hu Q h₁ h₂ x = T.pointBoundarySum hϖ hu Q h₁ h₂ hHA r := by
  classical
  induction r using DFinsupp.induction generalizing x with
  | h0 =>
    rw [map_zero]
    exact T.gaussBoundary_eq_zero_of_residue hϖ hu Q h₁ h₂ hHA hx
  | ha Pm y r _ _ ih =>
    obtain ⟨ha, ha'⟩ := (T.exists_residue_single hHA h₁ Pm y).choose_spec
    set x₁ := (T.exists_residue_single hHA h₁ Pm y).choose
    have h := ih (x - x₁) fun P ↦ by
      rw [map_sub, hx P, DFinsupp.add_apply]
      rcases eq_or_ne P Pm with rfl | hP
      · rw [DFinsupp.single_eq_same, ha, add_sub_cancel_left]
      · rw [DFinsupp.single_eq_of_ne hP, ha' P hP, zero_add, sub_zero]
    rw [map_sub, sub_eq_iff_eq_add'] at h
    rw [map_add, T.pointBoundarySum_single, h, ← ha,
      T.pointBoundary_residue hϖ hu Q h₁ h₂ hHA Pm ha']

/-- **(B4) (i)**: `∂_Q^{ϖ,P} = 0` if `Q` is not on the closure of `P`. -/
theorem pointBoundary_eq_zero (hB : T.B4) {Pm : MonicIrreducible F} (h : ¬ Meets Q Pm) :
    T.pointBoundary hϖ hu Q h₁ h₂ hHA Pm = 0 := by
  obtain ⟨P, c, hP, hprim⟩ := exists_primitive hϖ Pm
  refine AddMonoidHom.ext fun y ↦ ?_
  obtain ⟨-, ha'⟩ := (T.exists_residue_single hHA h₁ Pm y).choose_spec
  exact (hB F v).boundary_eq_zero ϖ P Pm c hϖ hP hprim u ι hu Q
    (fun hd ↦ h ((meets_iff hϖ hP hprim).2 hd)) k m n h₁ h₂ _ ha'

/-- If `Pm` is the only point through `Q` at which `x` has a residue, the diagram (1.3) has one
term. -/
theorem pointBoundary_residue_of_meets (hB : T.B4) (Pm : MonicIrreducible F)
    {x : T.obj (RatFunc F) n} (hx : ∀ P' : MonicIrreducible F, Meets Q P' → P' ≠ Pm →
      T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) :
    T.pointBoundary hϖ hu Q h₁ h₂ hHA Pm
      (T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x) = T.gaussBoundary v hu Q h₁ h₂ x := by
  classical
  set r : Π₀ P : MonicIrreducible F,
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m :=
    DFinsupp.mk (T.finite_setOf_residue_ne_zero h₁ x).toFinset
      fun P ↦ T.residue P.1.valuation P.1.unit P.1.ord_unit h₁ x with hr
  have hxr : ∀ P : MonicIrreducible F,
      T.residue P.valuation P.unit P.ord_unit h₁ x = r P := fun P ↦ by
    rw [hr, DFinsupp.mk_apply]
    split_ifs with hP
    · rfl
    · exact not_not.1 fun h ↦ hP ((Set.Finite.mem_toFinset _).2 h)
  rw [T.gaussBoundary_eq_sum hϖ hu Q h₁ h₂ hHA r x hxr, pointBoundarySum,
    DFinsupp.sumAddHom_apply, hxr, DFinsupp.sum, Finset.sum_eq_single Pm (fun P _ hP ↦ ?_)
      fun h ↦ by rw [DFinsupp.notMem_support_iff.1 h, map_zero]]
  by_cases hm : Meets Q P
  · rw [← hxr, hx P hm hP, map_zero]
  · rw [T.pointBoundary_eq_zero hϖ hu Q h₁ h₂ hHA hB hm, AddMonoidHom.zero_apply]

/-- **(B4) (ii), injectivity**: let `Q` be a simple zero modulo `ϖ` of the monic equation `P` of
`Pm`. A class of `F[T]/P` in the kernel of `∂_Q^{ϖ,P}` has no residue at the point `Q` of the
divisor of `P`. -/
theorem residue_eq_zero_of_pointBoundary_eq_zero (hB : T.B4) {Pm : MonicIrreducible F}
    {P : v.valuationSubring[X]} (hP : fracPoly v P = Pm.1) (hprim : resPoly v P ≠ 0)
    {R : (IsLocalRing.ResidueField v.valuationSubring)[X]} (hPQ : resPoly v P = Q.1 * R)
    (hQR : ¬ Q.1 ∣ R) {w : Valuation (IsLocalRing.ResidueField Pm.valuation.valuationSubring) ℤᵐ⁰}
    {ιw : IsLocalRing.ResidueField w.valuationSubring →+*
      IsLocalRing.ResidueField Q.valuation.valuationSubring}
    (hw : IsLift (pointEv v Pm) (pointRed v Q) (C ϖ) w ιw)
    {y : T.obj (IsLocalRing.ResidueField Pm.valuation.valuationSubring) m}
    (hy : T.pointBoundary hϖ hu Q h₁ h₂ hHA Pm y = 0) :
    T.residue w hw.uniformizer hw.ord_uniformizer h₂ y = 0 := by
  obtain ⟨x, rfl, hx⟩ := T.exists_residue_single hHA h₁ Pm y
  have hR : Q.residueHom R ≠ 0 := by rwa [Ne, Q.residueHom_eq_zero_iff]
  rw [T.pointBoundary_residue hϖ hu Q h₁ h₂ hHA Pm hx,
    (hB F v).boundary_eq_neg ϖ P Pm 1 hϖ (by rw [C_1, one_mul, hP]) hprim u ι hu Q R hPQ hQR w ιw hw
      (Units.mk0 _ hR) rfl Pm.unit Pm.ord_unit (congrArg (algebraMap _ _) hP.symm) k m n h₁ h₂ x hx,
    neg_eq_zero] at hy
  refine T.map_injective_of_bijective ιw ⟨ιw.injective, hw.point_surjective⟩ k ?_
  have h := congrArg (T.act (-Units.mk0 _ hR)⁻¹) hy
  rwa [← T.act_mul, inv_mul_cancel, T.act_one, map_zero, ← map_zero (T.map ιw k)] at h

/-- **(B4) (ii)**: `∂_Q^{ϖ,P}` is onto if `Q` is a simple zero of the equation of `P` modulo
`ϖ`. -/
theorem pointBoundary_surjective (hB : T.B4) {Pm : MonicIrreducible F}
    {P : v.valuationSubring[X]} {c : F} (hP : fracPoly v P = C c * Pm.1)
    (hprim : resPoly v P ≠ 0) {R : (IsLocalRing.ResidueField v.valuationSubring)[X]}
    (hPQ : resPoly v P = Q.1 * R) (hQR : ¬ Q.1 ∣ R) :
    Function.Surjective (T.pointBoundary hϖ hu Q h₁ h₂ hHA Pm) := by
  intro z
  obtain ⟨w, ιw, hw⟩ := exists_isLift_point hϖ hP hprim hPQ hQR
  have ha0 : Q.residueHom R ≠ 0 := by rwa [Ne, Q.residueHom_eq_zero_iff]
  set a := Units.mk0 _ ha0 with ha
  have hp1 := ord_gaussEv_primitive (Pm := Pm) hP hprim
  have hp0 : gaussEv v P ≠ 0 := fun h0 ↦ by
    rw [h0, Valuation.ord_zero] at hp1
    exact zero_ne_one hp1
  set p : (RatFunc F)ˣ := Units.mk0 _ hp0
  have hp : Pm.valuation.ord (p : RatFunc F) = 1 := hp1
  obtain ⟨c₁, hc₁⟩ := ((T.unramifiedTheory k).map_bijective ιw
    ⟨ιw.injective, hw.point_surjective⟩).2
    (-(T.act (-a)⁻¹ z))
  obtain ⟨c₂, hc₂⟩ := T.residue_surjective w hw.uniformizer hw.ord_uniformizer h₂ c₁
  obtain ⟨x₀, hx₀⟩ := T.residue_surjective Pm.valuation p hp h₁ c₂
  obtain ⟨x, hx, hx'⟩ := T.exists_residue_single hHA h₁ Pm
    (T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x₀)
  refine ⟨T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x, ?_⟩
  have hxp : T.residue Pm.valuation p hp h₁ x = c₂ := by
    rw [T.residue_eq_act_residue Pm.valuation Pm.unit p Pm.ord_unit hp h₁, hx,
      ← T.residue_eq_act_residue Pm.valuation Pm.unit p Pm.ord_unit hp h₁, hx₀]
  rw [T.pointBoundary_residue hϖ hu Q h₁ h₂ hHA Pm hx',
    (hB F v).boundary_eq_neg ϖ P Pm c hϖ hP hprim u ι hu Q R hPQ hQR w ιw hw a rfl p hp rfl
      k m n h₁ h₂ x hx', hxp, hc₂]
  change -T.act (-a) ((T.unramifiedTheory k).map ιw c₁) = z
  rw [hc₁, map_neg, neg_neg, ← T.act_mul, mul_inv_cancel, T.act_one]

/-! ### The exact sequence (1.4) and Lemma 1.39 -/

/-- **The exactness of (1.4)**: a class of `κ(v)(T)` and residues on the generic fibre with
`∂_Q z = Σ_P ∂_Q^{ϖ,P} r_P` for every `Q` come from one class of `F(T)`. -/
theorem exists_forall_residue_eq
    (z : T.obj (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) m)
    (r : Π₀ P : MonicIrreducible F,
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m)
    (h : ∀ Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring),
      T.residue Q.valuation Q.unit Q.ord_unit h₂ z =
        T.pointBoundarySum hϖ hu Q h₁ h₂ hHA r) :
    ∃ x : T.obj (RatFunc F) n,
      (∀ P : MonicIrreducible F, T.residue P.valuation P.unit P.ord_unit h₁ x = r P) ∧
      T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h₁ x) = z := by
  classical
  have hfin : {P : MonicIrreducible F | r P ≠ 0}.Finite :=
    r.support.finite_toSet.subset fun P hP ↦ DFinsupp.mem_support_iff.2 hP
  obtain ⟨x₀, hx₀⟩ := hHA.surjective F h₁ (fun P ↦ r P) hfin
  set z' := z - T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h₁ x₀) with hz'
  obtain ⟨c, hc⟩ := hHA.exact (IsLocalRing.ResidueField v.valuationSubring) h₂ z' fun Q ↦ by
    rw [hz', map_sub, h Q, ← T.gaussBoundary_eq_sum hϖ hu Q h₁ h₂ hHA r x₀ hx₀]
    exact sub_self _
  have hϖ0 : (ϖ : F) ≠ 0 := fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)
  obtain ⟨a, ha⟩ := T.residue_surjective v (Units.mk0 _ hϖ0) hϖ h₁ c
  refine ⟨x₀ + T.map RatFunc.C n a, fun P ↦ ?_, ?_⟩
  · rw [map_add, hx₀ P, T.residue_map_C, add_zero]
  · rw [map_add, map_add, T.map_residue_gauss_C hϖ hu h₁ a (Units.mk0 _ hϖ0) hϖ rfl, ha, hc, hz',
      add_sub_cancel]

/-- **Lemma 1.39**: at a closed point `Q` of the special fibre only the points of the generic
fibre through `Q` matter. Residues `r` at those points and a class `z` of `κ(v)(T)` with
`∂_Q z = Σ_P ∂_Q^{ϖ,P} r_P` come from a class of `F(T)`. -/
theorem exists_forall_residue_eq_of_meets (hB : T.B4)
    (z : T.obj (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) m)
    (r : Π₀ P : MonicIrreducible F,
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m)
    (h : T.residue Q.valuation Q.unit Q.ord_unit h₂ z =
      T.pointBoundarySum hϖ hu Q h₁ h₂ hHA r) :
    ∃ x : T.obj (RatFunc F) n,
      (∀ P : MonicIrreducible F, Meets Q P →
        T.residue P.valuation P.unit P.ord_unit h₁ x = r P) ∧
      T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h₁ x) = z := by
  classical
  choose L G hL hG using fun Q' : MonicIrreducible
    (IsLocalRing.ResidueField v.valuationSubring) ↦ exists_point_over hϖ Q'
  have hprim : ∀ Q', resPoly v (G Q') ≠ 0 := fun Q' ↦ by
    rw [hG]
    exact Q'.2.2.ne_zero
  -- the points `L Q'` meet the special fibre at `Q'` only
  have hmeets : ∀ Q' Q'', Meets Q' (L Q'') → Q' = Q'' := fun Q' Q'' hm ↦ by
    rw [meets_iff hϖ (hL Q'') (hprim Q''), hG] at hm
    exact MonicIrreducible.eq_of_dvd hm
  set δ : ∀ Q' : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring),
      T.obj (IsLocalRing.ResidueField Q'.valuation.valuationSubring) k := fun Q' ↦
    T.residue Q'.valuation Q'.unit Q'.ord_unit h₂ z - T.pointBoundarySum hϖ hu Q' h₁ h₂ hHA r
    with hδ
  have hfin : {Q' | δ Q' ≠ 0}.Finite := by
    have hP : ∀ P : MonicIrreducible F, {Q' | Meets Q' P}.Finite := fun P ↦ by
      obtain ⟨P₀, c, hP₀, hprim₀⟩ := exists_primitive hϖ P
      exact (MonicIrreducible.finite_setOf_dvd hprim₀).subset fun Q' hQ' ↦
        (meets_iff hϖ hP₀ hprim₀).1 hQ'
    refine ((T.finite_setOf_residue_ne_zero h₂ z).union
      (r.support.finite_toSet.biUnion fun P _ ↦ hP P)).subset fun Q' hQ' ↦ ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    refine hQ' ?_
    have h1 : T.residue Q'.valuation Q'.unit Q'.ord_unit h₂ z = 0 := not_not.1 hc.1
    have h2 : T.pointBoundarySum hϖ hu Q' h₁ h₂ hHA r = 0 := by
      change DFinsupp.sumAddHom (fun P ↦ T.pointBoundary hϖ hu Q' h₁ h₂ hHA P) r = 0
      rw [DFinsupp.sumAddHom_apply]
      refine Finset.sum_eq_zero fun P hPs ↦ ?_
      change T.pointBoundary hϖ hu Q' h₁ h₂ hHA P (r P) = 0
      rw [T.pointBoundary_eq_zero hϖ hu Q' h₁ h₂ hHA hB, AddMonoidHom.zero_apply]
      exact fun hm ↦ hc.2 (Set.mem_biUnion hPs hm)
    rw [hδ]
    change _ - _ = 0
    rw [h1, h2, sub_zero]
  choose y hy using fun Q' ↦ T.pointBoundary_surjective hϖ hu Q' h₁ h₂ hHA hB (hL Q') (hprim Q')
    (R := 1) (by rw [hG, mul_one]) (fun hd ↦ Q'.2.2.not_isUnit (isUnit_of_dvd_one hd)) (δ Q')
  set r' := r + ∑ Q' ∈ hfin.toFinset, DFinsupp.single (L Q') (y Q') with hr'
  have h' : ∀ Q'', T.residue Q''.valuation Q''.unit Q''.ord_unit h₂ z =
      T.pointBoundarySum hϖ hu Q'' h₁ h₂ hHA r' := by
    intro Q''
    have hs : T.pointBoundarySum hϖ hu Q'' h₁ h₂ hHA
        (∑ Q' ∈ hfin.toFinset, DFinsupp.single (L Q') (y Q')) = δ Q'' := by
      rw [map_sum]
      rw [Finset.sum_eq_single Q'']
      · rw [T.pointBoundarySum_single, hy]
      · intro Q' _ hne
        rw [T.pointBoundarySum_single, T.pointBoundary_eq_zero hϖ hu Q'' h₁ h₂ hHA hB,
          AddMonoidHom.zero_apply]
        exact fun hm ↦ hne (hmeets _ _ hm).symm
      · intro hn
        rw [Set.Finite.mem_toFinset] at hn
        have h0 : δ Q'' = 0 := not_not.1 hn
        rw [T.pointBoundarySum_single, hy, h0]
    rw [hr', map_add, hs, hδ]
    change _ = _ + (_ - _)
    rw [add_sub_cancel]
  obtain ⟨x, hx, hxu⟩ := T.exists_forall_residue_eq hϖ hu h₁ h₂ hHA z r' h'
  refine ⟨x, fun P hP ↦ ?_, hxu⟩
  have h0 : (∑ Q' ∈ hfin.toFinset, DFinsupp.single (β := fun P : MonicIrreducible F ↦
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m) (L Q') (y Q')) P = 0 := by
    rw [DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun Q' hQ' ↦ DFinsupp.single_eq_of_ne fun e ↦ ?_
    rw [Set.Finite.mem_toFinset] at hQ'
    obtain rfl := hmeets Q Q' (e ▸ hP)
    refine hQ' ?_
    rw [hδ]
    change _ - _ = 0
    rw [h, sub_self]
  rw [hx P, hr', DFinsupp.add_apply, h0, add_zero]

end ResidueTheory

end AtlasOfSpheres

end
