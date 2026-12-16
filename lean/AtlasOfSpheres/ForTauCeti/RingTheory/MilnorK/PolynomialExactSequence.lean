/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Data.DFinsupp.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.RingTheory.MilnorK.PolynomialFiltration.GradedPiece
public import TauCeti.RingTheory.MilnorK.TotalResidue
public import TauCeti.RingTheory.MilnorK.Ramification
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Milnor's exact sequence for `F(T)`

For a field `F` and every `n`, the sequence

`0 → K^M_{n+1}(F) → K^M_{n+1}(F(T)) → ⊕_P K^M_n(F[T]/P) → 0`

is exact, `P` over the monic irreducible polynomials, with TauCeti's residues `∂_P`
(`MilnorK.ratFuncResidue`) as the second map (J. Milnor, *Algebraic K-theory and quadratic
forms*, Invent. Math. 9 (1970); Weibel, *K-book*, chapter III). In degree `0` the map
`K^M_0(F) → K^M_0(F(T))` is onto. The proof is Milnor's: TauCeti has the filtration `L_d` by the
degrees of the polynomials, `L_0`, exhaustiveness and the graded pieces `L_{d+1}/L_d`; here they
are put together by induction on `d`.

* `ratFuncTotalResidue`: the sum of the residues, into the direct sum.
* `ratFunc_injective_exact_surjective`: the short exact sequence.
* `surjective_map_ratFuncC_degree_zero`: degree `0`.
* `ratFuncResidue_X_ofUnit_X_mul`: `∂_(T)({T}α) = (-1)^n α` for `α ∈ K^M_n(F)`, and
  `ratFuncResidue_X_mul_ofUnit_X`: `∂_(T)(α{T}) = α`. The sign is that of TauCeti's residue, which
  takes the uniformizer in the last slot.
-/

@[expose] public section

universe u

open TauCeti TauCeti.MilnorK Polynomial

open scoped DirectSum

noncomputable section

namespace TauCeti.MilnorK

variable (F : Type u) [Field F]

/-- The index set of the sum: the monic irreducible polynomials, the closed points of the affine
line. -/
abbrev MonicIrreduciblePoly : Type u := {P : F[X] // P.Monic ∧ Irreducible P}

/-! ### Finiteness of the support -/

/-- A non-zero polynomial has only finitely many monic irreducible divisors. -/
theorem finite_setOf_monicIrreducible_dvd {q : F[X]} (hq : q ≠ 0) :
    {P : MonicIrreduciblePoly F | (P : F[X]) ∣ q}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.normalizedFactors q).toFinset.finite_toSet.preimage
    (f := fun P : MonicIrreduciblePoly F ↦ (P : F[X]))
    Subtype.val_injective.injOn).subset fun P hP ↦ ?_
  obtain ⟨Q, hQ, h⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hq P.2.2 hP
  have hQm : Q.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor _ hQ]
    exact monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hQ).ne_zero
  have e : (P : F[X]) = Q := eq_of_monic_of_associated P.2.1 hQm h
  rw [Set.mem_preimage, Finset.mem_coe, e]
  exact Multiset.mem_toFinset.2 hQ

/-- A non-zero rational function has order zero at all but finitely many finite places. -/
theorem finite_setOf_ord_adicOfIrreducible_ne_zero (f : (RatFunc F)ˣ) :
    {P : MonicIrreduciblePoly F |
      (Place.adicOfIrreducible P.2.2).valuation.ord (f : RatFunc F) ≠ 0}.Finite := by
  have hn : (f : RatFunc F).num ≠ 0 := RatFunc.num_ne_zero f.ne_zero
  have hd : (f : RatFunc F).denom ≠ 0 := (f : RatFunc F).denom_ne_zero
  refine (finite_setOf_monicIrreducible_dvd F (mul_ne_zero hn hd)).subset fun P hP ↦ ?_
  by_contra h
  have h1 : ¬ (P : F[X]) ∣ (f : RatFunc F).num := fun h' ↦ h (h'.mul_right _)
  have h2 : ¬ (P : F[X]) ∣ (f : RatFunc F).denom := fun h' ↦ h (h'.mul_left _)
  apply hP
  have hf : (f : RatFunc F) = algebraMap F[X] (RatFunc F) (f : RatFunc F).num /
      algebraMap F[X] (RatFunc F) (f : RatFunc F).denom := (RatFunc.num_div_denom _).symm
  have en := Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd P.2.2 h1
  have ed := Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd P.2.2 h2
  have hn' : algebraMap F[X] (RatFunc F) (f : RatFunc F).num ≠ 0 :=
    RatFunc.algebraMap_ne_zero hn
  have hd' : algebraMap F[X] (RatFunc F) (f : RatFunc F).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hd
  rw [← Place.ord_valuation] at en ed
  have key := Valuation.ord_mul (Place.adicOfIrreducible P.2.2).valuation
    ((Valuation.ne_zero_iff _).2 (div_ne_zero hn' hd')) ((Valuation.ne_zero_iff _).2 hd')
  rw [div_mul_cancel₀ _ hd', ← hf, en, ed, add_zero] at key
  exact key.symm

/-- The residues of a class vanish at all but finitely many finite places. -/
theorem finite_setOf_ratFuncResidue_ne_zero (x : MilnorK (RatFunc F)) :
    {P : MonicIrreduciblePoly F | ratFuncResidue F P.2.2 x ≠ 0}.Finite := by
  classical
  induction x using induction_on_symbol with
  | symbol l =>
    refine (l.toFinset.finite_toSet.biUnion fun f _ ↦
      finite_setOf_ord_adicOfIrreducible_ne_zero F f).subset fun P hP ↦ ?_
    by_contra h
    refine hP (ratFuncResidue_symbol_of_forall_ord_eq_zero P.2.2 fun f hf ↦ ?_)
    by_contra hne
    exact h (Set.mem_biUnion (List.mem_toFinset.2 hf) ((Place.ord_valuation _ _).trans_ne hne))
  | zero => simp
  | add x y hx hy =>
    refine (hx.union hy).subset fun P hP ↦ ?_
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hP (by rw [map_add, not_not.1 h.1, not_not.1 h.2, add_zero])
  | zsmul n x hx =>
    exact hx.subset fun P hP h ↦ hP (by rw [map_zsmul, h, smul_zero])

/-! ### The maps -/

/-- The sum of the residues `∂_P` of a class of `K^M_*(F(T))`, over the monic irreducible
polynomials `P`. -/
def ratFuncTotalResidue :
    MilnorK (RatFunc F) →+ ⨁ P : MonicIrreduciblePoly F, MilnorK (F[X] ⧸ Ideal.span {(P : F[X])})
    where
  toFun x := DFinsupp.ofSupportFinite (fun P ↦ ratFuncResidue F P.2.2 x)
    (finite_setOf_ratFuncResidue_ne_zero F x)
  map_zero' := DFinsupp.ext fun P ↦ by
    rw [DFinsupp.ofSupportFinite_apply, map_zero, DirectSum.zero_apply]
  map_add' x y := by
    refine DFinsupp.ext fun P ↦ ?_
    rw [DirectSum.add_apply]
    simp only [DFinsupp.ofSupportFinite_apply, map_add]

@[simp]
theorem ratFuncTotalResidue_apply (x : MilnorK (RatFunc F)) (P : MonicIrreduciblePoly F) :
    ratFuncTotalResidue F x P = ratFuncResidue F P.2.2 x :=
  DFinsupp.ofSupportFinite_apply _ _ P

theorem ratFuncTotalResidue_eq_zero_iff (x : MilnorK (RatFunc F)) :
    ratFuncTotalResidue F x = 0 ↔ ∀ P : MonicIrreduciblePoly F, ratFuncResidue F P.2.2 x = 0 :=
  ⟨fun h P ↦ by rw [← ratFuncTotalResidue_apply, h, DirectSum.zero_apply],
    fun h ↦ DFinsupp.ext fun P ↦ (ratFuncTotalResidue_apply F x P).trans (h P)⟩

/-- The residues of constant classes vanish: the composite of the sequence is zero. -/
theorem ratFuncResidue_map_C {P : F[X]} (hP : Irreducible P) (x : MilnorK F) :
    ratFuncResidue F hP (MilnorK.map (RatFunc.C : F →+* RatFunc F) x) = 0 := by
  induction x using induction_on_symbol with
  | symbol l =>
    rw [map_symbol]
    refine ratFuncResidue_symbol_of_forall_ord_eq_zero hP fun f hf ↦ ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hf
    rw [Units.coe_map, MonoidHom.coe_ofClass, ← RatFunc.algebraMap_C]
    exact Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd hP fun h ↦
      hP.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.2 (isUnit_iff_ne_zero.2 r.ne_zero)))
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | zsmul n x hx => rw [map_zsmul, map_zsmul, hx, smul_zero]

/-! ### Exactness -/

/-- A class of `L_d` without residues lies in `L_0`: the induction on the degree. -/
theorem mem_polynomialFiltration_zero_of_ratFuncResidue_eq_zero (n d : ℕ)
    {x : MilnorK (RatFunc F)} (hx : x ∈ polynomialFiltration F (n + 1) d)
    (h : ∀ P : MonicIrreduciblePoly F, ratFuncResidue F P.2.2 x = 0) :
    x ∈ polynomialFiltration F (n + 1) 0 := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    refine ih ?_
    set y : polynomialFiltrationGradedPiece F (n + 1) d := Submodule.Quotient.mk ⟨x, hx⟩ with hy
    have hy0 : (polynomialFiltrationGradedEquiv F n d).symm y = 0 := by
      refine DFinsupp.ext fun π ↦ ?_
      rw [polynomialFiltrationGradedEquiv_symm_apply, DirectSum.zero_apply]
      refine Subtype.ext ?_
      rw [hy, coe_polynomialFiltrationResidue_mk, ZeroMemClass.coe_zero]
      exact h ⟨π.1, π.2.1, π.2.2.1⟩
    rw [LinearEquiv.map_eq_zero_iff, hy, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_submoduleOf] at hy0
    exact hy0

/-- **Exactness in the middle**: a class of `K^M_n(F(T))` without residues is constant. -/
theorem exists_map_C_eq_of_ratFuncResidue_eq_zero (n : ℕ) {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) n)
    (h : ∀ P : MonicIrreduciblePoly F, ratFuncResidue F P.2.2 x = 0) :
    ∃ a ∈ degree F n, MilnorK.map (RatFunc.C : F →+* RatFunc F) a = x := by
  have h0 : x ∈ polynomialFiltration F n 0 := by
    rw [← iSup_polynomialFiltration,
      Submodule.mem_iSup_of_directed _ (polynomialFiltration_mono n).directed_le] at hx
    obtain ⟨d, hd⟩ := hx
    cases n with
    | zero =>
      rw [polynomialFiltration_eq_pow, pow_zero] at hd ⊢
      exact hd
    | succ n => exact mem_polynomialFiltration_zero_of_ratFuncResidue_eq_zero F n d hd h
  rw [polynomialFiltration_zero] at h0
  obtain ⟨a, ha, e⟩ := h0
  exact ⟨a, ha, by rwa [← RatFunc.algebraMap_eq_C]⟩

/-- **Degree `0`**: `K^M_0(F) → K^M_0(F(T))` is onto (and `⊕_P K^M_{-1}` is zero). -/
theorem surjective_map_ratFuncC_degree_zero {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) 0) :
    ∃ a ∈ degree F 0, MilnorK.map (RatFunc.C : F →+* RatFunc F) a = x := by
  have h0 : x ∈ polynomialFiltration F 0 0 := by
    rw [← iSup_polynomialFiltration,
      Submodule.mem_iSup_of_directed _ (polynomialFiltration_mono 0).directed_le] at hx
    obtain ⟨d, hd⟩ := hx
    rw [polynomialFiltration_eq_pow, pow_zero] at hd ⊢
    exact hd
  rw [polynomialFiltration_zero] at h0
  obtain ⟨a, ha, e⟩ := h0
  exact ⟨a, ha, by rwa [← RatFunc.algebraMap_eq_C]⟩

/-! ### Surjectivity -/

/-- Every family of residues at the places of degree at most `d` occurs in `L_d`. -/
theorem exists_mem_polynomialFiltration_ratFuncResidue_eq (n d : ℕ)
    (y : (P : MonicIrreduciblePoly F) → MilnorK (F[X] ⧸ Ideal.span {(P : F[X])}))
    (hy : ∀ P, y P ∈ degree _ n) (hfin : {P | y P ≠ 0}.Finite) :
    ∃ x ∈ polynomialFiltration F (n + 1) d,
      ∀ P : MonicIrreduciblePoly F, (P : F[X]).natDegree ≤ d → ratFuncResidue F P.2.2 x = y P := by
  classical
  induction d generalizing y with
  | zero =>
    refine ⟨0, zero_mem _, fun P hP ↦ ?_⟩
    exact absurd (P.2.2.natDegree_pos) (by omega)
  | succ d ih =>
    -- the places of degree `d + 1`: the graded piece
    let ι := {π : F[X] // π.Monic ∧ Irreducible π ∧ π.natDegree = d + 1}
    let e : ι → MonicIrreduciblePoly F := fun π ↦ ⟨π.1, π.2.1, π.2.2.1⟩
    have he : Function.Injective e := fun a b h ↦
      Subtype.ext (congrArg (fun P : MonicIrreduciblePoly F ↦ (P : F[X])) h)
    let z : ⨁ π : ι, degree (F[X] ⧸ Ideal.span {(π : F[X])}) n :=
      DFinsupp.ofSupportFinite (fun π ↦ ⟨y (e π), hy (e π)⟩)
        ((hfin.preimage he.injOn).subset fun π hπ h ↦ hπ (Subtype.ext h))
    obtain ⟨⟨x₁, hx₁⟩, h₁⟩ := Submodule.Quotient.mk_surjective _
      (polynomialFiltrationGradedEquiv F n d z)
    have hres₁ : ∀ π : ι, ratFuncResidue F π.2.2.1 x₁ = y (e π) := fun π ↦ by
      have := polynomialFiltrationGradedEquiv_symm_apply
        (polynomialFiltrationGradedEquiv F n d z) π
      rw [LinearEquiv.symm_apply_apply, ← h₁] at this
      have := congrArg Subtype.val this
      rw [coe_polynomialFiltrationResidue_mk] at this
      rw [← this, DFinsupp.ofSupportFinite_apply]
    -- the places of smaller degree: induction
    have hx₁' : x₁ ∈ degree (RatFunc F) (n + 1) := polynomialFiltration_le_degree _ _ hx₁
    obtain ⟨x₂, hx₂, h₂⟩ := ih (fun P ↦ y P - ratFuncResidue F P.2.2 x₁)
      (fun P ↦ sub_mem (hy P) (ratFuncResidue_mem_degree P.2.2 hx₁'))
      ((hfin.union (finite_setOf_ratFuncResidue_ne_zero F x₁)).subset fun P hP ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h hP
        exact hP (by rw [h.1, h.2, sub_zero]))
    refine ⟨x₁ + x₂, add_mem hx₁ (polynomialFiltration_mono _ d.le_succ hx₂), fun P hP ↦ ?_⟩
    rw [map_add]
    rcases Nat.lt_or_eq_of_le hP with hP | hP
    · rw [h₂ P (by omega), add_sub_cancel]
    · rw [ratFuncResidue_eq_zero_of_mem_polynomialFiltration P.2.2 (by omega) hx₂, add_zero]
      exact hres₁ ⟨P.1, P.2.1, P.2.2, hP⟩

/-- **Surjectivity**: every finite family of classes of `K^M_n(F[T]/P)` is the family of residues
of a class of `K^M_{n+1}(F(T))`. -/
theorem exists_mem_degree_ratFuncResidue_eq (n : ℕ)
    (y : (P : MonicIrreduciblePoly F) → MilnorK (F[X] ⧸ Ideal.span {(P : F[X])}))
    (hy : ∀ P, y P ∈ degree _ n) (hfin : {P | y P ≠ 0}.Finite) :
    ∃ x ∈ degree (RatFunc F) (n + 1),
      ∀ P : MonicIrreduciblePoly F, ratFuncResidue F P.2.2 x = y P := by
  classical
  set d := hfin.toFinset.sup fun P ↦ (P : F[X]).natDegree with hd
  obtain ⟨x, hx, h⟩ := exists_mem_polynomialFiltration_ratFuncResidue_eq F n d y hy hfin
  refine ⟨x, polynomialFiltration_le_degree _ _ hx, fun P ↦ ?_⟩
  by_cases hP : (P : F[X]).natDegree ≤ d
  · exact h P hP
  · rw [ratFuncResidue_eq_zero_of_mem_polynomialFiltration P.2.2 (by omega) hx]
    by_contra hc
    exact hP (Finset.le_sup (f := fun P : MonicIrreduciblePoly F ↦ (P : F[X]).natDegree)
      (hfin.mem_toFinset.2 (Ne.symm hc)))

/-! ### The short exact sequence -/

/-- `K^M_n(F) → K^M_n(F(T))`. -/
def mapRatFuncCDegree (n : ℕ) : degree F n →+ degree (RatFunc F) n where
  toFun a := ⟨MilnorK.map (RatFunc.C : F →+* RatFunc F) a, map_mem_degree _ a.2⟩
  map_zero' := Subtype.ext (map_zero (MilnorK.map (RatFunc.C : F →+* RatFunc F)))
  map_add' _ _ := Subtype.ext (map_add (MilnorK.map (RatFunc.C : F →+* RatFunc F)) _ _)

@[simp]
theorem coe_mapRatFuncCDegree (n : ℕ) (a : degree F n) :
    (mapRatFuncCDegree F n a : MilnorK (RatFunc F)) =
      MilnorK.map (RatFunc.C : F →+* RatFunc F) a :=
  rfl

open scoped Classical in
/-- `∂ : K^M_{n+1}(F(T)) → ⊕_P K^M_n(F[T]/P)`. -/
def ratFuncTotalResidueDegree (n : ℕ) :
    degree (RatFunc F) (n + 1) →+
      ⨁ P : MonicIrreduciblePoly F, degree (F[X] ⧸ Ideal.span {(P : F[X])}) n where
  toFun x := DFinsupp.ofSupportFinite
    (fun P ↦ ⟨ratFuncResidue F P.2.2 x, ratFuncResidue_mem_degree P.2.2 x.2⟩)
    ((finite_setOf_ratFuncResidue_ne_zero F x).subset fun _ hP h ↦ hP (Subtype.ext h))
  map_zero' := DFinsupp.ext fun P ↦ Subtype.ext <| by
    rw [DFinsupp.ofSupportFinite_apply, DirectSum.zero_apply]
    exact map_zero (ratFuncResidue F P.2.2)
  map_add' x y := by
    refine DFinsupp.ext fun P ↦ Subtype.ext ?_
    rw [DirectSum.add_apply]
    simp only [DFinsupp.ofSupportFinite_apply]
    exact map_add (ratFuncResidue F P.2.2) x.1 y.1

@[simp]
theorem coe_ratFuncTotalResidueDegree_apply (n : ℕ) (x : degree (RatFunc F) (n + 1))
    (P : MonicIrreduciblePoly F) :
    (ratFuncTotalResidueDegree F n x P : MilnorK (F[X] ⧸ Ideal.span {(P : F[X])})) =
      ratFuncResidue F P.2.2 x := by
  rw [ratFuncTotalResidueDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    DFinsupp.ofSupportFinite_apply]

/-- **Milnor's exact sequence**:
`0 → K^M_{n+1}(F) → K^M_{n+1}(F(T)) → ⊕_P K^M_n(F[T]/P) → 0` is exact. -/
theorem ratFunc_injective_exact_surjective (n : ℕ) :
    Function.Injective (mapRatFuncCDegree F (n + 1)) ∧
      Function.Exact (mapRatFuncCDegree F (n + 1)) (ratFuncTotalResidueDegree F n) ∧
      Function.Surjective (ratFuncTotalResidueDegree F n) := by
  classical
  refine ⟨fun a b h ↦ Subtype.ext (map_ratFunc_C_injective (congrArg Subtype.val h)),
    fun x ↦ ⟨fun h ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · obtain ⟨a, ha, e⟩ := exists_map_C_eq_of_ratFuncResidue_eq_zero F (n + 1) x.2 fun P ↦ by
      rw [← coe_ratFuncTotalResidueDegree_apply, h, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  · rintro ⟨a, rfl⟩
    refine DFinsupp.ext fun P ↦ Subtype.ext ?_
    rw [coe_ratFuncTotalResidueDegree_apply, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact ratFuncResidue_map_C F P.2.2 _
  · obtain ⟨x, hx, e⟩ := exists_mem_degree_ratFuncResidue_eq F n (fun P ↦ (z P).1)
      (fun P ↦ (z P).2) ((DFinsupp.finite_support z).subset fun P hP h ↦
        hP (by rw [show z P = 0 from h, ZeroMemClass.coe_zero]))
    exact ⟨⟨x, hx⟩, DFinsupp.ext fun P ↦ Subtype.ext
      ((coe_ratFuncTotalResidueDegree_apply F n ⟨x, hx⟩ P).trans (e P))⟩

/-! ### The residue at `T` -/

/-- **`∂_(T)(α{T}) = α`** for a class `α` of `K^M_n(F)`, read in `F[T]/(T)`. -/
theorem ratFuncResidue_X_mul_ofUnit_X {n : ℕ} {α : MilnorK F} (hα : α ∈ degree F n) :
    ratFuncResidue F irreducible_X (MilnorK.map (RatFunc.C : F →+* RatFunc F) α *
        ofUnit (RatFunc.polyUnit (X : F[X]) X_ne_zero)) =
      MilnorK.map ((Ideal.Quotient.mk (Ideal.span {(X : F[X])})).comp C) α := by
  rw [degree_eq_span] at hα
  induction hα using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    set c : F →+* F[X] ⧸ Ideal.span {(X : F[X])} := (Ideal.Quotient.mk _).comp C
    set f : Fˣ →* (F[X] ⧸ Ideal.span {(X : F[X])})ˣ := Units.map (c : F →* _)
    have h := ratFuncResidue_symbol_ofFn_append (F := F) irreducible_X
      (fun i : Fin l.length ↦ f l[(i : ℕ)]) (fun i ↦ C (l[(i : ℕ)] : F))
      (fun i ↦ rfl) (fun i ↦ Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom l[(i : ℕ)])
      (fun i ↦ by simp) (RatFunc.polyUnit (X : F[X]) X_ne_zero) (by simp)
    rw [map_symbol, map_symbol, ← symbol_singleton, ← symbol_append]
    have e₁ : List.ofFn (fun i : Fin l.length ↦
        Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom l[(i : ℕ)]) =
        l.map (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom) :=
      List.ofFn_getElem_eq_map l (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom)
    have e₂ : List.ofFn (fun i : Fin l.length ↦ f l[(i : ℕ)]) =
        l.map f :=
      List.ofFn_getElem_eq_map l f
    rw [e₁, e₂] at h
    exact h
  | zero => rw [map_zero, zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add]
  | smul k x _ hx => rw [map_zsmul, smul_mul_assoc, map_zsmul, hx, map_zsmul]

/-- **`∂_(T)({T}α) = (-1)^n α`** for `α ∈ K^M_n(F)`: with the uniformizer in the first slot,
TauCeti's residue has the sign of graded commutativity. Morel's residue, with
`∂([π][u₂]⋯) = [ū₂]⋯`, is `(-1)^n` times this one. -/
theorem ratFuncResidue_X_ofUnit_X_mul {n : ℕ} {α : MilnorK F} (hα : α ∈ degree F n) :
    ratFuncResidue F irreducible_X (ofUnit (RatFunc.polyUnit (X : F[X]) X_ne_zero) *
        MilnorK.map (RatFunc.C : F →+* RatFunc F) α) =
      (-1) ^ n * MilnorK.map ((Ideal.Quotient.mk (Ideal.span {(X : F[X])})).comp C) α := by
  rw [ofUnit_mul_of_mem_degree _ (map_mem_degree _ hα), ← ratFuncResidue_X_mul_ofUnit_X F hα]
  rcases neg_one_pow_eq_or (MilnorK (RatFunc F)) n with h | h <;>
    rcases Nat.even_or_odd n with hn | hn
  · rw [h, one_mul, hn.neg_one_pow, one_mul]
  · rw [hn.neg_one_pow] at h
    rw [hn.neg_one_pow, hn.neg_one_pow, neg_one_mul, neg_one_mul, map_neg]
  · rw [hn.neg_one_pow, hn.neg_one_pow, one_mul, one_mul]
  · rw [hn.neg_one_pow, hn.neg_one_pow, neg_one_mul, neg_one_mul, map_neg]

end TauCeti.MilnorK
