import AtlasOfSpheres.MilnorSymbols
import TauCeti.RingTheory.MilnorK.Ramification
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Unramified Milnor K-theory of an integral scheme

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first layer of Morel's unramified sheaves (*`𝔸¹`-algebraic topology over a field*, §1.1) for
Milnor K-theory: the data (D1), (D2), that (D3) is well defined, and the sections over an integral
scheme, with the map from the symbols. It is not a sheaf yet, and the placeholder `KM` of
`Core.lean` stays an axiom: there are no restriction maps here.

**At a valuation.** For a field `F` with a `ℤᵐ⁰`-valued valuation `v`, `milnorUnramified v n` is the
subgroup of `K^M_n(F)` of the classes with residue zero at `v` (TauCeti's `Valuation.milnorResidue`,
which does not depend on the uniformizer): Morel's `S(𝒪_v) ⊂ S(F)`. Proved:

* in degree `0` every class is unramified (`milnorUnramified_zero`), and in degree `1` the class
  `{f}` is unramified exactly when `f` has order zero
  (`degreeOneEquiv_mem_milnorUnramified_iff`): the units of the valuation ring;
* on unramified classes the specialization to the residue field does not depend on the uniformizer
  (`milnorSpecialization_eq_of_mem_milnorUnramified`): Morel's `s_v` of (D3) is well defined;
* the image of `K^M_n(R)` is unramified when the units of `R` have order zero
  (`degreeMap_mem_milnorUnramified`); in particular everything from a subfield on which the
  valuation is trivial (Morel's (A3)(ii), the part without the specialization);
* along an extension of valuations with `ord_w = e · ord_v`, unramified classes map to unramified
  classes (`degreeMap_algebraMap_mem_milnorUnramified`; Morel's (A1), first half, and (A3)(i), the
  part without the specialization), by TauCeti's ramification formula.

**On an integral scheme.** A point `x` whose local ring is a discrete valuation ring gives the
normalized valuation `stalkValuation X x` of the function field. `unramifiedMilnorK X n` is the
subgroup of `K^M_n(k(X))` of the classes unramified at all these points: Morel's
`S(X) = ⋂_{x ∈ X^{(1)}} S(𝒪_{X,x})`, with "the local ring is a discrete valuation ring" in place of
"of codimension one" (the same points on a regular scheme; that is not used). Proved:

* on a scheme with one point, such as the spectrum of a field, every class is unramified
  (`unramifiedMilnorK_eq_top`);
* in degree `1` the class `{f}` is unramified exactly when the rational function `f` has neither a
  zero nor a pole at any of these points (`degreeOneEquiv_mem_unramifiedMilnorK_iff`);
* the symbols of global units are unramified: `K^M_n(Γ(X, 𝒪_X)) → K^M_n(k(X))` lands in
  `unramifiedMilnorK X n` (`symbolToUnramified`). This is the comparison map from the presheaf of
  symbols of `MilnorSymbols.lean` on the sections over an integral scheme.

Not formalized: the restriction maps (for smooth morphisms, then for closed immersions by the
specializations, Morel's Lemma 1.12), hence the sheaf; that the comparison map is an isomorphism on
local rings (Kerz's Gersten theorem).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti

open scoped WithZero

noncomputable section

namespace AtlasOfSpheres

/-! ### Unramified classes at a valuation -/

section Field

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- **The classes of `K^M_n(F)` unramified at `v`**: those with residue zero. Morel's
`S(𝒪_v) ⊂ S(F)` for Milnor K-theory. If `v` has no element of order one, every class is
unramified. -/
def milnorUnramified (n : ℕ) : AddSubgroup (MilnorK.degree F n) where
  carrier := {α | ∀ (t : Fˣ) (ht : v.ord (t : F) = 1), v.milnorResidue t ht (α : MilnorK F) = 0}
  zero_mem' := fun t ht ↦ by simp
  add_mem' := fun ha hb t ht ↦ by rw [Submodule.coe_add, map_add, ha t ht, hb t ht, add_zero]
  neg_mem' := fun ha t ht ↦ by rw [Submodule.coe_neg, map_neg, ha t ht, neg_zero]

/-- Unramified classes are detected by one uniformizer. -/
theorem mem_milnorUnramified_iff (t : Fˣ) (ht : v.ord (t : F) = 1) {n : ℕ}
    (α : MilnorK.degree F n) :
    α ∈ milnorUnramified v n ↔ v.milnorResidue t ht (α : MilnorK F) = 0 :=
  ⟨fun h ↦ h t ht, fun h t' ht' ↦ by rw [v.milnorResidue_eq_milnorResidue t ht t' ht']; exact h⟩

/-- In degree `0` every class is unramified. -/
theorem milnorUnramified_zero : milnorUnramified v 0 = ⊤ :=
  eq_top_iff.2 fun α _ t ht ↦ v.milnorResidue_of_mem_degree_zero t ht α.2

/-- **In degree `1` the unramified classes are the units of the valuation ring**: `{f}` is
unramified exactly when `f` has order zero. -/
theorem degreeOneEquiv_mem_milnorUnramified_iff (t : Fˣ) (ht : v.ord (t : F) = 1) (f : Fˣ) :
    MilnorK.degreeOneEquiv (Additive.ofMul f) ∈ milnorUnramified v 1 ↔ v.ord (f : F) = 0 := by
  rw [mem_milnorUnramified_iff v t ht, MilnorK.coe_degreeOneEquiv, toMul_ofMul,
    v.milnorResidue_ofUnit t ht, Int.cast_eq_zero]

/-- **On unramified classes the specialization does not depend on the uniformizer**, so Morel's
`s_v : S(𝒪_v) → S(κ(v))` is well defined for Milnor K-theory. On all of `K^M_n(F)` it does depend
on it (`Valuation.milnorSpecialization_eq_sub_milnorResidue_mul`). -/
theorem milnorSpecialization_eq_of_mem_milnorUnramified (t t' : Fˣ) (ht : v.ord (t : F) = 1)
    (ht' : v.ord (t' : F) = 1) {n : ℕ} {α : MilnorK.degree F n} (hα : α ∈ milnorUnramified v n) :
    v.milnorSpecialization t' ht' (α : MilnorK F) = v.milnorSpecialization t ht α := by
  rw [v.milnorSpecialization_eq_sub_milnorResidue_mul t ht t' ht', hα t ht, zero_mul, sub_zero]

/-- The image of the Milnor K-theory of a ring whose units have order zero is unramified. -/
theorem degreeMap_mem_milnorUnramified {R : Type*} [CommRing R] (φ : R →+* F)
    (h : ∀ u : Rˣ, v.ord (φ u) = 0) {n : ℕ} (x : MilnorK.degree R n) :
    MilnorK.degreeMap φ n x ∈ milnorUnramified v n := by
  intro t ht
  rw [MilnorK.coe_degreeMap]
  induction (x : MilnorK R) using MilnorK.induction_on_symbol with
  | symbol l =>
    rw [MilnorK.map_symbol]
    refine v.milnorResidue_symbol_of_forall_ord_eq_zero t ht fun f hf ↦ ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hf
    exact h u
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | zsmul m x hx => rw [map_zsmul, map_zsmul, hx, smul_zero]

/-- Unramified classes stay unramified along an extension of valuations. -/
theorem degreeMap_algebraMap_mem_milnorUnramified {E : Type*} [Field E] [Algebra F E]
    (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ) (ht : v.ord (t : F) = 1) {e : ℤ}
    (h : ∀ r : F, w.ord (algebraMap F E r) = e * v.ord r) {n : ℕ} {α : MilnorK.degree F n}
    (hα : α ∈ milnorUnramified v n) :
    MilnorK.degreeMap (algebraMap F E) n α ∈ milnorUnramified w n := by
  intro s hs
  rw [MilnorK.coe_degreeMap, v.milnorResidue_map_algebraMap w t ht s hs h, hα t ht, map_zero,
    smul_zero]

end Field

/-! ### On an integral scheme -/

section Scheme

variable (X : Scheme.{u}) [IsIntegral X]

/-- The normalized valuation of the function field at a point whose local ring is a discrete
valuation ring. -/
def stalkValuation (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    Valuation X.functionField ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation X.functionField

/-- A unit of the local ring has order zero. -/
theorem ord_stalkValuation_algebraMap_unit (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (u : (X.presheaf.stalk x)ˣ) :
    (stalkValuation X x).ord (algebraMap (X.presheaf.stalk x) X.functionField u) = 0 := by
  have h₁ := (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation_le_one
    (K := X.functionField) (u : X.presheaf.stalk x)
  have h₂ := (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation_le_one
    (K := X.functionField) ((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x)
  have h₃ : stalkValuation X x (algebraMap (X.presheaf.stalk x) X.functionField u) *
      stalkValuation X x (algebraMap (X.presheaf.stalk x) X.functionField
        ((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have h₄ : stalkValuation X x (algebraMap (X.presheaf.stalk x) X.functionField u) = 1 :=
    le_antisymm h₁ (by
      rw [← h₃]
      exact mul_le_of_le_one_right' h₂)
  simp [Valuation.ord_def, h₄]

/-- The valuation at such a point has an element of order one. -/
theorem exists_ord_stalkValuation_eq_one (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    ∃ t : X.functionFieldˣ, (stalkValuation X x).ord (t : X.functionField) = 1 := by
  obtain ⟨π, hπ⟩ := (IsDiscreteValuationRing.maximalIdeal
    (X.presheaf.stalk x)).valuation_exists_uniformizer X.functionField
  have h0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  exact ⟨Units.mk0 π h0, by simp [Valuation.ord_def, stalkValuation, hπ]⟩

/-- **The unramified Milnor K-group of an integral scheme**: the classes of `K^M_n(k(X))` with
residue zero at every point whose local ring is a discrete valuation ring. -/
def unramifiedMilnorK (n : ℕ) : AddSubgroup (MilnorK.degree X.functionField n) :=
  ⨅ (x : X) (hx : IsDiscreteValuationRing (X.presheaf.stalk x)),
    milnorUnramified (@stalkValuation X _ x hx) n

theorem mem_unramifiedMilnorK_iff {n : ℕ} (α : MilnorK.degree X.functionField n) :
    α ∈ unramifiedMilnorK X n ↔ ∀ (x : X) (hx : IsDiscreteValuationRing (X.presheaf.stalk x)),
      α ∈ milnorUnramified (@stalkValuation X _ x hx) n := by
  simp [unramifiedMilnorK, AddSubgroup.mem_iInf]

/-- **In degree `1`**: `{f}` is unramified exactly when the rational function `f` has neither a
zero nor a pole at any point whose local ring is a discrete valuation ring. -/
theorem degreeOneEquiv_mem_unramifiedMilnorK_iff (f : X.functionFieldˣ) :
    MilnorK.degreeOneEquiv (Additive.ofMul f) ∈ unramifiedMilnorK X 1 ↔
      ∀ (x : X) (hx : IsDiscreteValuationRing (X.presheaf.stalk x)),
        (@stalkValuation X _ x hx).ord (f : X.functionField) = 0 := by
  rw [mem_unramifiedMilnorK_iff]
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨t, ht⟩ := @exists_ord_stalkValuation_eq_one X _ x hx
  exact degreeOneEquiv_mem_milnorUnramified_iff _ t ht f

/-- The local ring at the generic point is a field, not a discrete valuation ring. -/
theorem not_isDiscreteValuationRing_stalk_genericPoint :
    ¬ IsDiscreteValuationRing (X.presheaf.stalk (genericPoint X)) := fun _ ↦
  IsDiscreteValuationRing.not_isField (X.presheaf.stalk (genericPoint X))
    (Field.toIsField X.functionField)

/-- On a scheme with one point, such as the spectrum of a field, every class is unramified. -/
theorem unramifiedMilnorK_eq_top [Subsingleton X] (n : ℕ) : unramifiedMilnorK X n = ⊤ :=
  eq_top_iff.2 fun α _ ↦ (mem_unramifiedMilnorK_iff X α).2 fun x hx ↦
    (not_isDiscreteValuationRing_stalk_genericPoint X
      (Subsingleton.elim x (genericPoint X) ▸ hx)).elim

/-- **Symbols of global units are unramified**: the comparison map from the Milnor K-theory of the
global functions to the unramified Milnor K-group. -/
def symbolToUnramified (n : ℕ) : MilnorK.degree Γ(X, ⊤) n →+ unramifiedMilnorK X n where
  toFun α := ⟨MilnorK.degreeMap (X.germToFunctionField ⊤).hom n α,
    (mem_unramifiedMilnorK_iff X _).2 fun x hx ↦ by
      have := hx
      refine degreeMap_mem_milnorUnramified _ _ (fun u ↦ ?_) α
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial]
      exact ord_stalkValuation_algebraMap_unit X x
        (Units.map (X.presheaf.germ ⊤ x trivial).hom.toMonoidHom u)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' α β := Subtype.ext (map_add _ α β)

end Scheme

end AtlasOfSpheres

end
