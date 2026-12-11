import AtlasOfSpheres.MilnorSymbols
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Unramified Milnor K-theory of an integral scheme

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first two layers of Morel's unramified sheaves (*`𝔸¹`-algebraic topology over a field*, §1.1)
for Milnor K-theory: the data (D1), (D2), that (D3) is well defined, the sections over an integral
scheme with the map from the symbols, and the restriction along the dominant morphisms that keep
codimension at most one, among them the smooth morphisms of smooth schemes over a field. It is not
a sheaf yet (the sheaf is in `MilnorSheaf.lean`, and `KM` is defined by it in `MilnorKM.lean`),
and there is no restriction along closed immersions.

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
* along an extension of valuations, unramified classes map to unramified classes, whatever the
  ramification index (`degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension`; Morel's (A1),
  first half, and (A3)(i), the part without the specialization), by TauCeti's ramification formula
  and `ord_algebraMap_eq_mul_ord`.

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

**Restriction.** A morphism `f : X ⟶ Y` of integral schemes *keeps codimension at most one*
(`KeepsCodimLEOne`) if it sends every point whose local ring is a discrete valuation ring to a point
whose local ring is a field or a discrete valuation ring. For such a dominant `f` the pullback of
rational functions restricts to `unramifiedMilnorKMap f : unramifiedMilnorK Y n →+
unramifiedMilnorK X n`: at a point over the generic point every pulled-back class has residue zero,
and at a point over a discrete valuation ring the valuation of `x` extends that of `f x`
(`hasExtension_stalkValuation`). Proved: it is functorial (`unramifiedMilnorKMap_id`,
`unramifiedMilnorKMap_comp`), and the map from the symbols is natural
(`unramifiedMilnorKMap_symbolToUnramified`). Open immersions keep codimension at most one
(`keepsCodimLEOne_of_isOpenImmersion`). So do flat morphisms to a scheme with regular local rings
(`keepsCodimLEOne_of_flat`: a flat morphism is generalizing, so the dimension of the local ring
does not grow, and a regular local ring of dimension at most one is a field or a discrete valuation
ring), hence flat morphisms to a smooth scheme over a field (`keepsCodimLEOne_of_flat_of_smooth`),
which gives the restriction along smooth dominant morphisms of integral smooth schemes
(`unramifiedMilnorKMapOfSmooth`).

Schemes with several components, and the presheaf on all smooth schemes with flat morphisms, are in
`MilnorSections.lean`. Not formalized: the restriction along closed immersions by the
specializations (Morel's Lemma 1.12, axiom (A4)), hence the sheaf; that the comparison map is an
isomorphism on local rings (Kerz's Gersten theorem).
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

/-! ### Extensions of valuations -/

section Extension

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w]

/-- Along an extension of valuations the order is multiplied by the ramification index, the order
of a uniformizer. -/
theorem ord_algebraMap_eq_mul_ord (t : Fˣ) (ht : v.ord (t : F) = 1) (r : F) :
    w.ord (algebraMap F E r) = w.ord (algebraMap F E (t : F)) * v.ord r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have ht0 : (t : F) ≠ 0 := t.ne_zero
  have h0 : r / (t : F) ^ v.ord r ≠ 0 := div_ne_zero hr (zpow_ne_zero _ ht0)
  have h1 : v (r / (t : F) ^ v.ord r) = 1 := by
    rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr h0),
      Valuation.ord_div_zpow v hr ht0, ht, mul_one, sub_self, neg_zero, WithZero.exp_zero]
  have h2 : w (algebraMap F E (r / (t : F) ^ v.ord r)) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff v w _).2 h1
  have h3 : w.ord (algebraMap F E r / algebraMap F E (t : F) ^ v.ord r) = 0 := by
    rw [← map_zpow₀, ← map_div₀, Valuation.ord_def, h2, WithZero.log_one, neg_zero]
  rw [Valuation.ord_div_zpow w ((map_ne_zero _).2 hr) ((map_ne_zero _).2 ht0)] at h3
  linarith [mul_comm (v.ord r) (w.ord (algebraMap F E (t : F)))]

/-- Unramified classes stay unramified along an extension of valuations, whatever its ramification
index. -/
theorem degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension (t : Fˣ)
    (ht : v.ord (t : F) = 1) {n : ℕ} {α : MilnorK.degree F n} (hα : α ∈ milnorUnramified v n) :
    MilnorK.degreeMap (algebraMap F E) n α ∈ milnorUnramified w n :=
  degreeMap_algebraMap_mem_milnorUnramified v w t ht (ord_algebraMap_eq_mul_ord v w t ht) hα

end Extension

/-! ### Restriction along dominant morphisms -/

section Restriction

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

/-- The rational functions of valuation at most one at a point are those of the local ring. -/
theorem stalkValuation_le_one_iff (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (a : X.functionField) :
    stalkValuation X x a ≤ 1 ↔
      ∃ b : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField b = a := by
  rw [stalkValuation, ← Valuation.mem_valuationSubring_iff, ← ValuationSubring.mem_toSubring,
    ← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := X.presheaf.stalk x) (K := X.functionField),
    Subring.mem_map]
  simp

/-- The rational functions of valuation less than one are those of the maximal ideal. -/
theorem stalkValuation_algebraMap_lt_one_iff (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (b : X.presheaf.stalk x) :
    stalkValuation X x (algebraMap (X.presheaf.stalk x) X.functionField b) < 1 ↔ ¬ IsUnit b := by
  rw [stalkValuation, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact IsLocalRing.mem_maximalIdeal b

variable (f : X ⟶ Y) [IsDominant f]

/-- At a point `x` whose image has a discrete valuation ring too, the valuation of `x` extends
the valuation of `f x` along the pullback of rational functions. -/
theorem hasExtension_stalkValuation (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] :
    letI := f.functionFieldMap.hom.toAlgebra
    (stalkValuation Y (f x)).HasExtension (stalkValuation X x) := by
  let := f.functionFieldMap.hom.toAlgebra
  refine ⟨Valuation.isEquiv_iff_val_le_one.2 fun {a} ↦ ?_⟩
  change stalkValuation Y (f x) a ≤ 1 ↔ stalkValuation X x (f.functionFieldMap.hom a) ≤ 1
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := (stalkValuation_le_one_iff (f x) a).1 h
    rw [f.functionFieldMap_algebraMap_stalk x b]
    exact (stalkValuation_le_one_iff x _).2 ⟨_, rfl⟩
  · intro h
    by_contra h'
    rw [not_le] at h'
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h'
    have h1 : stalkValuation Y (f x) a⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (lt_trans zero_lt_one h')).2 h'
    obtain ⟨b, hb⟩ := (stalkValuation_le_one_iff (f x) a⁻¹).1 h1.le
    rw [← hb, stalkValuation_algebraMap_lt_one_iff] at h1
    have h2 : ¬ IsUnit (f.stalkMap x b) := fun hu ↦ h1 (isUnit_of_map_unit (f.stalkMap x).hom b hu)
    rw [← stalkValuation_algebraMap_lt_one_iff, ← f.functionFieldMap_algebraMap_stalk x b, hb,
      map_inv₀, map_inv₀] at h2
    have h3 : 0 < stalkValuation X x (f.functionFieldMap.hom a) :=
      (Valuation.pos_iff _).2 ((map_ne_zero _).2 ha)
    exact absurd ((inv_lt_one₀ h3).1 h2) (not_lt.2 h)

/-- At a point `x` whose image is the generic point, every non-zero rational function of `Y` pulls
back to a function of order zero at `x`. -/
theorem ord_stalkValuation_functionFieldMap_of_isField (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] (hx : IsField (Y.presheaf.stalk (f x)))
    (r : Y.functionFieldˣ) :
    (stalkValuation X x).ord (f.functionFieldMap.hom (r : Y.functionField)) = 0 := by
  obtain ⟨b, hb⟩ := (IsFractionRing.surjective_iff_isField
    (R := Y.presheaf.stalk (f x)) (K := Y.functionField)).2 hx (r : Y.functionField)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact r.ne_zero (by rw [← hb, map_zero])
  obtain ⟨c, hc⟩ := hx.mul_inv_cancel hb0
  let u : (Y.presheaf.stalk (f x))ˣ := ⟨b, c, hc, by rw [mul_comm, hc]⟩
  rw [← hb, f.functionFieldMap_algebraMap_stalk x b]
  exact ord_stalkValuation_algebraMap_unit X x (Units.map (f.stalkMap x).hom.toMonoidHom u)

/-- **Pullback of unramified classes, at one point**: if the local ring at `f x` is a field or a
discrete valuation ring, the pullback of a class unramified on `Y` is unramified at `x`. -/
theorem degreeMap_functionFieldMap_mem_milnorUnramified (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (hx : IsField (Y.presheaf.stalk (f x)) ∨ IsDiscreteValuationRing (Y.presheaf.stalk (f x)))
    {n : ℕ} {α : MilnorK.degree Y.functionField n} (hα : α ∈ unramifiedMilnorK Y n) :
    MilnorK.degreeMap f.functionFieldMap.hom n α ∈ milnorUnramified (stalkValuation X x) n := by
  rcases hx with hx | hx
  · intro s hs
    rw [MilnorK.coe_degreeMap]
    exact Valuation.milnorResidue_map_of_forall_ord_eq_zero _ _ s hs
      (ord_stalkValuation_functionFieldMap_of_isField f x hx) _
  · let := f.functionFieldMap.hom.toAlgebra
    have := hasExtension_stalkValuation f x
    obtain ⟨t, ht⟩ := exists_ord_stalkValuation_eq_one Y (f x)
    exact degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension (stalkValuation Y (f x))
      (stalkValuation X x) t ht ((mem_unramifiedMilnorK_iff Y α).1 hα (f x) hx)

/-- A morphism **keeps codimension at most one** if it sends every point whose local ring is a
discrete valuation ring to a point whose local ring is a field or a discrete valuation ring. Open
immersions do; smooth morphisms of smooth schemes over a field do. The blow-up
of a surface in a point does not: the generic point of the exceptional curve goes to the point. -/
def KeepsCodimLEOne (f : X ⟶ Y) : Prop :=
  ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) →
    IsField (Y.presheaf.stalk (f x)) ∨ IsDiscreteValuationRing (Y.presheaf.stalk (f x))

/-- **The restriction of unramified Milnor K-theory** along a dominant morphism that keeps
codimension at most one: the pullback of rational functions on symbols. -/
def unramifiedMilnorKMap (hf : KeepsCodimLEOne f) (n : ℕ) :
    unramifiedMilnorK Y n →+ unramifiedMilnorK X n where
  toFun α := ⟨MilnorK.degreeMap f.functionFieldMap.hom n α,
    (mem_unramifiedMilnorK_iff X _).2 fun x hx ↦
      @degreeMap_functionFieldMap_mem_milnorUnramified X Y _ _ f _ x hx (hf x hx) n α α.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' α β := Subtype.ext (map_add _ (α : MilnorK.degree Y.functionField n) β)

@[simp]
theorem coe_unramifiedMilnorKMap (hf : KeepsCodimLEOne f) (n : ℕ) (α : unramifiedMilnorK Y n) :
    (unramifiedMilnorKMap f hf n α : MilnorK.degree X.functionField n) =
      MilnorK.degreeMap f.functionFieldMap.hom n α :=
  rfl

/-- The identity keeps codimension at most one. -/
theorem keepsCodimLEOne_id : KeepsCodimLEOne (𝟙 X) := fun _ hx ↦ Or.inr hx

/-- The restriction along the identity is the identity. -/
theorem unramifiedMilnorKMap_id (n : ℕ) (α : unramifiedMilnorK X n) :
    unramifiedMilnorKMap (𝟙 X) keepsCodimLEOne_id n α = α := by
  apply Subtype.ext
  rw [coe_unramifiedMilnorKMap, Scheme.Hom.functionFieldMap_id]
  exact congr($(MilnorK.degreeMap_id X.functionField n) α)

variable (g : Y ⟶ Z) [IsDominant g]

/-- Dominant morphisms that keep codimension at most one compose. -/
theorem KeepsCodimLEOne.comp {f : X ⟶ Y} {g : Y ⟶ Z} [IsDominant g] (hf : KeepsCodimLEOne f)
    (hg : KeepsCodimLEOne g) : KeepsCodimLEOne (f ≫ g) := by
  intro x hx
  rcases hf x hx with h | h
  · have hy : f x = genericPoint Y := Scheme.eq_genericPoint_of_isField_stalk h
    have hz : (f ≫ g) x = genericPoint Z := by
      rw [Scheme.Hom.comp_apply, hy, Scheme.Hom.genericPoint_eq_of_isDominant]
    exact Or.inl (hz ▸ Field.toIsField Z.functionField)
  · exact hg (f x) h

/-- The restriction along a composite is the composite of the restrictions. -/
theorem unramifiedMilnorKMap_comp (hf : KeepsCodimLEOne f) (hg : KeepsCodimLEOne g) (n : ℕ)
    (α : unramifiedMilnorK Z n) :
    unramifiedMilnorKMap (f ≫ g) (hf.comp hg) n α =
      unramifiedMilnorKMap f hf n (unramifiedMilnorKMap g hg n α) := by
  apply Subtype.ext
  rw [coe_unramifiedMilnorKMap, coe_unramifiedMilnorKMap, coe_unramifiedMilnorKMap,
    Scheme.Hom.functionFieldMap_comp]
  exact congr($(MilnorK.degreeMap_comp f.functionFieldMap.hom g.functionFieldMap.hom n) α)

/-- An open immersion keeps codimension at most one: it is an isomorphism on local rings. -/
theorem keepsCodimLEOne_of_isOpenImmersion (j : X ⟶ Y) [IsOpenImmersion j] :
    KeepsCodimLEOne j := fun x hx ↦
  have := hx
  Or.inr (IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.symm)

/-- **A flat morphism to a scheme with regular local rings keeps codimension at most one**: flat
morphisms are generalizing, so the local ring at `f x` has dimension at most that of the local
ring at `x`, and a regular local ring of dimension at most one is a field or a discrete valuation
ring. -/
theorem keepsCodimLEOne_of_flat (f : X ⟶ Y) [Flat f]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] : KeepsCodimLEOne f := by
  intro x hx
  have h1 : ringKrullDim (X.presheaf.stalk x) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one _
  have h2 : Order.coheight (f x) ≤ Order.coheight x :=
    (Flat.generalizingMap f).coheight_apply_le_coheight f.continuous x
  rw [ringKrullDim_stalk_eq_coheight] at h1
  have h3 : Order.coheight (f x) ≤ 1 := by
    have : (Order.coheight x : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := h1
    exact (WithBot.coe_injective this) ▸ h2
  rcases eq_or_lt_of_le h3 with h | h
  · refine Or.inr (IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr ?_)
    rw [ringKrullDim_stalk_eq_coheight, h]
    rfl
  · have h0 : Order.coheight (f x) = 0 := Order.lt_one_iff.1 h
    have : Ring.KrullDimLE 0 (Y.presheaf.stalk (f x)) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, h0]
      rfl
    exact Or.inl Ring.KrullDimLE.isField_of_isDomain

/-- **Flat morphisms to a smooth scheme over a field keep codimension at most one**; in
particular the smooth morphisms of smooth schemes over a field, the morphisms of Morel's
Proposition 1.8. -/
theorem keepsCodimLEOne_of_flat_of_smooth (k : Type u) [Field k] (f : X ⟶ Y) [Flat f]
    [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))] : KeepsCodimLEOne f :=
  have : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (Y ↘ Spec (.of k))
  keepsCodimLEOne_of_flat f

/-- **The restriction along a smooth morphism of smooth schemes over a field**, dominant and
between integral schemes: Morel's restriction of Proposition 1.8 for Milnor K-theory. -/
def unramifiedMilnorKMapOfSmooth (k : Type u) [Field k] (f : X ⟶ Y) [Smooth f] [IsDominant f]
    [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))] (n : ℕ) :
    unramifiedMilnorK Y n →+ unramifiedMilnorK X n :=
  unramifiedMilnorKMap f (keepsCodimLEOne_of_flat_of_smooth k f) n

/-- **The symbol map is natural**: restricting the symbols of global units is taking the symbols
of the restricted units. -/
theorem unramifiedMilnorKMap_symbolToUnramified (hf : KeepsCodimLEOne f) (n : ℕ)
    (α : MilnorK.degree Γ(Y, ⊤) n) :
    unramifiedMilnorKMap f hf n (symbolToUnramified Y n α) =
      symbolToUnramified X n (MilnorK.degreeMap f.appTop.hom n α) := by
  apply Subtype.ext
  change MilnorK.degreeMap f.functionFieldMap.hom n
      (MilnorK.degreeMap (Y.germToFunctionField ⊤).hom n α) =
    MilnorK.degreeMap (X.germToFunctionField ⊤).hom n (MilnorK.degreeMap f.appTop.hom n α)
  have h : (f.functionFieldMap.hom).comp (Y.germToFunctionField ⊤).hom =
      ((X.germToFunctionField ⊤).hom).comp f.appTop.hom :=
    congr($(f.germToFunctionField_functionFieldMap ⊤).hom)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp,
    ← MilnorK.degreeMap_comp, h]

end Restriction

end AtlasOfSpheres

end
