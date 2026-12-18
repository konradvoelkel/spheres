import AtlasOfSpheres.Theory.MilnorWitt.MilnorSymbols
import AtlasOfSpheres.Theory.MilnorWitt.UnramifiedSheaf
import TauCeti.RingTheory.MilnorK.Ramification

/-!
# Milnor K-theory as a theory of unramified classes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The data (D1) to (D3) of Morel's unramified sheaves (*`𝔸¹`-algebraic topology over a field*, §1.1)
for Milnor K-theory, with the axioms that the sheaf on the flat morphisms needs. The sections over
schemes and the sheaf are those of `UnramifiedSheaf.lean` for the theory `milnorTheory n`; `KM` is
defined by it in `MilnorKM.lean`.

**At a valuation.** For a field `F` with a `ℤᵐ⁰`-valued valuation `v`, `milnorUnramified v n` is the
subgroup of `K^M_n(F)` of the classes with residue zero at `v` (TauCeti's `Valuation.milnorResidue`,
which does not depend on the uniformizer): Morel's `S(𝒪_v) ⊂ S(F)`. Proved:

* in degree `0` every class is unramified (`milnorUnramified_zero`), and in degree `1` the class
  `{f}` is unramified exactly when `f` has order zero
  (`degreeOneEquiv_mem_milnorUnramified_iff`): the units of the valuation ring;
* on unramified classes the specialization to the residue field does not depend on the uniformizer
  (`milnorSpecialization_eq_of_mem_milnorUnramified`): Morel's `s_v` of (D3) is well defined;
* the image of `K^M_n(R)` is unramified when the units of `R` have order zero
  (`degreeMap_mem_milnorUnramified`), and on it the specialization is the reduction to the residue
  field (`milnorSpecialization_map_of_forall_le_one`); for a subfield on which the valuation is
  trivial this is Morel's (A3)(ii);
* along an extension of valuations, unramified classes map to unramified classes, whatever the
  ramification index (`degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension`; Morel's (A1),
  first half), and the specialization commutes with the extension
  (`milnorSpecialization_map_algebraMap_of_mem_milnorUnramified`; (A3)(i)), by TauCeti's
  ramification formulas;
* unramified classes descend along an extension of index one whose map on the Milnor K-theory of the
  residue fields is injective (`mem_milnorUnramified_of_degreeMap_algebraMap_mem`), the case of a
  Nisnevich neighbourhood (the second half of (A1)).

**On schemes.** `milnorTheory n : UnramifiedTheory` collects this. `(milnorTheory n).sections X` is
the group of the families of classes in `K^M_n(κ(η))`, `η` over the generic points of the components
of `X`, with residue zero at every point below whose local ring is a discrete valuation ring
(`mem_sections_milnorTheory_iff`): on a smooth scheme over a field Morel's product over the
components. Proved:

* in degree `0` every family is unramified (`sections_milnorTheory_zero`);
* the symbols of global units are unramified sections (`symbolToSections`), compatibly with the
  restriction (`sectionsMap_symbolToSections`): the map `milnorSymbolsToUnramified` from the
  presheaf of symbols of `MilnorSymbols.lean`.

Not formalized: that the map from the symbols is an isomorphism on local rings (Kerz's Gersten
theorem).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### Unramified classes at a valuation -/

/-- A bijective ring homomorphism induces an injection on Milnor K-theory. -/
theorem MilnorK.map_injective_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) : Function.Injective (MilnorK.map φ) := by
  let e := RingEquiv.ofBijective φ hφ
  refine Function.LeftInverse.injective (g := MilnorK.map e.symm.toRingHom) fun x ↦ ?_
  rw [MilnorK.map_map, show e.symm.toRingHom.comp φ = RingHom.id R from
    e.symm_toRingHom_comp_toRingHom, MilnorK.map_id]
  rfl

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

/-- **The specialization of classes that come from a ring of integral elements** is the map to
the residue field: `λ_t` sends the image of `K^M_*(R)` by reduction, whatever `t`. -/
theorem milnorSpecialization_map_of_forall_le_one {R : Type*} [CommRing R] (φ : R →+* F)
    (h : ∀ r, v (φ r) ≤ 1) (t : Fˣ) (ht : v.ord (t : F) = 1) (x : MilnorK R) :
    v.milnorSpecialization t ht (MilnorK.map φ x) =
      MilnorK.map ((IsLocalRing.residue v.valuationSubring).comp (toValuationSubring v φ h)) x := by
  suffices H : (v.milnorSpecialization t ht).comp (MilnorK.map φ) =
      MilnorK.map ((IsLocalRing.residue v.valuationSubring).comp (toValuationSubring v φ h)) from
    RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun a ↦ ?_
  rw [RingHom.comp_apply, MilnorK.map_ofUnit, MilnorK.map_ofUnit, v.milnorSpecialization_ofUnit]
  congr 1
  apply Units.ext
  refine v.coe_unitPartResidue_eq_residue t ht (x := toValuationSubring v φ h a) ?_
  have h0 : v.ord (φ a) = 0 := Valuation.ord_eq_zero_of_forall_le_one v φ h a
  rw [Valuation.coe_unitPart]
  simp [h0]

end Field

/-! ### Extensions of valuations -/

section Extension

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w]

/-- Unramified classes stay unramified along an extension of valuations, whatever its ramification
index. -/
theorem degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension (t : Fˣ)
    (ht : v.ord (t : F) = 1) {n : ℕ} {α : MilnorK.degree F n} (hα : α ∈ milnorUnramified v n) :
    MilnorK.degreeMap (algebraMap F E) n α ∈ milnorUnramified w n :=
  degreeMap_algebraMap_mem_milnorUnramified v w t ht
    (Valuation.ord_algebraMap_eq_mul_ord v w t ht) hα

/-- **Specialization commutes with extensions** (Morel's axiom (A3)(i) for Milnor K-theory), for
every ramification index. -/
theorem milnorSpecialization_map_algebraMap_of_mem_milnorUnramified (t : Fˣ)
    (ht : v.ord (t : F) = 1) {n : ℕ} (s : Eˣ) (hs : w.ord (s : E) = 1)
    {α : MilnorK.degree F n} (hα : α ∈ milnorUnramified v n) :
    w.milnorSpecialization s hs (MilnorK.map (algebraMap F E) (α : MilnorK F)) =
      MilnorK.map (algebraMap (ResidueField v.valuationSubring)
        (ResidueField w.valuationSubring)) (v.milnorSpecialization t ht α) := by
  rw [v.milnorSpecialization_map_algebraMap w t ht s hs, hα t ht, map_zero, zero_mul, add_zero]

/-- **Unramified classes descend along an extension of index one** whose map on the Milnor
K-theory of the residue fields is injective, for instance one with the same residue field: the
case of a Nisnevich neighbourhood, the second half of Morel's axiom (A1). -/
theorem mem_milnorUnramified_of_degreeMap_algebraMap_mem (t : Fˣ) (ht : v.ord (t : F) = 1)
    (hw : w.ord (algebraMap F E (t : F)) = 1)
    (hinj : Function.Injective (MilnorK.map (algebraMap
      (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField w.valuationSubring))))
    {n : ℕ} {α : MilnorK.degree F n}
    (hα : MilnorK.degreeMap (algebraMap F E) n α ∈ milnorUnramified w n) :
    α ∈ milnorUnramified v n := by
  rw [mem_milnorUnramified_iff v t ht]
  have hs : w.ord ((Units.map (algebraMap F E : F →* E) t : Eˣ) : E) = 1 := hw
  have h1 := hα (Units.map (algebraMap F E : F →* E) t) hs
  rw [MilnorK.coe_degreeMap, v.milnorResidue_map_algebraMap w t ht _ hs (e := 1)
    (fun r ↦ by rw [Valuation.ord_algebraMap_eq_mul_ord v w t ht r, hw]), one_smul] at h1
  exact hinj (h1.trans (map_zero _).symm)

end Extension

/-! ### The theory -/

/-- **Milnor K-theory in degree `n` as a theory of unramified classes**: the groups `K^M_n(F)` with
the classes of residue zero. -/
def milnorTheory (n : ℕ) : UnramifiedTheory.{u} where
  obj F := AddCommGrpCat.of (MilnorK.degree F n)
  map φ := (MilnorK.degreeMap φ n).toAddMonoidHom
  map_id F _ := by ext x; exact congr($(MilnorK.degreeMap_id F n) x)
  map_comp g f := by ext x; exact congr($(MilnorK.degreeMap_comp g f n) x)
  unramified v := milnorUnramified v n
  map_mem_of_ord_eq_zero φ v h x := degreeMap_mem_milnorUnramified v φ h x
  map_mem := by
    intro F E _ _ _ v w _ t ht α hα
    exact degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension v w t ht hα
  descent := by
    intro F E _ _ _ v w _ t ht hw hbij α hα
    exact mem_milnorUnramified_of_degreeMap_algebraMap_mem v w t ht hw
      (MilnorK.map_injective_of_bijective _ hbij) hα

/-! ### Sections and symbols -/

section Sections

variable (X : Scheme.{u}) (n : ℕ)

variable {X n} in
/-- **The unramified sections of Milnor K-theory**, written out: the families of classes of
`K^M_n` at the generic points of the components with residue zero (TauCeti's `milnorResidue`) at
every point below one of them whose local ring is a discrete valuation ring. -/
theorem mem_sections_milnorTheory_iff
    (α : ∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n) :
    α ∈ (milnorTheory n).sections X ↔ ∀ (η : MinimalPoint X) (y : X) (hy : IsDVRPoint X y)
      (h : (η : X) ⤳ y) (hne : (η : X) ≠ y) (t : (X.residueField η)ˣ)
      (ht : (generizationValuation hy h hne).ord (t : X.residueField η) = 1),
      (generizationValuation hy h hne).milnorResidue t ht (α η : MilnorK (X.residueField η)) = 0 :=
  Iff.rfl

/-- In degree `0` every family is unramified: the sections are `ℤ` for each component. -/
theorem sections_milnorTheory_zero : (milnorTheory 0).sections X = ⊤ :=
  eq_top_iff.2 fun α _ η _ hy h hne ↦
    (milnorUnramified_zero (generizationValuation hy h hne)).ge (AddSubgroup.mem_top (α η))

/-- **Symbols of global units are unramified sections.** -/
def symbolToSections : MilnorK.degree Γ(X, ⊤) n →+ (milnorTheory n).sections X where
  toFun α := ⟨fun η ↦ MilnorK.degreeMap (X.Γevaluation η).hom n α, fun η y hy h hne ↦ by
    refine degreeMap_mem_milnorUnramified _ _ (fun u ↦ ?_) α
    have hu : (X.Γevaluation η).hom u =
        generizationHom h (Units.map (X.presheaf.germ ⊤ y trivial).hom.toMonoidHom u) :=
      congr($(X.presheaf.germ_stalkSpecializes (U := ⊤) (hy := trivial) h).hom u |>
        (X.residue η).hom).symm
    rw [hu]
    exact ord_generizationValuation_unit hy h hne _⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' α β := Subtype.ext (funext fun _ ↦ map_add _ α β)

@[simp]
theorem coe_symbolToSections (α : MilnorK.degree Γ(X, ⊤) n) (η : MinimalPoint X) :
    (symbolToSections X n α).1 η =
      MilnorK.degreeMap (X.Γevaluation η).hom n α :=
  rfl

variable {X} in
/-- The restriction of the symbols of global units are the symbols of the restricted units. -/
theorem sectionsMap_symbolToSections {Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : KeepsCodimLEOnePoints f) (α : MilnorK.degree Γ(Y, ⊤) n) :
    (milnorTheory n).sectionsMap f hf (symbolToSections Y n α) =
      symbolToSections X n (MilnorK.degreeMap f.appTop.hom n α) := by
  refine Subtype.ext (funext fun η ↦ ?_)
  change MilnorK.degreeMap (f.residueFieldMap η).hom n
      (MilnorK.degreeMap (Y.Γevaluation (f η)).hom n α) =
    MilnorK.degreeMap (X.Γevaluation η).hom n (MilnorK.degreeMap f.appTop.hom n α)
  have h : (X.Γevaluation η).hom.comp f.appTop.hom =
      (f.residueFieldMap η).hom.comp (Y.Γevaluation (f η)).hom :=
    congr($(Scheme.Γevaluation_naturality f η).hom).symm
  rw [← LinearMap.comp_apply, ← MilnorK.degreeMap_comp, ← h, MilnorK.degreeMap_comp,
    LinearMap.comp_apply]

/-- **The comparison from the symbols**, as a map of presheaves on the smooth schemes with flat
morphisms. -/
def milnorSymbolsToUnramified (k : Type u) [Field k] (n : ℕ) :
    (SmFlat.toScheme (Spec (CommRingCat.of k))).op ⋙ Scheme.Γ ⋙ milnorKDegree n ⟶
      (milnorTheory n).presheaf k where
  app X := AddCommGrpCat.ofHom (symbolToSections X.unop.left n)
  naturality X Y f := by
    ext α
    exact (sectionsMap_symbolToSections n f.unop.left
      (SmFlat.keepsCodimLEOnePoints k f.unop) α).symm

end Sections

end AtlasOfSpheres

end
