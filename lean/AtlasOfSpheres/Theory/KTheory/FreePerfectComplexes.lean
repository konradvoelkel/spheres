import AtlasOfSpheres.Theory.KTheory.BasedFreeModules

/-!
# Bounded complexes of free modules, with duality

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `IsContractible`: the contractible complexes.
* `freePerf R j`: the bounded complexes of based free modules with the duality `Hom(-, R[j])`, the
  homotopy equivalences as weak equivalences and the degreewise split sequences as conflations.
* `freeAcyclic R j`: the same with the contractible complexes only.

Over a local ring every perfect complex is homotopy equivalent to an object of `freePerf R j`. This
is why these categories suffice for a Nisnevich sheaf; the comparison is not formalized.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

section Equivalences

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The contractible complexes. -/
def IsContractible : ObjectProperty (CochainComplex C ℤ) :=
  fun E ↦ Nonempty (Homotopy (𝟙 E) 0)

end Equivalences

/-! ## The form category of bounded complexes of based free modules -/

section

variable (R : Type u) [CommRing R] (j : ℤ)

/-- **The bounded complexes of based free `R`-modules of finite rank with the shifted duality**
`Hom(-, R[j])`, the homotopy equivalences and the degreewise split conflations. -/
noncomputable def freePerf : FormCategory (CochainComplex (BasedFree R) ℤ) where
  obj := IsBoundedComplex
  duality := (BasedFree.duality R).shifted j
  w := HomologicalComplex.homotopyEquivalences (BasedFree R) (.up ℤ)
  conf := IsDegreewiseSplit

/-- The contractible objects of `freePerf R j`. -/
noncomputable def freeAcyclic : FormCategory (CochainComplex (BasedFree R) ℤ) where
  obj := IsBoundedComplex ⊓ IsContractible
  duality := (BasedFree.duality R).shifted j
  w := HomologicalComplex.homotopyEquivalences (BasedFree R) (.up ℤ)
  conf := IsDegreewiseSplit

instance : (freePerf R j).w.IsMultiplicative :=
  inferInstanceAs (HomologicalComplex.homotopyEquivalences _ _).IsMultiplicative
instance : (freePerf R j).w.RespectsIso :=
  inferInstanceAs (HomologicalComplex.homotopyEquivalences _ _).RespectsIso
instance : (freeAcyclic R j).w.IsMultiplicative :=
  inferInstanceAs (HomologicalComplex.homotopyEquivalences _ _).IsMultiplicative
instance : (freeAcyclic R j).w.RespectsIso :=
  inferInstanceAs (HomologicalComplex.homotopyEquivalences _ _).RespectsIso

variable {R j}

theorem freePerf_isDualClosed : (freePerf R j).IsDualClosed := fun _ hE ↦
  isBoundedComplex_dual _ j hE

theorem isDegreewiseSplit_dual {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)
    (j : ℤ) (S : ShortComplex (CochainComplex C ℤ)) (hS : IsDegreewiseSplit S) :
    IsDegreewiseSplit (S.op.map (δ.shifted j).D) := fun n ↦
  ⟨(hS (-j - n)).some.op.map δ.D⟩

theorem freePerf_confDualClosed : (freePerf R j).ConfDualClosed := isDegreewiseSplit_dual _ j

theorem freeAcyclic_confDualClosed : (freeAcyclic R j).ConfDualClosed := isDegreewiseSplit_dual _ j

theorem isContractible_dual {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)
    (j : ℤ) {E : CochainComplex C ℤ} (hE : IsContractible E) : IsContractible (δ.dual j E) := by
  obtain ⟨h⟩ := hE
  have h₁ : δ.dualMap j (𝟙 E) = 𝟙 _ := (δ.dualFunctor j).map_id (op E)
  have h₂ : δ.dualMap j (0 : E ⟶ E) = 0 := (δ.dualFunctor j).map_zero (op E) (op E)
  exact ⟨(Homotopy.ofEq h₁.symm).trans ((δ.dualHomotopy j h).trans (Homotopy.ofEq h₂))⟩

theorem freeAcyclic_isDualClosed : (freeAcyclic R j).IsDualClosed := fun _ hE ↦
  ⟨isBoundedComplex_dual _ j hE.1, isContractible_dual _ j hE.2⟩

end
end AtlasOfSpheres
