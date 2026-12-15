import AtlasOfSpheres.BasedFreeModules

/-!
# Bounded complexes of free modules, with duality

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `isHomotopyEquiv C`, `IsContractible`: homotopy equivalences and contractible complexes.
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

/-- The homotopy equivalences of cochain complexes. -/
def isHomotopyEquiv (C : Type u) [Category.{v} C] [Preadditive C] :
    MorphismProperty (CochainComplex C ℤ) :=
  fun E F f ↦ ∃ g : F ⟶ E, Nonempty (Homotopy (f ≫ g) (𝟙 E)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 F))

instance : (isHomotopyEquiv C).IsMultiplicative where
  id_mem E := ⟨𝟙 E, ⟨Homotopy.ofEq (Category.comp_id _)⟩, ⟨Homotopy.ofEq (Category.comp_id _)⟩⟩
  comp_mem {E F G} f g := by
    rintro ⟨f', ⟨h₁⟩, ⟨h₂⟩⟩ ⟨g', ⟨k₁⟩, ⟨k₂⟩⟩
    refine ⟨g' ≫ f', ⟨?_⟩, ⟨?_⟩⟩
    · exact (Homotopy.ofEq (by simp)).trans
        (((k₁.compLeft f).compRight f').trans ((Homotopy.ofEq (by simp)).trans h₁))
    · exact (Homotopy.ofEq (by simp)).trans
        (((h₂.compLeft g').compRight g).trans ((Homotopy.ofEq (by simp)).trans k₂))

theorem isHomotopyEquiv_of_isIso {E F : CochainComplex C ℤ} (f : E ⟶ F) [IsIso f] :
    isHomotopyEquiv C f :=
  ⟨inv f, ⟨Homotopy.ofEq (IsIso.hom_inv_id f)⟩, ⟨Homotopy.ofEq (IsIso.inv_hom_id f)⟩⟩

instance : (isHomotopyEquiv C).RespectsIso where
  precomp _ _ _ hg := (isHomotopyEquiv C).comp_mem _ _ (isHomotopyEquiv_of_isIso _) hg
  postcomp _ _ _ hg := (isHomotopyEquiv C).comp_mem _ _ hg (isHomotopyEquiv_of_isIso _)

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
  w := isHomotopyEquiv (BasedFree R)
  conf := IsDegreewiseSplit

/-- The contractible objects of `freePerf R j`. -/
noncomputable def freeAcyclic : FormCategory (CochainComplex (BasedFree R) ℤ) where
  obj := IsBoundedComplex ⊓ IsContractible
  duality := (BasedFree.duality R).shifted j
  w := isHomotopyEquiv (BasedFree R)
  conf := IsDegreewiseSplit

instance : (freePerf R j).w.IsMultiplicative := inferInstanceAs (isHomotopyEquiv _).IsMultiplicative
instance : (freePerf R j).w.RespectsIso := inferInstanceAs (isHomotopyEquiv _).RespectsIso
instance : (freeAcyclic R j).w.IsMultiplicative :=
  inferInstanceAs (isHomotopyEquiv _).IsMultiplicative
instance : (freeAcyclic R j).w.RespectsIso := inferInstanceAs (isHomotopyEquiv _).RespectsIso

variable {R j}

theorem dual_d' {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C) (j : ℤ)
    (E : CochainComplex C ℤ) {n n' : ℤ} (h : n + 1 = n') :
    (δ.dual j E).d n n' = n'.negOnePow • δ.D.map (E.d (-j - n') (-j - n)).op := by
  subst h
  exact δ.dual_d j E n

/-- The dual of a homotopy of cochain complexes. -/
noncomputable def dualHomotopy {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)
    (j : ℤ) {E F : CochainComplex C ℤ} {f g : E ⟶ F} (h : Homotopy f g) :
    Homotopy (δ.dualMap j f) (δ.dualMap j g) where
  hom n m := (n.negOnePow) • δ.D.map (h.hom (-j - m) (-j - n)).op
  zero n m hnm := by
    rw [h.zero _ _ (fun hr ↦ hnm (by change _ + 1 = _ at hr ⊢; omega)), op_zero,
      δ.D.map_zero, smul_zero]
    rfl
  comm n := by
    have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    have hn' : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    have hm : (ComplexShape.up ℤ).Rel (-j - n) (-j - (n - 1)) := by
      change _ + 1 = _; omega
    have hm' : (ComplexShape.up ℤ).Rel (-j - (n + 1)) (-j - n) := by
      change _ + 1 = _; omega
    have hc := h.comm (-j - n)
    rw [dNext_eq _ hm, prevD_eq _ hm'] at hc
    have key (H : ∀ i k, (δ.dual j F).X i ⟶ (δ.dual j E).X k) : dNext n H + prevD n H =
        (δ.dual j F).d n (n + 1) ≫ H (n + 1) n + H n (n - 1) ≫ (δ.dual j E).d (n - 1) n := by
      rw [dNext_eq _ hn', prevD_eq _ hn]
    have h₁ : (δ.dual j F).d n (n + 1) ≫ ((n + 1).negOnePow •
        δ.D.map (h.hom (-j - n) (-j - (n + 1))).op) =
        δ.D.map (h.hom (-j - n) (-j - (n + 1)) ≫ F.d (-j - (n + 1)) (-j - n)).op := by
      erw [dual_d' δ j F rfl, DualityData.sign_comp, DualityData.comp_sign, smul_smul,
        Int.units_mul_self, one_smul, ← δ.D.map_comp, ← op_comp]
    have h₂ : (n.negOnePow • δ.D.map (h.hom (-j - (n - 1)) (-j - n)).op) ≫
        (δ.dual j E).d (n - 1) n =
        δ.D.map (E.d (-j - n) (-j - (n - 1)) ≫ h.hom (-j - (n - 1)) (-j - n)).op := by
      erw [dual_d' δ j E (show n - 1 + 1 = n by omega), DualityData.sign_comp,
        DualityData.comp_sign, smul_smul, Int.units_mul_self, one_smul, ← δ.D.map_comp, ← op_comp]
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((key _).trans (congrArg₂ (· + ·) h₁ h₂)) rfl).symm
    change δ.D.map (f.f (-j - n)).op = _ + _ + δ.D.map (g.f (-j - n)).op
    rw [hc, op_add, op_add, δ.D.map_add, δ.D.map_add]
    exact congrArg₂ (· + ·) (add_comm _ _) rfl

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
  exact ⟨(Homotopy.ofEq h₁.symm).trans ((dualHomotopy δ j h).trans (Homotopy.ofEq h₂))⟩

theorem freeAcyclic_isDualClosed : (freeAcyclic R j).IsDualClosed := fun _ hE ↦
  ⟨isBoundedComplex_dual _ j hE.1, isContractible_dual _ j hE.2⟩

end
end AtlasOfSpheres
