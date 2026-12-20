import AtlasOfSpheres.Theory.KTheory.FreePerfectComplexes

/-!
# The Bott form on the two-term complex of a function

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For `s ∈ R` the complex `[R —s→ R]` carries a symmetric form of degree one, the interchange of its
two terms. Tensoring with it is a form functor `BottForm.bottHom s j` from the complexes with
duality shifted by `j` to those with duality shifted by `j + 1`; on complexes it is
`BottForm.coneFunctor s`.
If `s` is a unit, its values are contractible (`BottForm.isContractible_cone_of_isUnit`). If `E` is
contractible, so is its image (`BottForm.isContractible_cone`).

On `ℙ¹` a form of this shape gives the Bott element of hermitian K-theory. The comparison is not
formalized.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe u

namespace BottForm

open BasedFree

variable {R : Type u} [CommRing R]

/-- The identity `E^a → E^b` for `a = b`, zero otherwise. -/
def tw (E : CochainComplex (BasedFree R) ℤ) (a b : ℤ) : E.X a ⟶ E.X b :=
  if h : a = b then eqToHom (congrArg E.X h) else 0

section tw

variable (E : CochainComplex (BasedFree R) ℤ)

/-- `tw E a a` is the identity. -/
@[simp]
theorem tw_self (a : ℤ) : tw E a a = 𝟙 _ := by
  simp [tw]

/-- `tw E a b` is zero for `a ≠ b`. -/
theorem tw_ne {a b : ℤ} (h : a ≠ b) : tw E a b = 0 := by
  simp [tw, h]

/-- Two identifications compose to one: `tw E a b ≫ tw E b c = tw E a c` for `a = b`. -/
theorem tw_comp {a b c : ℤ} (h : a = b) : tw E a b ≫ tw E b c = tw E a c := by
  subst h; simp

/-- Precomposing a differential with an identification of equal degrees: `tw E a b ≫ d_{b,c} =
d_{a,c}` for `a = b`. -/
theorem tw_d {a b c : ℤ} (h : a = b) : tw E a b ≫ E.d b c = E.d a c := by
  subst h; simp

/-- Postcomposing a differential with an identification of equal degrees: `d_{a,b} ≫ tw E b c =
d_{a,c}` for `b = c`. -/
theorem d_tw {a b c : ℤ} (h : b = c) : E.d a b ≫ tw E b c = E.d a c := by
  subst h; simp

/-- A map of complexes commutes with the identifications `tw`. -/
theorem f_tw {E F : CochainComplex (BasedFree R) ℤ} (f : E ⟶ F) (a b : ℤ) :
    f.f a ≫ tw F a b = tw E a b ≫ f.f b := by
  by_cases h : a = b
  · subst h; simp
  · simp [tw_ne _ h]

/-- The transpose of `tw E a b` is `tw E b a`. -/
theorem tr_tw (a b : ℤ) : tr (tw E a b) = tw E b a := by
  by_cases h : a = b
  · subst h; simp [tr_id]
  · rw [tw_ne _ h, tw_ne _ (Ne.symm h)]; rfl

/-- The transpose is additive. -/
theorem tr_add {a b : BasedFree R} (f g : a ⟶ b) : tr (f + g) = tr f + tr g := rfl
/-- The transpose of `0` is `0`. -/
theorem tr_zero {a b : BasedFree R} : tr (0 : a ⟶ b) = 0 := rfl
/-- The transpose commutes with negation. -/
theorem tr_neg {a b : BasedFree R} (f : a ⟶ b) : tr (-f) = -tr f := rfl
/-- The transpose is `R`-linear. -/
theorem tr_smul {a b : BasedFree R} (s : R) (f : a ⟶ b) : tr (s • f) = s • tr f := rfl

/-- The transpose commutes with multiplication by a sign `±1`. -/
theorem tr_units_smul {a b : BasedFree R} (s : ℤˣ) (f : a ⟶ b) : tr (s • f) = s • tr f := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [tr_neg]

/-- `tw E a b ≫ (d_{c,b})ᵀ = (d_{c,a})ᵀ` for `a = b`. -/
theorem tw_tr_d {a b c : ℤ} (h : a = b) : tw E a b ≫ tr (E.d c b) = tr (E.d c a) := by
  subst h; simp

/-- `(d_{a,c})ᵀ ≫ tw E a b = (d_{b,c})ᵀ` for `a = b`. -/
theorem tr_d_tw {a b c : ℤ} (h : a = b) : tr (E.d a c) ≫ tw E a b = tr (E.d b c) := by
  subst h; simp

end tw

variable (s : R)

/-- **The complex `[𝒪 —s→ 𝒪] ⊗ E`**, with `𝒪` in the degrees `-1` and `0`: the cone of the
multiplication by `s`. Reducible for instances, so that `rw` and `simp` see its objects and
differentials. -/
@[implicit_reducible]
def cone (E : CochainComplex (BasedFree R) ℤ) : CochainComplex (BasedFree R) ℤ where
  X n := sum (E.X (n + 1)) (E.X n)
  d n m := blk (-E.d (n + 1) (m + 1)) (s • tw E (n + 1) m) 0 (E.d n m)
  shape n m h := by
    rw [E.shape n m h, E.shape (n + 1) (m + 1) (fun hr ↦ h (by simp at hr ⊢; omega)),
      tw_ne E (fun e ↦ h e), smul_zero, neg_zero]
    exact blk_zero
  d_comp_d' n m k h h' := by
    obtain rfl : n + 1 = m := h
    obtain rfl : n + 1 + 1 = k := h'
    rw [blk_comp, ← blk_zero]
    congr 1 <;> simp

/-- The differential of `[𝒪 —s→ 𝒪] ⊗ E` in block form: `-d` on the first summand, `d` on the
second, and `s` from the first to the second. -/
theorem cone_d (E : CochainComplex (BasedFree R) ℤ) (n m : ℤ) : (cone s E).d n m =
    blk (-E.d (n + 1) (m + 1)) (s • tw E (n + 1) m) 0 (E.d n m) :=
  rfl

/-- The map of cones. -/
@[implicit_reducible]
def coneMap {E F : CochainComplex (BasedFree R) ℤ} (f : E ⟶ F) : cone s E ⟶ cone s F where
  f n := blk (f.f (n + 1)) 0 0 (f.f n)
  comm' n m _ := by
    rw [cone_d, cone_d, blk_comp, blk_comp]
    congr 1 <;> simp [f_tw]

/-- The map of cones is the block diagonal map of the components. -/
theorem coneMap_f {E F : CochainComplex (BasedFree R) ℤ} (f : E ⟶ F) (n : ℤ) :
    (coneMap s f).f n = blk (f.f (n + 1)) 0 0 (f.f n) :=
  rfl

/-- **`[𝒪 —s→ 𝒪] ⊗ -`** as a functor. -/
def coneFunctor : CochainComplex (BasedFree R) ℤ ⥤ CochainComplex (BasedFree R) ℤ where
  obj := cone s
  map := coneMap s
  map_id E := by
    ext n : 1
    exact blk_one
  map_comp f g := by
    ext n : 1
    refine Eq.trans ?_ (blk_comp _ _ _ _ _ _ _ _).symm
    change blk _ _ _ _ = _
    congr 1 <;> simp

/-- `[𝒪 —s→ 𝒪] ⊗ -` is an additive functor. -/
instance : (coneFunctor s).Additive where
  map_add {E F f g} := by
    ext n : 1
    refine Eq.trans ?_ (blk_add _ _ _ _ _ _ _ _).symm
    change blk _ _ _ _ = _
    congr 1 <;> simp

/-! ### Homotopies -/

/-- The cone of a homotopy. -/
def coneHomotopy {E F : CochainComplex (BasedFree R) ℤ} {f g : E ⟶ F} (h : Homotopy f g) :
    Homotopy (coneMap s f) (coneMap s g) where
  hom n m := blk (-h.hom (n + 1) (m + 1)) 0 0 (h.hom n m)
  zero n m hnm := by
    rw [h.zero _ _ hnm, h.zero _ _ (fun hr ↦ hnm (by change _ + 1 = _ at hr ⊢; omega)), neg_zero]
    exact blk_zero
  comm n := by
    have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    have hn' : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    have hm : (ComplexShape.up ℤ).Rel (n - 1 + 1) (n + 1) := by
      change _ + 1 = _; omega
    have hm' : (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) := rfl
    have hc := h.comm n
    have hc' := h.comm (n + 1)
    rw [dNext_eq _ hn', prevD_eq _ hn] at hc
    rw [dNext_eq _ hm', prevD_eq _ hm] at hc'
    have hz : h.hom (n + 1) (n - 1 + 1) ≫ tw F (n - 1 + 1) n = h.hom (n + 1) n := by
      have aux : ∀ k, k = n → h.hom (n + 1) k ≫ tw F k n = h.hom (n + 1) n := by
        rintro k rfl; simp
      exact aux _ (by omega)
    rw [dNext_eq _ hn', prevD_eq _ hn, cone_d, cone_d, blk_comp, blk_comp, blk_add, coneMap_f,
      coneMap_f, blk_add, hc, hc']
    congr 1 <;> simp [hz]

/-- **The cone of a unit is contractible.** -/
theorem isContractible_cone_of_isUnit (hs : IsUnit s) (E : CochainComplex (BasedFree R) ℤ) :
    IsContractible (cone s E) := by
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  refine ⟨{ hom := fun n m ↦ blk 0 0 (t • tw E n (m + 1)) 0
            zero := fun n m hnm ↦ ?_
            comm := fun n ↦ ?_ }⟩
  · rw [tw_ne E (fun h ↦ hnm h.symm), smul_zero]
    exact blk_zero
  · have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
    have hn' : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    rw [dNext_eq _ hn', prevD_eq _ hn, cone_d, cone_d, blk_comp, blk_comp, blk_add,
      HomologicalComplex.zero_f, add_zero, HomologicalComplex.id_f]
    refine blk_one.symm.trans ?_
    have h₁ : tw E n (n - 1 + 1) ≫ E.d (n - 1 + 1) (n + 1) = E.d n (n + 1) := tw_d E (by omega)
    have h₂ : tw E n (n - 1 + 1) ≫ tw E (n - 1 + 1) n = 𝟙 _ := by
      rw [tw_comp E (by omega), tw_self]
    congr 1 <;> simp [smul_smul, ht, mul_comm t s, h₁, h₂]

/-- **The cone of a contractible complex is contractible.** -/
theorem isContractible_cone {E : CochainComplex (BasedFree R) ℤ} (hE : IsContractible E) :
    IsContractible (cone s E) := by
  obtain ⟨h⟩ := hE
  exact ⟨(Homotopy.ofEq ((coneFunctor s).map_id E).symm).trans
    ((coneHomotopy s h).trans (Homotopy.ofEq ((coneFunctor s).map_zero E E)))⟩

/-- The cone of a bounded complex is bounded. -/
theorem isBoundedComplex_cone {E : CochainComplex (BasedFree R) ℤ} (hE : IsBoundedComplex E) :
    IsBoundedComplex (cone s E) := by
  obtain ⟨a, b, h⟩ := hE
  exact ⟨a - 1, b, fun n hn ↦ isZero_sum (h _ (by omega)) (h _ (by omega))⟩

/-- The cone of a homotopy equivalence. -/
def coneHomotopyEquiv {E F : CochainComplex (BasedFree R) ℤ} (e : HomotopyEquiv E F) :
    HomotopyEquiv (cone s E) (cone s F) where
  hom := coneMap s e.hom
  inv := coneMap s e.inv
  homotopyHomInvId := (Homotopy.ofEq ((coneFunctor s).map_comp _ _).symm).trans
    ((coneHomotopy s e.homotopyHomInvId).trans (Homotopy.ofEq ((coneFunctor s).map_id E)))
  homotopyInvHomId := (Homotopy.ofEq ((coneFunctor s).map_comp _ _).symm).trans
    ((coneHomotopy s e.homotopyInvHomId).trans (Homotopy.ofEq ((coneFunctor s).map_id F)))

/-- The cone of a homotopy equivalence is a homotopy equivalence. -/
theorem homotopyEquivalences_cone {E F : CochainComplex (BasedFree R) ℤ} {f : E ⟶ F}
    (hf : HomologicalComplex.homotopyEquivalences _ _ f) :
    HomologicalComplex.homotopyEquivalences _ _ (coneMap s f) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨coneHomotopyEquiv s e, rfl⟩

/-! ### The form of degree one -/

variable (j : ℤ)

/-- The comparison `[𝒪 → 𝒪] ⊗ E^* ⟶ ([𝒪 → 𝒪] ⊗ E)^*`, in degree `n`: it exchanges the two summands,
with the sign `(-1)^n` on the second. -/
def swapHom (E : CochainComplex (BasedFree R) ℤ) (n : ℤ) :
    (cone s ((duality R).dual j E)).X n ⟶ ((duality R).dual (j + 1) (cone s E)).X n :=
  blk (a := E.X (-j - (n + 1))) (b := E.X (-j - n)) (c := E.X (-(j + 1) - n + 1))
    (d := E.X (-(j + 1) - n)) 0 (tw E _ _) (n.negOnePow • tw E _ _) 0

/-- The inverse of `swapHom`. -/
def swapInv (E : CochainComplex (BasedFree R) ℤ) (n : ℤ) :
    ((duality R).dual (j + 1) (cone s E)).X n ⟶ (cone s ((duality R).dual j E)).X n :=
  blk (c := E.X (-j - (n + 1))) (d := E.X (-j - n)) (a := E.X (-(j + 1) - n + 1))
    (b := E.X (-(j + 1) - n)) 0 (n.negOnePow • tw E _ _) (tw E _ _) 0

/-- `swapHom` commutes with the differentials: it is a map of complexes. -/
theorem swapHom_comm (E : CochainComplex (BasedFree R) ℤ) (n m : ℤ) (h : n + 1 = m) :
    swapHom s j E n ≫ ((duality R).dual (j + 1) (cone s E)).d n m =
      (cone s ((duality R).dual j E)).d n m ≫ swapHom s j E m := by
  subst h
  have h₁ : ((duality R).dual (j + 1) (cone s E)).d n (n + 1) = (n + 1).negOnePow •
      blk (-tr (E.d (-(j + 1) - (n + 1) + 1) (-(j + 1) - n + 1))) 0
        (s • tw E (-(j + 1) - n) (-(j + 1) - (n + 1) + 1))
        (tr (E.d (-(j + 1) - (n + 1)) (-(j + 1) - n))) := by
    rw [DualityData.dual_d, cone_d]
    change _ • tr (blk _ _ _ _) = _
    rw [tr_blk, tr_neg, tr_smul, tr_tw, tr_zero]
    rfl
  have h₂ : (cone s ((duality R).dual j E)).d n (n + 1) =
      blk (a := E.X (-j - (n + 1))) (b := E.X (-j - n)) (c := E.X (-j - (n + 1 + 1)))
        (d := E.X (-j - (n + 1)))
        (-((n + 1 + 1).negOnePow • tr (E.d (-j - (n + 1 + 1)) (-j - (n + 1))))) (s • 𝟙 _) 0
        ((n + 1).negOnePow • tr (E.d (-j - (n + 1)) (-j - n))) := by
    rw [cone_d, DualityData.dual_d, DualityData.dual_d, tw_self]
    rfl
  rw [h₁, h₂, swapHom, swapHom, blk_units_smul]
  refine (blk_comp _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (blk_comp _ _ _ _ _ _ _ _).symm)
  have e₁ : tw E (-j - (n + 1)) (-(j + 1) - n) ≫ tw E (-(j + 1) - n) (-(j + 1) - (n + 1) + 1) =
      tw E (-j - (n + 1)) (-(j + 1) - (n + 1) + 1) := tw_comp E (by omega)
  have e₂ : tw E (-j - (n + 1)) (-(j + 1) - n) ≫ tr (E.d (-(j + 1) - (n + 1)) (-(j + 1) - n)) =
      tr (E.d (-(j + 1) - (n + 1)) (-j - (n + 1))) := tw_tr_d E (by omega)
  have e₃ : tr (E.d (-j - (n + 1 + 1)) (-j - (n + 1))) ≫
      tw E (-j - (n + 1 + 1)) (-(j + 1) - (n + 1)) =
      tr (E.d (-(j + 1) - (n + 1)) (-j - (n + 1))) := tr_d_tw E (by omega)
  have e₄ : tw E (-j - n) (-(j + 1) - n + 1) ≫
      tr (E.d (-(j + 1) - (n + 1) + 1) (-(j + 1) - n + 1)) =
      tr (E.d (-(j + 1) - (n + 1) + 1) (-j - n)) := tw_tr_d E (by omega)
  have e₅ : tr (E.d (-j - (n + 1)) (-j - n)) ≫ tw E (-j - (n + 1)) (-(j + 1) - (n + 1) + 1) =
      tr (E.d (-(j + 1) - (n + 1) + 1) (-j - n)) := tr_d_tw E (by omega)
  congr 1 <;> simp [e₁, e₂, e₃, e₄, e₅, smul_smul, Int.negOnePow_succ]

/-- `swapInv` is a right inverse of `swapHom`. -/
theorem swapHom_swapInv (E : CochainComplex (BasedFree R) ℤ) (n : ℤ) :
    swapHom s j E n ≫ swapInv s j E n = 𝟙 _ := by
  refine (blk_comp _ _ _ _ _ _ _ _).trans (Eq.trans ?_ blk_one)
  have e₁ : tw E (-j - (n + 1)) (-(j + 1) - n) ≫ tw E (-(j + 1) - n) (-j - (n + 1)) = 𝟙 _ := by
    rw [tw_comp E (by omega), tw_self]
  have e₂ : tw E (-j - n) (-(j + 1) - n + 1) ≫ tw E (-(j + 1) - n + 1) (-j - n) = 𝟙 _ := by
    rw [tw_comp E (by omega), tw_self]
  congr 1 <;> simp [e₁, e₂, smul_smul]

/-- `swapInv` is a left inverse of `swapHom`. -/
theorem swapInv_swapHom (E : CochainComplex (BasedFree R) ℤ) (n : ℤ) :
    swapInv s j E n ≫ swapHom s j E n = 𝟙 _ := by
  refine (blk_comp _ _ _ _ _ _ _ _).trans (Eq.trans ?_ blk_one)
  have e₁ : tw E (-(j + 1) - n) (-j - (n + 1)) ≫ tw E (-j - (n + 1)) (-(j + 1) - n) = 𝟙 _ := by
    rw [tw_comp E (by omega), tw_self]
  have e₂ : tw E (-(j + 1) - n + 1) (-j - n) ≫ tw E (-j - n) (-(j + 1) - n + 1) = 𝟙 _ := by
    rw [tw_comp E (by omega), tw_self]
  congr 1 <;> simp [e₁, e₂, smul_smul]

/-- The comparison `[𝒪 → 𝒪] ⊗ E^* ≅ ([𝒪 → 𝒪] ⊗ E)^*` of complexes. -/
noncomputable def swapIso (E : CochainComplex (BasedFree R) ℤ) :
    cone s ((duality R).dual j E) ≅ (duality R).dual (j + 1) (cone s E) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ⟨swapHom s j E n, swapInv s j E n, swapHom_swapInv s j E n, swapInv_swapHom s j E n⟩)
    (swapHom_comm s j E)

/-- The identification `E.XIsoOfEq h` of mathlib is `tw`. -/
theorem xIsoOfEq_eq_tw (E : CochainComplex (BasedFree R) ℤ) {a b : ℤ} (h : a = b) :
    (E.XIsoOfEq h).hom = tw E a b := by
  subst h; simp [HomologicalComplex.XIsoOfEq]

/-- The identification `XIsoOfEq` of the cone is block diagonal in the identifications of `E`. -/
theorem xIsoOfEq_cone (E : CochainComplex (BasedFree R) ℤ) {a b : ℤ} (h : a = b) :
    ((cone s E).XIsoOfEq h).hom = blk (tw E (a + 1) (b + 1)) 0 0 (tw E a b) := by
  subst h
  rw [tw_self, tw_self]
  refine Eq.trans ?_ blk_one.symm
  simp [HomologicalComplex.XIsoOfEq]
  rfl

/-- The identifications of the dual complex are the transposes of those of `E`, in the reflected
degrees. -/
theorem tw_dual (E : CochainComplex (BasedFree R) ℤ) (a b : ℤ) :
    tw ((duality R).dual j E) a b = tw E (-j - a) (-j - b) := by
  by_cases h : a = b
  · subst h; rw [tw_self, tw_self]; rfl
  · rw [tw_ne _ h, tw_ne _ (by omega)]; rfl

/-- The canonical map `E ⟶ E^{**}` in degree `p` is the sign of the duality times the
identification. -/
theorem can_eq (E : CochainComplex (BasedFree R) ℤ) (p : ℤ) :
    ((duality R).can j E).hom.f p =
      DualityData.canSign j p • tw E p (-j - (-j - p)) := by
  rw [DualityData.can_hom_f]
  congr 1
  change (E.XIsoOfEq _).hom ≫ 𝟙 _ = _
  rw [xIsoOfEq_eq_tw]
  exact Category.comp_id _

/-- The canonical map of the cone into its double dual, in degree `p`, in block form. -/
theorem can_cone (E : CochainComplex (BasedFree R) ℤ) (p : ℤ) :
    ((duality R).can (j + 1) (cone s E)).hom.f p = DualityData.canSign (j + 1) p •
      blk (tw E (p + 1) (-(j + 1) - (-(j + 1) - p) + 1)) 0 0
        (tw E p (-(j + 1) - (-(j + 1) - p))) := by
  rw [DualityData.can_hom_f]
  congr 1
  change ((cone s E).XIsoOfEq _).hom ≫ 𝟙 _ = _
  rw [xIsoOfEq_cone]
  exact Category.comp_id _

/-- A sign identity for the canonical maps: `ε_{j+1}(p) (-1)^{-(j+1)-p} = ε_j(p+1)`. -/
theorem sign₁ (p : ℤ) : DualityData.canSign (j + 1) p * (-(j + 1) - p).negOnePow =
    DualityData.canSign j (p + 1) := by
  unfold DualityData.canSign
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-j - 1 - p, by ring⟩

/-- A sign identity for the canonical maps: `ε_{j+1}(p) = ε_j(p) (-1)^p`. -/
theorem sign₂ (p : ℤ) : DualityData.canSign (j + 1) p = DualityData.canSign j p * p.negOnePow := by
  unfold DualityData.canSign
  rw [← Int.negOnePow_add]
  congr 1
  ring

/-- A block diagonal matrix times a block antidiagonal matrix is block antidiagonal. -/
theorem diag_anti {a b c d c' d' : BasedFree R} (f : a ⟶ c) (k : b ⟶ d) (g : c ⟶ d')
    (h : d ⟶ c') : blk f 0 0 k ≫ blk 0 g h 0 = blk 0 (f ≫ g) (k ≫ h) 0 := by
  rw [blk_comp]
  congr 1 <;> simp

/-- The transpose of `swapHom` in block form. -/
theorem tr_swapHom (E : CochainComplex (BasedFree R) ℤ) (n : ℤ) :
    tr (a := sum (E.X (-j - (n + 1))) (E.X (-j - n)))
      (b := sum (E.X (-(j + 1) - n + 1)) (E.X (-(j + 1) - n))) (swapHom s j E n) =
      blk 0 (n.negOnePow • tw E _ _) (tw E _ _) 0 := by
  rw [swapHom]
  refine (tr_blk _ _ _ _).trans ?_
  rw [tr_units_smul, tr_tw, tr_tw]
  rfl

/-- `swapHom` for the dual complex in block form. -/
theorem swapHom_dual (E : CochainComplex (BasedFree R) ℤ) (n : ℤ) :
    swapHom s j ((duality R).dual j E) n =
      blk (a := E.X (-j - (-j - (n + 1)))) (b := E.X (-j - (-j - n)))
        (c := E.X (-j - (-(j + 1) - n + 1))) (d := E.X (-j - (-(j + 1) - n)))
        0 (tw E _ _) (n.negOnePow • tw E _ _) 0 := by
  rw [swapHom, tw_dual, tw_dual]
  rfl

/-- **The interchange is compatible with the canonical maps into the double duals**: the square
that makes `[𝒪 —s→ 𝒪] ⊗ -` a form functor commutes. -/
theorem swap_compat (E : CochainComplex (BasedFree R) ℤ) :
    ((duality R).can (j + 1) (cone s E)).hom ≫ (duality R).dualMap (j + 1) (swapIso s j E).hom =
      coneMap s ((duality R).can j E).hom ≫ (swapIso s j ((duality R).dual j E)).hom := by
  ext p : 1
  change ((duality R).can (j + 1) (cone s E)).hom.f p ≫ tr (swapHom s j E (-(j + 1) - p)) =
    blk (((duality R).can j E).hom.f (p + 1)) 0 0 (((duality R).can j E).hom.f p) ≫
      swapHom s j ((duality R).dual j E) p
  rw [can_cone, can_eq, can_eq, swapHom_dual, blk_units_smul, smul_zero, smul_zero]
  refine (congrArg (fun g ↦ blk (DualityData.canSign (j + 1) p •
    tw E (p + 1) (-(j + 1) - (-(j + 1) - p) + 1)) 0 0 (DualityData.canSign (j + 1) p •
      tw E p (-(j + 1) - (-(j + 1) - p))) ≫ g) (tr_swapHom s j E (-(j + 1) - p))).trans ?_
  refine (diag_anti (DualityData.canSign (j + 1) p • tw E (p + 1) (-(j + 1) - (-(j + 1) - p) + 1))
    (DualityData.canSign (j + 1) p • tw E p (-(j + 1) - (-(j + 1) - p)))
    ((-(j + 1) - p).negOnePow • tw E _ (-j - (-(j + 1) - p)))
      (tw E _ (-j - (-(j + 1) - p + 1)))).trans
    (Eq.trans ?_ (diag_anti (DualityData.canSign j (p + 1) • tw E (p + 1) (-j - (-j - (p + 1))))
      (DualityData.canSign j p • tw E p (-j - (-j - p))) (tw E _ (-j - (-(j + 1) - p)))
      (p.negOnePow • tw E _ (-j - (-(j + 1) - p + 1)))).symm)
  have e₁ : tw E (p + 1) (-(j + 1) - (-(j + 1) - p) + 1) ≫
      tw E (-(j + 1) - (-(j + 1) - p) + 1) (-j - (-(j + 1) - p)) =
      tw E (p + 1) (-j - (-(j + 1) - p)) := tw_comp E (by omega)
  have e₂ : tw E (p + 1) (-j - (-j - (p + 1))) ≫
      tw E (-j - (-j - (p + 1))) (-j - (-(j + 1) - p)) =
      tw E (p + 1) (-j - (-(j + 1) - p)) := tw_comp E (by omega)
  have e₃ : tw E p (-(j + 1) - (-(j + 1) - p)) ≫
      tw E (-(j + 1) - (-(j + 1) - p)) (-j - (-(j + 1) - p + 1)) =
      tw E p (-j - (-(j + 1) - p + 1)) := tw_comp E (by omega)
  have e₄ : tw E p (-j - (-j - p)) ≫ tw E (-j - (-j - p)) (-j - (-(j + 1) - p + 1)) =
      tw E p (-j - (-(j + 1) - p + 1)) := tw_comp E (by omega)
  rw [Linear.comp_units_smul, Linear.units_smul_comp, Linear.units_smul_comp,
    Linear.units_smul_comp,
    Linear.comp_units_smul, Linear.units_smul_comp, e₁, e₂, e₃, e₄, smul_smul, smul_smul, ← sign₁,
    sign₂, mul_comm (-(j + 1) - p).negOnePow, mul_comm p.negOnePow]

/-- **The form functor `[𝒪 —s→ 𝒪] ⊗ -`**, from the shift `j` to the shift `j + 1`. -/
noncomputable def bottHom :
    DualityData.Hom ((duality R).shifted j) ((duality R).shifted (j + 1)) where
  F := coneFunctor s
  φ := NatIso.ofComponents (fun E ↦ swapIso s j E.unop) fun {E F} f ↦ by
    ext n : 1
    change blk (tr (f.unop.f (-j - (n + 1)))) 0 0 (tr (f.unop.f (-j - n))) ≫ swapHom s j F.unop n =
      swapHom s j E.unop n ≫ tr (blk (f.unop.f (-(j + 1) - n + 1)) 0 0 (f.unop.f (-(j + 1) - n)))
    refine (blk_comp _ _ _ _ _ _ _ _).trans (Eq.trans ?_
      ((congrArg (fun g ↦ swapHom s j E.unop n ≫ g) (tr_blk _ _ _ _)).trans
        (blk_comp _ _ _ _ _ _ _ _)).symm)
    have h (a b : ℤ) : tr (f.unop.f a) ≫ tw F.unop a b = tw E.unop a b ≫ tr (f.unop.f b) := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [tw_ne _ hab]
    congr 1 <;> simp [h, tr_zero]
  compat E := swap_compat s j E

end BottForm
end AtlasOfSpheres
