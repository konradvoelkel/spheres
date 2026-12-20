import AtlasOfSpheres.Theory.Simplicial.MappingPath
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Simplicial mapping objects in a closed category over simplicial sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`C` is a symmetric monoidal closed category with a monoidal functor `F : SSet ⥤ C` and a right
adjoint `G` of it (for simplicial presheaves: the constant presheaf and the limit, that is the
global sections). The mapping object `Map(A, W) = G (A ⟹ W)` of two objects is the simplicial set
with `K ⟶ Map(A, W)` the maps `A ⊗ F K ⟶ W` (`MapObj.homEquiv`).

* `MapObj.isPullback_of_isPushout`: it turns pushouts in `A` into pullbacks.
* `MapObj.tensorIso`: `Map(A ⊗ F K, W) ≅ Map(A, W) ^ K`, natural in `K`.
* `MapObj.hasLiftingProperty_iff`: the pushout product `c □ F m` lifts against `W ⟶ *` exactly when
  `m` lifts against `Map(c, W)`.

Stated in a general category, because `simp` and `rw` are slow on presheaves over `SmFtSite S`.
-/

universe u v w

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

noncomputable section

namespace AtlasOfSpheres

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  {F : SSet.{u} ⥤ C} {G : C ⥤ SSet.{u}} (adj : F ⊣ G) (W : C)

/-- `A ↦ Map(A, W)`. -/
def mapObj (G : C ⥤ SSet.{u}) (W : C) : Cᵒᵖ ⥤ SSet.{u} := internalHom.flip.obj W ⋙ G

namespace MapObj

variable {W}

/-- Maps `K ⟶ Map(A, W)` are maps `A ⊗ F K ⟶ W`. -/
def homEquiv (K : SSet.{u}) (A : C) : (K ⟶ (mapObj G W).obj (op A)) ≃ (A ⊗ F.obj K ⟶ W) :=
  (adj.homEquiv K ((ihom A).obj W)).symm.trans ((ihom.adjunction A).homEquiv (F.obj K) W).symm

lemma homEquiv_apply (K : SSet.{u}) (A : C) (g : K ⟶ (mapObj G W).obj (op A)) :
    homEquiv adj K A g = uncurry ((adj.homEquiv K ((ihom A).obj W)).symm g) := rfl

/-- `homEquiv` is natural in the simplicial set. -/
lemma homEquiv_comp {K K' : SSet.{u}} (k : K ⟶ K') {A : C} (g : K' ⟶ (mapObj G W).obj (op A)) :
    homEquiv adj K A (k ≫ g) = A ◁ F.map k ≫ homEquiv adj K' A g := by
  exact (congrArg uncurry (adj.homEquiv_naturality_left_symm k g)).trans
    (uncurry_natural_left _ _)

/-- `homEquiv` is natural in the object `A`. -/
lemma homEquiv_map {K : SSet.{u}} {A B : C} (s : A ⟶ B) (g : K ⟶ (mapObj G W).obj (op B)) :
    homEquiv adj K A (g ≫ (mapObj G W).map s.op) = s ▷ F.obj K ≫ homEquiv adj K B g := by
  exact (congrArg uncurry (adj.homEquiv_naturality_right_symm g ((pre s).app W))).trans
    (uncurry_pre_app _ _ s)

/-- The inverse of `homEquiv` is natural in the simplicial set. -/
lemma homEquiv_symm_comp {K K' : SSet.{u}} (k : K ⟶ K') {A : C} (g : A ⊗ F.obj K' ⟶ W) :
    (homEquiv adj K A).symm (A ◁ F.map k ≫ g) = k ≫ (homEquiv adj K' A).symm g := by
  rw [Equiv.symm_apply_eq, homEquiv_comp, Equiv.apply_symm_apply]

include adj in
/-- `Map(-, W)` turns pushouts into pullbacks. -/
theorem isPullback_of_isPushout [BraidedCategory C] {A B₁ B₂ P : C} {f₁ : A ⟶ B₁} {f₂ : A ⟶ B₂}
    {i₁ : B₁ ⟶ P}
    {i₂ : B₂ ⟶ P} (sq : IsPushout f₁ f₂ i₁ i₂) :
    IsPullback ((mapObj G W).map i₁.op) ((mapObj G W).map i₂.op) ((mapObj G W).map f₁.op)
      ((mapObj G W).map f₂.op) := by
  have hT (K : SSet.{u}) :
      IsPushout (f₁ ▷ F.obj K) (f₂ ▷ F.obj K) (i₁ ▷ F.obj K) (i₂ ▷ F.obj K) := by
    have h := (sq.map (tensorLeft (F.obj K)))
    exact h.of_iso (β_ _ _) (β_ _ _) (β_ _ _) (β_ _ _) (by simp) (by simp) (by simp) (by simp)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ (homEquiv adj _ P).symm
    ((hT c.pt).desc (homEquiv adj _ _ c.fst) (homEquiv adj _ _ c.snd) ?_)) ?_ ?_ ?_⟩⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, sq.w]
  · rw [← homEquiv_map, ← homEquiv_map, c.condition]
  · intro c
    apply (homEquiv adj _ _).injective
    rw [homEquiv_map, Equiv.apply_symm_apply, IsPushout.inl_desc]
  · intro c
    apply (homEquiv adj _ _).injective
    rw [homEquiv_map, Equiv.apply_symm_apply, IsPushout.inr_desc]
  · intro c m h₁ h₂
    apply (homEquiv adj _ _).injective
    rw [Equiv.apply_symm_apply]
    apply (hT c.pt).hom_ext
    · rw [← homEquiv_map, h₁, IsPushout.inl_desc]
    · rw [← homEquiv_map, h₂, IsPushout.inr_desc]

/-- The points of `Map(A ⊗ F K, W) ≅ Map(A, W) ^ K`. -/
def tensorHomEquiv [F.Monoidal] (K L : SSet.{u}) (A : C) :
    (L ⟶ (mapObj G W).obj (op (A ⊗ F.obj K))) ≃ (L ⟶ (ihom K).obj ((mapObj G W).obj (op A))) :=
  (homEquiv adj L (A ⊗ F.obj K)).trans <|
    (((α_ A (F.obj K) (F.obj L)) ≪≫ whiskerLeftIso A (Functor.Monoidal.μIso F K L)).homCongr
      (Iso.refl W)).trans <| (homEquiv adj (K ⊗ L) A).symm.trans ((ihom.adjunction K).homEquiv L _)

section Tensor

variable [F.Monoidal]

/-- `tensorHomEquiv`, unfolded through `homEquiv` and the monoidal structure of `F`. -/
lemma tensorHomEquiv_apply (K L : SSet.{u}) (A : C) (g : L ⟶ (mapObj G W).obj (op (A ⊗ F.obj K))) :
    tensorHomEquiv adj K L A g = curry ((homEquiv adj (K ⊗ L) A).symm
      (A ◁ Functor.OplaxMonoidal.δ F K L ≫ (α_ _ _ _).inv ≫ homEquiv adj L _ g)) := by
  simp only [tensorHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.trans_inv,
    whiskerLeftIso_inv, Functor.Monoidal.μIso_inv, Iso.refl_hom, Category.comp_id, Category.assoc]
  rfl

/-- `tensorHomEquiv` is natural in `L`. -/
lemma tensorHomEquiv_comp {K L L' : SSet.{u}} (l : L ⟶ L') {A : C}
    (g : L' ⟶ (mapObj G W).obj (op (A ⊗ F.obj K))) :
    tensorHomEquiv adj K L A (l ≫ g) = l ≫ tensorHomEquiv adj K L' A g := by
  rw [tensorHomEquiv_apply, tensorHomEquiv_apply, ← curry_natural_left, ← homEquiv_symm_comp,
    homEquiv_comp]
  congr 2
  rw [← whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc]

/-- `tensorHomEquiv` is natural in `K`. -/
lemma tensorHomEquiv_map {K K' L : SSet.{u}} (k : K ⟶ K') {A : C}
    (g : L ⟶ (mapObj G W).obj (op (A ⊗ F.obj K'))) :
    tensorHomEquiv adj K L A (g ≫ (mapObj G W).map (A ◁ F.map k).op) =
      tensorHomEquiv adj K' L A g ≫ (pre k).app _ := by
  rw [tensorHomEquiv_apply, tensorHomEquiv_apply, curry_pre_app, ← homEquiv_symm_comp, homEquiv_map]
  congr 2
  rw [← whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc]

variable (W) in
/-- `Map(A ⊗ F K, W) ≅ Map(A, W) ^ K`. -/
def tensorIso (K : SSet.{u}) (A : C) :
    (mapObj G W).obj (op (A ⊗ F.obj K)) ≅ (ihom K).obj ((mapObj G W).obj (op A)) where
  hom := tensorHomEquiv adj K _ A (𝟙 _)
  inv := (tensorHomEquiv adj K _ A).symm (𝟙 _)
  hom_inv_id := by
    apply (tensorHomEquiv adj K _ A).injective
    rw [tensorHomEquiv_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← tensorHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- `tensorIso` is `tensorHomEquiv` on points. -/
lemma comp_tensorIso_hom {K L : SSet.{u}} {A : C}
    (g : L ⟶ (mapObj G W).obj (op (A ⊗ F.obj K))) :
    g ≫ (tensorIso adj W K A).hom = tensorHomEquiv adj K L A g := by
  rw [tensorIso, ← tensorHomEquiv_comp, Category.comp_id]

/-- `tensorIso` is natural in `K`. -/
lemma tensorIso_hom_pre {K K' : SSet.{u}} (k : K ⟶ K') (A : C) :
    (tensorIso adj W K' A).hom ≫ (pre k).app _ =
      (mapObj G W).map (A ◁ F.map k).op ≫ (tensorIso adj W K A).hom := by
  rw [comp_tensorIso_hom, tensorIso, ← tensorHomEquiv_map, Category.id_comp]

open Simplicial SSet.KanComplex in
/-- The end of `A ⊗ F Δ[0]`. -/
def unitEnd (F : SSet.{u} ⥤ C) [F.Monoidal] (A : C) : A ⟶ A ⊗ F.obj (Δ[0] : SSet.{u}) :=
  (ρ_ A).inv ≫ A ◁ (Functor.LaxMonoidal.ε F ≫ F.map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ _)))

open Simplicial in
omit [MonoidalClosed C] in
/-- The comultiplication of `F` at `Δ[0] ⊗ L`, through the unit of `F`. -/
lemma δ_point (L : SSet.{u}) : Functor.OplaxMonoidal.δ F (Δ[0] : SSet.{u}) L =
    F.map (CartesianMonoidalCategory.snd _ _) ≫ (λ_ _).inv ≫
      (Functor.LaxMonoidal.ε F ≫ F.map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ _))) ▷ F.obj L := by
  have h : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) L ≫ (λ_ L).inv ≫
      SSet.stdSimplex.isTerminalObj₀.from (𝟙_ _) ▷ L = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [← cancel_mono (Functor.LaxMonoidal.μ F _ L), Functor.Monoidal.δ_μ]
  simp only [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left]
  rw [Functor.LaxMonoidal.left_unitality_inv_assoc, ← F.map_comp, ← F.map_comp, h, F.map_id]

open Simplicial SSet.KanComplex in
/-- `Map(A ⊗ F Δ[0], W) ≅ Map(A, W)` is `tensorIso` at `Δ[0]`. -/
lemma map_unitEnd_toPoints (A : C) :
    (mapObj G W).map (unitEnd F A).op ≫ toPoints ((mapObj G W).obj (op A)) =
      (tensorIso adj W (Δ[0] : SSet.{u}) A).hom := by
  refine Eq.trans ?_ (tensorHomEquiv_apply adj _ _ A (𝟙 _)).symm
  rw [toPoints, ← curry_natural_left]
  congr 1
  rw [CartesianMonoidalCategory.whiskerLeft_snd, Equiv.eq_symm_apply, homEquiv_comp, δ_point,
    ← Category.id_comp ((mapObj G W).map _), homEquiv_map, unitEnd]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, triangle_assoc_comp_left_inv_assoc]

end Tensor

include adj in
/-- The pushout product `c □ F m` lifts against `W ⟶ *` exactly when `m` lifts against
`Map(c, W)`. -/
theorem hasLiftingProperty_iff [HasPushouts C] [HasTerminal C] {A B : C} (c : A ⟶ B)
    {K L : SSet.{u}} (m : K ⟶ L) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor C) c (F.map m)).ι
      (terminal.from W) ↔ HasLiftingProperty m ((mapObj G W).map c.op) :=
  (ParametrizedAdjunction.hasLiftingProperty_iff MonoidalClosed.internalHomAdjunction₂
    (Functor.PushoutObjObj.ofHasPushout ..)
    (Functor.PullbackObjObj.ofIsTerminal internalHom c (terminal.from W) terminalIsTerminal)).trans
      (adj.hasLiftingProperty_iff m ((internalHom.map c.op).app W))

end MapObj

end AtlasOfSpheres
