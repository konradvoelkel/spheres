import AtlasOfSpheres.Theory.Stable.C2.C2Loops

/-!
# The map `R X ⟶ Ω Ω^σ R Y` of a map `S^ρ ∧ X ⟶ Y`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The third step towards the homotopy data of `SH(C₂)` (`C2Spectrum.lean`), the `C₂` counterpart of
`MotivicSuspension.lean`: for pointed `C₂`-spaces `X`, `Y` and a map `σ : (S¹ ∧ X) ∧ S^σ ⟶ Y`, a
map `R X ⟶ Ω Ω^σ R Y` between the fibrant replacements (`C2Space.suspensionLift`).

## Main definitions and results

* `C2SPsh.freePair B`: `(r, b) ↦ r₊ ∧ b`, the map `y(C₂/e) × B ⟶ (C₂/e)₊ ∧ B` of the underlying
  presheaves, natural in `B`.
* `C2Space.freeShiftAdj τ : B ⟶ Z^{y(C₂/e)}` for `τ : (C₂/e)₊ ∧ B ⟶ Z`: the adjoint of
  `y(C₂/e) × B ⟶ (C₂/e)₊ ∧ B ⟶ Z` in the presheaves, which preserves the base points. Natural in
  `B` (`C2Space.comp_freeShiftAdj`), and the restriction `Z ⟶ Z^{y(C₂/e)}` along `y(C₂/e) ⟶ *` is
  the adjoint of the collapse `(C₂/e)₊ ∧ Z ⟶ S⁰ ∧ Z ≅ Z` (`C2Space.comp_toFreeShift`).
* `C2Space.sigmaAdjoint σ : A ⟶ Ω^σ Z` for `σ : A ∧ S^σ ⟶ Z`: the point is `σ` at the pole
  (`C2Space.sigmaAdjointPoint`), the path the adjoint of `σ` on the arcs
  (`C2Space.sigmaAdjointPath`); that the path ends at the base point and starts at the restriction
  of the point is the pushout square of `S^σ` (`C2Space.sigmaAdjoint_condition`). `Ω^σ Z` is the
  homotopy fibre of `Z ⟶ Z^{y(C₂/e)}` (`C2Loops.lean`), which is the pullback of right adjoints
  that this pushout of left adjoints asks for.
* `C2Space.rhoAdjoint σ : X ⟶ Ω Ω^σ Y` for `σ : (S¹ ∧ X) ∧ S^σ ⟶ Y`, and
  `C2Space.suspensionLift σ : R X ⟶ Ω Ω^σ R Y`, an extension of the adjoint of
  `(S¹ ∧ X) ∧ S^σ ⟶ Y ⟶ R Y` over `X ⟶ R X` (`C2Space.toFibrantReplacement_suspensionLift`), a
  choice, as on the motivic side.

## Generality

The orbit category of `C₂`, as in `C2Fibrant.lean`.

## References

* L. G. Lewis, J. P. May and M. Steinberger, _Equivariant Stable Homotopy Theory_, LNM 1213,
  Springer, 1986 (the sign representation sphere).
-/

open CategoryTheory Limits MonoidalCategory TauCeti Opposite Simplicial

noncomputable section

namespace AtlasOfSpheres

namespace C2SPsh

/-- Whiskering on the right, on elements of a product of types. -/
@[simp]
private lemma types_whiskerRight_apply' {X Y : Type} (f : X ⟶ Y) (Z : Type) (p : X ⊗ Z) :
    ConcreteCategory.hom (f ▷ Z) p = (f p.1, p.2) := rfl

/-- Whiskering on the left, on elements of a product of types. -/
@[simp]
private lemma types_whiskerLeft_apply' (Z : Type) {X Y : Type} (f : X ⟶ Y) (p : Z ⊗ X) :
    ConcreteCategory.hom (Z ◁ f) p = (p.1, f p.2) := rfl

/-- The second projection, on elements of a product of types. -/
@[simp]
private lemma types_snd_apply' (X Y : Type) (p : X ⊗ Y) :
    ConcreteCategory.hom (SemiCartesianMonoidalCategory.snd X Y) p = p.2 := rfl

/-- `(r, b) ↦ r₊ ∧ b`. -/
def freePair (B : C2Space) :
    freeOrbit ⊗ C2Space.forget.obj B ⟶ C2Space.forget.obj (C2Space.freeOrbitPlus ⊗ B) where
  app V := (PointedSSet.addBasepointForgetAdjunction.unit.app _ ▷ _) ≫
    PointedSSet.smashProj (C2Space.freeOrbitPlus.obj V) (B.obj V)
  naturality V W f := by
    ext n ⟨r, b⟩
    simp only [C2Space.forget, SPshFrame.forget, Functor.whiskeringRight_obj_obj,
      Functor.comp_obj, Monoidal.tensorObj_obj, yoneda_obj_obj, Under.forget_obj,
      Functor.const_obj_obj, Monoidal.tensorObj_map, Functor.comp_map, yoneda_obj_map,
      Under.forget_map, Functor.id_obj, NatTrans.comp_app, Monoidal.tensorHom_app,
      Functor.const_map_app, Monoidal.whiskerRight_app, TypeCat.Fun.toFun_apply, comp_apply,
      types_whiskerRight_apply', PointedSSet.smashProj_app_apply, Category.assoc]
    refine congrArg₂ PointedSSet.smashMk ?_ rfl
    exact congrFun (congrArg (fun g ↦ (g.app n : _ → _))
      (PointedSSet.addBasepointForgetAdjunction.unit.naturality
        (C2Space.discrete.map (C2Space.freeOrbit.map f)))).symm r

/-- `(r, b) ↦ r₊ ∧ b` is natural in `B`. -/
lemma whiskerLeft_freePair {B B' : C2Space} (f : B ⟶ B') :
    freeOrbit ◁ C2Space.forget.map f ≫ freePair B' =
      freePair B ≫ C2Space.forget.map (C2Space.freeOrbitPlus ◁ f) := by
  ext V n ⟨r, b⟩
  simp only [C2Space.forget, SPshFrame.forget, Functor.whiskeringRight_obj_obj,
    Functor.comp_obj, Monoidal.tensorObj_obj, yoneda_obj_obj, Under.forget_obj,
    Functor.const_obj_obj, Functor.whiskeringRight_obj_map, freePair, Functor.id_obj,
    NatTrans.comp_app, Monoidal.whiskerLeft_app, Functor.whiskerRight_app, Under.forget_map,
    Monoidal.whiskerRight_app, TypeCat.Fun.toFun_apply, comp_apply, types_whiskerLeft_apply',
    types_whiskerRight_apply', PointedSSet.smashProj_app_apply, Category.assoc]
  rfl

/-- `(r, b) ↦ r₊ ∧ b` followed by the collapse `(C₂/e)₊ ∧ B ⟶ S⁰ ∧ B ≅ B` is the second
projection. -/
lemma freePair_collapse (B : C2Space) :
    freePair B ≫ C2Space.forget.map (C2Space.collapse ▷ B) ≫ C2Space.forget.map (λ_ B).hom =
      CartesianMonoidalCategory.snd _ _ := by
  ext V n ⟨r, b⟩
  have hc : (PointedSSet.addBasepointForgetAdjunction.unit.app _ ≫
      (C2Space.collapse.app V).right) = SSet.const (PointedSSet.tensorUnitSimplex _) :=
    (PointedSSet.addBasepointForgetAdjunction.homEquiv _ _).apply_symm_apply _
  have hc' : ((C2Space.collapse.app V).right.app n)
      ((PointedSSet.addBasepointForgetAdjunction.unit.app _).app n r) =
        PointedSSet.tensorUnitSimplex n :=
    (congrFun (congrArg (fun g ↦ (g.app n : _ → _)) hc) r).trans
      (PointedSSet.map_tensorUnitSimplex (SimplexCategory.const (unop n) ⦋0⦌ 0).op)
  simp only [freePair, C2Space.forget, SPshFrame.forget]
  exact congrArg (fun x ↦ ((λ_ (B.obj V)).hom.right.app n) (PointedSSet.smashMk x b)) hc'

/-- On the base point of `B`, `(r, b) ↦ τ(r₊ ∧ b)` is the base point of `Z`. -/
lemma pointHom_freePair {B Z : C2Space} (τ : C2Space.freeOrbitPlus ⊗ B ⟶ Z) :
    freeOrbit ◁ SPshFrame.pointHom B ≫ freePair B ≫ C2Space.forget.map τ =
      freeOrbit ◁ SPshFrame.pointHom Z ≫ CartesianMonoidalCategory.snd _ _ := by
  ext V n ⟨r, v⟩
  simp [freePair, SPshFrame.pointHom, PointedSSet.smashProj_app_apply, C2Space.forget,
    SPshFrame.forget, PointedSSet.smashMk_point_right]

end C2SPsh

namespace C2Space

/-- The adjoint `B ⟶ Z^{y(C₂/e)}` of a map `(C₂/e)₊ ∧ B ⟶ Z`. -/
def freeShiftAdj {B Z : C2Space} (τ : freeOrbitPlus ⊗ B ⟶ Z) : B ⟶ freeShift Z :=
  SPshFrame.toPointedHom' _ (MonoidalClosed.curry (C2SPsh.freePair B ≫ forget.map τ)) (by
    change _ = _ ≫ MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _)
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      C2SPsh.pointHom_freePair])

/-- The adjoint is natural in `B`. -/
lemma comp_freeShiftAdj {B' B Z : C2Space} (f : B' ⟶ B) (τ : freeOrbitPlus ⊗ B ⟶ Z) :
    f ≫ freeShiftAdj τ = freeShiftAdj ((freeOrbitPlus ◁ f) ≫ τ) := by
  refine SPshFrame.hom_ext_forget ?_
  change forget.map f ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _
  rw [← MonoidalClosed.curry_natural_left, ← Category.assoc, C2SPsh.whiskerLeft_freePair,
    Category.assoc, Functor.map_comp]

/-- A map followed by the restriction along `y(C₂/e) ⟶ *` is the adjoint of the map on the
collapse `(C₂/e)₊ ∧ B ⟶ S⁰ ∧ B ≅ B`. -/
lemma comp_toFreeShift {B Z : C2Space} (h : B ⟶ Z) :
    h ≫ toFreeShift Z = freeShiftAdj ((collapse ▷ B) ≫ (λ_ B).hom ≫ h) := by
  refine SPshFrame.hom_ext_forget ?_
  change forget.map h ≫ MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _) =
    MonoidalClosed.curry _
  rw [← MonoidalClosed.curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd,
    Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc (C2SPsh.freePair B), C2SPsh.freePair_collapse]


/-- The path part of the adjoint of `σ : A ∧ S^σ ⟶ Z`. -/
def sigmaAdjointPath {A Z : C2Space} (σ : A ⊗ signSphere ⟶ Z) :
    freeOrbitPlus ⊗ (const PtSSet.interval ⊗ A) ⟶ Z :=
  (α_ _ _ _).inv ≫ (β_ (freeOrbitPlus ⊗ const PtSSet.interval) A).hom ≫ (A ◁ signSphereArc) ≫ σ

/-- The point part of the adjoint of `σ : A ∧ S^σ ⟶ Z`: `σ` at the pole. -/
def sigmaAdjointPoint {A Z : C2Space} (σ : A ⊗ signSphere ⟶ Z) : A ⟶ Z :=
  (ρ_ A).inv ≫ (A ◁ signSpherePole) ≫ σ

/-- The path of the adjoint ends at the base point and starts at the restriction of its point:
the pushout square of `S^σ`. -/
lemma sigmaAdjoint_condition {A Z : C2Space} (σ : A ⊗ signSphere ⟶ Z) :
    (Functor.const _).map PtSSet.boundaryIntervalι ▷ A ≫ freeShiftAdj (sigmaAdjointPath σ) =
      boundaryToUnit ▷ A ≫ (λ_ A).hom ≫ sigmaAdjointPoint σ ≫ toFreeShift Z := by
  rw [comp_freeShiftAdj]
  simp only [← Category.assoc]
  rw [comp_toFreeShift]
  congr 1
  simp only [sigmaAdjointPath, sigmaAdjointPoint, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, signSphereArc_condition,
    MonoidalCategory.whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left]
  monoidal

/-- The adjoint `A ⟶ Ω^σ Z` of a map `A ∧ S^σ ⟶ Z`. -/
def sigmaAdjoint {A Z : C2Space} (σ : A ⊗ signSphere ⟶ Z) : A ⟶ sigmaLoops Z :=
  pullback.lift (SPshFrame.curryConst PtSSet.interval (freeShiftAdj (sigmaAdjointPath σ)))
    (sigmaAdjointPoint σ) (by
      rw [SPshFrame.curryConst_mapsFromPre, sigmaAdjoint_condition]
      exact (SPshFrame.comp_toMapsFromBoundary (sigmaAdjointPoint σ ≫ Z.toFreeShift)).symm.trans
        (Category.assoc _ _ _))


/-- The adjoint `X ⟶ Ω Ω^σ Y` of a map `(S¹ ∧ X) ∧ S^σ ⟶ Y`. -/
def rhoAdjoint {X Y : C2Space} (σ : (circle ⊗ X) ⊗ signSphere ⟶ Y) :
    X ⟶ loops.obj (sigmaLoops Y) :=
  SPshFrame.curryConst PtSSet.circle (sigmaAdjoint σ)

/-- The map `R X ⟶ Ω Ω^σ R Y` of a map `(S¹ ∧ X) ∧ S^σ ⟶ Y`. -/
def suspensionLift {X Y : C2Space} (σ : (circle ⊗ X) ⊗ signSphere ⟶ Y) :
    fibrantReplacement.obj X ⟶ loops.obj (sigmaLoops (fibrantReplacement.obj Y)) :=
  C2SPsh.frame.pointedFibrantReplacementLift X _
    (isFibrant_loops (isFibrant_sigmaLoops (C2SPsh.frame.isFibrant_pointedFibrantReplacement Y)))
    (rhoAdjoint (σ ≫ toFibrantReplacement.app Y))

/-- The map `R X ⟶ Ω Ω^σ R Y` extends the adjoint of `(S¹ ∧ X) ∧ S^σ ⟶ Y ⟶ R Y`. -/
lemma toFibrantReplacement_suspensionLift {X Y : C2Space}
    (σ : (circle ⊗ X) ⊗ signSphere ⟶ Y) :
    toFibrantReplacement.app X ≫ suspensionLift σ = rhoAdjoint (σ ≫ toFibrantReplacement.app Y) :=
  C2SPsh.frame.toPointedFibrantReplacement_lift _ _ _ _

end C2Space

end AtlasOfSpheres
