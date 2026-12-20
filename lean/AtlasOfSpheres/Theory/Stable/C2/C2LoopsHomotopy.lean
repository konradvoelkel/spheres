import AtlasOfSpheres.Theory.Stable.C2.C2Suspension
import AtlasOfSpheres.Theory.Presheaf.SPshHomotopy

/-!
# Pointed homotopies through `Ω^σ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`Ω^σ Z` is the homotopy fibre of the restriction `Z ⟶ Z^{y(C₂/e)}` (`C2Loops.lean`). Here: a
pointed homotopy of maps `A ⟶ W` induces one of the maps `Ω^σ A ⟶ Ω^σ W`
(`C2Space.PtHomotopy.sigmaLoops`), by the frame's transport through homotopy fibres
(`SPshHomotopy.lean`) once `(-)^{y(C₂/e)}` keeps pointed homotopies.

## Main definitions and results

* `C2Space.freeShiftCounit Z : (C₂/e)₊ ∧ Z^{y(C₂/e)} ⟶ Z`, `(r₊, φ) ↦ φ(r)`, the counit of the
  adjunction `(C₂/e)₊ ∧ - ⊣ (-)^{y(C₂/e)}` whose maps `C2Suspension.lean` builds
  (`C2Space.freeShiftAdj_counit`, `C2Space.freeShiftAdj_comp`, `C2Space.freeShiftMap_eq`); after the
  restriction it is the collapse (`C2Space.whiskerLeft_toFreeShift_counit`).
* `C2Space.freeShiftHom φ : E ∧ A^{y(C₂/e)} ⟶ B^{y(C₂/e)}` for `φ : E ∧ A ⟶ B`: natural in `E`,
  the plain map of `g` for `E = S⁰`, compatible with the restrictions.
* `C2Space.PtHomotopy.freeShift`, `C2Space.PtHomotopy.sigmaLoops`.

## Generality

The orbit category of `C₂`, as in `C2Fibrant.lean`; `E` any pointed `C₂`-space.

## References

* L. G. Lewis, J. P. May and M. Steinberger, *Equivariant Stable Homotopy Theory*, LNM 1213,
  Springer, 1986.
-/

open CategoryTheory MonoidalCategory TauCeti Opposite Simplicial Limits

noncomputable section

namespace AtlasOfSpheres

namespace C2Space

/-- The evaluation `y(C₂/e) × Y^{y(C₂/e)} ⟶ Y`, on simplices: natural in the degree. -/
lemma ev_map_simplex (Y : C2SPsh) (V : C2Orbitᵒᵖ) {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m)
    (p : ((C2SPsh.freeOrbit ⊗ (ihom C2SPsh.freeOrbit).obj Y).obj V).obj n) :
    (((ihom.ev C2SPsh.freeOrbit).app Y).app V).app m
      (((C2SPsh.freeOrbit ⊗ (ihom C2SPsh.freeOrbit).obj Y).obj V).map g p) =
    (Y.obj V).map g ((((ihom.ev C2SPsh.freeOrbit).app Y).app V).app n p) :=
  ConcreteCategory.congr_hom ((((ihom.ev C2SPsh.freeOrbit).app Y).app V).naturality g) p

/-- The evaluation `y(C₂/e) × Y^{y(C₂/e)} ⟶ Y`, on simplices: natural in the orbit. -/
lemma ev_map_orbit (Y : C2SPsh) {V W : C2Orbitᵒᵖ} (f : V ⟶ W) (n : SimplexCategoryᵒᵖ)
    (p : ((C2SPsh.freeOrbit ⊗ (ihom C2SPsh.freeOrbit).obj Y).obj V).obj n) :
    (((ihom.ev C2SPsh.freeOrbit).app Y).app W).app n
      (((C2SPsh.freeOrbit ⊗ (ihom C2SPsh.freeOrbit).obj Y).map f).app n p) =
    (Y.map f).app n ((((ihom.ev C2SPsh.freeOrbit).app Y).app V).app n p) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (((ihom.ev C2SPsh.freeOrbit).app Y).naturality f) n) p

/-- The evaluation `(r, φ) ↦ φ(r)` on simplices. -/
def freeEvalApp (Z : C2Space) (V : C2Orbitᵒᵖ) :
    (freeOrbitPlus.obj V).right ⊗ ((freeShift Z).obj V).right ⟶ (Z.obj V).right where
  app n := TypeCat.ofHom fun p ↦ Option.elim p.1 ((Z.obj V).point n) (fun r ↦
    (((ihom.ev C2SPsh.freeOrbit).app (forget.obj Z)).app V).app n (r, p.2))
  naturality n m g := by
    ext ⟨x, φ⟩
    cases x with
    | none => exact ((Z.obj V).map_point g).symm
    | some r =>
      exact ev_map_simplex (forget.obj Z) V g (r, φ)

/-- The evaluation after the restriction `Z ⟶ Z^{y(C₂/e)}` is the identity, on simplices. -/
lemma ev_toFreeShift (Z : C2Space) (V : C2Orbitᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (r : (C2SPsh.freeOrbit.obj V).obj n) (z : (Z.obj V).right.obj n) :
    (((ihom.ev C2SPsh.freeOrbit).app (forget.obj Z)).app V).app n
      (r, ((C2SPsh.toFreeShift.app (forget.obj Z)).app V).app n z) = z := by
  have h := MonoidalClosed.uncurry_curry (CartesianMonoidalCategory.snd C2SPsh.freeOrbit
    (forget.obj Z))
  exact congrFun (congrArg (fun t ↦ ((t.app V).app n : _ → _)) h) (r, z)

/-- **The counit** `(C₂/e)₊ ∧ Z^{y(C₂/e)} ⟶ Z`: `(r₊, φ) ↦ φ(r)`. -/
def freeShiftCounit (Z : C2Space) : freeOrbitPlus ⊗ freeShift Z ⟶ Z where
  app V := PointedSSet.smashLift (freeEvalApp Z V) (fun _ _ ↦ rfl) (fun n x ↦ by
    cases x with
    | none => rfl
    | some r =>
      change (((ihom.ev C2SPsh.freeOrbit).app (forget.obj Z)).app V).app n
        (r, ((freeShift Z).obj V).point n) = _
      rw [← PointedSSet.app_point ((toFreeShift Z).app V) n]
      exact ev_toFreeShift Z V n r _)
  naturality V W f := by
    refine PointedSSet.tensor_ext fun n x φ ↦ ?_
    cases x with
    | none => exact (PointedSSet.app_point (Z.map f) n).symm
    | some r => exact ev_map_orbit (forget.obj Z) f n (r, φ)


/-- The collapse `(C₂/e)₊ ⟶ S⁰` takes every point of the orbit to the non-base point. -/
lemma collapse_app_some (V : C2Orbitᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (r : (C2SPsh.freeOrbit.obj V).obj n) :
    (collapse.app V).right.app n (some r) = PointedSSet.tensorUnitSimplex n := by
  have hc : (PointedSSet.addBasepointForgetAdjunction.unit.app _ ≫
      (collapse.app V).right) = SSet.const (PointedSSet.tensorUnitSimplex _) :=
    (PointedSSet.addBasepointForgetAdjunction.homEquiv _ _).apply_symm_apply _
  exact (congrFun (congrArg (fun g ↦ (g.app n : _ → _)) hc) r).trans
    (PointedSSet.map_tensorUnitSimplex (SimplexCategory.const (unop n) ⦋0⦌ 0).op)

/-- The counit after the restriction `Z ⟶ Z^{y(C₂/e)}` is the collapse. -/
lemma whiskerLeft_toFreeShift_counit (Z : C2Space) :
    freeOrbitPlus ◁ toFreeShift Z ≫ freeShiftCounit Z = collapse ▷ Z ≫ (λ_ Z).hom := by
  refine NatTrans.ext (funext fun V ↦ PointedSSet.tensor_ext fun n x z ↦ ?_)
  cases x with
  | none =>
    have h : PointedSSet.smashMk ((freeOrbitPlus.obj V).point n) z =
        (freeOrbitPlus.obj V ⊗ Z.obj V).point n := PointedSSet.smashMk_point_left z
    exact (congrArg _ h).trans ((PointedSSet.app_point _ n).trans
      ((PointedSSet.app_point _ n).symm.trans (congrArg _ h.symm)))
  | some r =>
    refine (ev_toFreeShift Z V n r z).trans ?_
    change z = (λ_ (Z.obj V)).hom.right.app n
      (PointedSSet.smashMk ((collapse.app V).right.app n (some r)) z)
    rw [collapse_app_some]
    rfl

/-- The adjoint of the counit is the identity. -/
lemma freeShiftAdj_counit (Z : C2Space) : freeShiftAdj (freeShiftCounit Z) = 𝟙 (freeShift Z) := by
  have h : C2SPsh.freePair (freeShift Z) ≫ forget.map (freeShiftCounit Z) =
      (ihom.ev C2SPsh.freeOrbit).app (forget.obj Z) := by
    ext V n ⟨r, φ⟩
    rfl
  exact SPshFrame.hom_ext_forget ((MonoidalClosed.curry_eq_iff _ _).2
    (h.trans (MonoidalClosed.uncurry_id_eq_ev _ _).symm))

/-- The adjoint is natural in the target. -/
lemma freeShiftAdj_comp {B Z Z' : C2Space} (τ : freeOrbitPlus ⊗ B ⟶ Z) (g : Z ⟶ Z') :
    freeShiftAdj τ ≫ freeShiftMap g = freeShiftAdj (τ ≫ g) := by
  exact SPshFrame.hom_ext_forget ((Functor.map_comp _ _ _).trans
    ((MonoidalClosed.curry_natural_right (C2SPsh.freePair B ≫ forget.map τ)
      (forget.map g)).symm.trans
      (congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans
        (congrArg _ (forget.map_comp τ g).symm)))))

/-- The map of `(-)^{y(C₂/e)}` is the adjoint of the counit followed by the map. -/
lemma freeShiftMap_eq {Z Z' : C2Space} (g : Z ⟶ Z') :
    freeShiftMap g = freeShiftAdj (freeShiftCounit Z ≫ g) := by
  rw [← freeShiftAdj_comp, freeShiftAdj_counit, Category.id_comp]

/-- The map `E ∧ A^{y(C₂/e)} ⟶ B^{y(C₂/e)}` of a map `φ : E ∧ A ⟶ B`. -/
def freeShiftHom {E A B : C2Space} (φ : E ⊗ A ⟶ B) : E ⊗ freeShift A ⟶ freeShift B :=
  freeShiftAdj ((α_ _ _ _).inv ≫ (β_ freeOrbitPlus E).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    E ◁ freeShiftCounit A ≫ φ)

/-- It is natural in the smash factor `E`. -/
lemma whiskerRight_freeShiftHom {E E' A B : C2Space} (e : E' ⟶ E) (φ : E ⊗ A ⟶ B) :
    e ▷ freeShift A ≫ freeShiftHom φ = freeShiftHom (e ▷ A ≫ φ) := by
  rw [freeShiftHom, freeShiftHom, comp_freeShiftAdj]
  congr 1
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- For `E = S⁰` it is the map of `g`. -/
lemma freeShiftHom_leftUnitor {A B : C2Space} (g : A ⟶ B) :
    freeShiftHom ((λ_ A).hom ≫ g) = (λ_ _).hom ≫ freeShiftMap g := by
  rw [freeShiftHom, freeShiftMap_eq, comp_freeShiftAdj]
  congr 1
  rw [braiding_tensorUnit_right]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- It commutes with the restrictions `A ⟶ A^{y(C₂/e)}` and `B ⟶ B^{y(C₂/e)}`. -/
lemma whiskerLeft_toFreeShift_freeShiftHom {E A B : C2Space} (φ : E ⊗ A ⟶ B) :
    E ◁ toFreeShift A ≫ freeShiftHom φ = φ ≫ toFreeShift B := by
  rw [freeShiftHom, comp_freeShiftAdj, comp_toFreeShift]
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_toFreeShift_counit]
  exact SPshFrame.braiding_whiskerRight_toUnit_assoc collapse φ

/-- A pointed homotopy induces one of the maps of `(-)^{y(C₂/e)}`. -/
def PtHomotopy.freeShift {A W : C2Space} {h h' : A ⟶ W}
    (P : SPshFrame.PtHomotopy C2Orbit h h') :
    SPshFrame.PtHomotopy C2Orbit (freeShiftMap h) (freeShiftMap h') where
  H := freeShiftHom P.H
  ι₀ := by rw [whiskerRight_freeShiftHom, P.ι₀, freeShiftHom_leftUnitor]
  ι₁ := by rw [whiskerRight_freeShiftHom, P.ι₁, freeShiftHom_leftUnitor]

/-- **A pointed homotopy induces one of the maps of `Ω^σ`.** -/
def PtHomotopy.sigmaLoops {A W : C2Space} {h h' : A ⟶ W}
    (P : SPshFrame.PtHomotopy C2Orbit h h') :
    SPshFrame.PtHomotopy C2Orbit (sigmaLoopsMap h) (sigmaLoopsMap h') :=
  SPshFrame.PtHomotopy.homotopyFiberMap _ _ P (PtHomotopy.freeShift P)
    (whiskerLeft_toFreeShift_freeShiftHom P.H)

end C2Space

end AtlasOfSpheres
