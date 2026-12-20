import AtlasOfSpheres.Theory.Realization.SingularPointed
import AtlasOfSpheres.Theory.Simplicial.PointedCircle

/-!
# Maps from smash products and from the circle to singular simplicial sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `PtSSet.singSmash`: a pairing `X × Y ⟶ Z` that is based in each variable gives
  `Sing X ∧ Sing Y ⟶ Sing Z`.
* `PtSSet.circleTop`: a loop in `X` gives a map `Δ[1]/∂Δ[1] ⟶ Sing X`.

## Main results

* `PtSSet.singSmash_apply`: the smash of two singular simplices is the pairing of their values.
* `PtSSet.circleQuotient_circleTop`: restricted along `Δ[1] ⟶ S¹`, `circleTop` is the path.

## Generality

Any pointed topological spaces and any pairing that is based in each variable.

## References

None read for this file: the constructions are direct, with TauCeti's smash product and circle.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti unitInterval Convexity

noncomputable section

namespace AtlasOfSpheres

namespace PtSSet

section Smash

variable {X Y Z : TopCat.{u}} {x₀ : X} {y₀ : Y} {z₀ : Z} (μ : C(X × Y, Z))
  (hl : ∀ y, μ (x₀, y) = z₀) (hr : ∀ x, μ (x, y₀) = z₀)

/-- The pairing of singular simplices. -/
def singPair : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj Z where
  app n := ↾fun p ↦ (Z.toSSetObjEquiv n).symm
    ⟨fun w ↦ μ (X.toSSetObjEquiv n p.1 w, Y.toSSetObjEquiv n p.2 w),
      μ.continuous.comp ((ContinuousMap.continuous _).prodMk (ContinuousMap.continuous _))⟩
  naturality _ _ _ := by ext; rfl

/-- **The smash product of singular simplicial sets** under a pairing of spaces that is based in
each variable. -/
def singSmash : sing X x₀ ⊗ sing Y y₀ ⟶ sing Z z₀ :=
  PointedSSet.smashLift (singPair μ)
    (fun n _ ↦ (Z.toSSetObjEquiv n).injective (ContinuousMap.ext fun _ ↦ hl _))
    (fun n _ ↦ (Z.toSSetObjEquiv n).injective (ContinuousMap.ext fun _ ↦ hr _))

/-- The smash of two singular simplices is the pairing of their values, pointwise. -/
lemma singSmash_apply (n : SimplexCategoryᵒᵖ) (x : (sing X x₀).right.obj n)
    (y : (sing Y y₀).right.obj n) (w) :
    Z.toSSetObjEquiv n ((singSmash μ hl hr).right.app n (PointedSSet.smashMk x y)) w =
      μ (X.toSSetObjEquiv n x w, Y.toSSetObjEquiv n y w) := rfl

end Smash

section Circle

variable {X : TopCat.{u}} {x₀ : X} (κ : C(I, X)) (h₀ : κ 0 = x₀) (h₁ : κ 1 = x₀)

/-- A path as a map from the interval. -/
def intervalTop : (Δ[1] : SSet.{u}) ⟶ TopCat.toSSet.obj X where
  app n := ↾fun b ↦ (X.toSSetObjEquiv n).symm
    ⟨fun w ↦ κ (StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv b))), by fun_prop⟩
  naturality n m f := by
    ext b
    apply (X.toSSetObjEquiv _).injective
    ext w
    refine congrArg (fun t ↦ κ (StdSimplex.homeomorphI t)) ?_
    exact (StdSimplex.map_map (R := ℝ) w f.unop (stdSimplex.objEquiv b)).symm

/-- The path `intervalTop κ` at a simplex of `Δ[1]` is `κ` at the corresponding point of the
interval. -/
lemma intervalTop_apply {n : SimplexCategoryᵒᵖ} (b : (Δ[1] : SSet.{u}).obj n) (w) :
    X.toSSetObjEquiv n ((intervalTop κ).app n b) w =
      κ (StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv b))) := rfl

include h₀ h₁ in
/-- The ends of the path of a loop are the base point. -/
lemma δ_intervalTop (i : Fin 2) :
    SSet.stdSimplex.δ i ≫ intervalTop κ = (sing X x₀).hom := by
  ext n c
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  apply (X.toSSetObjEquiv _).injective
  ext w
  fin_cases i
  · exact (congrArg κ (SSet.homeomorphI_map_δ_zero w c)).trans h₁
  · exact (congrArg κ (SSet.homeomorphI_map_δ_one w c)).trans h₀

include h₀ h₁ in
/-- The path of a loop sends the boundary `∂Δ[1]` to the base point. -/
lemma boundary_intervalTop : (SSet.boundary 1).ι ≫ intervalTop κ =
    SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} 1 : SSet.{u}) ≫ (sing X x₀).hom := by
  refine SSet.boundary.hom_ext fun i ↦ ?_
  rw [SSet.boundary.ι_ι_assoc]
  refine (δ_intervalTop κ h₀ h₁ i).trans ?_
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (sing X x₀).hom)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))).symm

/-- **A loop as a map from the simplicial circle.** -/
def circleTop : circle ⟶ sing X x₀ :=
  Under.homMk (pushout.desc (intervalTop κ) (sing X x₀).hom (boundary_intervalTop κ h₀ h₁))
    (pushout.inr_desc _ _ _)

/-- The loop as a map from the simplicial circle, restricted along `Δ[1] ⟶ S¹`, is the path. -/
lemma circleQuotient_circleTop :
    circleQuotient.right ≫ (circleTop κ h₀ h₁).right = intervalTop κ :=
  pushout.inl_desc _ _ _

end Circle

end PtSSet

end AtlasOfSpheres

end
