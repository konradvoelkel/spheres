import AtlasOfSpheres.ForMathlib.CategoryTheory.Action.FixedPoints
import AtlasOfSpheres.Theory.Realization.PointsRealization
import AtlasOfSpheres.Theory.Stable.C2Spectrum
import Mathlib.AlgebraicTopology.SingularSet

/-!
# The Betti points of a real scheme as a `C₂`-space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first step of the Betti realization `SH(ℝ) ⥤ SH(C₂)` (decision 38 (a) of the plan of the Lean
track): the functor on the smooth real schemes of finite type from which the realization of
simplicial presheaves is the left Kan extension. A smooth `ℝ`-scheme `U` goes to the complex points
`U(ℂ)` with complex conjugation, a topological `C₂`-space (`bettiPoints`); its singular complex
is a simplicial `C₂`-set, and its system of fixed points (`fixedPointsSSet`,
`ForMathlib/CategoryTheory/Action/FixedPoints.lean`) is a presheaf of simplicial sets on the orbit
category of `C₂`, the form of `C₂`-spaces of `C2Spectrum.lean` (decision 34). This is
`bettiGen U`: its value at the free orbit `C₂/e` is `Sing U(ℂ)` (`bettiGenFree`), and its
`n`-simplices at the trivial orbit `C₂/C₂` are the singular simplices of `U(ℂ)` with values fixed
by conjugation (`bettiGenTrivEquiv`).

## Main definitions

* `C2Group.involution X c hc`: an object with an involution as an object with an action of `C₂`;
  `C2Group.involutionFunctor`: the same for a functor with an involutive natural endomorphism.
* `bettiPoints : SmFtSite (Spec ℝ) ⥤ Action TopCat C2Group`: `U ↦ U(ℂ)` with conjugation, the
  topological space and the involution of `c2Realization` (`PointsRealization.lean`).
* `bettiGen : SmFtSite (Spec ℝ) ⥤ C2Orbitᵒᵖ ⥤ SSet`: `U ↦ Fix(Sing U(ℂ))`.

## Not yet here

The left Kan extension to simplicial presheaves and its right adjoint are in
`BettiRealization.lean`; the rest of the route (products, `𝔾ₘ ↦ S^σ`, spectra, the descent to
`SH`) follows the design note of lane K.
That the points fixed by conjugation are the real points `U(ℝ)` is not stated.

## Generality

`C₂` and universe `0`, as in `C2Spectrum.lean`. `C2Group.involution` is for any category.

## References

* A. D. Elmendorf, *Systems of fixed point sets*, Trans. Amer. Math. Soc. 277 (1983) (not checked
  against a locator here, and not formalized).
-/

open CategoryTheory Opposite AlgebraicGeometry Convexity Action.OrbitCategory
open TauCeti.SchemePointTopology

noncomputable section

namespace AtlasOfSpheres

namespace C2Group

variable {V : Type*} [Category V]

/-- The action of `C₂` by an involution `c`: the generator acts by `c`. -/
def involutionHom (X : V) (c : X ⟶ X) (hc : c ≫ c = 𝟙 X) : C2Group →* End X where
  toFun g := if g = 1 then 1 else .of c
  map_one' := by simp
  map_mul' g h := by
    have key : ∀ x : C2Group, x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have h11 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;>
      simp only [one_mul, mul_one, hne, h11, ↓reduceIte]
    exact End.ext hc.symm

/-- The generator of `C₂` acts by the involution, the unit by the identity. -/
lemma involutionHom_asHom (X : V) (c : X ⟶ X) (hc : c ≫ c = 𝟙 X) (g : C2Group) :
    (involutionHom X c hc g).asHom = if g = 1 then 𝟙 X else c := by
  change (if g = 1 then (1 : End X) else End.of c).asHom = _
  split_ifs <;> rfl

/-- **An object with an involution is an object with an action of `C₂`.** -/
def involution (X : V) (c : X ⟶ X) (hc : c ≫ c = 𝟙 X) : Action V C2Group where
  V := X
  ρ := involutionHom X c hc

/-- The action of an element of `C₂` on an object with an involution. -/
lemma involution_ρ (X : V) (c : X ⟶ X) (hc : c ≫ c = 𝟙 X) (g : C2Group) :
    ((involution X c hc).ρ g).asHom = if g = 1 then 𝟙 X else c :=
  involutionHom_asHom X c hc g

/-- **A functor with an involutive natural endomorphism is a functor to objects with an action of
`C₂`.** -/
def involutionFunctor {C : Type*} [Category C] (F : C ⥤ V) (c : F ⟶ F) (hc : c ≫ c = 𝟙 F) :
    C ⥤ Action V C2Group where
  obj U := involution (F.obj U) (c.app U) (congrArg (fun φ ↦ φ.app U) hc)
  map f :=
    { hom := F.map f
      comm := fun g ↦ by
        rw [involution_ρ, involution_ρ]
        split_ifs
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · exact (c.naturality f).symm }

end C2Group

/-! ### The Betti points -/

/-- Complex conjugation on the complex points is an involution. -/
lemma c2Realization_act_comp_act :
    c2Realization.act () ≫ c2Realization.act () = 𝟙 c2Realization.T := by
  ext U x
  exact conjPt_conjPt Conj.complex x

/-- **The Betti points**: a smooth real scheme `U` goes to its complex points `U(ℂ)`, with complex
conjugation as the action of `C₂`. -/
def bettiPoints : SmFtSite (Spec (.of ℝ)) ⥤ Action TopCat.{0} C2Group :=
  C2Group.involutionFunctor c2Realization.T (c2Realization.act ()) c2Realization_act_comp_act

/-- **The generator of the Betti realization**: `U ↦ Fix(Sing U(ℂ))`, the system of fixed points of
the singular complex of the complex points with conjugation, a `C₂`-space in the form of
presheaves on the orbit category. -/
def bettiGen : SmFtSite (Spec (.of ℝ)) ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  bettiPoints ⋙ TopCat.toSSet.mapAction C2Group ⋙ fixedPointsSSet C2Group

/-- **At the free orbit, the generator is the singular complex of the complex points.** -/
def bettiGenFree (U : SmFtSite (Spec (.of ℝ))) :
    (bettiGen.obj U).obj (op (free C2Group)) ≅ TopCat.toSSet.obj (c2Realization.T.obj U) :=
  fixedPointsSSetFree _

/-- The action of `C₂` on the singular complex of the Betti points, on an `n`-simplex: the
generator composes it with conjugation. -/
lemma bettiSimplex_act (U : SmFtSite (Spec (.of ℝ))) (n : SimplexCategoryᵒᵖ)
    (y : (TopCat.toSSet.obj (c2Realization.T.obj U)).obj n) (g : C2Group) :
    TopCat.toSSetObjEquiv _ n
        (ConcreteCategory.hom (((levels C2Group).obj ((TopCat.toSSet.mapAction C2Group).obj
          (bettiPoints.obj U))).obj n |>.ρ g).asHom y) =
      (if g = 1 then ContinuousMap.id _ else (c2Realization.actOn U ())).comp
        (TopCat.toSSetObjEquiv _ n y) := by
  split_ifs with h
  · subst h
    rw [map_one]
    rfl
  · have hρ : ((bettiPoints.obj U).ρ g).asHom = (c2Realization.act ()).app U :=
      (C2Group.involution_ρ _ _ _ g).trans (ite_eq_right_of_eq_false _ _ (eq_false h))
    change TopCat.toSSetObjEquiv _ n
      ((TopCat.toSSet.map ((bettiPoints.obj U).ρ g).asHom).app n y) = _
    rw [hρ]
    rfl

/-- **At the trivial orbit, the `n`-simplices of the generator are the singular simplices of the
complex points that are fixed by conjugation.** -/
def bettiGenTrivEquiv (U : SmFtSite (Spec (.of ℝ))) (n : SimplexCategoryᵒᵖ) :
    ((bettiGen.obj U).obj (op (triv C2Group))).obj n ≃
      {σ : C(StdSimplex ℝ (Fin (n.unop.len + 1)), c2Realization.T.obj U) //
        ∀ t, c2Realization.actOn U () (σ t) = σ t} :=
  (topEquiv _).trans ((TopCat.toSSetObjEquiv _ n).subtypeEquiv fun y ↦ by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2) : C2Group) ≠ 1 := by decide
    constructor
    · intro hy t
      have h := (bettiSimplex_act U n y _).symm.trans
        (congrArg (TopCat.toSSetObjEquiv _ n) (hy (Multiplicative.ofAdd 1)))
      simp only [hne, ↓reduceIte] at h
      exact DFunLike.congr_fun h t
    · intro hσ g
      refine (TopCat.toSSetObjEquiv _ n).injective ((bettiSimplex_act U n y g).trans ?_)
      split_ifs
      · exact ContinuousMap.id_comp _
      · exact ContinuousMap.ext hσ)

end AtlasOfSpheres
