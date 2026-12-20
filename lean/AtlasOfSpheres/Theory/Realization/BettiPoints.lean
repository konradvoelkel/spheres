import AtlasOfSpheres.ForMathlib.CategoryTheory.Action.FixedPoints
import AtlasOfSpheres.Theory.Realization.PointsRealization
import AtlasOfSpheres.Theory.Stable.C2.C2Spectrum
import AtlasOfSpheres.Theory.Motivic.BaseSections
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
* `SmFtSite.prodObj U V`: the product in the site over an affine base, the fibre product
  `U ×_S V` (`SmFtSite.prodIsLimit`); `SmFtSite.isTerminalFtBase`: the base is terminal.

## Main statements

* `bettiPoints`, and with it `bettiGen`, preserves binary products and the terminal object: the
  complex points of `U ×_ℝ V` are `U(ℂ) × V(ℂ)` (TauCeti's `pointsProdHomeomorphOfIsPullback`), and
  `Spec ℝ` has one complex point.

## Not yet here

The left Kan extension to simplicial presheaves, its right adjoint and its compatibility with
products are in `BettiRealization.lean`; the rest of the route (`𝔾ₘ ↦ S^σ`, spectra, the descent
to `SH`) follows the design note of lane K.
That the points fixed by conjugation are the real points `U(ℝ)` is not stated.

## Generality

`C₂` and universe `0`, as in `C2Spectrum.lean`. `C2Group.involution` is for any category; the
products of the site for any affine base `Spec R`.

## References

* A. D. Elmendorf, *Systems of fixed point sets*, Trans. Amer. Math. Soc. 277 (1983) (not checked
  against a locator here, and not formalized).
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Convexity Action.OrbitCategory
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

/-! ### Products and the terminal object -/

namespace SmFtSite

variable {R : CommRingCat.{0}}

/-- The base `Spec R` is the terminal object of the site. -/
def isTerminalFtBase (R : CommRingCat.{0}) : IsTerminal (ftBase R) :=
  IsTerminal.isTerminalOfObj (SmFtSite.toSm _) _ (isTerminalSmBase _)

/-- **The product in the site**: the fibre product `U ×_S V` over the affine base `S = Spec R`,
smooth, quasi-compact and separated as a base change of `V ⟶ S`. -/
def prodObj (U V : SmFtSite (Spec R)) : SmFtSite (Spec R) :=
  haveI : CompactSpace ↑(pullback U.str V.str) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst U.str V.str)
  haveI : (pullback U.str V.str).IsSeparated := .of_hom (pullback.fst U.str V.str)
  SmFtSite.mk' (pullback.fst U.str V.str ≫ U.str)

/-- The first projection of the product. -/
def prodFst (U V : SmFtSite (Spec R)) : prodObj U V ⟶ U :=
  SmFtSite.homMk (pullback.fst _ _) rfl

/-- The second projection of the product. -/
def prodSnd (U V : SmFtSite (Spec R)) : prodObj U V ⟶ V :=
  SmFtSite.homMk (pullback.snd _ _) pullback.condition.symm

/-- The map into the product given by two maps. -/
def prodLift {W U V : SmFtSite (Spec R)} (f : W ⟶ U) (g : W ⟶ V) : W ⟶ prodObj U V :=
  SmFtSite.homMk (pullback.lift f.hom.left g.hom.left
    ((MorphismProperty.Over.w f.hom).trans (MorphismProperty.Over.w g.hom).symm))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst U.str V.str ≫ U.str = _
      rw [pullback.lift_fst_assoc]
      exact MorphismProperty.Over.w f.hom)

/-- The product cone. -/
abbrev prodFan (U V : SmFtSite (Spec R)) : BinaryFan U V :=
  BinaryFan.mk (prodFst U V) (prodSnd U V)

/-- **The fibre product over the base is the product in the site.** -/
def prodIsLimit (U V : SmFtSite (Spec R)) : IsLimit (prodFan U V) :=
  BinaryFan.isLimitMk (fun s ↦ prodLift s.fst s.snd)
    (fun _ ↦ SmFtSite.hom_ext (pullback.lift_fst _ _ _))
    (fun _ ↦ SmFtSite.hom_ext (pullback.lift_snd _ _ _))
    (fun _ _ h₁ h₂ ↦ SmFtSite.hom_ext (pullback.hom_ext
      ((congrArg (fun φ ↦ φ.hom.left) h₁).trans (pullback.lift_fst _ _ _).symm)
      ((congrArg (fun φ ↦ φ.hom.left) h₂).trans (pullback.lift_snd _ _ _).symm)))

end SmFtSite

/-- A binary fan of topological spaces is a product if its point is homeomorphic to the product
space through the two legs. -/
def TopCat.isLimitBinaryFanOfHomeomorph {X Y P : TopCat.{0}} (f : P ⟶ X) (g : P ⟶ Y)
    (h : P ≃ₜ X × Y) (hf : ∀ p, (h p).1 = f p) (hg : ∀ p, (h p).2 = g p) :
    IsLimit (BinaryFan.mk f g) :=
  BinaryFan.isLimitMk (fun s ↦ TopCat.ofHom ⟨fun x ↦ h.symm (s.fst x, s.snd x), by fun_prop⟩)
    (fun s ↦ TopCat.ext fun x ↦ by
      change f (h.symm _) = _
      rw [← hf, Homeomorph.apply_symm_apply])
    (fun s ↦ TopCat.ext fun x ↦ by
      change g (h.symm _) = _
      rw [← hg, Homeomorph.apply_symm_apply])
    (fun s m h₁ h₂ ↦ TopCat.ext fun x ↦ h.injective (by
      change h (m x) = h (h.symm _)
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext ((hf _).trans (ConcreteCategory.congr_hom h₁ x))
        ((hg _).trans (ConcreteCategory.congr_hom h₂ x))))

/-- **The complex points of a product are the product of the complex points.** -/
def pointsProdIsLimit (U V : SmFtSite (Spec (.of ℝ))) :
    IsLimit (BinaryFan.mk (c2Realization.T.map (SmFtSite.prodFst U V))
      (c2Realization.T.map (SmFtSite.prodSnd U V))) :=
  TopCat.isLimitBinaryFanOfHomeomorph _ _
    (pointsProdHomeomorphOfIsPullback (R := ℂ) (IsPullback.of_hasPullback U.str V.str) rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The Betti points preserve the product of two objects. -/
instance (U V : SmFtSite (Spec (.of ℝ))) : PreservesLimit (pair U V) bettiPoints :=
  preservesLimit_of_preserves_limit_cone (SmFtSite.prodIsLimit U V)
    ((isLimitMapConeBinaryFanEquiv bettiPoints _ _).symm
      (isLimitOfReflects (Action.forget _ _)
        ((isLimitMapConeBinaryFanEquiv (Action.forget _ _) _ _).symm (pointsProdIsLimit U V))))

/-- **The Betti points preserve binary products.** -/
instance : PreservesLimitsOfShape (Discrete WalkingPair) bettiPoints :=
  ⟨fun {K} ↦ preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩

/-- `Spec ℝ` has exactly one complex point over itself. -/
instance : Unique (Points (R := ℂ) (ftBase (.of ℝ)).obj.hom) where
  default := ⟨Spec.algebraMap ℝ ℂ, Category.comp_id _⟩
  uniq x := Subtype.ext ((Category.comp_id _).symm.trans x.property)

/-- The complex points of the base form a terminal space. -/
def isTerminalPointsBase : IsTerminal (c2Realization.T.obj (ftBase (.of ℝ))) :=
  IsTerminal.ofUniqueHom (fun _ ↦ TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩)
    (fun _ _ ↦ TopCat.ext fun _ ↦
      Subsingleton.elim (α := Points (R := ℂ) (ftBase (.of ℝ)).obj.hom) _ _)

/-- The Betti points preserve the terminal object. -/
instance : PreservesLimit (Functor.empty.{0} _) bettiPoints :=
  preservesLimit_of_preserves_limit_cone (SmFtSite.isTerminalFtBase (.of ℝ))
    ((isLimitMapConeEmptyConeEquiv bettiPoints _).symm
      (IsTerminal.isTerminalOfObj (Action.forget _ _) _ isTerminalPointsBase))

/-- The Betti points preserve the terminal object, as limits of the empty shape. -/
instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) bettiPoints :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

/-- **The generator preserves binary products**: `A(U × V) ≅ A U × A V`, since the singular
complex and the system of fixed points preserve limits. -/
instance : PreservesLimitsOfShape (Discrete WalkingPair) bettiGen :=
  inferInstanceAs (PreservesLimitsOfShape _
    (bettiPoints ⋙ TopCat.toSSet.mapAction C2Group ⋙ fixedPointsSSet C2Group))

/-- **The generator preserves the terminal object**: `A(Spec ℝ)` is a point. -/
instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) bettiGen :=
  inferInstanceAs (PreservesLimitsOfShape _
    (bettiPoints ⋙ TopCat.toSSet.mapAction C2Group ⋙ fixedPointsSSet C2Group))

end AtlasOfSpheres
