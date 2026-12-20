import AtlasOfSpheres.Theory.Stable.BettiPoints
import AtlasOfSpheres.Theory.Motivic.MotivicFibrant
import AtlasOfSpheres.Theory.Presheaf.SPshCotensor
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda

/-!
# The Betti realization of simplicial presheaves on `Sm/ℝ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The second step (R2) of the Betti realization `SH(ℝ) ⥤ SH(C₂)` (decision 38 (a) of the plan of
the Lean track). A simplicial presheaf on the smooth real schemes of finite type is a presheaf of
sets on `Sm/ℝ × Δ`; its realization is the left Kan extension, along the Yoneda embedding, of
`(U, [n]) ↦ Δ[n] ⊗ A U`, where `A U = Fix(Sing U(ℂ))` is the generator of `BettiPoints.lean`. The
Kan extension is taken on the small model of the site (`SmFtSite.Sk`), so that the colimits are
small; the equivalence with presheaves on the site itself is `bettiPresheafEquiv`.

## Main definitions

* `SPshFrame.tensorWith X`: `K ↦ K ⊗ X` for a simplicial presheaf `X` on a small category; it
  preserves colimits, and its right adjoint is `SPshFrame.simplicialMaps X`, the simplicial set of
  maps `Map(X, Y)` with `n`-simplices `Δ[n] ⊗ X ⟶ Y` (`SPshFrame.simplicialMapsAdjunction`).
* `bettiRe : SPsh (Spec ℝ) ⥤ C2Orbitᵒᵖ ⥤ SSet`: the Betti realization of simplicial presheaves.
* `bettiSing`: its right adjoint, `Y ↦ (U ↦ Map(A U, Y))` up to the small model
  (`bettiSingEvalIso`); `bettiAdjunction : bettiRe ⊣ bettiSing`.
* `bettiReRepIso U : Re(F_U K) ≅ K ⊗ A U`, naturally in the simplicial set `K`, where
  `F_U K = K ⊗ y U` is mathlib's left adjoint of evaluation at `U`.

## Main statements

* `bettiRe` preserves colimits (a left adjoint).

## Not yet here

Pointed spaces and products (R3), `𝔾ₘ ↦ S^σ` (R4), spectra (R5), the descent to `SH` (R6, a
hard theorem: Jardine's local Whitehead theorem), in the order of the design note of lane K.

## Generality

`tensorWith` and `simplicialMaps` are for simplicial presheaves on any small category. The
realization is for `Spec ℝ` and the `C₂`-spaces of `C2Spectrum.lean` (universe `0`).

## References

* D. Dugger, *Universal homotopy theories*, Adv. Math. 164 (2001), §2 (realizations as left Kan
  extensions along the Yoneda embedding; not checked against a locator here).
* S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, I.5 (the Yoneda
  extension and its right adjoint, as in mathlib).
-/

universe v v' u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

noncomputable section

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type u} [Category.{u} C]

/-- The tensor with a fixed simplicial presheaf, as a functor of the simplicial set:
`K ↦ K ⊗ X`, objectwise `(K ⊗ X)(U) = K ⊗ X(U)`. -/
abbrev tensorWith (X : Cᵒᵖ ⥤ SSet.{u}) : SSet.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  (tensorBifunctor C).flip.obj X

/-- At an object `U`, the tensor with `X` is the tensor of simplicial sets with `X(U)`. -/
def tensorWithEvalIso (X : Cᵒᵖ ⥤ SSet.{u}) (U : Cᵒᵖ) :
    tensorWith X ⋙ (evaluation _ _).obj U ≅ tensorRight (X.obj U) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The tensor with a fixed simplicial presheaf preserves colimits (objectwise, the tensor of
simplicial sets has a right adjoint). -/
instance (X : Cᵒᵖ ⥤ SSet.{u}) : PreservesColimitsOfSize.{v, v'} (tensorWith X) := by
  refine preservesColimits_of_evaluation _ (fun U ↦ ?_)
  have : PreservesColimitsOfSize.{v, v'} (tensorRight (X.obj U)) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (X.obj U))
  exact preservesColimits_of_natIso (tensorWithEvalIso X U).symm

/-- The simplicial set of maps `Map(X, Y)`: its `n`-simplices are the maps `Δ[n] ⊗ X ⟶ Y`. -/
def simplicialMaps (X : Cᵒᵖ ⥤ SSet.{u}) : (Cᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{u} (SSet.stdSimplex ⋙ tensorWith X)

/-- **Maps `K ⊗ X ⟶ Y` are maps `K ⟶ Map(X, Y)`.** The tensor with `X` is the left Kan extension
of `[n] ↦ Δ[n] ⊗ X` along the Yoneda embedding, because it preserves colimits. -/
def simplicialMapsAdjunction (X : Cᵒᵖ ⥤ SSet.{u}) : tensorWith X ⊣ simplicialMaps X :=
  have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits
    (Iso.refl (uliftYoneda.{u} ⋙ tensorWith X))
  @Presheaf.restrictedULiftYonedaAdjunction _ _ _ _ (tensorWith X) _ _
    (Iso.refl (uliftYoneda.{u} ⋙ tensorWith X)).inv this

end SPshFrame

open SPshFrame

/-- The index category of the realization: the small model of `Sm/ℝ` times the simplex
category. -/
abbrev BettiIndex : Type := SmFtSite.Sk (Spec (.of ℝ)) × SimplexCategory

/-- The generator on the index category: `(U, [n]) ↦ Δ[n] ⊗ A U`. -/
def bettiGenSm : BettiIndex ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  (SmFtSite.sk _ ⋙ bettiGen).prod SSet.stdSimplex ⋙
    Functor.uncurry.obj (tensorBifunctor C2Orbit).flip

/-- Simplicial presheaves on `Sm/ℝ` are presheaves of sets on the index category. -/
def bettiPresheafEquiv : SPsh (Spec (.of ℝ)) ≌ BettiIndexᵒᵖ ⥤ Type :=
  (equivSmallModel.{0} (SmFtSite (Spec (.of ℝ)))).op.congrLeft.trans
    (Functor.currying.trans (prodOpEquiv _ _).symm.congrLeft)

/-- **The Betti realization of simplicial presheaves on `Sm/ℝ`**: the left Kan extension of the
generator along the Yoneda embedding of the index category. -/
def bettiRe : SPsh (Spec (.of ℝ)) ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  bettiPresheafEquiv.functor ⋙ uliftYoneda.{0}.leftKanExtension bettiGenSm

/-- The right adjoint of the Betti realization: `Y ↦ (U ↦ Map(A U, Y))`. -/
def bettiSing : (C2Orbitᵒᵖ ⥤ SSet.{0}) ⥤ SPsh (Spec (.of ℝ)) :=
  Presheaf.restrictedULiftYoneda.{0} bettiGenSm ⋙ bettiPresheafEquiv.inverse

/-- **The Betti realization is left adjoint to `bettiSing`.** -/
def bettiAdjunction : bettiRe ⊣ bettiSing :=
  bettiPresheafEquiv.toAdjunction.comp
    (Presheaf.restrictedULiftYonedaAdjunction.{0}
      (uliftYoneda.{0}.leftKanExtensionUnit bettiGenSm))

/-- The Betti realization preserves colimits. -/
instance : PreservesColimitsOfSize.{0, 0} bettiRe :=
  bettiAdjunction.leftAdjoint_preservesColimits

/-- The generator at a fixed scheme `U`, as a functor of `[n]`: `[n] ↦ Δ[n] ⊗ A U'`, where `U'` is
the representative of `U` in the small model. -/
def bettiGenAt (U : SmFtSite (Spec (.of ℝ))) : SimplexCategory ⥤ C2Orbitᵒᵖ ⥤ SSet.{0} :=
  Prod.sectR ((equivSmallModel.{0} _).functor.obj U) _ ⋙ bettiGenSm

/-- The generator at `U` is `[n] ↦ Δ[n] ⊗ A U`. -/
def bettiGenAtIso (U : SmFtSite (Spec (.of ℝ))) :
    bettiGenAt U ≅ SSet.stdSimplex ⋙ tensorWith (bettiGen.obj U) :=
  NatIso.ofComponents
    (fun n ↦ ((tensorBifunctor C2Orbit).obj (SSet.stdSimplex.obj n)).mapIso
      (bettiGen.mapIso ((equivSmallModel.{0} _).unitIso.app U).symm))
    (fun f ↦ by
      ext O : 2
      dsimp [bettiGenAt, bettiGenSm, tensorBifunctor]
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact (whisker_exchange _ _).symm)

/-- **The right adjoint of the realization at `U` is `Map(A U, -)`.** -/
def bettiSingEvalIso (U : SmFtSite (Spec (.of ℝ))) :
    bettiSing ⋙ (evaluation _ _).obj (op U) ≅ simplicialMaps (bettiGen.obj U) :=
  (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) :
      bettiSing ⋙ (evaluation _ _).obj (op U) ≅
        Presheaf.restrictedULiftYoneda.{0} (bettiGenAt U)) ≪≫
    Functor.isoWhiskerLeft uliftYoneda.{0}
      ((Functor.whiskeringLeft _ _ _).mapIso (NatIso.op (bettiGenAtIso U).symm))

/-- **The realization of a representable: `Re(F_U K) ≅ K ⊗ A U`**, naturally in the simplicial set
`K`, where `F_U K = K ⊗ y U` is the left adjoint of evaluation at `U`. Both sides are left adjoints,
of `Y ↦ (bettiSing Y)(U)` and of `Map(A U, -)`, which agree (`bettiSingEvalIso`). -/
def bettiReRepIso (U : SmFtSite (Spec (.of ℝ))) :
    evaluationLeftAdjoint SSet.{0} (op U) ⋙ bettiRe ≅ tensorWith (bettiGen.obj U) :=
  ((evaluationAdjunctionRight SSet.{0} (op U)).comp bettiAdjunction).leftAdjointUniq
    ((simplicialMapsAdjunction (bettiGen.obj U)).ofNatIsoRight (bettiSingEvalIso U).symm)

end AtlasOfSpheres
