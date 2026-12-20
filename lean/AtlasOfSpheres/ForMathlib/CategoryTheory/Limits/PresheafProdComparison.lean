/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Colimit-preserving functors out of presheaves, tested on representables

A natural transformation between two functors out of a category of presheaves that preserve
colimits is an isomorphism as soon as it is one at the representable presheaves, since every
presheaf is the colimit of the representables over it (`Presheaf.isIso_of_isIso_app_uliftYoneda`).
As a consequence, a colimit-preserving functor `L` to a cartesian monoidal category in which the
products with a fixed object preserve colimits preserves binary products as soon as its product
comparison `L (X ⊗ Y) ⟶ L X ⊗ L Y` is an isomorphism for representable `X` and `Y`
(`Presheaf.isIso_prodComparison_of_uliftYoneda`).

## Main results

* `Presheaf.isIso_of_isIso_app_uliftYoneda`
* `Presheaf.prodComparisonNatTransRight`: the product comparison with a fixed right factor,
  natural in the left one (mathlib's `prodComparisonNatTrans` fixes the left factor).
* `Presheaf.isIso_prodComparison_of_uliftYoneda`

## Generality

Presheaves of sets of universe `u` on a small category of universe `u`; any target category for
the first statement, a cartesian monoidal one for the second.

## References

* M. Kashiwara, P. Schapira, *Categories and Sheaves*, Springer, 2006, Proposition 2.6.3 (every
  presheaf is a colimit of representables, as in mathlib's `denseAtUliftYoneda`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [SmallCategory C] {E : Type*} [Category.{v} E]

/-- **A natural transformation between colimit-preserving functors out of presheaves is an
isomorphism if it is one at the representables.** -/
theorem isIso_of_isIso_app_uliftYoneda {F G : (Cᵒᵖ ⥤ Type u) ⥤ E}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G] (α : F ⟶ G)
    (h : ∀ c, IsIso (α.app (uliftYoneda.{u}.obj c))) : IsIso α := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have : ∀ j, IsIso (((CostructuredArrow.proj uliftYoneda.{u} X ⋙ uliftYoneda.{u}).whiskerLeft
    α).app j) := fun j ↦ h j.left
  have : IsIso ((CostructuredArrow.proj uliftYoneda.{u} X ⋙ uliftYoneda.{u}).whiskerLeft α) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit _ α _ (denseAtUliftYoneda X)

variable [CartesianMonoidalCategory E]

/-- The product comparison of `L` with a fixed right factor, natural in the left one. -/
@[simps]
def prodComparisonNatTransRight {D : Type*} [Category D] [CartesianMonoidalCategory D]
    (L : D ⥤ E) (Y : D) : tensorRight Y ⋙ L ⟶ L ⋙ tensorRight (L.obj Y) where
  app X := CartesianMonoidalCategory.prodComparison L X Y
  naturality X X' f := by
    simpa using CartesianMonoidalCategory.prodComparison_natural L f (𝟙 Y)

variable [∀ Y : E, PreservesColimitsOfSize.{u, u} (tensorLeft Y)]
  [∀ Y : E, PreservesColimitsOfSize.{u, u} (tensorRight Y)]

/-- **A colimit-preserving functor out of presheaves preserves binary products if it does so on
representables**, provided that the products with a fixed object preserve colimits in the
target. -/
theorem isIso_prodComparison_of_uliftYoneda (L : (Cᵒᵖ ⥤ Type u) ⥤ E)
    [PreservesColimitsOfSize.{u, u} L]
    (h : ∀ a b, IsIso (CartesianMonoidalCategory.prodComparison L (uliftYoneda.{u}.obj a)
      (uliftYoneda.{u}.obj b)))
    (X Y : Cᵒᵖ ⥤ Type u) : IsIso (CartesianMonoidalCategory.prodComparison L X Y) := by
  have h₁ (a : C) (Y : Cᵒᵖ ⥤ Type u) :
      IsIso (CartesianMonoidalCategory.prodComparison L (uliftYoneda.{u}.obj a) Y) := by
    have := isIso_of_isIso_app_uliftYoneda (F := tensorLeft (uliftYoneda.{u}.obj a) ⋙ L)
      (G := L ⋙ tensorLeft (L.obj (uliftYoneda.{u}.obj a)))
      (CartesianMonoidalCategory.prodComparisonNatTrans L _) (fun b ↦ h a b)
    simpa using NatIso.isIso_app_of_isIso
      (CartesianMonoidalCategory.prodComparisonNatTrans L (uliftYoneda.{u}.obj a)) Y
  have : PreservesColimitsOfSize.{u, u} (tensorRight Y) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)
  have := isIso_of_isIso_app_uliftYoneda (F := tensorRight Y ⋙ L)
    (G := L ⋙ tensorRight (L.obj Y)) (prodComparisonNatTransRight L Y) (fun a ↦ h₁ a Y)
  simpa using NatIso.isIso_app_of_isIso (prodComparisonNatTransRight L Y) X

end CategoryTheory.Presheaf
