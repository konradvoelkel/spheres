/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumHomotopy
public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Quasicategory.NerveLocalization
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Additive

/-!
# The stable homotopy category as the homotopy category of a quasicategory

For homotopy data `D` on the sequential spectra of an endofunctor, `D.StableCategory` is the
localization of the category of spectra at the `π_{*,*}`-isomorphisms. Here it is compared with
TauCeti's quasicategories: a localization of the nerve of the category of spectra at the
`π_{*,*}`-isomorphisms, in the sense of quasicategories, has `D.StableCategory` as its homotopy
category. This holds for every instance of `HomotopyData`, so for classical, `C₂`-equivariant and
motivic spectra at once.

## Main definitions and results

* `HomotopyData.IsStableQuasicategoryModel D f`: the map `f` from the nerve of the category of
  spectra to a quasicategory is a localization at the `π_{*,*}`-isomorphisms.
* `HomotopyData.exists_isStableQuasicategoryModel`: such a quasicategory exists; it is unique up
  to categorical equivalence (`SSet.IsLocalization.isCategoricalEquivalence_of_isEquivalence`).
* `HomotopyData.stableCategoryEquivalence`: `D.StableCategory` is equivalent to its homotopy
  category, compatibly with the functors from spectra.
* `HomotopyData.preadditiveOfIsStable`: if the quasicategory is stable, then `D.StableCategory` is
  preadditive.

## What is not proved

That the quasicategory is stable, for any of the instances. The name says "model" of the stable
homotopy category, not that `SSet.IsStable` holds.
-/

@[expose] public section

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Limits Simplicial SSet

namespace CategoryTheory.SequentialSpectrum.HomotopyData

variable {C : Type u} [Category.{v} C] {T : C ⥤ C} {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B] [HasColimitsOfShape ℕ B] (D : HomotopyData T A B)

/-- A map from the nerve of the category of spectra to a simplicial set is a localization at the
`π_{*,*}`-isomorphisms, in the sense of quasicategories. -/
abbrev IsStableQuasicategoryModel {X : SSet.{max v u}}
    (f : nerve (AsSmall.{0} (SequentialSpectrum T)) ⟶ X) : Prop :=
  IsLocalization f (D.piIsomorphisms.inverseImage AsSmall.down).nerveEdges

/-- The localization of the category of spectra at the `π_{*,*}`-isomorphisms exists as a
quasicategory. -/
theorem exists_isStableQuasicategoryModel :
    ∃ (X : SSet.{max v u}) (f : nerve (AsSmall.{0} (SequentialSpectrum T)) ⟶ X),
      Quasicategory X ∧ D.IsStableQuasicategoryModel f :=
  exists_isLocalization _ _

variable {D} {X : SSet.{max v u}} {f : nerve (AsSmall.{0} (SequentialSpectrum T)) ⟶ X}

/-- The functor from spectra to the homotopy category of a quasicategory under their nerve. -/
abbrev toHomotopyCategory (f : nerve (AsSmall.{0} (SequentialSpectrum T)) ⟶ X) :
    SequentialSpectrum T ⥤ X.HomotopyCategory :=
  AsSmall.up ⋙ nerve.toHomotopyCategory _ ⋙ mapHomotopyCategory f

/-- *The stable homotopy category is the homotopy category of the quasicategorical localization of
the category of spectra.* -/
noncomputable def stableCategoryEquivalence (hf : D.IsStableQuasicategoryModel f) :
    D.StableCategory ≌ X.HomotopyCategory :=
  have := hf.isLocalization_asSmall
  Localization.uniq D.toStable (toHomotopyCategory f) D.piIsomorphisms

/-- The equivalence is compatible with the functors from the category of spectra. -/
noncomputable def toStableCompStableCategoryEquivalence (hf : D.IsStableQuasicategoryModel f) :
    D.toStable ⋙ (stableCategoryEquivalence hf).functor ≅ toHomotopyCategory f :=
  have := hf.isLocalization_asSmall
  Localization.compUniqFunctor D.toStable (toHomotopyCategory f) D.piIsomorphisms

/-- If the quasicategorical localization of the category of spectra is stable, then the stable
homotopy category is preadditive. -/
@[implicit_reducible]
noncomputable def preadditiveOfIsStable [Quasicategory X] [IsStable X]
    (hf : D.IsStableQuasicategoryModel f) : Preadditive D.StableCategory :=
  Preadditive.ofFullyFaithful (stableCategoryEquivalence hf).fullyFaithfulFunctor

end CategoryTheory.SequentialSpectrum.HomotopyData
