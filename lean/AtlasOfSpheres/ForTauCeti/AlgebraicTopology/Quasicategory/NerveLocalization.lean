/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Localization.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Existence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# The localization of a category and the localization of its nerve

Let `W` be a class of morphisms of a category `C`. The localization of the nerve of `C` at the edges
of `W`, in the sense of quasicategories (`SSet.IsLocalization`), is a quasicategory whose homotopy
category is the localization of `C` at `W` in the sense of categories.

## Main definitions and results

* `CategoryTheory.nerve.toHomotopyCategory C : C ⥤ (nerve C).HomotopyCategory`: the functor that
  sends a morphism to the class of its edge; it is an equivalence.
* `CategoryTheory.MorphismProperty.nerveEdges W`: the edges of the nerve given by the morphisms
  in `W`.
* `SSet.IsLocalization.isLocalization_toHomotopyCategory_comp`: for a localization
  `f : nerve C ⟶ D` at the edges of `W`, the functor `C ⥤ D.HomotopyCategory` is a localization
  of `C` at `W`.
* `SSet.IsLocalization.isLocalization_asSmall`: the same for a category in any universes, with the
  nerve of `AsSmall C`.

## References

* J. Lurie, *Higher Algebra*, Definition 1.3.4.1.
-/

@[expose] public section

universe w v u

open CategoryTheory Simplicial

namespace CategoryTheory

namespace nerve

open SSet

variable (C : Type u) [Category.{u} C]

/-- The functor from a category to the homotopy category of its nerve that sends a morphism to the
class of the corresponding edge. -/
def toHomotopyCategory : C ⥤ (nerve C).HomotopyCategory where
  obj x := HomotopyCategory.mk (nerveEquiv.symm x)
  map f := HomotopyCategory.homMk (edgeMk f)
  map_id x := (congrArg HomotopyCategory.homMk (edgeMk_id x)).trans (HomotopyCategory.homMk_id _)
  map_comp f g := by
    obtain ⟨h⟩ := (nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (HomotopyCategory.homMk_comp_homMk h).symm

@[simp]
lemma toHomotopyCategory_map {x y : C} (f : x ⟶ y) :
    (toHomotopyCategory C).map f = HomotopyCategory.homMk (edgeMk f) := rfl

/-- The class of the edge given by `f` is the image of `f`, as an arrow of the homotopy category. -/
lemma arrowMk_homMk_mk' {x y : C} (f : x ⟶ y) :
    Arrow.mk (HomotopyCategory.homMk (Edge.mk' (X := nerve C) (ComposableArrows.mk₁ f))) =
      Arrow.mk ((toHomotopyCategory C).map f) :=
  HomotopyCategory.arrowMk_homMk_eq_arrowMk_homMk_iff.2 rfl

instance : (toHomotopyCategory C).Faithful where
  map_injective {x y f g} h := by
    have h' : edgeMk f = edgeMk g := HomotopyCategory.homMk_injective h
    rw [← homEquiv_edgeMk f, ← homEquiv_edgeMk g, h']

instance : (toHomotopyCategory C).Full where
  map_surjective f := by
    obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective f
    obtain ⟨g, rfl⟩ := edgeMk_surjective e
    exact ⟨g, rfl⟩

instance : (toHomotopyCategory C).EssSurj where
  mem_essImage x := by
    induction x with | mk x => ?_
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact ⟨x, ⟨Iso.refl _⟩⟩

instance : (toHomotopyCategory C).IsEquivalence where

end nerve

/-- The edges of the nerve of `C` given by the morphisms in `W`. -/
def MorphismProperty.nerveEdges {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    Set ((nerve C) _⦋1⦌) :=
  {e | W e.hom}

end CategoryTheory

namespace SSet.IsLocalization

/-- *The homotopy category of the localization of a nerve.* If `f : nerve C ⟶ D` is a localization
at the edges given by the morphisms in `W`, then `C ⥤ D.HomotopyCategory` is a localization of the
category `C` at `W`. -/
theorem isLocalization_toHomotopyCategory_comp {C : Type u} [Category.{u} C]
    {W : MorphismProperty C} {D : SSet.{u}} {f : nerve C ⟶ D}
    (hf : IsLocalization f W.nerveEdges) :
    (nerve.toHomotopyCategory C ⋙ mapHomotopyCategory f).IsLocalization W := by
  have := hf.isLocalization_mapHomotopyCategory
  let F := nerve.toHomotopyCategory C
  refine Functor.IsLocalization.of_equivalence_source (mapHomotopyCategory f)
    (MorphismProperty.ofHoms fun w : W.nerveEdges ↦
      HomotopyCategory.homMk (Edge.mk' (w : (nerve C) _⦋1⦌))) _ W
    F.asEquivalence.symm ?_ ?_ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  · rintro _ _ _ ⟨w, hw⟩
    obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective w
    let i : Arrow.mk g ≅ Arrow.mk (F.asEquivalence.inverse.map (F.map g)) :=
      Arrow.isoMk (F.asEquivalence.unitIso.app x) (F.asEquivalence.unitIso.app y)
        (F.asEquivalence.unitIso.hom.naturality g).symm
    exact ⟨_, _, g, hw, ⟨i ≪≫
      eqToIso (congrArg F.asEquivalence.inverse.mapArrow.obj (nerve.arrowMk_homMk_mk' C g).symm)⟩⟩
  · intro x y g hg
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso (congrArg
      (mapHomotopyCategory f).mapArrow.obj (nerve.arrowMk_homMk_mk' C g)))).1
      (hf.isIso_homotopyCategoryHomMk_map (ComposableArrows.mk₁ g) hg)

/-- *The homotopy category of the localization of a nerve*, for a category in any universes: the
nerve of the small category `AsSmall C` is localized at the edges given by `W`. -/
theorem isLocalization_asSmall {C : Type u} [Category.{v} C] {W : MorphismProperty C}
    {D : SSet.{max w v u}} {f : nerve (AsSmall.{w} C) ⟶ D}
    (hf : IsLocalization f (W.inverseImage AsSmall.down).nerveEdges) :
    (AsSmall.up ⋙ nerve.toHomotopyCategory (AsSmall.{w} C) ⋙
      mapHomotopyCategory f).IsLocalization W := by
  have := hf.isLocalization_toHomotopyCategory_comp
  refine Functor.IsLocalization.of_equivalence_source
    (nerve.toHomotopyCategory (AsSmall.{w} C) ⋙ mapHomotopyCategory f)
    (W.inverseImage AsSmall.down) _ W AsSmall.equiv.symm (fun _ _ g hg ↦ W.le_isoClosure _ hg)
    (fun x y g hg ↦ ?_) ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight AsSmall.equiv.counitIso _ ≪≫ Functor.leftUnitor _)
  exact Localization.inverts (nerve.toHomotopyCategory (AsSmall.{w} C) ⋙ mapHomotopyCategory f)
    (W.inverseImage AsSmall.down) (AsSmall.up.map g) hg

end SSet.IsLocalization
