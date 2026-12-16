/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# The small object argument for a small family of maps with presentable domains

## Main results

* `CategoryTheory.exists_isCardinalPresentable_forall`: the objects of a small family of presentable
  objects are `κ`-presentable for one regular cardinal `κ`.
* `CategoryTheory.MorphismProperty.hasSmallObjectArgument_ofHoms`: a small family of morphisms with
  presentable domains, in a locally small cocomplete category, permits the small object argument.

## Tags

small object argument, presentable object
-/

public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- The objects of a small family of presentable objects are `κ`-presentable for one regular
cardinal `κ`. -/
lemma exists_isCardinalPresentable_forall {ι : Type w} (X : ι → C)
    [∀ i, IsPresentable.{w} (X i)] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), ∀ i, IsCardinalPresentable (X i) κ := by
  choose κ' hκ' h using fun i ↦
    Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (Opposite.op (X i)))
  obtain ⟨κ, hκ, hlt⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} fun i ↦ (κ' i).out
  have : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ, inferInstance, fun i ↦ ?_⟩
  have := hκ' i
  have : IsCardinalPresentable (X i) (κ' i) := h i
  exact isCardinalPresentable_of_le _ (le_of_lt (by simpa [HasCardinalLT] using hlt i))

/-- A small family of morphisms with presentable domains permits the small object argument. -/
lemma MorphismProperty.hasSmallObjectArgument_ofHoms [LocallySmall.{w} C]
    [HasColimitsOfSize.{w, w} C] {ι : Type w} (f : ι → Arrow C)
    [∀ i, IsPresentable.{w} (f i).left] :
    (MorphismProperty.ofHoms fun i ↦ (f i).hom).HasSmallObjectArgument.{w} := by
  obtain ⟨κ, hκ, h⟩ := exists_isCardinalPresentable_forall fun i ↦ (f i).left
  have : Nonempty κ.ord.ToType := by simpa using hκ.out.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { isSmall := inferInstance
      locallySmall := inferInstance
      preservesColimit := fun {A B X Y} i hi g hg ↦ by
        obtain ⟨j⟩ := hi
        have := h j
        have := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall
          (f j).left κ κ.ord.ToType
        infer_instance }⟩

end CategoryTheory
