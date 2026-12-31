/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumFrame
public import AtlasOfSpheres.ForMathlib.CategoryTheory.Localization.Reflection
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Completion at an integer in the stable homotopy category of homotopy data

For homotopy data `D` of sequential spectra whose stable homotopy objects lie in a preadditive
category (`ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`), an object `Z` of the stable
homotopy category is _local away from `ℓ`_ if multiplication by `ℓ` is invertible on all its
homotopy objects `π_{s,w}(Z)`. The `ℓ`-complete objects are then the right orthogonal of this
property (`ForMathlib/CategoryTheory/Localization/Reflection.lean`): an `ℓ`-complete object receives
at most one map from every object local away from `ℓ`, and an `ℓ`-completion is a reflection to the
`ℓ`-complete objects.

For a stable frame, a completion of the sphere at a property `P` is a reflection of the sphere to
the right orthogonal of `P`, and its homotopy objects do not depend on the choice.

## Main definitions

* `HomotopyData.IsLocalAway D ℓ`: the objects on whose homotopy objects `ℓ` acts invertibly.
* `HomotopyData.IsComplete D ℓ E`, `HomotopyData.IsCompletion D ℓ c`: the `ℓ`-complete objects and
  the `ℓ`-completions.
* `StableFrame.SphereCompletionAt F P`: a completion of the sphere at a property `P` of objects.
* `StableFrame.completedStablePi C s w`: the homotopy object `π_{s,w}` of a completed sphere.

## Main results

* `HomotopyData.IsLocalAway` is closed under isomorphisms.
* `HomotopyData.isIso_of_isComplete`: an `ℓ`-completion of an `ℓ`-complete object is an
  isomorphism.
* `StableFrame.completedStablePiIso`: *the homotopy objects of a completed sphere do not depend on
  the completion*, since two completions are isomorphic under the sphere.

## Generality

Any homotopy data whose colimits are taken in a preadditive category with colimits of sequences;
any natural number `ℓ`, any property `P`. That a completion exists is not proved: the type
`SphereCompletionAt F P` may be empty, and a statement about every completion is a statement only
as far as one exists.

## References

* A. K. Bousfield, _The localization of spectra with respect to homology_, Topology 18 (1979):
  local objects and the localization at a Moore spectrum. Not read for this file, so without a
  locator; the definitions here are by the universal property only.

## Tags

spectrum, stable homotopy category, completion, localization
-/

@[expose] public noncomputable section

universe v u u₁ v₁ u₂ v₂

namespace CategoryTheory

namespace SequentialSpectrum

variable {M : Type u} [Category.{v} M] {T : M ⥤ M} {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Limits.HasColimitsOfShape ℕ B]

namespace HomotopyData

variable (D : HomotopyData T A B)

/-- *`ℓ` acts invertibly on all homotopy objects of `Z`*, a property of the objects of the
stable homotopy category. It is meant to say `Z/ℓ = 0`, that `Z` is acyclic for the Moore spectrum
`𝟙/ℓ`; that needs cofibres, which are not assumed here. -/
def IsLocalAway (ℓ : ℕ) : ObjectProperty D.StableCategory :=
  fun Z ↦ ∀ s w : ℤ, IsIso (ℓ • 𝟙 ((D.stablePiLocalized s w).obj Z))

/-- Being local away from `ℓ` is invariant under isomorphism: `ℓ • 𝟙` on the homotopy objects of
an isomorphic object is a conjugate of `ℓ • 𝟙`. -/
instance (ℓ : ℕ) : (D.IsLocalAway ℓ).IsClosedUnderIsomorphisms where
  of_iso {Z Z'} e h s w := by
    have := h s w
    let e' := (D.stablePiLocalized s w).mapIso e
    have h' : ℓ • 𝟙 ((D.stablePiLocalized s w).obj Z') =
        e'.inv ≫ (ℓ • 𝟙 ((D.stablePiLocalized s w).obj Z)) ≫ e'.hom := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Iso.inv_hom_id]
    rw [h']
    infer_instance

/-- *`E` is `ℓ`-complete*: an object that receives at most one map from every object on whose
homotopy objects `ℓ` acts invertibly (`ObjectProperty.rightOrthogonal'`). -/
abbrev IsComplete (ℓ : ℕ) (E : D.StableCategory) : Prop := (D.IsLocalAway ℓ).rightOrthogonal' E

/-- *`c : X ⟶ E` is an `ℓ`-completion of `X`*: `E` is `ℓ`-complete, and every map from `X` to an
`ℓ`-complete object factors through `c` in exactly one way (`ObjectProperty.IsReflection`). -/
abbrev IsCompletion (ℓ : ℕ) {X E : D.StableCategory} (c : X ⟶ E) : Prop :=
  (D.IsLocalAway ℓ).rightOrthogonal'.IsReflection c

/-- An `ℓ`-completion of an object that is itself `ℓ`-complete is an isomorphism. -/
theorem isIso_of_isComplete (ℓ : ℕ) {X E : D.StableCategory} {c : X ⟶ E}
    (h : D.IsCompletion ℓ c) (hX : D.IsComplete ℓ X) : IsIso c :=
  h.isIso hX

end HomotopyData

namespace StableFrame

variable [MonoidalCategory M] (F : StableFrame T A B)

/-- *A completion of the sphere at a property `P` of objects*: an object of the stable homotopy
category with a map from the sphere that is a reflection to the right orthogonal of `P`
(`ObjectProperty.Reflection`); the completion at `ℓ` for `P` the objects local away from `ℓ`. The
type may be empty. -/
abbrev SphereCompletionAt (P : ObjectProperty F.StableCategory) :=
  P.rightOrthogonal'.Reflection F.stableSphere

variable {F}

/-- *The homotopy object `π_{s,w}` of a completion of the sphere.* -/
def completedStablePi {P : ObjectProperty F.StableCategory} (C : F.SphereCompletionAt P)
    (s w : ℤ) : B :=
  (F.stablePiLocalized s w).obj C.obj

/-- *The homotopy objects of a completed sphere do not depend on the completion*: two
completions are isomorphic under the sphere (`ObjectProperty.Reflection.iso`), and `π_{s,w}` is a
functor on the stable homotopy category. -/
def completedStablePiIso {P : ObjectProperty F.StableCategory} (C C' : F.SphereCompletionAt P)
    (s w : ℤ) : completedStablePi C s w ≅ completedStablePi C' s w :=
  (F.stablePiLocalized s w).mapIso (C.iso C')

end StableFrame

end SequentialSpectrum

end CategoryTheory
