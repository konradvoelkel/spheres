/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Reflections, and completion as a localization

Let `Q` be a property of the objects of a category `C`, thought of as the local objects. A
*`Q`-reflection* of an object `X` is a morphism `c : X ⟶ E` to an object satisfying `Q` that is
initial among the morphisms from `X` to objects satisfying `Q`. It is unique up to a unique
isomorphism under `X`.

A *completion* is the special case in which the local objects are given by a property `P` of
objects, thought of as the acyclic ones (for a natural number `ℓ`: the objects on which `ℓ` acts
invertibly). The `P`-complete objects are those that receive at most one morphism from every object
satisfying `P`, and a `P`-completion of `X` is a reflection of `X` to the `P`-complete objects.

## Main definitions

* `ObjectProperty.IsReflection Q c`: the morphism `c : X ⟶ E` is a `Q`-reflection of `X`.
* `ObjectProperty.complete P`: the `P`-complete objects.
* `ObjectProperty.IsCompletion P c`: the morphism `c : X ⟶ E` is a `P`-completion of `X`.

## Main results

* `ObjectProperty.IsReflection.iso`, `ObjectProperty.IsReflection.comp_iso_hom`,
  `ObjectProperty.IsReflection.iso_hom_unique`: **two reflections of an object are isomorphic by
  exactly one isomorphism under it.**
* `ObjectProperty.IsReflection.isIso`: the reflection of an object that satisfies `Q` is an
  isomorphism.
* `ObjectProperty.isReflection_unit_app`: if the inclusion of the objects satisfying `Q` has a left
  adjoint, the unit of the adjunction is a reflection of every object.
* `ObjectProperty.complete_sup`: **an object is complete for `P ⊔ P'` if and only if it is complete
  for `P` and for `P'`.** So the completion at "`ℓ` or `η` acts invertibly" is the reflection to the
  objects that are `ℓ`-complete and `η`-complete.
* `ObjectProperty.complete_eq_rightOrthogonal`: in a category with zero morphisms the `P`-complete
  objects are the right orthogonal of `P`.

## What is used from Mathlib, and what does not fit

A reflection is stated with Mathlib's `ObjectProperty.isLocal`: `c` is a `Q`-reflection if its
target satisfies `Q` and `Q.isLocal c` holds, that is, composition with `c` is a bijection on the
morphisms to every object satisfying `Q`. Mathlib proves this pair of statements for the unit of a
reflective subcategory (`ObjectProperty.isLocal_adj_unit_app`, used in `isReflection_unit_app`) and
for its small object argument (`OrthogonalReflection.isLocal_isLocal_reflection`,
`isLocal_reflectionObj`), without a name for the pair. In a category with zero morphisms the
complete objects are Mathlib's `ObjectProperty.rightOrthogonal`.

Two notions of Mathlib do not fit the complete objects in general. `rightOrthogonal` needs zero
morphisms, which the categories this file is written for do not have in Lean (a localization of a
category of spectra, with no additive structure formalized). `MorphismProperty.isLocal`, the local
objects of a class of morphisms, expresses "exactly one morphism from `Z`" (as locality for a map
from an initial object to `Z`), not "at most one"; the two agree when there are zero morphisms.

## Generality

Any category; no limits, no additive or triangulated structure, no smallness. Existence of
reflections is not addressed: it needs hypotheses (a left adjoint of the inclusion, or Mathlib's
small object argument in a locally presentable category).

## References

* A. K. Bousfield, *The localization of spectra with respect to homology*, Topology 18 (1979):
  the acyclic and the local objects of a homology theory and the localization as the initial map
  to a local object. Not read for this file, so without a locator; the statements here are
  elementary and their proofs are ours.
-/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

namespace ObjectProperty

/-! ### Reflections -/

/-- **A `Q`-reflection of `X`**: a morphism `c : X ⟶ E` whose target satisfies `Q` and through
which every morphism from `X` to an object satisfying `Q` factors in exactly one way
(`Q.isLocal c`). -/
structure IsReflection (Q : ObjectProperty C) {X E : C} (c : X ⟶ E) : Prop where
  /-- The target satisfies `Q`. -/
  prop : Q E
  /-- Composition with `c` is a bijection on the morphisms to every object satisfying `Q`. -/
  isLocal : Q.isLocal c

namespace IsReflection

variable {Q : ObjectProperty C} {X E E' : C} {c : X ⟶ E} {c' : X ⟶ E'}

/-- The morphism from a reflection of `X` that extends a morphism from `X` to an object satisfying
`Q`. -/
noncomputable def desc (h : Q.IsReflection c) {W : C} (hW : Q W) (f : X ⟶ W) : E ⟶ W :=
  (h.isLocal.homEquiv W hW).symm f

/-- The extension of `f` along a reflection restricts to `f`. -/
@[reassoc (attr := simp)]
lemma fac (h : Q.IsReflection c) {W : C} (hW : Q W) (f : X ⟶ W) : c ≫ h.desc hW f = f :=
  (h.isLocal.homEquiv W hW).apply_symm_apply f

/-- Two morphisms from a reflection of `X` to an object satisfying `Q` are equal if they agree on
`X`. -/
lemma hom_ext (h : Q.IsReflection c) {W : C} (hW : Q W) {f g : E ⟶ W} (hfg : c ≫ f = c ≫ g) :
    f = g :=
  (h.isLocal W hW).1 hfg

/-- **Two reflections of the same object are isomorphic.** -/
@[simps]
noncomputable def iso (h : Q.IsReflection c) (h' : Q.IsReflection c') : E ≅ E' where
  hom := h.desc h'.prop c'
  inv := h'.desc h.prop c
  hom_inv_id := h.hom_ext h.prop (by simp)
  inv_hom_id := h'.hom_ext h'.prop (by simp)

/-- The isomorphism between two reflections is an isomorphism under the object. -/
@[reassoc (attr := simp)]
lemma comp_iso_hom (h : Q.IsReflection c) (h' : Q.IsReflection c') : c ≫ (h.iso h').hom = c' :=
  h.fac h'.prop c'

/-- **The isomorphism between two reflections is the only morphism under the object.** -/
theorem iso_hom_unique (h : Q.IsReflection c) (h' : Q.IsReflection c') {e : E ⟶ E'}
    (he : c ≫ e = c') : e = (h.iso h').hom :=
  h.hom_ext h'.prop (he.trans (h.comp_iso_hom h').symm)

/-- An isomorphism to an object satisfying `Q` is a reflection. -/
lemma of_isIso (c : X ⟶ E) [IsIso c] (hE : Q E) : Q.IsReflection c :=
  ⟨hE, Q.isLocal_of_isIso c⟩

/-- **The reflection of an object that satisfies `Q` is an isomorphism.** -/
lemma isIso (h : Q.IsReflection c) (hX : Q X) : IsIso c :=
  (Q.isLocal_iff_isIso c hX h.prop).1 h.isLocal

/-- A reflection followed by an isomorphism is a reflection, if `Q` is closed under
isomorphisms. -/
lemma comp_iso [Q.IsClosedUnderIsomorphisms] (h : Q.IsReflection c) (e : E ≅ E') :
    Q.IsReflection (c ≫ e.hom) :=
  ⟨Q.prop_of_iso e h.prop, (Q.isLocal.postcomp_iff c e.hom (Q.isLocal_of_isIso e.hom)).2 h.isLocal⟩

end IsReflection

/-- **The unit of a reflective subcategory is a reflection**: if the inclusion of the objects
satisfying `Q` has a left adjoint `L`, the unit `X ⟶ L X` is a `Q`-reflection of `X`. -/
lemma isReflection_unit_app (Q : ObjectProperty C) {L : C ⥤ Q.FullSubcategory} (adj : L ⊣ Q.ι)
    (X : C) : Q.IsReflection (adj.unit.app X) :=
  ⟨(L.obj X).property, fun Z hZ ↦ isLocal_adj_unit_app adj X Z ⟨⟨Z, hZ⟩, rfl⟩⟩

/-! ### Complete objects and completions -/

variable (P P' : ObjectProperty C)

/-- **The `P`-complete objects**: those that receive at most one morphism from every object
satisfying `P`. For `P` the objects on which a number `ℓ` acts invertibly, these are the
`ℓ`-complete objects. -/
def complete : ObjectProperty C := fun E ↦ ∀ ⦃Z : C⦄, P Z → Subsingleton (Z ⟶ E)

/-- An object is `P`-complete if it receives at most one morphism from every object satisfying
`P`. -/
lemma complete_iff (E : C) : P.complete E ↔ ∀ ⦃Z : C⦄, P Z → Subsingleton (Z ⟶ E) := Iff.rfl

/-- A larger property has fewer complete objects. -/
lemma antitone_complete : Antitone (complete (C := C)) :=
  fun _ _ h _ hE _ hZ ↦ hE (h _ hZ)

/-- **An object is complete for `P ⊔ P'` if and only if it is complete for `P` and for `P'`.** -/
theorem complete_sup : (P ⊔ P').complete = P.complete ⊓ P'.complete := by
  ext E
  exact ⟨fun h ↦ ⟨fun _ hZ ↦ h (Or.inl hZ), fun _ hZ ↦ h (Or.inr hZ)⟩,
    fun h _ hZ ↦ hZ.elim (fun hZ ↦ h.1 hZ) fun hZ ↦ h.2 hZ⟩

instance : P.complete.IsClosedUnderIsomorphisms where
  of_iso e h _ hZ :=
    have := h hZ
    ⟨fun f g ↦ (cancel_mono e.inv).1 (Subsingleton.elim (f ≫ e.inv) (g ≫ e.inv))⟩

/-- In a category with zero morphisms the `P`-complete objects are the right orthogonal of `P`:
the objects to which every morphism from an object satisfying `P` is zero. -/
lemma complete_eq_rightOrthogonal [HasZeroMorphisms C] : P.complete = P.rightOrthogonal := by
  ext E
  exact ⟨fun h _ f hZ ↦ (h hZ).elim f 0,
    fun h _ hZ ↦ ⟨fun f g ↦ (h f hZ).trans (h g hZ).symm⟩⟩

/-- **A `P`-completion of `X`**: a morphism `c : X ⟶ E` to a `P`-complete object through which
every morphism from `X` to a `P`-complete object factors in exactly one way; a reflection of `X` to
the `P`-complete objects. -/
abbrev IsCompletion {X E : C} (c : X ⟶ E) : Prop := P.complete.IsReflection c

end ObjectProperty

end CategoryTheory
