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
# Reflections to a class of objects, and the orthogonal of a class of objects

Let `Q` be a property of the objects of a category `C`, thought of as the local objects. A
*`Q`-reflection* of an object `X` is a morphism `c : X ⟶ E` to an object satisfying `Q` that is
initial among the morphisms from `X` to objects satisfying `Q`. It is unique up to a unique
isomorphism under `X`. Mathlib has this notion as a corepresentation of the functor
`W ↦ (X ⟶ W)` on the objects satisfying `Q`; `IsReflection` is the same statement about the one
morphism `c` (`isReflection_iff_exists_corepresentableBy`), which is the form in which a
localization or a completion of one object is given.

The second notion is the class of objects that receive at most one morphism from every object
satisfying a property `P` (`ObjectProperty.complete P`): the right orthogonal of `P`, stated
without zero morphisms. A reflection to it is called a `P`-completion.

**Where the word "complete" fits.** In a stable setting, with `P` the acyclic objects of a
homology theory (closed under all shifts), the orthogonal of `P` is the class of local objects,
and for the homology theory of a Moore spectrum `𝟙/ℓ` these are the `ℓ`-complete objects. That
is the use this file is written for. In other categories `complete P` is only the orthogonal and
a `P`-completion only the reflection to it: in abelian groups, for `P` the groups on which `ℓ` is
invertible, `ℤ` is in the orthogonal (it has no `ℓ`-divisible subgroup but `0`) and is not
`ℓ`-adically complete, and its `P`-completion is the identity, not `ℤ ⟶ ℤ_ℓ`. Unstably the same
happens (the circle and the `𝔽_p`-acyclic spaces): there a completion is a reflection to the local
objects of a class of maps, `IsReflection` for `Q := W.isLocal`.

## Main definitions

* `ObjectProperty.IsReflection Q c`: the morphism `c : X ⟶ E` is a `Q`-reflection of `X`.
* `ObjectProperty.Reflection Q X`: a `Q`-reflection of `X`, as data (the object and the map).
* `ObjectProperty.complete P`: the objects that receive at most one morphism from every object
  satisfying `P`.
* `ObjectProperty.IsCompletion P c`: the morphism `c : X ⟶ E` is a reflection of `X` to them.

## Main results

* `ObjectProperty.IsReflection.iso`, `ObjectProperty.IsReflection.comp_iso_hom`,
  `ObjectProperty.IsReflection.iso_hom_unique`: **two reflections of an object are isomorphic by
  exactly one isomorphism under it.**
* `ObjectProperty.IsReflection.isIso`: the reflection of an object that satisfies `Q` is an
  isomorphism.
* `ObjectProperty.IsReflection.corepresentableBy`,
  `ObjectProperty.IsReflection.of_corepresentableBy`,
  `ObjectProperty.isReflection_iff_exists_corepresentableBy`: **a reflection is a corepresentation
  of `W ↦ (X ⟶ W)` on the objects satisfying `Q`**, in Mathlib's sense.
* `ObjectProperty.isReflection_unit_app`: if the inclusion of the objects satisfying `Q` has a left
  adjoint, the unit of the adjunction is a reflection of every object.
* `ObjectProperty.complete_iSup`, `ObjectProperty.complete_sup`: **an object is in the orthogonal
  of a union of classes if and only if it is in the orthogonal of each.**
* `ObjectProperty.complete_eq_rightOrthogonal`: in a category with zero morphisms `complete P` is
  the right orthogonal of `P`.
* `ObjectProperty.complete_obj_of_adjunction`: **a right adjoint whose left adjoint maps `P` into
  `P'` maps the orthogonal of `P'` into the orthogonal of `P`.** With `IsReflection.desc` it gives
  the map from the completion of an object into the right adjoint of a complete object, as a
  realization of a completed sphere needs.

## What is used from Mathlib, and what does not fit

A reflection is stated with Mathlib's `ObjectProperty.isLocal`: `c` is a `Q`-reflection if its
target satisfies `Q` and `Q.isLocal c` holds, that is, composition with `c` is a bijection on the
morphisms to every object satisfying `Q`. Mathlib states this pair as a structure on the object,
`(Q.ι ⋙ coyoneda.obj (op X)).CorepresentableBy ⟨E, hE⟩`: it is what
`OrthogonalReflection.corepresentableBy` proves for the small object argument, what
`Functor.leftAdjointObjIsDefined` asks of one object, and (as an initial object of a comma
category) `StructuredArrow.IsUniversal`; its uniqueness is `CorepresentableBy.uniqueUpToIso`. The
bridge is `isReflection_iff_exists_corepresentableBy`, so that this file is a way to speak about
the morphism `c`, not a second notion. For the unit of a reflective subcategory Mathlib has
`ObjectProperty.isLocal_adj_unit_app`, used in `isReflection_unit_app`. In a category with zero
morphisms `complete P` is Mathlib's `ObjectProperty.rightOrthogonal`.

Two notions of Mathlib do not fit `complete P` in general. `rightOrthogonal` needs zero morphisms,
which the categories this file is written for do not have in Lean (a localization of a category of
spectra, with no additive structure formalized). `MorphismProperty.isLocal`, the local objects of
a class of morphisms, expresses "exactly one morphism from `Z`" (as locality for a map from an
initial object to `Z`), not "at most one"; the two agree when there are zero morphisms.

## Generality

Any category; no limits, no additive or triangulated structure, no smallness. The statements hold
in this generality; the word "complete" has its usual meaning only in the stable setting described
above. Existence of reflections is not addressed: it needs hypotheses (a left adjoint of the
inclusion, or Mathlib's small object argument in a locally presentable category).

## References

* A. K. Bousfield, *The localization of spectra with respect to homology*, Topology 18 (1979):
  the acyclic and the local objects of a homology theory and the localization as the initial map
  to a local object. Not read for this file, so without a locator; the statements here are
  elementary and their proofs are ours.
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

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

/-- **A reflection corepresents the morphisms from `X` to the objects satisfying `Q`**: the
bijection sends a morphism `E ⟶ W` of objects satisfying `Q` to its composite with `c`. -/
noncomputable def corepresentableBy (h : Q.IsReflection c) :
    (Q.ι ⋙ coyoneda.obj (op X)).CorepresentableBy (⟨E, h.prop⟩ : Q.FullSubcategory) where
  homEquiv {A} := Q.fullyFaithfulι.homEquiv.trans (Equiv.ofBijective _ (h.isLocal _ A.property))

/-- The corepresentation of a reflection sends the identity to the reflection. -/
lemma corepresentableBy_homEquiv_id (h : Q.IsReflection c) :
    h.corepresentableBy.homEquiv (𝟙 _) = c :=
  Category.comp_id c

/-- **A corepresentation of the morphisms from `X` to the objects satisfying `Q` is a
reflection**: the image of the identity is a `Q`-reflection of `X`. -/
lemma of_corepresentableBy {E : Q.FullSubcategory}
    (e : (Q.ι ⋙ coyoneda.obj (op X)).CorepresentableBy E) :
    Q.IsReflection (e.homEquiv (𝟙 E) : X ⟶ E.obj) where
  prop := E.property
  isLocal W hW := by
    let A : Q.FullSubcategory := ⟨W, hW⟩
    let pre (g : E.obj ⟶ W) : E ⟶ A := Q.fullyFaithfulι.preimage g
    have hpre (g : E.obj ⟶ W) : Q.ι.map (pre g) = g :=
      Q.fullyFaithfulι.map_preimage (X := E) (Y := A) g
    have key (f : E ⟶ A) : (e.homEquiv (𝟙 E) : X ⟶ E.obj) ≫ Q.ι.map f = e.homEquiv f :=
      (e.homEquiv_comp f (𝟙 E)).symm.trans (congrArg _ (Category.id_comp f))
    have key' (g : E.obj ⟶ W) : (e.homEquiv (𝟙 E) : X ⟶ E.obj) ≫ g = e.homEquiv (pre g) :=
      (congrArg (_ ≫ ·) (hpre g).symm).trans (key _)
    refine ⟨fun g g' h ↦ ?_, fun f ↦ ⟨Q.ι.map (e.homEquiv (Y := A).symm f), ?_⟩⟩
    · have h' : pre g = pre g' :=
        e.homEquiv.injective ((key' g).symm.trans ((h : _ ≫ g = _ ≫ g').trans (key' g')))
      exact (hpre g).symm.trans ((congrArg Q.ι.map h').trans (hpre g'))
    · exact (key _).trans (e.homEquiv (Y := A).apply_symm_apply f)

end IsReflection

/-- **A morphism to an object satisfying `Q` is a reflection if and only if it is the image of the
identity under a corepresentation** of the morphisms from its source to the objects satisfying
`Q` (Mathlib's `Functor.CorepresentableBy`). -/
theorem isReflection_iff_exists_corepresentableBy {Q : ObjectProperty C} {X E : C} (hE : Q E)
    (c : X ⟶ E) :
    Q.IsReflection c ↔
      ∃ e : (Q.ι ⋙ coyoneda.obj (op X)).CorepresentableBy (⟨E, hE⟩ : Q.FullSubcategory),
        e.homEquiv (𝟙 _) = c :=
  ⟨fun h ↦ ⟨h.corepresentableBy, h.corepresentableBy_homEquiv_id⟩,
    fun ⟨e, he⟩ ↦ he ▸ IsReflection.of_corepresentableBy e⟩

/-- **A `Q`-reflection of `X`, as data**: an object with a morphism from `X` that is a
`Q`-reflection. The type may be empty: that a reflection exists is a theorem in each case. Any
two are isomorphic under `X` (`Reflection.iso`). -/
structure Reflection (Q : ObjectProperty C) (X : C) where
  /-- The target of the reflection. -/
  obj : C
  /-- The morphism from `X`. -/
  map : X ⟶ obj
  /-- The morphism is a reflection. -/
  isReflection : Q.IsReflection map

namespace Reflection

variable {Q : ObjectProperty C} {X : C}

/-- Two reflections of the same object are isomorphic. -/
noncomputable def iso (r r' : Q.Reflection X) : r.obj ≅ r'.obj :=
  r.isReflection.iso r'.isReflection

/-- The isomorphism between two reflections is an isomorphism under the object. -/
@[reassoc (attr := simp)]
lemma map_iso_hom (r r' : Q.Reflection X) : r.map ≫ (r.iso r').hom = r'.map :=
  r.isReflection.comp_iso_hom r'.isReflection

end Reflection

/-- **The unit of a reflective subcategory is a reflection**: if the inclusion of the objects
satisfying `Q` has a left adjoint `L`, the unit `X ⟶ L X` is a `Q`-reflection of `X`. -/
lemma isReflection_unit_app (Q : ObjectProperty C) {L : C ⥤ Q.FullSubcategory} (adj : L ⊣ Q.ι)
    (X : C) : Q.IsReflection (adj.unit.app X) :=
  ⟨(L.obj X).property, fun Z hZ ↦ isLocal_adj_unit_app adj X Z ⟨⟨Z, hZ⟩, rfl⟩⟩

/-! ### Complete objects and completions -/

variable (P P' : ObjectProperty C)

/-- **The objects that receive at most one morphism from every object satisfying `P`**: the right
orthogonal of `P`, stated without zero morphisms. In a stable setting, for `P` the acyclic objects
of a homology theory, these are the local objects, the complete ones for a Moore spectrum; in
other categories the name says more than the definition (in abelian groups `ℤ` has the property
for "`ℓ` acts invertibly"). -/
def complete : ObjectProperty C := fun E ↦ ∀ ⦃Z : C⦄, P Z → Subsingleton (Z ⟶ E)

/-- An object is `P`-complete if it receives at most one morphism from every object satisfying
`P`. -/
lemma complete_iff (E : C) : P.complete E ↔ ∀ ⦃Z : C⦄, P Z → Subsingleton (Z ⟶ E) := Iff.rfl

/-- A larger property has fewer complete objects. -/
lemma antitone_complete : Antitone (complete (C := C)) :=
  fun _ _ h _ hE _ hZ ↦ hE (h _ hZ)

/-- **An object is complete for a union of properties if and only if it is complete for each.** -/
theorem complete_iSup {ι : Sort*} (P : ι → ObjectProperty C) :
    (⨆ i, P i).complete = ⨅ i, (P i).complete := by
  ext E
  simp only [complete_iff, iSup_apply, iSup_Prop_eq, iInf_apply, iInf_Prop_eq]
  exact ⟨fun h i _ hZ ↦ h ⟨i, hZ⟩, fun h _ ⟨i, hZ⟩ ↦ h i hZ⟩

/-- **An object is complete for `P ⊔ P'` if and only if it is complete for `P` and for `P'`.** -/
theorem complete_sup : (P ⊔ P').complete = P.complete ⊓ P'.complete := by
  ext E
  exact ⟨fun h ↦ ⟨fun _ hZ ↦ h (Or.inl hZ), fun _ hZ ↦ h (Or.inr hZ)⟩,
    fun h _ hZ ↦ hZ.elim (fun hZ ↦ h.1 hZ) fun hZ ↦ h.2 hZ⟩

/-- The property of being `P`-complete is closed under isomorphisms. -/
instance : P.complete.IsClosedUnderIsomorphisms where
  of_iso e h _ hZ :=
    have := h hZ
    ⟨fun f g ↦ (cancel_mono e.inv).1 (Subsingleton.elim (f ≫ e.inv) (g ≫ e.inv))⟩

/-- **A right adjoint whose left adjoint maps `P` into `P'` maps the orthogonal of `P'` into the
orthogonal of `P`**: maps `Z ⟶ R E` are maps `L Z ⟶ E`. -/
lemma complete_obj_of_adjunction {D : Type*} [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {P' : ObjectProperty D} (hP : ∀ ⦃Z : C⦄, P Z → P' (L.obj Z)) {E : D} (hE : P'.complete E) :
    P.complete (R.obj E) := fun Z hZ ↦
  have := hE (hP hZ)
  (adj.homEquiv Z E).symm.subsingleton

/-- In a category with zero morphisms the `P`-complete objects are the right orthogonal of `P`:
the objects to which every morphism from an object satisfying `P` is zero. -/
lemma complete_eq_rightOrthogonal [HasZeroMorphisms C] : P.complete = P.rightOrthogonal := by
  ext E
  exact ⟨fun h _ f hZ ↦ (h hZ).elim f 0,
    fun h _ hZ ↦ ⟨fun f g ↦ (h f hZ).trans (h g hZ).symm⟩⟩

/-- **A `P`-completion of `X`**: a morphism `c : X ⟶ E` to an object of `P.complete` through which
every morphism from `X` to such an object factors in exactly one way; a reflection of `X` to
`P.complete`. A completion in the usual sense where `P.complete` is the class of complete objects
(see `complete`). -/
abbrev IsCompletion {X E : C} (c : X ⟶ E) : Prop := P.complete.IsReflection c

end ObjectProperty

end CategoryTheory
