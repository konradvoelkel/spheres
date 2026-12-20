/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrum
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Stable homotopy objects of sequential spectra, and the stable homotopy category

Let `T : C ⥤ C` be an endofunctor, thought of as the suspension by a sphere `S^{2,1}` of a
bigraded theory: `S¹ ∧ 𝔾ₘ` for motivic spaces, the regular representation sphere `S^ρ` for
`C₂`-spaces. Homotopy objects `π_{m,w} : C ⥤ A` with a suspension map
`π_{m,w}(X) ⟶ π_{m+1,w+1}(Y)` along every map `T X ⟶ Y`, natural in the map, give every sequential
spectrum `E` of `T` the sequence `π_{m,w}(E_N) ⟶ π_{m+1,w+1}(E_{N+1}) ⟶ ⋯` along its structure maps.
Its colimit, after a functor `L : A ⥤ B` (sheafification and abelianization in the motivic case),
is the stable homotopy object; the maps of spectra that induce isomorphisms of all of them are the
`π_{*,*}`-isomorphisms, and the localization at them is the stable homotopy category.

The integer grading `(s, w)` of the stable objects is read off from three functions
`start`, `degree`, `weight : ℤ → ℤ → ℕ`, part of the data: the sequence of `π_{s,w}` starts at the
spectrum's object `start s w` with the homotopy object `π_{degree s w, weight s w}`.

## Main definitions and results

* `SequentialSpectrum.HomotopyData T A B`: the data above.
* `HomotopyData.piSequence D E N m w`: the sequence `π_{m+n,w+n}(E_{N+n})`, `n : ℕ`, along the
  suspension maps of the structure maps; `HomotopyData.piSequenceFunctor`: as a functor of `E`.
* `HomotopyData.stablePi D E s w`: its colimit after `L`, the stable homotopy object
  `π_{s,w}(E)`; `HomotopyData.stablePiFunctor D s w`: as a functor of `E`.
* `HomotopyData.piIsomorphisms D`: the maps of spectra that induce isomorphisms of all
  `π_{s,w}`.
* `HomotopyData.StableCategory D`: the localization at the `π_{*,*}`-isomorphisms, with the
  localization functor `HomotopyData.toStable D`; the homotopy objects descend to it
  (`HomotopyData.stablePiLocalized`, `HomotopyData.toStable_comp_stablePiLocalized`), and a map of
  spectra is an isomorphism there exactly when it is a `π_{*,*}`-isomorphism
  (`HomotopyData.isIso_toStable_map_iff`).

## Generality

Any category `C` with an endofunctor, any categories `A` and `B` with a functor between them, and
`B` with colimits of sequences where colimits are taken. Nothing is assumed of the homotopy
objects beyond the naturality of the suspension maps, so whether the localization is the stable
homotopy category of a model structure is a separate question in each instance; the morphisms of
`StableCategory D` live one universe up in general.

## Tags

spectrum, stable homotopy group, stable homotopy category, localization
-/

@[expose] public noncomputable section

universe v u v₁ u₁ v₂ u₂

namespace CategoryTheory

open Limits

namespace SequentialSpectrum

variable {C : Type u} [Category.{v} C]

/-- Bigraded homotopy objects for the sequential spectra of an endofunctor `T`: functors
`π m w : C ⥤ A`, a suspension map `π_{m,w}(X) ⟶ π_{m+1,w+1}(Y)` along every map `T X ⟶ Y`,
natural in the map, a functor `L : A ⥤ B` to the category where the colimits are formed, and the
indices at which the sequence of an integer bidegree `(s, w)` starts. -/
structure HomotopyData (T : C ⥤ C) (A : Type u₁) [Category.{v₁} A] (B : Type u₂)
    [Category.{v₂} B] where
  /-- The homotopy object `π_{m,w}`, as a functor. -/
  π : ℕ → ℕ → C ⥤ A
  /-- The suspension map `π_{m,w}(X) ⟶ π_{m+1,w+1}(Y)` along a map `T X ⟶ Y`. -/
  susp {X Y : C} (f : T.obj X ⟶ Y) (m w : ℕ) : (π m w).obj X ⟶ (π (m + 1) (w + 1)).obj Y
  /-- The suspension map is natural in the map `T X ⟶ Y`. -/
  susp_natural {X X' Y Y' : C} {f : T.obj X ⟶ Y} {f' : T.obj X' ⟶ Y'} {g : X ⟶ X'}
    {g' : Y ⟶ Y'} (h : f ≫ g' = T.map g ≫ f') (m w : ℕ) :
    susp f m w ≫ (π (m + 1) (w + 1)).map g' = (π m w).map g ≫ susp f' m w
  /-- The functor applied before the colimit is taken. -/
  L : A ⥤ B
  /-- The object of the spectrum at which the sequence of `π_{s,w}` starts. -/
  start : ℤ → ℤ → ℕ
  /-- The first index of the homotopy object at which the sequence of `π_{s,w}` starts. -/
  degree : ℤ → ℤ → ℕ
  /-- The second index of the homotopy object at which the sequence of `π_{s,w}` starts. -/
  weight : ℤ → ℤ → ℕ

namespace HomotopyData

variable {T : C ⥤ C} {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  (D : HomotopyData T A B)

/-- The sequence `π_{m,w}(E_N) ⟶ π_{m+1,w+1}(E_{N+1}) ⟶ ⋯` of a spectrum, along the suspension
maps of its structure maps. -/
def piSequence (E : SequentialSpectrum T) (N m w : ℕ) : ℕ ⥤ A :=
  Functor.ofSequence (X := fun n ↦ (D.π (m + n) (w + n)).obj (E.obj (N + n)))
    fun n ↦ D.susp (E.σ (N + n)) (m + n) (w + n)

/-- Each step of the sequence `piSequence` is the suspension of a structure map of the spectrum. -/
lemma piSequence_map_succ (E : SequentialSpectrum T) (N m w n : ℕ) :
    (D.piSequence E N m w).map (homOfLE (n.le_add_right 1)) =
      D.susp (E.σ (N + n)) (m + n) (w + n) :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- The map of the sequences that a map of spectra induces. -/
def piSequenceMap {E F : SequentialSpectrum T} (f : E ⟶ F) (N m w : ℕ) :
    D.piSequence E N m w ⟶ D.piSequence F N m w :=
  NatTrans.ofSequence (fun n ↦ (D.π (m + n) (w + n)).map (f.app (N + n))) fun n ↦ by
    rw [piSequence_map_succ, piSequence_map_succ]
    exact D.susp_natural (f.comm (N + n)) (m + n) (w + n)

/-- The sequence of a spectrum, as a functor of the spectrum. -/
@[simps]
def piSequenceFunctor (N m w : ℕ) : SequentialSpectrum T ⥤ ℕ ⥤ A where
  obj E := D.piSequence E N m w
  map f := D.piSequenceMap f N m w
  map_id E := NatTrans.ext (funext fun n ↦ (D.π (m + n) (w + n)).map_id (E.obj (N + n)))
  map_comp f g := NatTrans.ext (funext fun n ↦
    (D.π (m + n) (w + n)).map_comp (f.app (N + n)) (g.app (N + n)))

variable [HasColimitsOfShape ℕ B]

/-- **The stable homotopy object `π_{s,w}(E) = colim_n π_{m+n,w'+n}(E_{N+n})` of a spectrum**,
with `N`, `m`, `w'` the values of `start`, `degree`, `weight` at `(s, w)`: the colimit of the
sequence after `L`. -/
def stablePi (E : SequentialSpectrum T) (s w : ℤ) : B :=
  colimit (D.piSequence E (D.start s w) (D.degree s w) (D.weight s w) ⋙ D.L)

/-- The inclusion of the `n`-th term into `π_{s,w}(E)`. -/
def stablePi.ι (E : SequentialSpectrum T) (s w : ℤ) (n : ℕ) :
    D.L.obj ((D.π (D.degree s w + n) (D.weight s w + n)).obj (E.obj (D.start s w + n))) ⟶
      D.stablePi E s w :=
  colimit.ι (D.piSequence E (D.start s w) (D.degree s w) (D.weight s w) ⋙ D.L) n

/-- **`π_{s,w}` as a functor on spectra.** -/
def stablePiFunctor (s w : ℤ) : SequentialSpectrum T ⥤ B :=
  D.piSequenceFunctor (D.start s w) (D.degree s w) (D.weight s w) ⋙
    (Functor.whiskeringRight ℕ _ _).obj D.L ⋙ colim

/-- The stable homotopy functor sends a spectrum `E` to the stable homotopy object `π_{s,w} E`. -/
lemma stablePiFunctor_obj (E : SequentialSpectrum T) (s w : ℤ) :
    (D.stablePiFunctor s w).obj E = D.stablePi E s w := rfl

/-- The `π_{*,*}`-isomorphisms: the maps of spectra that induce isomorphisms of all stable
homotopy objects `π_{s,w}`. -/
def piIsomorphisms : MorphismProperty (SequentialSpectrum T) :=
  fun _ _ f ↦ ∀ s w : ℤ, IsIso ((D.stablePiFunctor s w).map f)

/-- An isomorphism of spectra is a `π_{*,*}`-isomorphism. -/
lemma piIsomorphisms_of_isIso {E F : SequentialSpectrum T} (f : E ⟶ F) [IsIso f] :
    D.piIsomorphisms f :=
  fun _ _ ↦ inferInstance

/-- The stable homotopy objects invert the `π_{*,*}`-isomorphisms, by definition. -/
lemma piIsomorphisms_isInvertedBy (s w : ℤ) :
    D.piIsomorphisms.IsInvertedBy (D.stablePiFunctor s w) :=
  fun _ _ _ hf ↦ hf s w

/-- **The stable homotopy category**: the localization of the spectra at the
`π_{*,*}`-isomorphisms. -/
def StableCategory := D.piIsomorphisms.Localization

/-- The stable homotopy category, as a localization, is a category. -/
instance : Category D.StableCategory :=
  inferInstanceAs (Category D.piIsomorphisms.Localization)

/-- The localization functor from spectra to the stable homotopy category. -/
def toStable : SequentialSpectrum T ⥤ D.StableCategory := D.piIsomorphisms.Q

/-- `toStable` is a localization at the `π_{*,*}`-isomorphisms. -/
instance : D.toStable.IsLocalization D.piIsomorphisms :=
  inferInstanceAs (D.piIsomorphisms.Q.IsLocalization D.piIsomorphisms)

/-- **The stable homotopy object `π_{s,w}` on the stable homotopy category.** -/
def stablePiLocalized (s w : ℤ) : D.StableCategory ⥤ B :=
  Localization.Construction.lift (D.stablePiFunctor s w) (D.piIsomorphisms_isInvertedBy s w)

/-- `π_{s,w}` on the stable homotopy category restricts to `π_{s,w}` of spectra. -/
lemma toStable_comp_stablePiLocalized (s w : ℤ) :
    D.toStable ⋙ D.stablePiLocalized s w = D.stablePiFunctor s w :=
  Localization.Construction.fac _ _

/-- A map of spectra is an isomorphism in the stable homotopy category exactly when it is a
`π_{*,*}`-isomorphism. -/
theorem isIso_toStable_map_iff {E F : SequentialSpectrum T} (f : E ⟶ F) :
    IsIso (D.toStable.map f) ↔ D.piIsomorphisms f := by
  refine ⟨fun h s w ↦ ?_, fun h ↦ Localization.inverts D.toStable D.piIsomorphisms f h⟩
  have : IsIso ((D.toStable ⋙ D.stablePiLocalized s w).map f) :=
    inferInstanceAs (IsIso ((D.stablePiLocalized s w).map (D.toStable.map f)))
  exact (NatIso.isIso_map_iff (eqToIso (D.toStable_comp_stablePiLocalized s w)) f).1 this

end HomotopyData

end SequentialSpectrum

end CategoryTheory
