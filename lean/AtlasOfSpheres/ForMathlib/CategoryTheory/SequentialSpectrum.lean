/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Sequential spectra of an endofunctor

Let `T : C ⥤ C` be an endofunctor, thought of as a suspension. A sequential spectrum for `T` is a
sequence of objects `E₀, E₁, …` of `C` with structure maps `T Eₙ ⟶ Eₙ₊₁`. For the suspension of
pointed spaces these are the classical sequential (pre)spectra.

## Main definitions

* `CategoryTheory.SequentialSpectrum T`: the sequential spectra for `T`, a category.
* `SequentialSpectrum.ev T n`: the functor `E ↦ Eₙ`.
* `SequentialSpectrum.isColimitColimitCocone`: colimits are formed degreewise, for every shape that
  `C` has and `T` preserves; the functors `ev T n` preserve them.
* `SequentialSpectrum.suspension X`: the suspension spectrum `X, T X, T (T X), …`.
* `SequentialSpectrum.free`, `SequentialSpectrum.freeAdjunction`: the free spectrum on an object in
  degree `n`, left adjoint to `ev T n`. It is the initial object below degree `n`; initial objects
  `Z` and `T Z` are given as data, so that a particular one can be chosen.

## Tags

spectrum, suspension, stabilization
-/

@[expose] public section

universe w w' v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- A sequential spectrum for an endofunctor `T`: objects `Eₙ` with structure maps
`T Eₙ ⟶ Eₙ₊₁`. -/
structure SequentialSpectrum (T : C ⥤ C) where
  /-- The objects of the spectrum. -/
  obj : ℕ → C
  /-- The structure maps. -/
  σ : ∀ n, T.obj (obj n) ⟶ obj (n + 1)

namespace SequentialSpectrum

variable {T : C ⥤ C}

/-- A morphism of sequential spectra: morphisms in every degree that commute with the structure
maps. -/
@[ext]
structure Hom (E F : SequentialSpectrum T) where
  /-- The morphism in degree `n`. -/
  app : ∀ n, E.obj n ⟶ F.obj n
  comm : ∀ n, E.σ n ≫ app (n + 1) = T.map (app n) ≫ F.σ n := by cat_disch

attribute [reassoc] Hom.comm

/-- Sequential spectra and their maps form a category. -/
instance : Category (SequentialSpectrum T) where
  Hom := Hom
  id E := { app := fun _ ↦ 𝟙 _ }
  comp f g := { app := fun n ↦ f.app n ≫ g.app n
                comm := fun n ↦ by rw [f.comm_assoc, g.comm, T.map_comp, Category.assoc] }

/-- Two maps of sequential spectra are equal if they agree in every degree. -/
@[ext]
lemma hom_ext {E F : SequentialSpectrum T} {f g : E ⟶ F} (h : ∀ n, f.app n = g.app n) : f = g :=
  Hom.ext (funext h)

/-- The identity map of a spectrum is the identity in every degree. -/
@[simp] lemma id_app (E : SequentialSpectrum T) (n : ℕ) : Hom.app (𝟙 E) n = 𝟙 _ := rfl

/-- Composition of maps of spectra is computed degreewise. -/
@[simp, reassoc] lemma comp_app {E F G : SequentialSpectrum T} (f : E ⟶ F) (g : F ⟶ G) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

variable (T) in
/-- The object of a spectrum in degree `n`, as a functor. -/
@[simps]
def ev (n : ℕ) : SequentialSpectrum T ⥤ C where
  obj E := E.obj n
  map f := f.app n

variable (T) in
/-- The structure maps in degree `n`, as a natural transformation. -/
@[simps]
def evσ (n : ℕ) : ev T n ⋙ T ⟶ ev T (n + 1) where
  app E := E.σ n
  naturality _ _ f := (f.comm n).symm

/-! ### Colimits -/

section Colimits

variable {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C] [PreservesColimitsOfShape J T]
  (F : J ⥤ SequentialSpectrum T)

/-- `T` of the colimit in degree `n` is the colimit of `T` of the objects in degree `n`. -/
noncomputable def isColimitMapCocone (n : ℕ) :
    IsColimit (T.mapCocone (colimit.cocone (F ⋙ ev T n))) :=
  isColimitOfPreserves T (colimit.isColimit _)

/-- The degreewise colimit of a diagram of spectra. -/
noncomputable def colimitSpectrum : SequentialSpectrum T where
  obj n := colimit (F ⋙ ev T n)
  σ n := (isColimitMapCocone F n).desc
    ⟨_, Functor.whiskerLeft F (evσ T n) ≫ (colimit.cocone (F ⋙ ev T (n + 1))).ι⟩

/-- The structure maps of the degreewise colimit are compatible with the colimit inclusions. -/
lemma ι_colimitSpectrum_σ (n : ℕ) (j : J) :
    T.map (colimit.ι (F ⋙ ev T n) j) ≫ (colimitSpectrum F).σ n =
      (F.obj j).σ n ≫ colimit.ι (F ⋙ ev T (n + 1)) j :=
  (isColimitMapCocone F n).fac _ j

/-- The cocone of the degreewise colimit. -/
noncomputable def colimitCocone : Cocone F where
  pt := colimitSpectrum F
  ι :=
    { app j := { app := fun n ↦ colimit.ι (F ⋙ ev T n) j
                 comm := fun n ↦ (ι_colimitSpectrum_σ F n j).symm }
      naturality i j f := by
        ext n
        exact (colimit.w (F ⋙ ev T n) f).trans (Category.comp_id _).symm }

/-- The degreewise colimit is a colimit. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone F) where
  desc s :=
    { app := fun n ↦ colimit.desc (F ⋙ ev T n) ((ev T n).mapCocone s)
      comm := fun n ↦ (isColimitMapCocone F n).hom_ext fun j ↦ by
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (ι_colimitSpectrum_σ F n j)).trans (Category.assoc _ _ _))).trans ?_
        refine (congrArg ((F.obj j).σ n ≫ ·) (colimit.ι_desc (F := F ⋙ ev T (n + 1))
          ((ev T (n + 1)).mapCocone s) j)).trans ?_
        refine ((s.ι.app j).comm n).trans ?_
        refine (congrArg (T.map · ≫ s.pt.σ n) (colimit.ι_desc (F := F ⋙ ev T n)
          ((ev T n).mapCocone s) j).symm).trans ?_
        exact T.map_comp_assoc _ _ _ }
  fac s j := by
    ext n
    exact colimit.ι_desc _ _
  uniq s m h := by
    ext n
    refine colimit.hom_ext fun j ↦ ?_
    exact (congrArg (fun f ↦ Hom.app f n) (h j)).trans
      (colimit.ι_desc (F := F ⋙ ev T n) ((ev T n).mapCocone s) j).symm

/-- Sequential spectra have colimits of shape `J`, computed degreewise. -/
instance : HasColimitsOfShape J (SequentialSpectrum T) :=
  ⟨fun F ↦ ⟨⟨⟨_, isColimitColimitCocone F⟩⟩⟩⟩

/-- Evaluation in degree `n` preserves colimits of shape `J`. -/
instance (n : ℕ) : PreservesColimitsOfShape J (ev T n) := ⟨fun {F} ↦
  preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone F)
    (colimit.isColimit (F ⋙ ev T n))⟩

end Colimits

/-! ### Suspension spectra -/

/-- The suspension spectrum `X, T X, T (T X), …`, with identities as structure maps. -/
@[simps]
def suspension (X : C) : SequentialSpectrum T where
  obj n := Nat.rec X (fun _ Y ↦ T.obj Y) n
  σ _ := 𝟙 _

/-- Morphisms out of the suspension spectrum of `X` are morphisms from `X` to the object in
degree `0`. -/
def suspensionHomEquiv (X : C) (E : SequentialSpectrum T) :
    (suspension X ⟶ E) ≃ (X ⟶ E.obj 0) where
  toFun g := g.app 0
  invFun f := { app := Nat.rec f fun n g ↦ T.map g ≫ E.σ n
                comm := fun _ ↦ Category.id_comp _ }
  left_inv g := by
    ext n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (T.map · ≫ E.σ n) ih).trans ((g.comm n).symm.trans (Category.id_comp _))
  right_inv _ := rfl

/-! ### Shift and free spectra -/

/-- The shift `(E₁, E₂, …)` of a spectrum. -/
@[simps]
def shift : SequentialSpectrum T ⥤ SequentialSpectrum T where
  obj E := { obj := fun n ↦ E.obj (n + 1), σ := fun n ↦ E.σ (n + 1) }
  map f := { app := fun n ↦ f.app (n + 1), comm := fun n ↦ f.comm (n + 1) }

section Initial

variable {Z : C} (hZ : IsInitial Z) (hTZ : IsInitial (T.obj Z))

/-- The objects of `delay`. -/
def delayObj (Z : C) (X : ℕ → C) : ℕ → C
  | 0 => Z
  | n + 1 => X n

/-- The spectrum `(Z, E₀, E₁, …)`, for an initial object `Z` with `T Z` initial. -/
def delay (E : SequentialSpectrum T) : SequentialSpectrum T where
  obj := delayObj Z E.obj
  σ n := match n with
    | 0 => hTZ.to _
    | n + 1 => E.σ n

/-- `delay` is left adjoint to `shift`. -/
def delayHomEquiv (E F : SequentialSpectrum T) :
    (delay hTZ E ⟶ F) ≃ (E ⟶ shift.obj F) where
  toFun g := { app := fun n ↦ g.app (n + 1), comm := fun n ↦ g.comm (n + 1) }
  invFun g :=
    { app := fun n ↦ match n with
        | 0 => hZ.to _
        | n + 1 => g.app n
      comm := fun n ↦ match n with
        | 0 => hTZ.hom_ext _ _
        | n + 1 => g.comm n }
  left_inv g := by
    ext n
    cases n with
    | zero => exact hZ.hom_ext _ _
    | succ n => rfl
  right_inv _ := rfl

/-- The free spectrum on an object `X` in degree `n`: initial below degree `n`, and the suspension
spectrum of `X` from there on. -/
def free : ℕ → C → SequentialSpectrum T
  | 0, X => suspension X
  | n + 1, X => delay hTZ (free n X)

/-- Morphisms out of the free spectrum on `X` in degree `n` are morphisms from `X` to the object in
degree `n`. -/
def freeHomEquiv : (n : ℕ) → (X : C) → (E : SequentialSpectrum T) →
    (free hTZ n X ⟶ E) ≃ (X ⟶ E.obj n)
  | 0, X, E => suspensionHomEquiv X E
  | n + 1, X, E => (delayHomEquiv hZ hTZ _ _).trans (freeHomEquiv n X (shift.obj E))

/-- The bijection between maps out of the free spectrum on `X` in degree `n` and maps `X ⟶ E.obj n`
is natural in the spectrum `E`. -/
lemma freeHomEquiv_comp : ∀ (n : ℕ) (X : C) {E E' : SequentialSpectrum T}
    (f : free hTZ n X ⟶ E) (g : E ⟶ E'),
    freeHomEquiv hZ hTZ n X E' (f ≫ g) = freeHomEquiv hZ hTZ n X E f ≫ g.app n
  | 0, _, _, _, _, _ => rfl
  | n + 1, X, _, _, f, g => freeHomEquiv_comp n X (delayHomEquiv hZ hTZ _ _ f) (shift.map g)

/-- The free spectrum in degree `n`, as a functor. -/
def freeFunctor (n : ℕ) : C ⥤ SequentialSpectrum T :=
  Adjunction.leftAdjointOfEquiv (G := ev T n) (F_obj := free hTZ n)
    (freeHomEquiv hZ hTZ n) (fun X _ _ g f ↦ freeHomEquiv_comp hZ hTZ n X f g)

/-- The free spectrum in degree `n` is left adjoint to the object in degree `n`. -/
def freeAdjunction (n : ℕ) : freeFunctor hZ hTZ n ⊣ ev T n :=
  Adjunction.adjunctionOfEquivLeft _ _

end Initial

end SequentialSpectrum

end CategoryTheory
