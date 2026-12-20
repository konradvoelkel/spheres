/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumCylinder
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Smashing a sequential spectrum with an object, and homotopies through an interval

Let `T` be an endofunctor of a monoidal category `M` with a *left strength*, maps
`T (K ⊗ X) ⟶ K ⊗ T X` natural in `K` and the unitor for `K = 𝟙_ M`. Then a sequential spectrum `E`
for `T` can be smashed with an object `K` levelwise, `(K ⊗ E)_n = K ⊗ E_n`. An *interval* `I` in
`M` (two points `𝟙_ M ⟶ I` with a common retraction) gives the cylinder `I ⊗ E` of a spectrum,
with its two ends and its projection. If `p ≫ i₀` acts as the identity on the homotopy objects of
a homotopy data `D`, this is a `HomotopyData.Cylinder`. Maps joined by a homotopy `I ⊗ E ⟶ F` are
then equal in the stable homotopy category of `D`.

The suspensions `X ↦ (c ⊗ X) ⊗ g` of a braided monoidal category have a left strength,
`braidedStrength c g`, which moves `K` past `c` by the braiding. Both suspensions of the
library, by `ℙ¹ = S¹ ∧ 𝔾ₘ` and by `S^ρ = S¹ ∧ S^σ`, are of this form.

## Main definitions

* `SequentialSpectrum.LeftStrength T`: a left strength of `T`; `braidedStrength c g`, the one of
  `X ↦ (c ⊗ X) ⊗ g` in a braided monoidal category.
* `SequentialSpectrum.smashLeft st K E`, functorial in `K` (`smashLeftMap`), with the unitor
  `𝟙_ M ⊗ E ≅ E` (`smashLeftUnitorHom`, `smashLeftUnitorInv`).
* `SequentialSpectrum.Interval M`: an object with two points and a common retraction;
  `Interval.cylEnd`, `Interval.cylProj`: the ends and the projection of `I ⊗ E`.
* `SequentialSpectrum.HomotopyData.cylinderOfInterval`: the cylinder `I ⊗ E` as a
  `HomotopyData.Cylinder`, when `(q ≫ i₀) ⊗ E_n` is the identity on the homotopy objects.
* `SequentialSpectrum.Homotopy st I f f'`: a map `I ⊗ E ⟶ F` with ends `f` and `f'`.

## Main results

* `SequentialSpectrum.Homotopy.toStable_map_eq`: **maps joined by a homotopy are equal in the
  stable homotopy category**, if `(q ≫ i₀) ⊗ X` is the identity on the homotopy objects for every
  level `X`.

## References

* D. G. Quillen, *Homotopical algebra*, Lecture Notes in Mathematics 43, Springer, 1967, §I.1
  (cylinder objects and left homotopies). Not read for this file; the argument is the standard
  one.

## Tags

spectrum, smash product, strength, cylinder, homotopy
-/

@[expose] public noncomputable section

universe v u u₁ v₁ u₂ v₂

namespace CategoryTheory

open MonoidalCategory

namespace SequentialSpectrum

section Strength

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- A **left strength** of an endofunctor `T` of a monoidal category: maps
`T (K ⊗ X) ⟶ K ⊗ T X`, natural in `K`, and the unitor for `K = 𝟙_ M`. -/
structure LeftStrength (T : M ⥤ M) where
  /-- The map moving `K` out of `T`. -/
  app (K X : M) : T.obj (K ⊗ X) ⟶ K ⊗ T.obj X
  natural {K K' : M} (k : K ⟶ K') (X : M) :
    T.map (k ▷ X) ≫ app K' X = app K X ≫ k ▷ T.obj X
  unit (X : M) : app (𝟙_ M) X ≫ (λ_ (T.obj X)).hom = T.map (λ_ X).hom

variable [BraidedCategory M]

/-- The map `(c ⊗ (K ⊗ X)) ⊗ g ⟶ K ⊗ ((c ⊗ X) ⊗ g)` moving `K` to the front, in a braided
monoidal category. -/
def smashStrength (c g K X : M) : (c ⊗ (K ⊗ X)) ⊗ g ⟶ K ⊗ ((c ⊗ X) ⊗ g) :=
  ((α_ c K X).inv ≫ (β_ c K).hom ▷ X ≫ (α_ K c X).hom) ▷ g ≫ (α_ K (c ⊗ X) g).hom

/-- Moving `K` to the front is natural in `K`. -/
lemma smashStrength_natural (c g : M) {K K' : M} (k : K ⟶ K') (X : M) :
    (c ◁ (k ▷ X)) ▷ g ≫ smashStrength c g K' X = smashStrength c g K X ≫ k ▷ ((c ⊗ X) ⊗ g) := by
  simp only [smashStrength, ← comp_whiskerRight_assoc, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right]
  monoidal

/-- Moving the unit to the front, followed by the unitor, is the unitor inside. -/
lemma smashStrength_unit (c g X : M) :
    smashStrength c g (𝟙_ M) X ≫ (λ_ _).hom = (c ◁ (λ_ X).hom) ▷ g := by
  simp only [smashStrength, braiding_tensorUnit_right]
  monoidal

/-- **The left strength of `X ↦ (c ⊗ X) ⊗ g`** in a braided monoidal category, by the braiding
of `c` and `K`. -/
def braidedStrength (c g : M) : LeftStrength (tensorLeft c ⋙ tensorRight g) where
  app := smashStrength c g
  natural k X := smashStrength_natural c g k X
  unit X := smashStrength_unit c g X

end Strength

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {T : M ⥤ M} (st : LeftStrength T)

/-- **The smash product `K ⊗ E` of an object and a spectrum**, levelwise: `(K ⊗ E)_n = K ⊗ E_n`,
with the structure maps of `E` after moving `K` out of `T`. -/
def smashLeft (K : M) (E : SequentialSpectrum T) : SequentialSpectrum T where
  obj n := K ⊗ E.obj n
  σ n := st.app K (E.obj n) ≫ K ◁ E.σ n

/-- The map `K ⊗ E ⟶ K' ⊗ E` of a map `K ⟶ K'`. -/
def smashLeftMap {K K' : M} (k : K ⟶ K') (E : SequentialSpectrum T) :
    smashLeft st K E ⟶ smashLeft st K' E where
  app n := k ▷ E.obj n
  comm n := by
    change (st.app K _ ≫ K ◁ E.σ n) ≫ k ▷ _ = T.map (k ▷ _) ≫ st.app K' _ ≫ K' ◁ E.σ n
    rw [Category.assoc, whisker_exchange, ← Category.assoc, ← st.natural, Category.assoc]

/-- `K ⊗ E` is functorial in `K`: composition. -/
lemma smashLeftMap_comp {K K' K'' : M} (k : K ⟶ K') (k' : K' ⟶ K'')
    (E : SequentialSpectrum T) :
    smashLeftMap st (k ≫ k') E = smashLeftMap st k E ≫ smashLeftMap st k' E :=
  hom_ext fun _ ↦ comp_whiskerRight k k' _

/-- `K ⊗ E` is functorial in `K`: identity. -/
lemma smashLeftMap_id (K : M) (E : SequentialSpectrum T) : smashLeftMap st (𝟙 K) E = 𝟙 _ :=
  hom_ext fun _ ↦ id_whiskerRight K _

/-- The unitor `𝟙_ M ⊗ E ⟶ E`. -/
def smashLeftUnitorHom (E : SequentialSpectrum T) : smashLeft st (𝟙_ M) E ⟶ E where
  app n := (λ_ (E.obj n)).hom
  comm n := by
    change (st.app (𝟙_ M) _ ≫ 𝟙_ M ◁ E.σ n) ≫ (λ_ _).hom = T.map (λ_ _).hom ≫ E.σ n
    rw [Category.assoc, leftUnitor_naturality, ← Category.assoc, st.unit]

/-- The inverse unitor `E ⟶ 𝟙_ M ⊗ E`. -/
def smashLeftUnitorInv (E : SequentialSpectrum T) : E ⟶ smashLeft st (𝟙_ M) E where
  app n := (λ_ (E.obj n)).inv
  comm n := by
    change E.σ n ≫ (λ_ _).inv = T.map (λ_ _).inv ≫ st.app (𝟙_ M) _ ≫ 𝟙_ M ◁ E.σ n
    have h : st.app (𝟙_ M) (E.obj n) = T.map (λ_ (E.obj n)).hom ≫ (λ_ _).inv := by
      rw [← st.unit, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h, Category.assoc, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp,
      leftUnitor_inv_naturality]

/-- The inverse unitor followed by the unitor is the identity. -/
lemma smashLeftUnitorInv_hom (E : SequentialSpectrum T) :
    smashLeftUnitorInv st E ≫ smashLeftUnitorHom st E = 𝟙 E :=
  hom_ext fun n ↦ (λ_ (E.obj n)).inv_hom_id

/-- An **interval** in a monoidal category: an object `I` with two points `𝟙_ M ⟶ I` and a common
retraction `I ⟶ 𝟙_ M`. -/
structure Interval (M : Type u) [Category.{v} M] [MonoidalCategory M] where
  /-- The interval. -/
  obj : M
  /-- The two ends. -/
  ι : Fin 2 → (𝟙_ M ⟶ obj)
  /-- The retraction. -/
  q : obj ⟶ 𝟙_ M
  ι_q : ∀ j, ι j ≫ q = 𝟙 _

namespace Interval

variable (I : Interval M)

/-- The end `E ⟶ I ⊗ E` of the cylinder of a spectrum at the point `ι j`. -/
def cylEnd (j : Fin 2) (E : SequentialSpectrum T) : E ⟶ smashLeft st I.obj E :=
  smashLeftUnitorInv st E ≫ smashLeftMap st (I.ι j) E

/-- The projection `I ⊗ E ⟶ E` of the cylinder of a spectrum. -/
def cylProj (E : SequentialSpectrum T) : smashLeft st I.obj E ⟶ E :=
  smashLeftMap st I.q E ≫ smashLeftUnitorHom st E

/-- Each end of the cylinder followed by the projection is the identity. -/
lemma cylEnd_cylProj (j : Fin 2) (E : SequentialSpectrum T) :
    I.cylEnd st j E ≫ I.cylProj st E = 𝟙 E := by
  rw [cylEnd, cylProj, Category.assoc, ← Category.assoc (smashLeftMap st _ _),
    ← smashLeftMap_comp, I.ι_q, smashLeftMap_id, Category.id_comp, smashLeftUnitorInv_hom]

/-- The projection followed by the end `ι 0` is `(q ≫ ι 0) ⊗ E_n` on every level. -/
lemma cylProj_cylEnd_app (E : SequentialSpectrum T) (n : ℕ) :
    (I.cylProj st E ≫ I.cylEnd st 0 E).app n = (I.q ≫ I.ι 0) ▷ E.obj n := by
  change (I.q ▷ E.obj n ≫ (λ_ _).hom) ≫ (λ_ _).inv ≫ I.ι 0 ▷ E.obj n = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

end Interval

namespace HomotopyData

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (D : HomotopyData T A B)

/-- **The cylinder `I ⊗ E` of a spectrum** as a `HomotopyData.Cylinder`, when `(q ≫ ι 0) ⊗ E_n`
is the identity on the homotopy objects of every level. -/
def cylinderOfInterval (I : Interval M) (E : SequentialSpectrum T)
    (hπ : ∀ n m w, (D.π m w).map ((I.q ≫ I.ι 0) ▷ E.obj n) = 𝟙 _) : D.Cylinder E where
  Cyl := smashLeft st I.obj E
  i₀ := I.cylEnd st 0 E
  i₁ := I.cylEnd st 1 E
  p := I.cylProj st E
  i₀_p := I.cylEnd_cylProj st 0 E
  i₁_p := I.cylEnd_cylProj st 1 E
  π_map_p_i₀ n m w :=
    (congrArg (D.π m w).map (I.cylProj_cylEnd_app st E n)).trans (hπ n m w)

end HomotopyData

/-- A **homotopy** between maps `f f' : E ⟶ F` of spectra through an interval `I`: a map
`I ⊗ E ⟶ F` that is `f` at the end `ι 0` and `f'` at the end `ι 1`. -/
structure Homotopy (I : Interval M) {E F : SequentialSpectrum T} (f f' : E ⟶ F) where
  /-- The homotopy. -/
  H : smashLeft st I.obj E ⟶ F
  ι₀ : I.cylEnd st 0 E ≫ H = f
  ι₁ : I.cylEnd st 1 E ≫ H = f'

namespace Homotopy

variable {st} {I : Interval M} {E F : SequentialSpectrum T} {f f' : E ⟶ F}

/-- On each level, the homotopy at the end `ι j` is the map at that end. -/
lemma ι₀_app (P : Homotopy st I f f') (n : ℕ) :
    (λ_ (E.obj n)).inv ≫ I.ι 0 ▷ E.obj n ≫ P.H.app n = f.app n :=
  (Category.assoc _ _ _).symm.trans (congrArg (·.app n) P.ι₀)

/-- On each level, the homotopy at the end `ι 1` is the map at that end. -/
lemma ι₁_app (P : Homotopy st I f f') (n : ℕ) :
    (λ_ (E.obj n)).inv ≫ I.ι 1 ▷ E.obj n ≫ P.H.app n = f'.app n :=
  (Category.assoc _ _ _).symm.trans (congrArg (·.app n) P.ι₁)

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [Limits.HasColimitsOfShape ℕ B]

/-- **Maps joined by a homotopy are equal in the stable homotopy category**, if `(q ≫ ι 0) ⊗ X`
is the identity on the homotopy objects for every level `X` of `E`.

Proof: the cylinder `I ⊗ E` is a `HomotopyData.Cylinder` (`cylinderOfInterval`), and `f`, `f'` are
its two ends followed by the homotopy (`HomotopyData.Cylinder.toStable_map_eq`). -/
theorem toStable_map_eq (D : HomotopyData T A B)
    (hπ : ∀ n m w, (D.π m w).map ((I.q ≫ I.ι 0) ▷ E.obj n) = 𝟙 _) (P : Homotopy st I f f') :
    D.toStable.map f = D.toStable.map f' :=
  (D.cylinderOfInterval st I E hπ).toStable_map_eq P.H P.ι₀ P.ι₁

end Homotopy

end SequentialSpectrum

end CategoryTheory
