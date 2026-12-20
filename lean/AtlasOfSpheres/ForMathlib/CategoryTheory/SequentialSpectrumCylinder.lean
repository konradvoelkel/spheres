/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumHomotopy

/-!
# Cylinders of sequential spectra, and homotopic maps in the stable homotopy category

For homotopy data `D` of the sequential spectra of an endofunctor
(`ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`), a *cylinder* of a spectrum `E` is
a spectrum `Cyl` with two maps `i₀ i₁ : E ⟶ Cyl` and a common retraction `p : Cyl ⟶ E` such that
`p ≫ i₀` induces the identity on the homotopy objects of every level. Then `p` is a
`π_{*,*}`-isomorphism, so `i₀` and `i₁` become equal in the stable homotopy category, and so do any
two maps `f = i₀ ≫ H` and `f' = i₁ ≫ H` that are joined by a homotopy `H : Cyl ⟶ F`.

In the motivic case `Cyl` is the smash product of `E` with the cylinder `Δ[1]₊`, levelwise, and the
condition on `p ≫ i₀` holds because `p ≫ i₀` is homotopic to the identity, levelwise
(`Theory/Stable/Motivic/MotivicSpectrumHomotopy.lean`).

## Main definitions and results

* `HomotopyData.stablePiFunctor_map_eq`: maps of spectra that induce the same maps of the homotopy
  objects at every level induce the same maps of the stable homotopy objects.
* `HomotopyData.Cylinder D E`: a cylinder of `E`, as above.
* `HomotopyData.Cylinder.piIsomorphisms_p`: its retraction is a `π_{*,*}`-isomorphism.
* `HomotopyData.Cylinder.toStable_map_i₀_eq`: `i₀` and `i₁` are equal in the stable homotopy
  category.
* `HomotopyData.Cylinder.toStable_map_eq`: **maps joined by a homotopy through a cylinder are
  equal in the stable homotopy category.**

## Generality

The generality of `SequentialSpectrumHomotopy.lean`: any endofunctor, any homotopy data, `B` with
colimits of sequences. The cylinder is not required to be functorial in `E`, and no model
structure is assumed.

## References

* D. G. Quillen, *Homotopical algebra*, Lecture Notes in Mathematics 43, Springer, 1967, §I.1
  (cylinder objects, left homotopies, and why homotopic maps agree in the homotopy category).
  Not read for this file; the argument is the standard one.

## Tags

spectrum, cylinder, homotopy, stable homotopy category
-/

@[expose] public noncomputable section

universe v u u₁ v₁ u₂ v₂

namespace CategoryTheory

namespace SequentialSpectrum

namespace HomotopyData

variable {C : Type u} [Category.{v} C] {T : C ⥤ C} {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B] (D : HomotopyData T A B)

/-- Maps that agree on the homotopy objects of every level induce the same maps of sequences. -/
lemma piSequenceMap_eq {E F : SequentialSpectrum T} {f f' : E ⟶ F}
    (h : ∀ n m w, (D.π m w).map (f.app n) = (D.π m w).map (f'.app n)) (N m w : ℕ) :
    D.piSequenceMap f N m w = D.piSequenceMap f' N m w :=
  NatTrans.ext (funext fun k ↦ by
    simp only [piSequenceMap]
    exact h _ _ _)

variable [Limits.HasColimitsOfShape ℕ B]

/-- **Maps of spectra that agree on the homotopy objects of every level have the same `π_{s,w}`.**
-/
lemma stablePiFunctor_map_eq {E F : SequentialSpectrum T} {f f' : E ⟶ F}
    (h : ∀ n m w, (D.π m w).map (f.app n) = (D.π m w).map (f'.app n)) (s w : ℤ) :
    (D.stablePiFunctor s w).map f = (D.stablePiFunctor s w).map f' := by
  simp only [stablePiFunctor, Functor.comp_map, piSequenceFunctor_map, D.piSequenceMap_eq h]

/-- A **cylinder** of a spectrum `E`: maps `i₀ i₁ : E ⟶ Cyl` with a common retraction
`p : Cyl ⟶ E`, such that `p ≫ i₀` is the identity on the homotopy objects of every level. -/
structure Cylinder (E : SequentialSpectrum T) where
  /-- The cylinder. -/
  Cyl : SequentialSpectrum T
  /-- The first end. -/
  i₀ : E ⟶ Cyl
  /-- The second end. -/
  i₁ : E ⟶ Cyl
  /-- The projection. -/
  p : Cyl ⟶ E
  i₀_p : i₀ ≫ p = 𝟙 E
  i₁_p : i₁ ≫ p = 𝟙 E
  /-- `p ≫ i₀` is the identity on the homotopy objects of every level. -/
  π_map_p_i₀ : ∀ n m w, (D.π m w).map ((p ≫ i₀).app n) = 𝟙 _

namespace Cylinder

variable {D} {E : SequentialSpectrum T} (Z : D.Cylinder E)

/-- **The projection of a cylinder is a `π_{*,*}`-isomorphism.**

Proof: `π_{s,w}(i₀)` is a two-sided inverse of `π_{s,w}(p)`: on one side `i₀ ≫ p = 𝟙`, on the
other `p ≫ i₀` agrees with the identity on every level, hence on `π_{s,w}`
(`stablePiFunctor_map_eq`). -/
theorem piIsomorphisms_p : D.piIsomorphisms Z.p := fun s w ↦
  ⟨(D.stablePiFunctor s w).map Z.i₀,
    by rw [← Functor.map_comp, D.stablePiFunctor_map_eq (f' := 𝟙 Z.Cyl) fun n m w ↦ by
      rw [Z.π_map_p_i₀, id_app, Functor.map_id], Functor.map_id],
    by rw [← Functor.map_comp, Z.i₀_p, Functor.map_id]⟩

/-- **The two ends of a cylinder are equal in the stable homotopy category.**

Proof: both are right inverse to `p`, which is an isomorphism there (`piIsomorphisms_p`). -/
theorem toStable_map_i₀_eq : D.toStable.map Z.i₀ = D.toStable.map Z.i₁ := by
  have := Localization.inverts D.toStable D.piIsomorphisms Z.p Z.piIsomorphisms_p
  rw [← cancel_mono (D.toStable.map Z.p), ← Functor.map_comp, ← Functor.map_comp, Z.i₀_p, Z.i₁_p]

/-- **Maps joined by a homotopy through a cylinder are equal in the stable homotopy category**:
`f = i₀ ≫ H` and `f' = i₁ ≫ H` for a map `H : Cyl ⟶ F`.

Proof: apply the localization functor to `i₀ ≫ H` and `i₁ ≫ H`, and use
`toStable_map_i₀_eq`. -/
theorem toStable_map_eq {F : SequentialSpectrum T} {f f' : E ⟶ F} (H : Z.Cyl ⟶ F)
    (hf : Z.i₀ ≫ H = f) (hf' : Z.i₁ ≫ H = f') : D.toStable.map f = D.toStable.map f' := by
  rw [← hf, ← hf', Functor.map_comp, Functor.map_comp, Z.toStable_map_i₀_eq]

end Cylinder

end HomotopyData

end SequentialSpectrum

end CategoryTheory
