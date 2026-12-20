/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumSmash

/-!
# Stable frames: homotopy data with a cylinder and a sphere

A *stable frame* for the sequential spectra of an endofunctor `T` of a monoidal category `M` is
homotopy data (`ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`) together with
* a left strength of `T`, so that spectra can be smashed with objects of `M` levelwise,
* an interval `I` in `M` whose contraction `q ≫ ι 0` acts as the identity on the homotopy objects
  of `I ⊗ X` for every `X`,
* and a sphere spectrum.

From these the stable layer is built once: the stable homotopy category with its localization
functor and its sphere, the homotopy objects on it, and the cylinder `I ⊗ E` of every spectrum,
so that maps joined by a homotopy through `I` are equal in the stable homotopy category.

The two instances of the library are the stable motivic homotopy category `SH(S)`
(`Theory/Stable/Motivic/MotivicSpectrumHomotopy.lean`) and the stable homotopy category `SH(C₂)` of
genuine `C₂`-spectra (`Theory/Stable/C2/C2SpectrumHomotopy.lean`); for both, `M` is a category of
pointed simplicial presheaves and `I` the constant cylinder `Δ[1]₊`
(`SPshFrame.stableFrame`, `Theory/Presheaf/SPshStableFrame.lean`).

## Main definitions

* `SequentialSpectrum.StableFrame T A B`: the data above.
* `StableFrame.stableSphere F`: the sphere spectrum as an object of the stable homotopy category.
* `StableFrame.cylinder F E`: the cylinder `I ⊗ E` of a spectrum, a `HomotopyData.Cylinder`.
* `StableFrame.Homotopy F f f'`: a homotopy `I ⊗ E ⟶ F` between maps of spectra.

## Main results

* `HomotopyData.stablePiLocalized_obj_toStable`: `π_{s,w}` of a spectrum, read in the stable
  homotopy category, is `π_{s,w}` of the spectrum; `StableFrame.stablePiLocalized_stableSphere`,
  the case of the sphere.
* `StableFrame.Homotopy.toStable_map_eq`: **maps joined by a homotopy are equal in the stable
  homotopy category.**

## Generality

Any monoidal category `M` with an endofunctor, any homotopy data with values in any `A`, colimits
in any `B` with colimits of sequences. The sphere is part of the data and is not required to be the
suspension spectrum of the unit; no model structure is assumed.

## References

None read for this file: the definitions bundle those of `SequentialSpectrumHomotopy.lean` and
`SequentialSpectrumSmash.lean`.

## Tags

spectrum, stable homotopy category, cylinder, homotopy
-/

@[expose] public noncomputable section

universe v u u₁ v₁ u₂ v₂

namespace CategoryTheory

open MonoidalCategory

namespace SequentialSpectrum

variable {M : Type u} [Category.{v} M] {T : M ⥤ M} {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B]

namespace HomotopyData

variable (D : HomotopyData T A B) [Limits.HasColimitsOfShape ℕ B]

/-- **`π_{s,w}` of a spectrum, read in the stable homotopy category, is `π_{s,w}` of the
spectrum.** -/
lemma stablePiLocalized_obj_toStable (E : SequentialSpectrum T) (s w : ℤ) :
    (D.stablePiLocalized s w).obj (D.toStable.obj E) = D.stablePi E s w :=
  Functor.congr_obj (D.toStable_comp_stablePiLocalized s w) E

end HomotopyData

variable [MonoidalCategory M]

variable (T A B) in
/-- A **stable frame**: homotopy data for the sequential spectra of `T`, a left strength of `T`,
an interval whose contraction `q ≫ ι 0` acts as the identity on the homotopy objects of `I ⊗ X`,
and a sphere spectrum. -/
structure StableFrame extends HomotopyData T A B where
  /-- The left strength of the suspension, to smash spectra with objects levelwise. -/
  strength : LeftStrength T
  /-- The interval of the cylinders. -/
  interval : Interval M
  /-- The contraction of the interval acts as the identity on the homotopy objects. -/
  π_map_interval : ∀ (X : M) (m w : ℕ),
    (π m w).map ((interval.q ≫ interval.ι 0) ▷ X) = 𝟙 _
  /-- The sphere spectrum. -/
  sphere : SequentialSpectrum T

namespace StableFrame

variable (F : StableFrame T A B) [Limits.HasColimitsOfShape ℕ B]

/-- **The sphere spectrum, as an object of the stable homotopy category.** -/
def stableSphere : F.StableCategory := F.toStable.obj F.sphere

/-- **`π_{s,w}` of the sphere in the stable homotopy category is `π_{s,w}` of the sphere
spectrum.** -/
lemma stablePiLocalized_stableSphere (s w : ℤ) :
    (F.stablePiLocalized s w).obj F.stableSphere = F.stablePi F.sphere s w :=
  F.stablePiLocalized_obj_toStable F.sphere s w

/-- **The cylinder `I ⊗ E` of a spectrum** (`HomotopyData.Cylinder`). -/
def cylinder (E : SequentialSpectrum T) : F.Cylinder E :=
  F.cylinderOfInterval F.strength F.interval E fun n m w ↦ F.π_map_interval (E.obj n) m w

/-- A **homotopy** between maps `f f' : E ⟶ E'` of spectra: a map `I ⊗ E ⟶ E'` that is `f` at the
end `ι 0` and `f'` at the end `ι 1`. -/
abbrev Homotopy {E E' : SequentialSpectrum T} (f f' : E ⟶ E') :=
  SequentialSpectrum.Homotopy F.strength F.interval f f'

/-- **Maps joined by a homotopy are equal in the stable homotopy category.**

Proof: the projection of the cylinder `I ⊗ E` is a `π_{*,*}`-isomorphism, because the contraction
of the interval acts as the identity on the homotopy objects; so the two ends of the cylinder agree
in the stable homotopy category, and `f`, `f'` are the two ends followed by the homotopy. -/
theorem Homotopy.toStable_map_eq {F : StableFrame T A B} {E E' : SequentialSpectrum T}
    {f f' : E ⟶ E'} (P : F.Homotopy f f') : F.toStable.map f = F.toStable.map f' :=
  (F.cylinder E).toStable_map_eq P.H P.ι₀ P.ι₁

end StableFrame

end SequentialSpectrum

end CategoryTheory
