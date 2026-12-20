import AtlasOfSpheres.Theory.Motivic.MotivicPoint
import AtlasOfSpheres.Theory.Stable.Motivic.MotivicSpectrum
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Colimits of motivic spectra and free spectra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The spectra `MotSpectrumOn S` are the sequential spectra of the suspension `X ↦ (S¹ ∧ X) ∧ 𝔾ₘ`
(`MotSpaceFtOn.suspP1`), so the general theory applies
(`ForMathlib/CategoryTheory/SequentialSpectrum.lean`).

## Main definitions and results

* They have all small colimits, formed level by level, because `suspP1` preserves them.
* `MotSpectrumOn.freeFunctor S n`: the free spectrum `F_n X` on a pointed space `X` in level `n`,
  the point below level `n` and the suspension spectrum of `X` from there on;
  `MotSpectrumOn.freeAdjunction`: `F_n` is left adjoint to the `n`-th space. In the stable homotopy
  category `F_n X` is `Σ^{-2n,-n} Σ^∞ X` (not formalized).

Used for the small object argument on spectra (`EffectiveCover.lean`).

## Generality

Any base scheme `S`.

## References

None read for this file: the statements are instances of the general theory of sequential spectra.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

open MotSpaceFtOn

namespace MotSpectrumOn

open SequentialSpectrum

/-- Motivic spectra have small colimits, computed levelwise. -/
instance : HasColimitsOfSize.{u, u} (MotSpectrumOn S) := ⟨fun _ _ ↦ inferInstance⟩

/-- Evaluation at a level preserves colimits. -/
instance (n : ℕ) : PreservesColimitsOfSize.{u, u} (ev (suspP1 S) n) := ⟨inferInstance⟩

variable (S) in
/-- The suspension of the point is initial. -/
def suspPt : IsInitial ((suspP1 S).obj (point S)) :=
  have : PreservesColimitsOfSize.{0, 0} (suspP1 S) := preservesColimitsOfSize_shrink.{0, u, 0, u} _
  (isZero_point S).isInitial.isInitialObj (suspP1 S) _

variable (S) in
/-- **The free spectrum `F_n X`** on a pointed space `X` in level `n`, as a functor: the point below
level `n` and the suspension spectrum of `X` from there on, the desuspension
`Σ^{-2n,-n} Σ^∞ X`. -/
abbrev freeFunctor (n : ℕ) : MotSpaceFtOn S ⥤ MotSpectrumOn S :=
  SequentialSpectrum.freeFunctor (isZero_point S).isInitial (suspPt S) n

variable (S) in
/-- The free spectrum functor is left adjoint to the `n`-th space. -/
abbrev freeAdjunction (n : ℕ) : freeFunctor S n ⊣ ev (suspP1 S) n :=
  SequentialSpectrum.freeAdjunction (isZero_point S).isInitial (suspPt S) n

end MotSpectrumOn

end AtlasOfSpheres
