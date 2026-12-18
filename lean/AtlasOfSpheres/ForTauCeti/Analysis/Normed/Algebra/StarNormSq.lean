/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Real normed division algebras whose norm is the norm form of the conjugation

A real normed division algebra `K` with an involution `a ↦ ā` satisfies `StarNormSqClass K` if
`ā a = ‖a‖²` for every `a`. The real numbers, the complex numbers and Hamilton's quaternions do,
each with its conjugation; these are the coefficients over which the orthogonal, unitary and
compact symplectic groups are the groups of matrices `A` with `Aᴴ A = 1`.

## Main definitions

* `StarNormSqClass K`: `star a * a = ‖a‖ ^ 2` in `K`.

## Main results

* `StarNormSqClass.mul_star_self`, `StarNormSqClass.norm_star`: `a ā = ‖a‖²` and `‖ā‖ = ‖a‖`.
* `StarNormSqClass.star_dotProduct_self_ofLp`: the Hermitian square `xᴴ x` of a vector of
  `Kⁿ = PiLp 2 (fun _ ↦ K)` is the square of its norm.
* The instances for an `RCLike` field and for the quaternions.
* `StarNormSqClass.toStarModule`, `StarNormSqClass.toNormedStarGroup`: the conjugation is real
  linear and an isometry (theorems, to be made local instances where a proof needs them).

## Generality

The class is a property of mathlib's `NormedDivisionRing K`, `StarRing K`, `NormedAlgebra ℝ K`; it
carries no data. By the theorems of Frobenius and of Gelfand–Mazur an algebra with this property is
`ℝ`, `ℂ` or `ℍ` with the usual conjugation, but nothing here uses that: every proof uses only the
identity `ā a = ‖a‖²`. In particular commutativity is not assumed, and where a file needs the
determinant it asks for a `NormedField` in addition. The next instance would be a statement that a
given algebra is one of the three, not a fourth algebra.
-/

@[expose] public section

open scoped Quaternion

/-- A real normed division algebra with an involution is of this class if its norm is the norm form
of the involution: `ā a = ‖a‖²`. The instances are `ℝ`, `ℂ` and `ℍ`. -/
class StarNormSqClass (K : Type*) [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] :
    Prop where
  /-- The product `ā a` is the real number `‖a‖²`. -/
  star_mul_self (a : K) : star a * a = algebraMap ℝ K (‖a‖ ^ 2)

namespace StarNormSqClass

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]

/-- The conjugation preserves the norm: `‖ā‖ = ‖a‖`, since `‖ā‖ ‖a‖ = ‖ā a‖ = ‖a‖²`. -/
theorem norm_star (a : K) : ‖star a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h := congrArg norm (star_mul_self a)
    rw [norm_mul, norm_algebraMap', Real.norm_of_nonneg (sq_nonneg _), sq] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 ha) h

/-- The product in the other order is the same real number: `a ā = ‖a‖²`. -/
theorem mul_star_self (a : K) : a * star a = algebraMap ℝ K (‖a‖ ^ 2) := by
  simpa [norm_star] using star_mul_self (star a)

/-- A real number is its own conjugate: `r̄ r = ‖r‖² = r r`, and `K` has no zero divisors. -/
theorem star_algebraMap (r : ℝ) : star (algebraMap ℝ K r) = algebraMap ℝ K r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have h := star_mul_self (algebraMap ℝ K r)
    rw [norm_algebraMap', Real.norm_eq_abs, sq_abs, sq, map_mul] at h
    exact mul_right_cancel₀ ((map_ne_zero _).2 hr) h

/-- The conjugation is real linear. A theorem and not a global instance: as an instance it would
be tried at every search for a `StarModule ℝ _`. Where a proof needs it for a general `K`, make it
a local instance. -/
theorem toStarModule : StarModule ℝ K where
  star_smul r a := by
    rw [Algebra.smul_def, star_mul, star_algebraMap, ← Algebra.commutes, Algebra.smul_def,
      star_trivial r]

/-- The conjugation is an isometry. A theorem and not a global instance, as `toStarModule`. -/
theorem toNormedStarGroup : NormedStarGroup K where
  norm_star_le a := (norm_star a).le

variable {ι : Type*} [Fintype ι]

/-- The Hermitian square `vᴴ v = ∑ₖ v̄ₖ vₖ` of a vector is the real number `∑ₖ ‖vₖ‖²`. -/
lemma star_dotProduct_self (v : ι → K) :
    star v ⬝ᵥ v = algebraMap ℝ K (∑ k, ‖v k‖ ^ 2) := by
  simp only [dotProduct, Pi.star_apply, star_mul_self, map_sum]

/-- The Hermitian square of a vector of `Kⁿ = PiLp 2 (fun _ ↦ K)` is the square of its norm. -/
lemma star_dotProduct_self_ofLp (x : PiLp 2 fun _ : ι ↦ K) :
    star x.ofLp ⬝ᵥ x.ofLp = algebraMap ℝ K (‖x‖ ^ 2) := by
  rw [star_dotProduct_self, PiLp.norm_sq_eq_of_L2]

end StarNormSqClass

/-- The real and the complex numbers: `z̄ z = ‖z‖²`. -/
instance RCLike.instStarNormSqClass {𝕜 : Type*} [RCLike 𝕜] : StarNormSqClass 𝕜 where
  star_mul_self a := by simpa using RCLike.conj_mul a

/-- Hamilton's quaternions: `q̄ q = ‖q‖²`. -/
instance Quaternion.instStarNormSqClass : StarNormSqClass ℍ[ℝ] where
  star_mul_self a := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
    rfl
