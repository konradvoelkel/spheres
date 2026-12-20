import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Multiplication by a quaternion and by an octonion, as matrices

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

* `quaternionMat x`, `octonionMat x`: left multiplication by the quaternion `x ∈ ℝ⁴` and by the
  octonion `x ∈ ℝ⁸` (Cayley–Dickson), as `4 × 4` and `8 × 8` matrices;
* `quaternionMat_mul_transpose`, `octonionMat_mul_transpose`: for `x` of norm `1` they are
  orthogonal.

Used by the frames of `S³` and `S⁷` (`Theory/Groups/ClassicalGroupsValues.lean`) and the Hopf
fibrations (`Theory/Classical/HopfSplitting.lean`); split from the first in S1 of
`research/lean-superstructure.md`, so that the classical spheres do not import the groups.

## Generality

Real coordinates, `x` any vector for the matrices, of norm `1` for orthogonality.
-/

namespace AtlasOfSpheres

open Matrix

/-- Multiplication by the quaternion `x`, as a matrix. -/
def quaternionMat (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x 0, -x 1, -x 2, -x 3;
    x 1, x 0, -x 3, x 2;
    x 2, x 3, x 0, -x 1;
    x 3, -x 2, x 1, x 0]

/-- Left multiplication by a quaternion of norm `1` is orthogonal. -/
theorem quaternionMat_mul_transpose (x : Fin 4 → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    quaternionMat x * (quaternionMat x)ᵀ = 1 := by
  rw [Fin.sum_univ_four] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quaternionMat, Fin.isValue, transpose_of, Fin.zero_eta, Matrix.mul_apply, of_apply,
        cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_succ, cons_val_succ, mul_neg,
        neg_mul, neg_neg, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const,
        Finset.card_singleton, one_smul, one_apply_eq, Fin.mk_one, cons_val_one,
        ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
        Fin.reduceFinMk, cons_val, Fin.reduceEq, one_ne_zero] <;>
      first | ring1 | linear_combination h

/-- Multiplication by the octonion `x`, as a matrix. -/
def octonionMat (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7;
    x 1, x 0, -x 3, x 2, -x 5, x 4, x 7, -x 6;
    x 2, x 3, x 0, -x 1, -x 6, -x 7, x 4, x 5;
    x 3, -x 2, x 1, x 0, -x 7, x 6, -x 5, x 4;
    x 4, x 5, x 6, x 7, x 0, -x 1, -x 2, -x 3;
    x 5, -x 4, x 7, -x 6, x 1, x 0, x 3, -x 2;
    x 6, -x 7, -x 4, x 5, x 2, -x 3, x 0, x 1;
    x 7, x 6, -x 5, -x 4, x 3, x 2, -x 1, x 0]

/-- Left multiplication by an octonion of norm `1` is orthogonal. -/
theorem octonionMat_mul_transpose (x : Fin 8 → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    octonionMat x * (octonionMat x)ᵀ = 1 := by
  rw [Fin.sum_univ_eight] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [octonionMat, Fin.isValue, transpose_of, Fin.zero_eta, Matrix.mul_apply, of_apply,
        cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_succ, cons_val_succ, mul_neg,
        neg_mul, neg_neg, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const,
        Finset.card_singleton, one_smul, one_apply_eq, Fin.mk_one, cons_val_one, ne_eq, zero_ne_one,
        not_false_eq_true, one_apply_ne, Fin.reduceFinMk, cons_val,
        Fin.reduceEq, one_ne_zero] <;> first | ring1 | linear_combination h

end AtlasOfSpheres
