import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integral matrices as lists of entries

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib
only, no `sorry`, no axioms beyond the standard three.

A tool: an identity between products of sparse integral matrices is reduced to a computation with
short lists, which the kernel carries out quickly.

## Main definitions and results

* `toMat l`: the matrix that is the sum of the entries `(i, j, c)` of the list `l`.
* `mulS`, `negL`: the product and the negative on lists (`toMat_mulS`, `toMat_negL`); the sum is the
  concatenation (`toMat_append`).
* `isZ l`: the check that `toMat l` vanishes (`toMat_eq_zero`); `toMat_eq`: two matrices are
  equal if the check succeeds for the difference.

## Generality

Square matrices over `ℤ` with indices in `Fin n`.
-/

namespace AtlasOfSpheres.Sparse

open Matrix

variable {n : ℕ}

/-- A list of entries: row, column, coefficient. -/
abbrev SL (n : ℕ) := List (Fin n × Fin n × ℤ)

/-- The matrix with the given entries; entries at the same place are added. -/
def toMat (l : SL n) : Matrix (Fin n) (Fin n) ℤ := (l.map fun e ↦ single e.1 e.2.1 e.2.2).sum

/-- The coefficient of the list at a place. -/
def coef (l : SL n) (a b : Fin n) : ℤ :=
  (l.map fun e ↦ if e.1 = a ∧ e.2.1 = b then e.2.2 else 0).sum

lemma toMat_apply (l : SL n) (a b : Fin n) : toMat l a b = coef l a b := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [toMat, coef, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Matrix.add_apply,
      single_apply]
    exact congrArg _ ih

lemma toMat_nil : toMat ([] : SL n) = 0 := rfl

lemma toMat_cons (e) (l : SL n) : toMat (e :: l) = single e.1 e.2.1 e.2.2 + toMat l := by
  rw [toMat, List.map_cons, List.sum_cons, toMat]

lemma toMat_append (l l' : SL n) : toMat (l ++ l') = toMat l + toMat l' := by
  rw [toMat, List.map_append, List.sum_append, toMat, toMat]

/-- The negative. -/
def negL (l : SL n) : SL n := l.map fun e ↦ (e.1, e.2.1, -e.2.2)

lemma toMat_negL (l : SL n) : toMat (negL l) = -toMat l := by
  ext a b
  rw [Matrix.neg_apply, toMat_apply, toMat_apply]
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [coef, coef, negL, List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      neg_add]
    refine congrArg₂ _ ?_ ih
    split_ifs
    · rfl
    · rfl

/-- The product. -/
def mulS (l l' : SL n) : SL n :=
  l.flatMap fun e ↦ (l'.filter fun f ↦ f.1 = e.2.1).map fun f ↦ (e.1, f.2.1, e.2.2 * f.2.2)

lemma toMat_mulS (l l' : SL n) : toMat (mulS l l') = toMat l * toMat l' := by
  have h (e : Fin n × Fin n × ℤ) : toMat ((l'.filter fun f ↦ f.1 = e.2.1).map fun f ↦
      (e.1, f.2.1, e.2.2 * f.2.2)) = single e.1 e.2.1 e.2.2 * toMat l' := by
    induction l' with
    | nil => rw [toMat_nil, Matrix.mul_zero]; rfl
    | cons f l' ih =>
      rw [toMat_cons, Matrix.mul_add, ← ih]
      by_cases k : f.1 = e.2.1
      · rw [List.filter_cons_of_pos (by simpa using k), List.map_cons, toMat_cons, k,
          single_mul_single_same]
      · rw [List.filter_cons_of_neg (by simpa using k), single_mul_single_of_ne _ _ _ _ (Ne.symm k),
          zero_add]
  induction l with
  | nil => rw [toMat_nil, Matrix.zero_mul]; rfl
  | cons e l ih =>
    rw [toMat_cons, Matrix.add_mul, ← ih, ← h e, ← toMat_append]
    rfl

/-- The check that the matrix of a list vanishes. -/
def isZ (l : SL n) : Bool := l.all fun e ↦ coef l e.1 e.2.1 = 0

lemma toMat_eq_zero {l : SL n} (h : isZ l = true) : toMat l = 0 := by
  ext a b
  rw [toMat_apply, Matrix.zero_apply]
  by_cases k : ∃ e ∈ l, e.1 = a ∧ e.2.1 = b
  · obtain ⟨e, he, rfl, rfl⟩ := k
    simpa using List.all_eq_true.1 h e he
  · push Not at k
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ite_eq_right fun c ↦ k e he c.1 c.2

lemma toMat_eq {l l' : SL n} (h : isZ (l ++ negL l') = true) : toMat l = toMat l' := by
  have := toMat_eq_zero h
  rwa [toMat_append, toMat_negL, ← sub_eq_add_neg, sub_eq_zero] at this

/-- The list of a diagonal matrix. -/
def diagL (d : Fin n → ℤ) : SL n := (List.finRange n).map fun i ↦ (i, i, d i)

lemma toMat_diagL (d : Fin n → ℤ) : toMat (diagL d) = diagonal d := by
  ext a b
  rw [toMat, diagL, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, Matrix.sum_apply,
    diagonal_apply]
  simp only [Function.comp_apply, single_apply]
  split_ifs with h
  · subst h
    simp
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun c ↦ h (c.1.symm.trans c.2)

/-- The bracket of two lists. -/
def lieL (l l' : SL n) : SL n := mulS l l' ++ negL (mulS l' l)

lemma toMat_lieL (l l' : SL n) :
    toMat (lieL l l') = toMat l * toMat l' - toMat l' * toMat l := by
  rw [lieL, toMat_append, toMat_negL, toMat_mulS, toMat_mulS, sub_eq_add_neg]

/-- The multiple of a list. -/
def smulS (c : ℤ) (l : SL n) : SL n := l.map fun e ↦ (e.1, e.2.1, c * e.2.2)

lemma toMat_smulS (c : ℤ) (l : SL n) : toMat (smulS c l) = c • toMat l := by
  induction l with
  | nil => rw [toMat_nil, smul_zero]; rfl
  | cons e l ih =>
    rw [toMat_cons, smul_add, ← ih, smul_single, smul_eq_mul]
    exact toMat_cons (e.1, e.2.1, c * e.2.2) _

end AtlasOfSpheres.Sparse
