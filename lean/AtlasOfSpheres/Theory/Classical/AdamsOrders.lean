/-
Copyright (c) 2026 Alon Amit. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alon Amit, OpenAI ChatGPT
-/
import AtlasOfSpheres.Interface.Values
import Mathlib.Tactic.NormNum.BigOperators

/-!
# The first five values of Adams' function

The denominator of the reduced fraction $`B_{2s}/(4s)` gives `adamsM` in stem $`4s-1`.
The calculation uses the recurrence `sum_bernoulli` at indices nine and eleven.

*Generality.* Mathlib supplies the Bernoulli numbers through index six and the vanishing
at odd indices greater than one. The two remaining evaluations give all five orders.
The existence of a cyclic subgroup of this order in the stable stem is a separate theorem.

*References.* `Interface/Values.lean`, definition `adamsM`, and Mathlib's
`NumberTheory/Bernoulli.lean`, theorem `sum_bernoulli`.
-/

namespace AtlasOfSpheres

open Finset

/-- The recurrence at index nine gives $`B_8=-1/30`. -/
private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h7 := bernoulli_eq_zero_of_odd (n := 7) (by decide) (by decide)
  norm_num [sum_range_succ, Nat.choose, h7, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six] at h
  linarith

/-- The recurrence at index eleven gives $`B_{10}=5/66`. -/
private lemma bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have h7 := bernoulli_eq_zero_of_odd (n := 7) (by decide) (by decide)
  have h9 := bernoulli_eq_zero_of_odd (n := 9) (by decide) (by decide)
  norm_num [sum_range_succ, Nat.choose, h7, h9, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six,
    bernoulli_eight] at h
  linarith

/-- In stem 3, $`B_{2}/4=1/24` has denominator *24*. -/
theorem adamsM_3 : adamsM 3 = 24 := by
  change (bernoulli 2 / (4 * ↑(1 : ℕ) : ℚ)).den = 24
  rw [bernoulli_two]
  decide +kernel

/-- In stem 7, $`B_{4}/8=-1/240` has denominator *240*. -/
theorem adamsM_7 : adamsM 7 = 240 := by
  change (bernoulli 4 / (4 * ↑(2 : ℕ) : ℚ)).den = 240
  rw [bernoulli_four]
  decide +kernel

/-- In stem 11, $`B_{6}/12=1/504` has denominator *504*. -/
theorem adamsM_11 : adamsM 11 = 504 := by
  change (bernoulli 6 / (4 * ↑(3 : ℕ) : ℚ)).den = 504
  rw [bernoulli_six]
  decide +kernel

/-- In stem 15, $`B_{8}/16=-1/480` has denominator *480*. -/
theorem adamsM_15 : adamsM 15 = 480 := by
  change (bernoulli 8 / (4 * ↑(4 : ℕ) : ℚ)).den = 480
  rw [bernoulli_eight]
  decide +kernel

/-- In stem 19, $`B_{10}/20=1/264` has denominator *264*. -/
theorem adamsM_19 : adamsM 19 = 264 := by
  change (bernoulli 10 / (4 * ↑(5 : ℕ) : ℚ)).den = 264
  rw [bernoulli_ten]
  decide +kernel

end AtlasOfSpheres
