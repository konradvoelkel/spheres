import AtlasOfSpheres.Theory.Motivic.SpinCoincidences

/-!
# The coincidence `SL₄ = Spin₆` of split groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the map `msl_in_mspin` of the
atlases of the split groups, beside `SpinCoincidences.lean`.

* `repSix`: the split Clifford algebra of rank `6` acts on `R⁴ ⊕ R⁴`. A vector is an alternating
  matrix `S` of size `4` in the upper right block and minus its dual in the lower left one; the
  quadratic form is the Pfaffian. This is the second exterior power of `R⁴`.
* `slFourSpin`: the isomorphism of functors `SL₄ ≅ Spin₆`, over every commutative ring. The value
  on `g` is the only element of `Spin₆` that acts as `g` on the first and as the inverse transpose
  on the second summand (`apply_slFourSpin`), so conjugation by it moves the vectors as
  `S ↦ g S gᵀ`: the action on the second exterior power.

## Generality

Every commutative ring, also in characteristic `2`. No source was read for this file.
-/

universe u

open CliffordAlgebra Module Matrix CategoryTheory

noncomputable section

namespace AtlasOfSpheres

variable (R : Type u) [CommRing R]

/-! ## `SL₄ = Spin₆` -/

variable {R} in
/-- The alternating matrix with the given entries above the diagonal. -/
def altFour (a b c d e f : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

/-- The matrix of a vector of the split form of rank `6`: an alternating matrix of size `4`, and
minus its dual, off the diagonal. -/
def vecSix : SplitModule R 6 →ₗ[R] Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R where
  toFun v := fromBlocks 0
    (altFour (v.1 ⟨0, by decide⟩) (v.1 ⟨1, by decide⟩) (v.1 ⟨2, by decide⟩)
      (v.2.1 ⟨2, by decide⟩) (-v.2.1 ⟨1, by decide⟩) (v.2.1 ⟨0, by decide⟩))
    (-altFour (v.2.1 ⟨0, by decide⟩) (v.2.1 ⟨1, by decide⟩) (v.2.1 ⟨2, by decide⟩)
      (v.1 ⟨2, by decide⟩) (-v.1 ⟨1, by decide⟩) (v.1 ⟨0, by decide⟩)) 0
  map_add' v w := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [altFour, add_comm]
  map_smul' r v := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [altFour]

variable {R} in
/-- The vector with given coordinates. -/
def mkSix (x₀ x₁ x₂ y₀ y₁ y₂ : R) : SplitModule R 6 := (![x₀, x₁, x₂], ![y₀, y₁, y₂], ![])

/-- The matrix of the vector with given coordinates. -/
lemma vecSix_mk (x₀ x₁ x₂ y₀ y₁ y₂ : R) : vecSix R (mkSix x₀ x₁ x₂ y₀ y₁ y₂) =
    fromBlocks 0 (altFour x₀ x₁ x₂ y₂ (-y₁) y₀) (-altFour y₀ y₁ y₂ x₂ (-x₁) x₀) 0 := rfl

variable {R} in
omit [CommRing R] in
/-- A vector is given by its coordinates. -/
lemma exists_mkSix (v : SplitModule R 6) :
    ∃ x₀ x₁ x₂ y₀ y₁ y₂, v = mkSix x₀ x₁ x₂ y₀ y₁ y₂ := by
  refine ⟨v.1 ⟨0, by decide⟩, v.1 ⟨1, by decide⟩, v.1 ⟨2, by decide⟩, v.2.1 ⟨0, by decide⟩,
    v.2.1 ⟨1, by decide⟩, v.2.1 ⟨2, by decide⟩, Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))⟩
  · change Fin 3 at i
    fin_cases i <;> rfl
  · change Fin 3 at i
    fin_cases i <;> rfl
  · change Fin 0 at i
    exact i.elim0

/-- The split form of rank `6` in coordinates. -/
lemma splitForm_mkSix (x₀ x₁ x₂ y₀ y₁ y₂ : R) :
    splitForm R 6 (mkSix x₀ x₁ x₂ y₀ y₁ y₂) = x₀ * y₀ + x₁ * y₁ + x₂ * y₂ := by
  rw [splitForm_apply]
  refine (congrArg₂ _ (Fin.sum_univ_three (fun i : Fin 3 ↦
    (![x₀, x₁, x₂] : Fin 3 → R) i * (![y₀, y₁, y₂] : Fin 3 → R) i))
    (Finset.sum_of_isEmpty (ι := Fin 0) _)).trans ?_
  simp

/-- An alternating matrix of size `4` times its dual is minus its Pfaffian. -/
lemma altFour_mul_dual (a b c d e f : R) :
    altFour a b c d e f * altFour f (-e) d c (-b) a = -(a * f - b * e + c * d) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altFour, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The representation of the Clifford algebra of rank `6` on two copies of the matrices of
size `4`. -/
def repSix : SplitClifford R 6 →ₐ[R] Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R :=
  CliffordAlgebra.lift _ ⟨vecSix R, fun v ↦ by
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, rfl⟩ := exists_mkSix v
    have h₁ := altFour_mul_dual R x₀ x₁ x₂ y₂ (-y₁) y₀
    have h₂ := altFour_mul_dual R y₀ y₁ y₂ x₂ (-x₁) x₀
    rw [neg_neg] at h₁ h₂
    rw [splitForm_mkSix, Algebra.algebraMap_eq_smul_one, vecSix_mk, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_smul]
    simp only [zero_mul, mul_zero, zero_add, add_zero, mul_neg, neg_mul, h₁, h₂, smul_zero,
      neg_zero]
    refine congrArg₂ (fromBlocks · 0 0 ·) ?_ ?_ <;>
      · simp only [neg_smul, neg_neg]
        refine congrArg (· • (1 : Matrix (Fin 4) (Fin 4) R)) ?_
        ring⟩

/-- The representation on a vector is the matrix of the vector. -/
lemma repSix_ι (v : SplitModule R 6) : repSix R (ι _ v) = vecSix R v :=
  lift_ι_apply _ _ v

/-- A matrix of size `4` as the upper block. -/
def topBlock : Matrix (Fin 4) (Fin 4) R →ₗ[R] Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R where
  toFun a := fromBlocks a 0 0 0
  map_add' a b := by simp [fromBlocks_add]
  map_smul' r a := by simp [fromBlocks_smul]

/-- A matrix of size `4` as the lower block. -/
def bottomBlock : Matrix (Fin 4) (Fin 4) R →ₗ[R] Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R where
  toFun a := fromBlocks 0 0 0 a
  map_add' a b := by simp [fromBlocks_add]
  map_smul' r a := by simp [fromBlocks_smul]

/-- The matrix units of the first column of the upper block, from the one in the corner. -/
lemma six_top_col (i : Fin 4) : ∃ v w,
    vecSix R v * vecSix R w * fromBlocks (Matrix.single 0 0 1) 0 0 0 =
    (fromBlocks (Matrix.single i 0 1) 0 0 0 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R) := by
  fin_cases i
  · refine ⟨mkSix 1 0 0 1 0 0, mkSix 1 0 0 1 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 0 0 0 (-1) 0, mkSix 0 0 0 0 0 1, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 0 0 1 0 0, mkSix 0 0 0 0 0 1, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 0 0 (-1) 0 0, mkSix 0 0 0 0 1 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]

/-- The matrix units of the first row of the upper block, from the one in the corner. -/
lemma six_top_row (i : Fin 4) : ∃ v w,
    fromBlocks (Matrix.single 0 0 1) 0 0 0 * (vecSix R v * vecSix R w) =
    (fromBlocks (Matrix.single 0 i 1) 0 0 0 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R) := by
  fin_cases i
  · refine ⟨mkSix 1 0 0 1 0 0, mkSix 1 0 0 1 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 1 0 0 0 0, mkSix 0 0 1 0 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix (-1) 0 0 0 0 0, mkSix 0 0 1 0 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 1 0 0 0 0 0, mkSix 0 1 0 0 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks · 0 0 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]

/-- The matrix units of the first column of the lower block, from the one in the corner. -/
lemma six_bottom_col (i : Fin 4) : ∃ v w,
    vecSix R v * vecSix R w * fromBlocks 0 0 0 (Matrix.single 0 0 1) =
    (fromBlocks 0 0 0 (Matrix.single i 0 1) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R) := by
  fin_cases i
  · refine ⟨mkSix 1 0 0 1 0 0, mkSix 1 0 0 1 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 (-1) 0 0 0 0, mkSix 0 0 1 0 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 1 0 0 0 0 0, mkSix 0 0 1 0 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix (-1) 0 0 0 0 0, mkSix 0 1 0 0 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]

/-- The matrix units of the first row of the lower block, from the one in the corner. -/
lemma six_bottom_row (i : Fin 4) : ∃ v w,
    fromBlocks 0 0 0 (Matrix.single 0 0 1) * (vecSix R v * vecSix R w) =
    (fromBlocks 0 0 0 (Matrix.single 0 i 1) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R) := by
  fin_cases i
  · refine ⟨mkSix 1 0 0 1 0 0, mkSix 1 0 0 1 0 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 0 0 0 1 0, mkSix 0 0 0 0 0 1, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 0 0 (-1) 0 0, mkSix 0 0 0 0 0 1, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkSix 0 0 0 1 0 0, mkSix 0 0 0 0 1 0, ?_⟩
    simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
    refine congrArg (fromBlocks 0 0 0 ·) ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Matrix.single_apply]

/-- The matrix unit in the corner of the upper block. -/
lemma six_top_corner : vecSix R (mkSix 1 0 0 0 0 0) * vecSix R (mkSix 0 1 0 0 0 0) *
    (vecSix R (mkSix 0 0 1 0 0 0) * vecSix R (mkSix 0 0 0 1 0 0)) *
    (vecSix R (mkSix 0 0 0 0 0 1) * vecSix R (mkSix 0 0 0 0 1 0)) =
    fromBlocks (Matrix.single 0 0 1) 0 0 0 := by
  simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Fin.sum_univ_four]

/-- The matrix unit in the corner of the lower block. -/
lemma six_bottom_corner : vecSix R (mkSix 0 0 0 1 0 0) * vecSix R (mkSix 1 0 0 0 0 0) *
    (vecSix R (mkSix 0 0 0 0 1 0) * vecSix R (mkSix 0 1 0 0 0 0)) *
    (vecSix R (mkSix 0 0 0 0 0 1) * vecSix R (mkSix 0 0 1 0 0 0)) =
    fromBlocks 0 0 0 (Matrix.single 0 0 1) := by
  simp only [vecSix_mk, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
  congr 1 <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [altFour, Matrix.mul_apply, Fin.sum_univ_four]

/-- Every matrix in the upper block is the value of an even element. -/
lemma six_top_mem (a : Matrix (Fin 4) (Fin 4) R) : fromBlocks a 0 0 0 ∈ evenValues (repSix R) := by
  have key (v w) : vecSix R v * vecSix R w ∈ evenValues (repSix R) := by
    simpa only [repSix_ι] using vec_mul_vec_mem (φ := repSix R) v w
  have m₀ := mul_mem_evenValues (mul_mem_evenValues
    (key (mkSix 1 0 0 0 0 0) (mkSix 0 1 0 0 0 0))
    (key (mkSix 0 0 1 0 0 0) (mkSix 0 0 0 1 0 0)))
    (key (mkSix 0 0 0 0 0 1) (mkSix 0 0 0 0 1 0))
  rw [six_top_corner] at m₀
  let S := (evenValues (repSix R)).comap (topBlock R)
  have hS (a b) (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
    have := mul_mem_evenValues ha hb
    simpa [S, topBlock, fromBlocks_multiply] using this
  change a ∈ S
  rw [Matrix.matrix_eq_sum_single a]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ single_mem_of_corner hS (i₀ := 0) ?_ ?_ _
  · obtain ⟨v, w, h⟩ := six_top_col R i
    change fromBlocks (Matrix.single i 0 1) 0 0 0 ∈ evenValues (repSix R)
    rw [← h]
    exact mul_mem_evenValues (key v w) m₀
  · obtain ⟨v, w, h⟩ := six_top_row R j
    change fromBlocks (Matrix.single 0 j 1) 0 0 0 ∈ evenValues (repSix R)
    rw [← h]
    exact mul_mem_evenValues m₀ (key v w)

/-- Every matrix in the lower block is the value of an even element. -/
lemma six_bottom_mem (a : Matrix (Fin 4) (Fin 4) R) :
    fromBlocks 0 0 0 a ∈ evenValues (repSix R) := by
  have key (v w) : vecSix R v * vecSix R w ∈ evenValues (repSix R) := by
    simpa only [repSix_ι] using vec_mul_vec_mem (φ := repSix R) v w
  have m₀ := mul_mem_evenValues (mul_mem_evenValues
    (key (mkSix 0 0 0 1 0 0) (mkSix 1 0 0 0 0 0))
    (key (mkSix 0 0 0 0 1 0) (mkSix 0 1 0 0 0 0)))
    (key (mkSix 0 0 0 0 0 1) (mkSix 0 0 1 0 0 0))
  rw [six_bottom_corner] at m₀
  let S := (evenValues (repSix R)).comap (bottomBlock R)
  have hS (a b) (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
    have := mul_mem_evenValues ha hb
    simpa [S, bottomBlock, fromBlocks_multiply] using this
  change a ∈ S
  rw [Matrix.matrix_eq_sum_single a]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ single_mem_of_corner hS (i₀ := 0) ?_ ?_ _
  · obtain ⟨v, w, h⟩ := six_bottom_col R i
    change fromBlocks 0 0 0 (Matrix.single i 0 1) ∈ evenValues (repSix R)
    rw [← h]
    exact mul_mem_evenValues (key v w) m₀
  · obtain ⟨v, w, h⟩ := six_bottom_row R j
    change fromBlocks 0 0 0 (Matrix.single 0 j 1) ∈ evenValues (repSix R)
    rw [← h]
    exact mul_mem_evenValues m₀ (key v w)

/-- The representation is onto. -/
lemma repSix_surjective : Function.Surjective (repSix R) := by
  intro a
  have he : vecSix R (mkSix 1 0 0 1 0 0) * vecSix R (mkSix 1 0 0 1 0 0) = 1 := by
    rw [← repSix_ι, ← map_mul, ι_sq_scalar, splitForm_mkSix]
    simp
  have hm {b} (hb : b ∈ evenValues (repSix R)) : b ∈ (repSix R).range := by
    obtain ⟨x, -, hx⟩ := hb
    exact ⟨x, hx⟩
  have h : a = fromBlocks a.toBlocks₁₁ 0 0 0 + fromBlocks 0 0 0 a.toBlocks₂₂ +
      fromBlocks 0 a.toBlocks₁₂ a.toBlocks₂₁ 0 * vecSix R (mkSix 1 0 0 1 0 0) *
        vecSix R (mkSix 1 0 0 1 0 0) := by
    rw [mul_assoc, he, mul_one, fromBlocks_add, fromBlocks_add]
    simp [fromBlocks_toBlocks]
  change a ∈ (repSix R).range
  rw [h]
  refine add_mem (add_mem (hm (six_top_mem R _)) (hm (six_bottom_mem R _)))
    (mul_mem ?_ ⟨ι _ _, repSix_ι R _⟩)
  rw [vecSix_mk, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  have := add_mem (hm (six_top_mem R (a.toBlocks₁₂ * -altFour 1 0 0 0 (-0) 1)))
    (hm (six_bottom_mem R (a.toBlocks₂₁ * altFour 1 0 0 0 (-0) 1)))
  simpa only [fromBlocks_add, zero_add, add_zero] using this

/-- The representation is injective. -/
lemma repSix_injective : Function.Injective (repSix R) :=
  injective_of_surjective_clifford _ (repSix_surjective R) (by intro _; simp [finrank_matrix])

/-- The value of an even element has no block off the diagonal. -/
lemma repSix_even_blocks {x : SplitClifford R 6} (hx : x ∈ evenOdd (splitForm R 6) 0) :
    ∃ a d, repSix R x = fromBlocks a 0 0 d := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    refine ⟨r • 1, r • 1, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]
    simp
  | add x y _ _ hx hy =>
    obtain ⟨a, d, h⟩ := hx
    obtain ⟨a', d', h'⟩ := hy
    exact ⟨a + a', d + d', by rw [map_add, h, h', fromBlocks_add, add_zero]⟩
  | ι_mul_ι_mul v w x _ hx =>
    obtain ⟨a, d, h⟩ := hx
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, rfl⟩ := exists_mkSix v
    obtain ⟨x₀', x₁', x₂', y₀', y₁', y₂', rfl⟩ := exists_mkSix w
    rw [map_mul, map_mul, repSix_ι, repSix_ι, h, vecSix_mk, vecSix_mk, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    exact ⟨_, _, rfl⟩

/-- The transpose of an alternating matrix is its negative. -/
lemma altFour_transpose (a b c d e f : R) : (altFour a b c d e f)ᵀ = -altFour a b c d e f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altFour]

/-- The symplectic adjoint in blocks. -/
lemma adjSymp_fromBlocks (l : Type) [Fintype l] [DecidableEq l] (a b c d : Matrix l l R) :
    adjSymp R l (fromBlocks a b c d) = fromBlocks dᵀ (-bᵀ) (-cᵀ) aᵀ := by
  simp [adjSymp, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

/-- On even elements the reversal becomes the symplectic adjoint. -/
lemma repSix_reverse {x : SplitClifford R 6} (hx : x ∈ evenOdd (splitForm R 6) 0) :
    repSix R (reverse x) = adjSymp R (Fin 4) (repSix R x) :=
  apply_reverse_of_anti _ (adjSymp_one R _) (adjSymp_mul R _) (ε := 1) (one_mul 1)
    (fun v ↦ by
      obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, rfl⟩ := exists_mkSix v
      rw [repSix_ι, vecSix_mk, adjSymp_fromBlocks, transpose_neg, altFour_transpose,
        altFour_transpose, one_smul]
      simp) hx

/-- A congruence `g S gᵀ` of an alternating matrix is alternating. -/
lemma altFour_congr (g : Matrix (Fin 4) (Fin 4) R) (a b c d e f : R) :
    let S := g * altFour a b c d e f * gᵀ
    altFour (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) = S := by
  intro S
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, altFour, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The determinant of a matrix of size `4`, expanded. -/
lemma det_four (g : Matrix (Fin 4) (Fin 4) R) : g.det =
    (g 0 0 * g 1 1 - g 0 1 * g 1 0) * (g 2 2 * g 3 3 - g 2 3 * g 3 2) -
    (g 0 0 * g 1 2 - g 0 2 * g 1 0) * (g 2 1 * g 3 3 - g 2 3 * g 3 1) +
    (g 0 0 * g 1 3 - g 0 3 * g 1 0) * (g 2 1 * g 3 2 - g 2 2 * g 3 1) +
    (g 0 1 * g 1 2 - g 0 2 * g 1 1) * (g 2 0 * g 3 3 - g 2 3 * g 3 0) -
    (g 0 1 * g 1 3 - g 0 3 * g 1 1) * (g 2 0 * g 3 2 - g 2 2 * g 3 0) +
    (g 0 2 * g 1 3 - g 0 3 * g 1 2) * (g 2 0 * g 3 1 - g 2 1 * g 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix_apply]
  ring

/-- An entry of a congruence, through the minors of size `2`. -/
lemma altFour_congr_apply (g : Matrix (Fin 4) (Fin 4) R) (a b c d e f : R) (i j : Fin 4) :
    (g * altFour a b c d e f * gᵀ) i j =
      a * (g i 0 * g j 1 - g i 1 * g j 0) + b * (g i 0 * g j 2 - g i 2 * g j 0) +
      c * (g i 0 * g j 3 - g i 3 * g j 0) + d * (g i 1 * g j 2 - g i 2 * g j 1) +
      e * (g i 1 * g j 3 - g i 3 * g j 1) + f * (g i 2 * g j 3 - g i 3 * g j 2) := by
  simp [altFour, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- The dual of the congruence `g S gᵀ`: `gᵀ (g S gᵀ)* g = det g • S*`. -/
lemma altFour_dual_congr (g : Matrix (Fin 4) (Fin 4) R) (a b c d e f : R) :
    let S := g * altFour a b c d e f * gᵀ
    gᵀ * altFour (S 2 3) (-S 1 3) (S 1 2) (S 0 3) (-S 0 2) (S 0 1) * g =
      g.det • altFour f (-e) d c (-b) a := by
  intro S
  have hs : g.det • altFour f (-e) d c (-b) a = altFour (g.det * f) (g.det * -e) (g.det * d)
      (g.det * c) (g.det * -b) (g.det * a) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [altFour]
  have h := altFour_congr R gᵀ (S 2 3) (-S 1 3) (S 1 2) (S 0 3) (-S 0 2) (S 0 1)
  rw [transpose_transpose] at h
  have e (i j) := altFour_congr_apply R gᵀ (S 2 3) (-S 1 3) (S 1 2) (S 0 3) (-S 0 2) (S 0 1) i j
  rw [transpose_transpose] at e
  rw [hs, ← h]
  simp only [e]
  simp only [transpose_apply, S, altFour_congr_apply, det_four]
  congr 1 <;> ring

/-- The Pfaffian of the congruence `g S gᵀ`. -/
lemma altFour_pf_congr (g : Matrix (Fin 4) (Fin 4) R) (a b c d e f : R) :
    let S := g * altFour a b c d e f * gᵀ
    S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2 = g.det * (a * f - b * e + c * d) := by
  intro S
  simp only [S, altFour_congr_apply, det_four]
  ring

/-- `SL₄` on the sum of its standard representation and the dual. -/
def slFourRep : SpecialLinearGroup (Fin 4) R →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R where
  toFun g := fromBlocks g.val 0 0 (g⁻¹).valᵀ
  map_one' := by simp
  map_mul' g h := by
    rw [fromBlocks_multiply, _root_.mul_inv_rev]
    simp [transpose_mul]

/-- `SL₄` on the sum of its standard representation and the dual lifts to `Spin₆`. -/
lemma dataSix : SpinLiftData (repSix R) (slFourRep R) where
  even_inj x _ h := repSix_injective R (h.trans (map_zero _).symm)
  odd_inj x _ h := repSix_injective R (h.trans (map_zero _).symm)
  exists_even g := by
    obtain ⟨x, hx, h⟩ := six_top_mem R g.val
    obtain ⟨y, hy, h'⟩ := six_bottom_mem R (g⁻¹).valᵀ
    refine ⟨x + y, add_mem hx hy, ?_⟩
    rw [map_add]
    refine (congrArg₂ (· + ·) h h').trans ?_
    simp [slFourRep, fromBlocks_add]
  normalizes g v := by
    obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, rfl⟩ := exists_mkSix v
    let S := g.val * altFour x₀ x₁ x₂ y₂ (-y₁) y₀ * g.valᵀ
    have hS : altFour (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) = S :=
      altFour_congr R _ _ _ _ _ _ _
    have hd := altFour_dual_congr R g.val x₀ x₁ x₂ y₂ (-y₁) y₀
    rw [g.property, one_smul, neg_neg] at hd
    have h₁ : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have h₂ : (g⁻¹).valᵀ * g.valᵀ = 1 := by rw [← transpose_mul, h₁, transpose_one]
    have h₃ : g.valᵀ * (g⁻¹).valᵀ = 1 := by
      rw [← transpose_mul, show (g⁻¹).val * g.val = 1 from congrArg Subtype.val (inv_mul_cancel g),
        transpose_one]
    refine ⟨mkSix (S 0 1) (S 0 2) (S 0 3) (S 2 3) (-S 1 3) (S 1 2), ?_⟩
    rw [repSix_ι, repSix_ι, vecSix_mk, vecSix_mk, neg_neg, hS]
    change fromBlocks _ _ _ _ * _ = _ * fromBlocks _ _ _ _
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_zero]
    refine congrArg₂ (fun b c : Matrix (Fin 4) (Fin 4) R ↦ fromBlocks 0 b c 0) ?_ (congrArg _ ?_)
    · rw [mul_assoc, h₃, mul_one]
    · rw [← hd, ← mul_assoc, ← mul_assoc, h₂, one_mul]
  reverse_eq g x hx h := by
    rw [repSix_reverse R hx, h]
    change adjSymp R _ (fromBlocks _ _ _ _) = fromBlocks _ _ _ _
    rw [adjSymp_fromBlocks, inv_inv]
    simp

/-- The representation of `SL₄` on two blocks is injective. -/
lemma slFourRep_injective : Function.Injective (slFourRep R) := fun _ _ h ↦
  Subtype.ext (fromBlocks_inj.1 h).1

/-- The lift is an isomorphism. The determinant of the upper block of an element of `Spin₆` is `1`
because it preserves the quadratic form, the Pfaffian. -/
lemma bijective_spinSix : Function.Bijective (dataSix R).spinLift := by
  refine (dataSix R).spinLift_bijective (slFourRep_injective R) fun u ↦ ?_
  have h := apply_mul_apply_reverse (φ := repSix R) u
  rw [repSix_reverse R u.property.1] at h
  obtain ⟨w, hw⟩ := u.property.2.1 (mkSix 1 0 0 1 0 0)
  have hw' := congrArg (repSix R) hw
  obtain ⟨a, d, had⟩ := repSix_even_blocks R u.property.1
  obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, rfl⟩ := exists_mkSix w
  rw [map_mul, map_mul, had, repSix_ι, repSix_ι, vecSix_mk, vecSix_mk, fromBlocks_multiply,
    fromBlocks_multiply] at hw'
  rw [had, adjSymp_fromBlocks, fromBlocks_multiply, ← fromBlocks_one] at h
  obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 h
  simp only [mul_zero, neg_zero, add_zero, zero_add, transpose_zero] at h₁ h₂
  have hS := (fromBlocks_inj.1 hw').2.1
  simp only [mul_zero, add_zero, zero_add] at hS
  have h₂' : d * aᵀ = 1 := h₂
  have hS' : a * altFour 1 0 0 0 (-0) 1 * aᵀ = altFour x₀ x₁ x₂ y₂ (-y₁) y₀ := by
    rw [hS, mul_assoc, h₂', mul_one]
  have hq : x₀ * y₀ + x₁ * y₁ + x₂ * y₂ = 1 := by
    have e₁ : ι (splitForm R 6) (mkSix x₀ x₁ x₂ y₀ y₁ y₂) *
        ι (splitForm R 6) (mkSix x₀ x₁ x₂ y₀ y₁ y₂) = 1 := by
      have e₂ : ι (splitForm R 6) (mkSix 1 0 0 1 0 0) * ι (splitForm R 6) (mkSix 1 0 0 1 0 0) =
          1 := by
        rw [ι_sq_scalar, splitForm_mkSix]
        simp
      have e₃ : ι (splitForm R 6) (mkSix x₀ x₁ x₂ y₀ y₁ y₂) *
          ι (splitForm R 6) (mkSix x₀ x₁ x₂ y₀ y₁ y₂) *
            ((u : (SplitClifford R 6)ˣ) : SplitClifford R 6) =
          ((u : (SplitClifford R 6)ˣ) : SplitClifford R 6) := by
        rw [mul_assoc, ← hw, ← mul_assoc, ← hw, mul_assoc, e₂, mul_one]
      have e₅ := congrArg (· * ((u : (SplitClifford R 6)ˣ)⁻¹ : (SplitClifford R 6)ˣ).val) e₃
      simpa only [mul_assoc, Units.mul_inv, mul_one] using e₅
    rw [ι_sq_scalar, splitForm_mkSix] at e₁
    have e₄ := congrArg (repSix R) e₁
    rw [AlgHom.commutes, map_one, Algebra.algebraMap_eq_smul_one] at e₄
    simpa using congrFun (congrFun e₄ (.inl 0)) (.inl 0)
  have hdet : a.det = 1 := by
    have := altFour_pf_congr R a 1 0 0 0 (-0) 1
    simp only [hS'] at this
    exact (by simpa [altFour] using this.symm : a.det = _).trans hq
  let g : SpecialLinearGroup (Fin 4) R := ⟨a, hdet⟩
  refine ⟨g, ?_⟩
  rw [had]
  refine congrArg (fromBlocks a 0 0 ·) ?_
  have h₃ : (g⁻¹).valᵀ * aᵀ = 1 := by
    rw [← transpose_mul]
    exact (congrArg transpose (congrArg Subtype.val (mul_inv_cancel g))).trans transpose_one
  have h₄ : aᵀ * d = 1 := mul_eq_one_comm.1 h₂'
  calc (g⁻¹).valᵀ = (g⁻¹).valᵀ * (aᵀ * d) := by rw [h₄, mul_one]
    _ = d := by rw [← mul_assoc, h₃, one_mul]

variable {R} in
/-- The representation is natural in the ring. -/
lemma repSix_cliffordMap {A : Type u} [CommRing A] (f : R →+* A) (x : SplitClifford R 6) :
    repSix A (cliffordMap 6 f x) = f.mapMatrix (repSix R x) := by
  refine DFunLike.congr_fun (clifford_ringHom_ext 6
    (g := (repSix A).toRingHom.comp (cliffordMap 6 f))
    (h := f.mapMatrix.comp (repSix R).toRingHom) (fun r ↦ ?_) fun v ↦ ?_) x
  · change repSix A (cliffordMap 6 f (algebraMap R _ r)) = f.mapMatrix (repSix R (algebraMap R _ r))
    rw [cliffordMap_algebraMap, AlgHom.commutes, AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite f]
  · obtain ⟨x₀, x₁, x₂, y₀, y₁, y₂, rfl⟩ := exists_mkSix v
    change repSix A (cliffordMap 6 f (ι _ (mkSix x₀ x₁ x₂ y₀ y₁ y₂))) =
      f.mapMatrix (repSix R (ι _ (mkSix x₀ x₁ x₂ y₀ y₁ y₂)))
    have h : splitModuleMap 6 f (mkSix x₀ x₁ x₂ y₀ y₁ y₂) =
        mkSix (f x₀) (f x₁) (f x₂) (f y₀) (f y₁) (f y₂) := by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      · change Fin 3 at i
        fin_cases i <;> rfl
      · change Fin 3 at i
        fin_cases i <;> rfl
      · change Fin 0 at i
        exact i.elim0
    rw [cliffordMap_ι, repSix_ι, repSix_ι, h, vecSix_mk, vecSix_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [altFour]

/-- *The isomorphism `SL₄ ≅ Spin₆`* of split groups, as functors on commutative rings. -/
def slFourSpin : slFunctor.{u} (Fin 4) ≅ spinFunctor.{u} 6 :=
  NatIso.ofComponents (fun R ↦ (MulEquiv.ofBijective _ (bijective_spinSix R)).toGrpIso)
    fun {R A} f ↦ by
      ext g : 2
      refine (dataSix A).splitSpin_ext ?_
      refine ((dataSix A).apply_spinLift _).trans ?_
      refine Eq.trans ?_ (repSix_cliffordMap f.hom _).symm
      refine Eq.trans ?_ (congrArg f.hom.mapMatrix ((dataSix R).apply_spinLift g)).symm
      change fromBlocks _ _ _ _ = (fromBlocks _ _ _ _).map f.hom
      rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      refine congrArg (fromBlocks _ 0 0 ·) ?_
      exact congrArg transpose (congrArg Subtype.val
        (map_inv (SpecialLinearGroup.map (n := Fin 4) f.hom) g).symm)

/-- The element of `Spin₆` that belongs to `g` acts as `g` and as its inverse transpose. -/
lemma apply_slFourSpin (g : SpecialLinearGroup (Fin 4) R) :
    repSix R ((splitSpin R 6).subtype ((slFourSpin.hom.app (.of R)).hom g)) =
      fromBlocks g.1 0 0 (g⁻¹).1ᵀ :=
  (dataSix R).apply_spinLift g

end AtlasOfSpheres

end
