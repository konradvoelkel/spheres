import AtlasOfSpheres.Theory.Motivic.SplitClifford
import AtlasOfSpheres.Theory.Motivic.MotivicStableGroups

/-!
# The coincidences `SL₂ = Spin₃` and `Sp₄ = Spin₅` of split groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the maps `msl_in_mspin` and
`msp_in_mspin` of the atlases of the split groups. The case `SL₄ = Spin₆` is in
`SpinCoincidenceSix.lean`.

* `repThree`: the split Clifford algebra of rank `3` acts on `R²`; the vector `(x, y, z)` is the
  matrix `[[z, x], [y, -z]]` of trace `0`, with square `xy + z²`.
* `repFive`: the split Clifford algebra of rank `5` acts on `R⁴`; the vectors are the matrices `M`
  for which `J M` is alternating and a block has trace `0`, with `J` the matrix of the symplectic
  form.
* `slTwoSpin`, `spFourSpin`: the isomorphisms of functors `SL₂ ≅ Spin₃` and `Sp₄ ≅ Spin₅`, over
  every commutative ring. The value on `g` is the only element of `Spin` that acts as `g`
  (`apply_slTwoSpin`, `apply_spFourSpin`), so conjugation by it moves the vectors as `M ↦ g M g⁻¹`.

## Generality

Every commutative ring, also in characteristic `2`. No source was read for this file.
-/

universe u

open CliffordAlgebra Module Matrix CategoryTheory

noncomputable section

namespace AtlasOfSpheres

variable (R : Type u) [CommRing R]

/-! ## `SL₂ = Spin₃` -/

/-- The matrix of trace `0` of a vector of the split form of rank `3`. -/
def vecThree : SplitModule R 3 →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun v := !![v.2.2 ⟨0, by decide⟩, v.1 ⟨0, by decide⟩; v.2.1 ⟨0, by decide⟩,
    -v.2.2 ⟨0, by decide⟩]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The split form of rank `3`, written out. -/
lemma splitForm_three (v : SplitModule R 3) : splitForm R 3 v =
    v.1 ⟨0, by decide⟩ * v.2.1 ⟨0, by decide⟩ + v.2.2 ⟨0, by decide⟩ * v.2.2 ⟨0, by decide⟩ := by
  rw [splitForm_apply]
  exact congrArg₂ _ (Fin.sum_univ_one (fun i : Fin 1 ↦ v.1 i * v.2.1 i))
    (Fin.sum_univ_one (fun i : Fin 1 ↦ v.2.2 i * v.2.2 i))

/-- The representation of the Clifford algebra of rank `3` on matrices of size `2`. -/
def repThree : SplitClifford R 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  CliffordAlgebra.lift _ ⟨vecThree R, fun v ↦ by
    rw [splitForm_three, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecThree, Matrix.mul_apply] <;> ring⟩

/-- The representation on a vector is the matrix of the vector. -/
lemma repThree_ι (v : SplitModule R 3) : repThree R (ι _ v) = vecThree R v :=
  lift_ι_apply _ _ v

variable {R} in
/-- The vector with given coordinates. -/
def mkThree (x y z : R) : SplitModule R 3 := (![x], ![y], ![z])

lemma vecThree_mk (x y z : R) : vecThree R (mkThree x y z) = !![z, x; y, -z] := rfl

/-- Every matrix is the value of an even element. -/
lemma repThree_even (a : Matrix (Fin 2) (Fin 2) R) :
    ∃ x ∈ evenOdd (splitForm R 3) 0, repThree R x = a := by
  have key (v w) : vecThree R v * vecThree R w ∈ evenValues (repThree R) := by
    simpa only [repThree_ι] using vec_mul_vec_mem (φ := repThree R) v w
  have h : a = a 0 0 • (vecThree R (mkThree 1 0 0) * vecThree R (mkThree 0 1 0)) +
      a 1 1 • (vecThree R (mkThree 0 1 0) * vecThree R (mkThree 1 0 0)) +
      a 0 1 • (vecThree R (mkThree 0 0 1) * vecThree R (mkThree 1 0 0)) +
      a 1 0 • (vecThree R (mkThree 0 1 0) * vecThree R (mkThree 0 0 1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecThree_mk]
  rw [h]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (key _ _))
    (Submodule.smul_mem _ _ (key _ _))) (Submodule.smul_mem _ _ (key _ _)))
    (Submodule.smul_mem _ _ (key _ _))

/-- The split form of rank `3` in coordinates. -/
lemma splitForm_mkThree (x y z : R) : splitForm R 3 (mkThree x y z) = x * y + z * z :=
  splitForm_three R _

/-- Every matrix is the value of an odd element. -/
lemma repThree_odd (a : Matrix (Fin 2) (Fin 2) R) :
    ∃ x ∈ evenOdd (splitForm R 3) 1, repThree R x = a :=
  exists_odd_of_even (e := mkThree 0 0 1) (by simp [splitForm_mkThree]) (repThree_even R _)

/-- The adjugate of a matrix of size `2`, as a linear map. -/
def adjTwo : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun a := !![a 1 1, -a 0 1; -a 1 0, a 0 0]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- On even elements the reversal becomes the adjugate. -/
lemma repThree_reverse {x : SplitClifford R 3} (hx : x ∈ evenOdd (splitForm R 3) 0) :
    repThree R (reverse x) = adjTwo R (repThree R x) := by
  refine apply_reverse_of_anti (adjTwo R) ?_ (fun a b ↦ ?_) (ε := -1) (by ring) (fun v ↦ ?_) hx
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adjTwo]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [adjTwo, Matrix.mul_apply] <;> ring
  · rw [repThree_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjTwo, vecThree]

/-- The standard representation of `SL₂` lifts to `Spin₃`. -/
lemma dataThree : SpinLiftData (repThree R)
    (SpecialLinearGroup.coeMonoidHom : SpecialLinearGroup (Fin 2) R →* _) where
  even_inj _ := eq_zero_of_even _ (repThree_even R) (repThree_odd R)
    (by intro _; simp [finrank_matrix])
  odd_inj _ := eq_zero_of_odd _ (repThree_even R) (repThree_odd R)
    (by intro _; simp [finrank_matrix])
  exists_even g := repThree_even R _
  normalizes g v := by
    have hd : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.property
    let N := g.val * vecThree R v * adjTwo R g.val
    refine ⟨mkThree (N 0 1) (N 1 0) (N 0 0), ?_⟩
    have hN : vecThree R (mkThree (N 0 1) (N 1 0) (N 0 0)) = N := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N, vecThree, mkThree, adjTwo, Matrix.mul_apply]
      ring
    have hg : adjTwo R g.val * g.val = 1 := by
      rw [show adjTwo R g.val = g.val.adjugate from (Matrix.adjugate_fin_two g.val).symm,
        Matrix.adjugate_mul, g.property, one_smul]
    rw [repThree_ι, repThree_ι, hN, SpecialLinearGroup.coeMonoidHom_apply, mul_assoc _ _ g.val, hg,
      mul_one]
  reverse_eq g x hx h := by
    rw [repThree_reverse R hx, h]
    exact (Matrix.adjugate_fin_two g.val).symm

/-- The lift `SL₂(R) ⟶ Spin₃(R)` is bijective. -/
lemma bijective_spinThree : Function.Bijective (dataThree R).spinLift := by
  refine (dataThree R).spinLift_bijective SpecialLinearGroup.coeMonoidHom_injective fun u ↦ ?_
  have h := apply_mul_apply_reverse (repThree R) u
  rw [repThree_reverse R u.property.1] at h
  have h₀ := congrFun (congrFun h 0) 0
  refine ⟨⟨repThree R _, ?_⟩, rfl⟩
  rw [Matrix.det_fin_two]
  simpa [adjTwo, Matrix.mul_apply, sub_eq_add_neg] using h₀

/-! ## `Sp₄ = Spin₅` -/

/-- The matrix of a vector of the split form of rank `5`. -/
def vecFive : SplitModule R 5 →ₗ[R] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R where
  toFun v := fromBlocks
    !![v.2.2 ⟨0, by decide⟩, v.1 ⟨0, by decide⟩; v.2.1 ⟨0, by decide⟩, -v.2.2 ⟨0, by decide⟩]
    !![0, v.1 ⟨1, by decide⟩; -v.1 ⟨1, by decide⟩, 0]
    !![0, -v.2.1 ⟨1, by decide⟩; v.2.1 ⟨1, by decide⟩, 0]
    !![v.2.2 ⟨0, by decide⟩, v.2.1 ⟨0, by decide⟩; v.1 ⟨0, by decide⟩, -v.2.2 ⟨0, by decide⟩]
  map_add' v w := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r v := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

/-- The split form of rank `5`, written out. -/
lemma splitForm_five (v : SplitModule R 5) : splitForm R 5 v =
    v.1 ⟨0, by decide⟩ * v.2.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩ * v.2.1 ⟨1, by decide⟩ +
      v.2.2 ⟨0, by decide⟩ * v.2.2 ⟨0, by decide⟩ := by
  rw [splitForm_apply]
  exact congrArg₂ _ (Fin.sum_univ_two (fun i : Fin 2 ↦ v.1 i * v.2.1 i))
    (Fin.sum_univ_one (fun i : Fin 1 ↦ v.2.2 i * v.2.2 i))

/-- The representation of the Clifford algebra of rank `5` on matrices of size `4`. -/
def repFive : SplitClifford R 5 →ₐ[R] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  CliffordAlgebra.lift _ ⟨vecFive R, fun v ↦ by
    rw [splitForm_five, Algebra.algebraMap_eq_smul_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [vecFive, Matrix.mul_apply] <;> ring⟩

/-- The representation on a vector is the matrix of the vector. -/
lemma repFive_ι (v : SplitModule R 5) : repFive R (ι _ v) = vecFive R v :=
  lift_ι_apply _ _ v

variable {R} in
/-- The vector with given coordinates. -/
def mkFive (x₀ x₁ y₀ y₁ z : R) : SplitModule R 5 := (![x₀, x₁], ![y₀, y₁], ![z])

/-- The matrix of the vector with given coordinates. -/
lemma vecFive_mk (x₀ x₁ y₀ y₁ z : R) : vecFive R (mkFive x₀ x₁ y₀ y₁ z) = fromBlocks
    !![z, x₀; y₀, -z] !![0, x₁; -x₁, 0] !![0, -y₁; y₁, 0] !![z, y₀; x₀, -z] := rfl

/-- The split form of rank `5` in coordinates. -/
lemma splitForm_mkFive (x₀ x₁ y₀ y₁ z : R) :
    splitForm R 5 (mkFive x₀ x₁ y₀ y₁ z) = x₀ * y₀ + x₁ * y₁ + z * z :=
  splitForm_five R _

/-- The matrix units of the first column, from the one in the corner. -/
lemma five_col : ∀ i, ∃ v w, vecFive R v * vecFive R w * Matrix.single (.inl 0) (.inl 0) 1 =
    Matrix.single i (.inl 0) 1 := by
  rintro (i | i) <;> fin_cases i
  · refine ⟨mkFive 0 0 0 0 1, mkFive 0 0 0 0 1, ?_⟩
    rw [vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkFive 0 0 1 0 0, mkFive 0 0 0 0 1, ?_⟩
    rw [vecFive_mk, vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkFive 0 0 1 0 0, mkFive 0 0 0 1 0, ?_⟩
    rw [vecFive_mk, vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkFive 0 0 0 1 0, mkFive 0 0 0 0 1, ?_⟩
    rw [vecFive_mk, vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]

/-- The matrix units of the first row, from the one in the corner. -/
lemma five_row : ∀ i, ∃ v w, Matrix.single (.inl 0) (.inl 0) 1 * (vecFive R v * vecFive R w) =
    Matrix.single (.inl 0) i 1 := by
  rintro (i | i) <;> fin_cases i
  · refine ⟨mkFive 0 0 0 0 1, mkFive 0 0 0 0 1, ?_⟩
    rw [vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkFive 0 0 0 0 1, mkFive 1 0 0 0 0, ?_⟩
    rw [vecFive_mk, vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkFive 0 1 0 0 0, mkFive 1 0 0 0 0, ?_⟩
    rw [vecFive_mk, vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  · refine ⟨mkFive 0 0 0 0 1, mkFive 0 1 0 0 0, ?_⟩
    rw [vecFive_mk, vecFive_mk]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]

/-- The matrix unit in the corner. -/
lemma five_corner : vecFive R (mkFive 1 0 0 0 0) * vecFive R (mkFive 0 1 0 0 0) *
    (vecFive R (mkFive 0 0 0 1 0) * vecFive R (mkFive 0 0 1 0 0)) =
    Matrix.single (.inl 0) (.inl 0) 1 := by
  simp only [vecFive_mk]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [fromBlocks_multiply]

/-- Every matrix is the value of an even element. -/
lemma repFive_even (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    ∃ x ∈ evenOdd (splitForm R 5) 0, repFive R x = a := by
  have key (v w) : vecFive R v * vecFive R w ∈ evenValues (repFive R) := by
    simpa only [repFive_ι] using vec_mul_vec_mem (φ := repFive R) v w
  have m₀ := mul_mem_evenValues (key (mkFive 1 0 0 0 0) (mkFive 0 1 0 0 0))
    (key (mkFive 0 0 0 1 0) (mkFive 0 0 1 0 0))
  rw [five_corner] at m₀
  change a ∈ evenValues (repFive R)
  rw [Matrix.matrix_eq_sum_single a]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦
    single_mem_of_corner (fun _ _ ↦ mul_mem_evenValues) (i₀ := .inl 0) ?_ ?_ _
  · obtain ⟨v, w, h⟩ := five_col R i
    exact h ▸ mul_mem_evenValues (key v w) m₀
  · obtain ⟨v, w, h⟩ := five_row R j
    exact h ▸ mul_mem_evenValues m₀ (key v w)

/-- Every matrix is the value of an odd element. -/
lemma repFive_odd (a : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    ∃ x ∈ evenOdd (splitForm R 5) 1, repFive R x = a :=
  exists_odd_of_even (e := mkFive 0 0 0 0 1) (by simp [splitForm_mkFive]) (repFive_even R _)

/-- The adjoint of a matrix for the symplectic form, `a ↦ -J aᵀ J`. -/
def adjSymp (l : Type) [Fintype l] [DecidableEq l] :
    Matrix (l ⊕ l) (l ⊕ l) R →ₗ[R] Matrix (l ⊕ l) (l ⊕ l) R where
  toFun a := -J l R * aᵀ * J l R
  map_add' a b := by rw [transpose_add, mul_add, add_mul]
  map_smul' r a := by rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The symplectic adjoint of the identity matrix. -/
lemma adjSymp_one (l : Type) [Fintype l] [DecidableEq l] : adjSymp R l 1 = 1 := by
  simp [adjSymp, J_squared]

/-- The symplectic adjoint reverses products. -/
lemma adjSymp_mul (l : Type) [Fintype l] [DecidableEq l] (a b : Matrix (l ⊕ l) (l ⊕ l) R) :
    adjSymp R l (a * b) = adjSymp R l b * adjSymp R l a := by
  have h : J l R * -J l R = 1 := by rw [mul_neg, J_squared, neg_neg]
  change -J l R * (a * b)ᵀ * J l R = -J l R * bᵀ * J l R * (-J l R * aᵀ * J l R)
  rw [transpose_mul]
  calc _ = -J l R * bᵀ * 1 * aᵀ * J l R := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

/-- The matrices of the vectors are their own symplectic adjoints. -/
lemma adjSymp_vecFive (v : SplitModule R 5) : adjSymp R (Fin 2) (vecFive R v) = vecFive R v := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [adjSymp, vecFive, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

/-- On even elements the reversal becomes the symplectic adjoint. -/
lemma repFive_reverse {x : SplitClifford R 5} (hx : x ∈ evenOdd (splitForm R 5) 0) :
    repFive R (reverse x) = adjSymp R (Fin 2) (repFive R x) :=
  apply_reverse_of_anti _ (adjSymp_one R _) (adjSymp_mul R _) (ε := 1) (one_mul 1)
    (fun v ↦ by rw [repFive_ι, adjSymp_vecFive, one_smul]) hx

variable {R} in
omit [CommRing R] in
/-- A vector is given by its coordinates. -/
lemma exists_mkFive (v : SplitModule R 5) : ∃ x₀ x₁ y₀ y₁ z, v = mkFive x₀ x₁ y₀ y₁ z := by
  refine ⟨v.1 ⟨0, by decide⟩, v.1 ⟨1, by decide⟩, v.2.1 ⟨0, by decide⟩, v.2.1 ⟨1, by decide⟩,
    v.2.2 ⟨0, by decide⟩, Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
      (funext fun i ↦ ?_))⟩
  · change Fin 2 at i
    fin_cases i <;> rfl
  · change Fin 2 at i
    fin_cases i <;> rfl
  · change Fin 1 at i
    fin_cases i
    rfl

/-- The conjugate of the matrix of a vector, entry by entry: `J` times it is alternating. -/
lemma conj_vecFive_zero (g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) (v : SplitModule R 5)
    (i : Fin 2) : (g * vecFive R v * adjSymp R (Fin 2) g) (.inl i) (.inr i) = 0 ∧
      (g * vecFive R v * adjSymp R (Fin 2) g) (.inr i) (.inl i) = 0 := by
  obtain ⟨x₀, x₁, y₀, y₁, z, rfl⟩ := exists_mkFive v
  constructor <;>
    simp [vecFive_mk, adjSymp, J, Matrix.mul_apply, Matrix.one_apply] <;> ring

/-- The conjugate of the matrix of a vector by a symplectic matrix has a block of trace `0`. -/
lemma conj_vecFive_trace (g : symplecticGroup (Fin 2) R) (v : SplitModule R 5) :
    (g.val * vecFive R v * adjSymp R (Fin 2) g.val) (.inl 1) (.inl 1) =
      -(g.val * vecFive R v * adjSymp R (Fin 2) g.val) (.inl 0) (.inl 0) := by
  have hJ := (SymplecticGroup.mem_iff' (A := g.val)).1 g.property
  have h (i j) := congrFun (congrFun hJ i) j
  have h₀₁ := h (.inl 0) (.inl 1)
  have h₀₂ := h (.inl 0) (.inr 0)
  have h₀₃ := h (.inl 0) (.inr 1)
  have h₁₂ := h (.inl 1) (.inr 0)
  have h₁₃ := h (.inl 1) (.inr 1)
  have h₂₃ := h (.inr 0) (.inr 1)
  clear h hJ
  simp [Matrix.mul_apply, J, Matrix.one_apply] at h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃
  obtain ⟨x₀, x₁, y₀, y₁, z, rfl⟩ := exists_mkFive v
  simp [vecFive_mk, adjSymp, J, Matrix.mul_apply, Matrix.one_apply]
  linear_combination x₁ * h₀₁ - z * h₀₂ - x₀ * h₀₃ - y₀ * h₁₂ + z * h₁₃ + y₁ * h₂₃

/-- The adjoint is an involution. -/
lemma adjSymp_adjSymp (l : Type) [Fintype l] [DecidableEq l] (a : Matrix (l ⊕ l) (l ⊕ l) R) :
    adjSymp R l (adjSymp R l a) = a := by
  change -J l R * (-J l R * aᵀ * J l R)ᵀ * J l R = a
  rw [transpose_mul, transpose_mul, transpose_neg, J_transpose, transpose_transpose]
  simp only [neg_neg, neg_mul, mul_neg, ← mul_assoc, J_squared]
  simp only [mul_assoc, J_squared, one_mul, mul_neg, mul_one, neg_neg]

/-- Conjugation by a symplectic matrix preserves the matrices of the vectors. -/
lemma vecFive_of_conj (g : symplecticGroup (Fin 2) R) (v : SplitModule R 5) :
    let N := g.val * vecFive R v * adjSymp R (Fin 2) g.val
    vecFive R (mkFive (N (.inl 0) (.inl 1)) (N (.inl 0) (.inr 1)) (N (.inl 1) (.inl 0))
      (N (.inr 1) (.inl 0)) (N (.inl 0) (.inl 0))) = N := by
  intro N
  have hN : adjSymp R (Fin 2) N = N := by
    simp only [N, adjSymp_mul, adjSymp_adjSymp, adjSymp_vecFive, mul_assoc]
  have h (i j) := congrFun (congrFun hN i) j
  have t : N (.inl 1) (.inl 1) = -N (.inl 0) (.inl 0) := conj_vecFive_trace R g v
  have z (i) : N (.inl i) (.inr i) = 0 ∧ N (.inr i) (.inl i) = 0 := conj_vecFive_zero R g.val v i
  clear_value N
  have a : N (.inl 0) (.inl 0) = N (.inr 0) (.inr 0) := by
    simpa [adjSymp, J, Matrix.mul_apply, Matrix.one_apply] using h (.inr 0) (.inr 0)
  have b : N (.inl 1) (.inl 0) = N (.inr 0) (.inr 1) := by
    simpa [adjSymp, J, Matrix.mul_apply, Matrix.one_apply] using h (.inr 0) (.inr 1)
  have c : N (.inl 0) (.inl 1) = N (.inr 1) (.inr 0) := by
    simpa [adjSymp, J, Matrix.mul_apply, Matrix.one_apply] using h (.inr 1) (.inr 0)
  have d : N (.inl 1) (.inl 1) = N (.inr 1) (.inr 1) := by
    simpa [adjSymp, J, Matrix.mul_apply, Matrix.one_apply] using h (.inr 1) (.inr 1)
  have e : -N (.inl 0) (.inr 1) = N (.inl 1) (.inr 0) := by
    simpa [adjSymp, J, Matrix.mul_apply, Matrix.one_apply] using h (.inl 1) (.inr 0)
  have f : -N (.inr 1) (.inl 0) = N (.inr 0) (.inl 1) := by
    simpa [adjSymp, J, Matrix.mul_apply, Matrix.one_apply] using h (.inr 0) (.inl 1)
  have d' : -N (.inr 0) (.inr 0) = N (.inr 1) (.inr 1) := by rw [← d, t, a]
  rw [vecFive_mk]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [*]

/-- The standard representation of `Sp₄` lifts to `Spin₅`. -/
lemma dataFive : SpinLiftData (repFive R) (symplecticGroup (Fin 2) R).subtype where
  even_inj _ := eq_zero_of_even _ (repFive_even R) (repFive_odd R)
    (by intro _; simp [finrank_matrix])
  odd_inj _ := eq_zero_of_odd _ (repFive_even R) (repFive_odd R)
    (by intro _; simp [finrank_matrix])
  exists_even g := repFive_even R _
  normalizes g v := by
    let N := g.val * vecFive R v * adjSymp R (Fin 2) g.val
    refine ⟨mkFive (N (.inl 0) (.inl 1)) (N (.inl 0) (.inr 1)) (N (.inl 1) (.inl 0))
      (N (.inr 1) (.inl 0)) (N (.inl 0) (.inl 0)), ?_⟩
    have hg : adjSymp R (Fin 2) g.val * g.val = 1 := by
      have := congrArg Subtype.val (inv_mul_cancel g)
      exact this
    have hJ := (SymplecticGroup.mem_iff' (A := g.val)).1 g.property
    have h₁ (i j) := congrFun (congrFun hJ i) j
    have hN : vecFive R (mkFive (N (.inl 0) (.inl 1)) (N (.inl 0) (.inr 1)) (N (.inl 1) (.inl 0))
      (N (.inr 1) (.inl 0)) (N (.inl 0) (.inl 0))) = N := vecFive_of_conj R g v
    rw [repFive_ι, repFive_ι, hN, Submonoid.subtype_apply, mul_assoc _ _ g.val, hg, mul_one]
  reverse_eq g x hx h := by
    rw [repFive_reverse R hx, h]
    rfl

/-- The lift `Sp₄(R) ⟶ Spin₅(R)` is bijective. -/
lemma bijective_spinFive : Function.Bijective (dataFive R).spinLift := by
  refine (dataFive R).spinLift_bijective Subtype.val_injective fun u ↦ ?_
  have h := apply_mul_apply_reverse (repFive R) u
  rw [repFive_reverse R u.property.1] at h
  refine ⟨⟨repFive R _, ?_⟩, rfl⟩
  rw [SymplecticGroup.mem_iff]
  set a := repFive R ((u : (SplitClifford R 5)ˣ) : SplitClifford R 5)
  have h' : a * (J (Fin 2) R * aᵀ * J (Fin 2) R) = -1 := by
    rw [← h, adjSymp]
    simp [mul_assoc]
  calc a * J (Fin 2) R * aᵀ
      = -(a * (J (Fin 2) R * aᵀ * J (Fin 2) R)) * J (Fin 2) R := by
        simp only [neg_mul, mul_assoc, J_squared, mul_neg, mul_one, neg_neg]
    _ = J (Fin 2) R := by rw [h', neg_neg, one_mul]

/-! ## The isomorphisms of functors -/

variable {R} in
/-- The representation of rank `3` is natural in the ring. -/
lemma repThree_cliffordMap {A : Type u} [CommRing A] (f : R →+* A) (x : SplitClifford R 3) :
    repThree A (cliffordMap 3 f x) = f.mapMatrix (repThree R x) := by
  refine DFunLike.congr_fun (clifford_ringHom_ext 3
    (g := (repThree A).toRingHom.comp (cliffordMap 3 f))
    (h := f.mapMatrix.comp (repThree R).toRingHom) (fun r ↦ ?_) fun v ↦ ?_) x
  · change repThree A (cliffordMap 3 f (algebraMap R _ r)) =
      f.mapMatrix (repThree R (algebraMap R _ r))
    rw [cliffordMap_algebraMap, AlgHom.commutes, AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite f]
  · change repThree A (cliffordMap 3 f (ι _ v)) = f.mapMatrix (repThree R (ι _ v))
    rw [cliffordMap_ι, repThree_ι, repThree_ι]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecThree, splitModuleMap]

variable {R} in
/-- The representation of rank `5` is natural in the ring. -/
lemma repFive_cliffordMap {A : Type u} [CommRing A] (f : R →+* A) (x : SplitClifford R 5) :
    repFive A (cliffordMap 5 f x) = f.mapMatrix (repFive R x) := by
  refine DFunLike.congr_fun (clifford_ringHom_ext 5
    (g := (repFive A).toRingHom.comp (cliffordMap 5 f))
    (h := f.mapMatrix.comp (repFive R).toRingHom) (fun r ↦ ?_) fun v ↦ ?_) x
  · change repFive A (cliffordMap 5 f (algebraMap R _ r)) =
      f.mapMatrix (repFive R (algebraMap R _ r))
    rw [cliffordMap_algebraMap, AlgHom.commutes, AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite f]
  · change repFive A (cliffordMap 5 f (ι _ v)) = f.mapMatrix (repFive R (ι _ v))
    rw [cliffordMap_ι, repFive_ι, repFive_ι]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [vecFive, splitModuleMap]

/-- *The isomorphism `SL₂ ≅ Spin₃`* of split groups, as functors on commutative rings. -/
def slTwoSpin : slFunctor.{u} (Fin 2) ≅ spinFunctor.{u} 3 :=
  NatIso.ofComponents (fun R ↦ (MulEquiv.ofBijective _ (bijective_spinThree R)).toGrpIso)
    fun {R A} f ↦ by
      ext g : 2
      refine (dataThree A).splitSpin_ext ?_
      refine ((dataThree A).apply_spinLift _).trans ?_
      refine Eq.trans ?_ (repThree_cliffordMap f.hom _).symm
      exact (congrArg f.hom.mapMatrix ((dataThree R).apply_spinLift g)).symm

/-- *The isomorphism `Sp₄ ≅ Spin₅`* of split groups, as functors on commutative rings. -/
def spFourSpin : spFunctor.{u} (Fin 2) ≅ spinFunctor.{u} 5 :=
  NatIso.ofComponents (fun R ↦ (MulEquiv.ofBijective _ (bijective_spinFive R)).toGrpIso)
    fun {R A} f ↦ by
      ext g : 2
      refine (dataFive A).splitSpin_ext ?_
      refine ((dataFive A).apply_spinLift _).trans ?_
      refine Eq.trans ?_ (repFive_cliffordMap f.hom _).symm
      exact (congrArg f.hom.mapMatrix ((dataFive R).apply_spinLift g)).symm

/-- The element of `Spin₃` that belongs to `g` acts as `g`. -/
lemma apply_slTwoSpin (g : SpecialLinearGroup (Fin 2) R) :
    repThree R ((splitSpin R 3).subtype ((slTwoSpin.hom.app (.of R)).hom g)) = g.1 :=
  (dataThree R).apply_spinLift g

/-- The element of `Spin₅` that belongs to `g` acts as `g`. -/
lemma apply_spFourSpin (g : symplecticGroup (Fin 2) R) :
    repFive R ((splitSpin R 5).subtype ((spFourSpin.hom.app (.of R)).hom g)) = g.1 :=
  (dataFive R).apply_spinLift g

end AtlasOfSpheres

end
