import AtlasOfSpheres.Theory.Realization.OrthogonalRetraction
import AtlasOfSpheres.Theory.Motivic.MotivicEvaluation
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.CliffordGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal

/-!
# The complex points of the split `Spinₙ` and `SO(n)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The split group `Spinₙ` acts on the vectors by `v ↦ u v u⁻¹`. Over `ℂ` the split form
`∑ xᵢ yᵢ + ∑ zⱼ²` is a sum of `n` squares, in the coordinates `(x + y)/2`, `(x - y)/2i`, `z`. So a
complex point of `Spinₙ` gives a matrix of `SO_n(ℂ)`, and its unitary factor is in `SO(n)`.

## Main definitions

* `splitCoord n`: the `n` coordinates of a vector of the split form.
* `squareCoord n`: the coordinates over `ℂ` in which the split form is the sum of the squares
  (`sum_squareCoord_sq`).
* `spinMatrix u`: the matrix of `v ↦ u v u⁻¹` in the coordinates `splitCoord`.
* `spinTarget n`: `Spinₙ(ℂ) → SO_n(ℂ) → SO(n)`.

## What is and is not proved

`det_vectorMatrix`: the matrix of a complex point of `Spinₙ` has determinant `1`; over `ℂ` the
atlas's `Spinₙ` is Mathlib's (`mem_spinGroup_of_mem_splitSpin`). Not proved: that
`Spinₙ(ℂ) → SO(n)` is, up to homotopy, the universal covering for `n ≥ 3`, so that it induces
isomorphisms on `π_i` for `i ≥ 2`. TauCeti's `CliffordAlgebra.spinPolarHomotopyEquiv` is the
homotopy equivalence for the complex `Spin` group of a definite real form; the passage to the split
form and the covering are missing.

## References

None read for this file: the construction is ours.
-/

open Matrix TauCeti CliffordAlgebra
open scoped Topology

noncomputable section

namespace AtlasOfSpheres

universe u

/-! ### The matrix of the vector representation -/

section Vector

variable {R : Type u} [CommRing R] {n : ℕ}

/-- `v ↦ u v u⁻¹` is linear. -/
def spinVectorLin (u : splitSpin R n) : SplitModule R n →ₗ[R] SplitModule R n where
  toFun := spinVector u
  map_add' v w := (eq_spinVector (by
    rw [map_add, map_add, mul_add, add_mul, mul_ι_spinVector, mul_ι_spinVector])).symm
  map_smul' r v := (eq_spinVector (by
    rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, mul_ι_spinVector]; rfl)).symm

/-- The indices of the coordinates of the split form. -/
abbrev SplitIndex (n : ℕ) : Type := Fin (n / 2) ⊕ (Fin (n / 2) ⊕ Fin (n % 2))

variable (R n) in
/-- The coordinates `(x, y, z)` of a vector of the split form, as one family. -/
def splitCoord : SplitModule R n ≃ₗ[R] (SplitIndex n → R) where
  toFun v := Sum.elim v.1 (Sum.elim v.2.1 v.2.2)
  invFun c := (fun i ↦ c (.inl i), fun i ↦ c (.inr (.inl i)), fun i ↦ c (.inr (.inr i)))
  map_add' v w := by ext (i | i | i) <;> rfl
  map_smul' r v := by ext (i | i | i) <;> rfl
  left_inv _ := rfl
  right_inv c := by ext (i | i | i) <;> rfl

/-- The coordinates are natural in the ring. -/
lemma splitCoord_symm_map {A : Type u} [CommRing A] (f : R →+* A) (c : SplitIndex n → R) :
    splitModuleMap n f ((splitCoord R n).symm c) = (splitCoord A n).symm (f ∘ c) := rfl

/-- The matrix of `v ↦ u v u⁻¹` in the coordinates of the split form. -/
def spinMatrix (u : splitSpin R n) : Matrix (SplitIndex n) (SplitIndex n) R :=
  fun i j ↦ splitCoord R n (spinVector u ((splitCoord R n).symm (Pi.single j 1))) i

/-- The matrix is natural in the ring. -/
lemma spinMatrix_map {A : Type u} [CommRing A] (f : R →+* A) (u : splitSpin R n) :
    spinMatrix (splitSpinMap n f u) = (spinMatrix u).map f := by
  ext i j
  have h : (Pi.single j 1 : SplitIndex n → A) = f ∘ Pi.single j 1 := by
    ext k
    by_cases hk : k = j <;> simp [hk]
  rw [spinMatrix, h, ← splitCoord_symm_map, spinVector_map]
  rcases i with i | i | i <;> rfl

/-- The matrix describes the linear map. -/
lemma mulVecLin_spinMatrix (u : splitSpin R n) :
    (spinMatrix u).mulVecLin = (splitCoord R n).conj (spinVectorLin u) := by
  refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (funext fun i ↦ ?_)
  simp [spinMatrix, spinVectorLin, LinearEquiv.conj_apply]

end Vector

/-! ### Over the complex numbers -/

section Complex

variable {n : ℕ}

/-- The split form over `ℂ` is nondegenerate. -/
lemma splitForm_nondegenerate (n : ℕ) : (splitForm ℂ n).Nondegenerate := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  refine QuadraticMap.nondegenerate_iff_radical_eq_bot.2 (eq_bot_iff.2 fun v hv ↦ ?_)
  rw [QuadraticMap.mem_radical_iff'] at hv
  have h (w : SplitModule ℂ n) : ∑ i, (v.1 i * w.2.1 i + w.1 i * v.2.1 i) +
      ∑ j, 2 * (v.2.2 j * w.2.2 j) = 0 := by
    have h₁ := hv.2 w
    have h₂ := hv.1
    rw [splitForm_apply] at h₁ h₂
    rw [splitForm_apply] at h₁
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib] at h₁ ⊢
    simp only [← Finset.mul_sum]
    have h₃ : ∑ j, w.2.2 j * v.2.2 j = ∑ j, v.2.2 j * w.2.2 j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linear_combination h₁ - h₂ - h₃
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
  · simpa [Pi.single_apply] using h (0, Pi.single i 1, 0)
  · simpa [Pi.single_apply] using h (Pi.single i 1, 0, 0)
  · simpa [Pi.single_apply] using h (0, 0, Pi.single j 1)

/-- *Over `ℂ`, the atlas's `Spinₙ` is contained in Mathlib's.* -/
lemma mem_spinGroup_of_mem_splitSpin (hn : 1 ≤ n) (u : splitSpin ℂ n) :
    ((u : (SplitClifford ℂ n)ˣ) : SplitClifford ℂ n) ∈ spinGroup (splitForm ℂ n) := by
  have hv : ∃ v, IsUnit (splitForm ℂ n v) := by
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact ⟨spinBase ℂ _ (by omega), by rw [splitForm_spinBase]; exact isUnit_one⟩
    · refine ⟨(0, 0, fun _ ↦ 1), ?_⟩
      have h : (2 * m + 1) % 2 = 1 := by omega
      simp [splitForm_apply, h]
  have hs : star ((u : (SplitClifford ℂ n)ˣ) : SplitClifford ℂ n) =
      reverse ((u : (SplitClifford ℂ n)ˣ) : SplitClifford ℂ n) := by
    rw [star_def, involute_eq_of_mem_even u.property.left]
  have hr : reverse ((u : (SplitClifford ℂ n)ˣ) : SplitClifford ℂ n) =
      ((u : (SplitClifford ℂ n)ˣ)⁻¹ : (SplitClifford ℂ n)ˣ) :=
    (Units.inv_eq_of_mul_eq_one_right u.property.right.right.right).symm
  refine (mem_spinGroup_iff_unitary_and_mem_even_and_conj_mem _ (splitForm_nondegenerate n) hv).2
    ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hs, hr, Units.inv_mul]
  · rw [hs, hr, Units.mul_inv]
  · rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
    exact u.property.left
  · rintro _ ⟨v, rfl⟩
    refine ⟨spinVector u v, ?_⟩
    rw [mul_ι_spinVector, hs, hr, mul_assoc, Units.mul_inv, mul_one]

/-- `v ↦ u v u⁻¹` has determinant `1`. -/
lemma det_spinVectorLin (u : splitSpin ℂ n) : LinearMap.det (spinVectorLin u) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (SplitModule ℂ 0) :=
      inferInstanceAs (Subsingleton ((Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin 0 → ℂ)))
    rw [Subsingleton.elim (spinVectorLin u) LinearMap.id, LinearMap.det_id]
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  set x : spinGroup (splitForm ℂ n) := ⟨_, mem_spinGroup_of_mem_splitSpin hn u⟩
  have h : spinVectorLin u = (spinToSpecialOrthogonal (splitForm ℂ n) x).val.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    refine Eq.trans ?_ (coe_spinToSpecialOrthogonal_apply _ x v).symm
    refine (eq_spinVector ?_).symm
    rw [ι_spinVectorAction_apply, mul_assoc]
    exact (congrArg _ (spinGroup.star_mul_self_of_mem x.property)
      |>.trans (mul_one _)).symm
  rw [h, ← LinearEquiv.coe_det]
  exact congrArg Units.val (QuadraticMap.det_coe_specialOrthogonalGroup _)

/-- The order of the coordinates. -/
def splitIndexEquiv (n : ℕ) : SplitIndex n ≃ Fin n :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))

/-- *The coordinates over `ℂ` in which the split form is a sum of squares*: `(x + y)/2`,
`(x - y)/2i` and `z`. -/
def squareCoord (n : ℕ) : SplitModule ℂ n ≃ₗ[ℂ] (SplitIndex n → ℂ) where
  toFun v := Sum.elim (fun i ↦ (v.1 i + v.2.1 i) / 2)
    (Sum.elim (fun i ↦ -Complex.I * (v.1 i - v.2.1 i) / 2) v.2.2)
  invFun c := (fun i ↦ c (.inl i) + Complex.I * c (.inr (.inl i)),
    fun i ↦ c (.inl i) - Complex.I * c (.inr (.inl i)), fun i ↦ c (.inr (.inr i)))
  map_add' v w := by
    ext (i | i | i) <;> simp <;> ring
  map_smul' r v := by
    ext (i | i | i) <;> simp <;> ring
  left_inv v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl) <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  right_inv c := by
    ext (i | i | i)
    · simp
    · simp only [Sum.elim_inl, Sum.elim_inr]
      ring_nf
      rw [Complex.I_sq]
      ring
    · rfl

/-- The split form is the sum of the squares of these coordinates. -/
lemma sum_squareCoord_sq (v : SplitModule ℂ n) :
    ∑ i, squareCoord n v i ^ 2 = splitForm ℂ n v := by
  rw [splitForm_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
  · change ((v.1 i + v.2.1 i) / 2) ^ 2 + (-Complex.I * (v.1 i - v.2.1 i) / 2) ^ 2 = _
    linear_combination (v.1 i - v.2.1 i) ^ 2 / 4 * Complex.I_sq
  · exact pow_two _

/-- The change of coordinates from `splitCoord` to `squareCoord`. -/
def squareChange (n : ℕ) : (SplitIndex n → ℂ) ≃ₗ[ℂ] (SplitIndex n → ℂ) :=
  (splitCoord ℂ n).symm.trans (squareCoord n)

/-- The matrix of `v ↦ u v u⁻¹` in the coordinates `squareCoord`, from its matrix in the
coordinates `splitCoord`. -/
def toSquare (A : Matrix (SplitIndex n) (SplitIndex n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  reindex (splitIndexEquiv n) (splitIndexEquiv n)
    (LinearMap.toMatrix' (squareChange n) * A * LinearMap.toMatrix' (squareChange n).symm)

/-- `toSquare` is continuous. -/
lemma continuous_toSquare : Continuous (toSquare (n := n)) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_reindex _ _

/-- The matrix of a complex point of `Spinₙ` on the vectors, with the sum of squares as the
form. -/
def vectorMatrix (u : splitSpin ℂ n) : Matrix (Fin n) (Fin n) ℂ := toSquare (spinMatrix u)

/-- Before the reindexing it is the matrix of `v ↦ u v u⁻¹` in the coordinates `squareCoord`. -/
lemma vectorMatrix_eq (u : splitSpin ℂ n) :
    vectorMatrix u = reindex (splitIndexEquiv n) (splitIndexEquiv n)
      (LinearMap.toMatrix' ((squareCoord n).conj (spinVectorLin u))) := by
  refine congrArg (reindex _ _) ?_
  have h : spinMatrix u = LinearMap.toMatrix' ((splitCoord ℂ n).conj (spinVectorLin u)) := by
    rw [← mulVecLin_spinMatrix, Matrix.toMatrix'_mulVecLin]
  rw [h, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
  refine congrArg _ (LinearMap.ext fun c ↦ ?_)
  simp [squareChange, LinearEquiv.conj_apply]

/-- The matrix of `1` is `1`. -/
lemma vectorMatrix_one : vectorMatrix (1 : splitSpin ℂ n) = 1 := by
  have h : spinVectorLin (1 : splitSpin ℂ n) = LinearMap.id := LinearMap.ext spinVector_one
  rw [vectorMatrix_eq, h, LinearEquiv.conj_id, LinearMap.toMatrix'_id]
  simp

/-- The matrix is orthogonal. -/
lemma transpose_vectorMatrix_mul (u : splitSpin ℂ n) :
    (vectorMatrix u)ᵀ * vectorMatrix u = 1 := by
  have h : (LinearMap.toMatrix' ((squareCoord n).conj (spinVectorLin u)))ᵀ *
      LinearMap.toMatrix' ((squareCoord n).conj (spinVectorLin u)) = 1 := by
    refine transpose_mul_eq_one_of_sum_sq fun c ↦ ?_
    obtain ⟨v, rfl⟩ := (squareCoord n).surjective c
    have h₁ : LinearMap.toMatrix' ((squareCoord n).conj (spinVectorLin u)) *ᵥ squareCoord n v =
        squareCoord n (spinVector u v) := by
      rw [LinearMap.toMatrix'_mulVec]
      simp [LinearEquiv.conj_apply, spinVectorLin]
    rw [h₁, sum_squareCoord_sq, sum_squareCoord_sq, splitForm_spinVector]
  rw [vectorMatrix_eq, transpose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, h]
  simp

/-- The matrix has determinant `1`. -/
lemma det_vectorMatrix (u : splitSpin ℂ n) : (vectorMatrix u).det = 1 := by
  rw [vectorMatrix_eq, det_reindex_self, LinearMap.det_toMatrix', LinearEquiv.conj_apply,
    LinearMap.comp_assoc, LinearMap.det_conj, det_spinVectorLin]

/-- The unitary factor of the matrix of a complex point of `Spinₙ`. -/
def spinRetraction (u : splitSpin ℂ n) : SO n :=
  ⟨realFactor (vectorMatrix u) (transpose_vectorMatrix_mul u),
    mem_specialUnitaryGroup_real (transpose_realFactor_mul _)
      (det_realFactor _ (det_vectorMatrix u))⟩

/-- The retraction takes `1` to `1`. -/
lemma spinRetraction_one : spinRetraction (1 : splitSpin ℂ n) = 1 := by
  refine Subtype.ext ?_
  have h (A : Matrix (Fin n) (Fin n) ℂ) (hA : A = 1) (h₁ : Aᵀ * A = 1) : realFactor A h₁ = 1 := by
    subst hA
    exact realFactor_one _
  exact h _ vectorMatrix_one _

/-- The retraction is continuous in the entries of the matrix of the vector representation. -/
lemma continuous_spinRetraction : Continuous[.induced spinMatrix inferInstance, inferInstance]
    (spinRetraction : splitSpin ℂ n → SO n) := by
  let _ : TopologicalSpace (splitSpin ℂ n) := .induced spinMatrix inferInstance
  exact (continuous_realFactor (continuous_toSquare.comp continuous_induced_dom)
    transpose_vectorMatrix_mul).subtype_mk _

end Complex

/-- *The map `Spinₙ(ℂ) → SO(n)`*: the vector representation `Spinₙ(ℂ) → SO_n(ℂ)`, followed by the
unitary factor of the polar decomposition. -/
def spinTarget (n : ℕ) : GroupTarget (spinFunctor n) (SO n) 1 where
  ι := SplitIndex n
  ρ _ u := spinMatrix u
  ρ_map f u := spinMatrix_map f.hom u
  r := spinRetraction
  r_one := spinRetraction_one
  continuous_r := continuous_spinRetraction

end AtlasOfSpheres
