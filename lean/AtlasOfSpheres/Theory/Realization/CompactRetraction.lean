import AtlasOfSpheres.Theory.Realization.GroupRealization
import AtlasOfSpheres.Theory.Groups.ClassicalGroups
import TauCeti.Analysis.Matrix.Polar.SpecialLinear
import TauCeti.Analysis.Matrix.Polar.Symplectic
import TauCeti.Algebra.Quaternion.ComplexMatrix

/-!
# The complex points of `SLₙ` and `Sp₂ₙ` and their compact groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

An invertible complex matrix is in exactly one way a positive matrix times a unitary one. The
unitary factor is a retraction of `SLₙ(ℂ)` onto `SU(n)`, and of `Sp₂ₙ(ℂ)` onto the compact
symplectic group.

## Main definitions

* `slTarget n`: `SLₙ(ℂ) → SU(n)`, TauCeti's `Matrix.SpecialLinearGroup.polarRetraction`.
* `quaternionMatrix`: a complex `2n × 2n` matrix with blocks `A, B` in the upper row as the
  quaternionic matrix `A + B j`; `quaternionMatrix_mem_unitary`: on unitary symplectic matrices the
  value is unitary.
* `spTarget n`: `Sp₂ₙ(ℂ) → Sp(n)`, the unitary factor read as a quaternionic matrix.

## What is and is not proved

Both maps are continuous, take `1` to `1`, and are the identity on the compact group
(`slTarget_r_toSL`, `spTarget_r_of_unitary`). That `slTarget` is a homotopy equivalence is
TauCeti's `Matrix.SpecialLinearGroup.polarHomotopyEquiv`; for `Sp₂ₙ(ℂ)` it is not proved here.

## References

None read for this file: the polar decomposition is TauCeti's.
-/

open Matrix TauCeti
open scoped Quaternion Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace AtlasOfSpheres

/-! ### The special linear group -/

/-- The retraction takes the unit matrix to the unit matrix. -/
lemma polarRetraction_one (n : ℕ) :
    SpecialLinearGroup.polarRetraction (Fin n) ℂ (1 : SpecialLinearGroup (Fin n) ℂ) = 1 := by
  have h := SpecialLinearGroup.polarRetraction_toSL (1 : SU n)
  rwa [map_one] at h

/-- *The retraction `SLₙ(ℂ) → SU(n)`* onto the unitary factor of the polar decomposition. -/
def slTarget (n : ℕ) : GroupTarget (slFunctor (Fin n)) (SU n) 1 where
  ι := Fin n
  ρ _ A := A.val
  ρ_map _ _ := rfl
  r := SpecialLinearGroup.polarRetraction (Fin n) ℂ
  r_one := polarRetraction_one n
  continuous_r := (SpecialLinearGroup.polarRetraction (Fin n) ℂ).continuous

/-- The retraction is the identity on `SU(n)`. -/
lemma slTarget_r_toSL (n : ℕ) (k : SU n) :
    (slTarget n).r (specialUnitaryGroup.toSL k) = k :=
  SpecialLinearGroup.polarRetraction_toSL k

/-! ### The symplectic group -/

section Symplectic

variable {l : Type} [Fintype l] [DecidableEq l]

/-- The quaternionic matrix `A + B j` of a complex matrix with blocks `A, B` in the upper row. -/
def quaternionMatrix (M : Matrix (l ⊕ l) (l ⊕ l) ℂ) : Matrix l l ℍ[ℝ] := fun i j ↦
  ⟨(M (.inl i) (.inl j)).re, (M (.inl i) (.inl j)).im,
    (M (.inl i) (.inr j)).re, (M (.inl i) (.inr j)).im⟩

omit [Fintype l] in
/-- The unit matrix goes to the unit matrix. -/
lemma quaternionMatrix_one : quaternionMatrix (1 : Matrix (l ⊕ l) (l ⊕ l) ℂ) = 1 := by
  ext i j : 1
  by_cases h : i = j <;> ext <;> simp [quaternionMatrix, Matrix.one_apply, h]

/-- The matrices that are unitary and symplectic. -/
def unitarySymplectic (l : Type) [Fintype l] [DecidableEq l] :
    Submonoid (Matrix (l ⊕ l) (l ⊕ l) ℂ) :=
  unitary _ ⊓ symplecticGroup l ℂ

/-- The conjugate transpose of a unitary symplectic matrix is unitary and symplectic. -/
lemma star_mem_unitarySymplectic {M : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hM : M ∈ unitarySymplectic l) :
    star M ∈ unitarySymplectic l :=
  ⟨Unitary.star_mem hM.1,
    SymplecticGroup.map_mem (SymplecticGroup.transpose_mem hM.2) (starRingEnd ℂ)⟩

/-- A unitary symplectic matrix `M` satisfies `M J = J M̄`. -/
lemma mul_J_eq {M : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hM : M ∈ unitarySymplectic l) :
    M * J l ℂ = J l ℂ * M.map star := by
  have h₁ : Mᵀ * M.map star = 1 := by
    have h : (star M * M)ᵀ = 1 := by rw [Unitary.star_mul_self_of_mem hM.1, transpose_one]
    rw [transpose_mul] at h
    exact h
  calc M * J l ℂ = M * J l ℂ * (Mᵀ * M.map star) := by rw [h₁, mul_one]
    _ = J l ℂ * M.map star := by rw [← mul_assoc, SymplecticGroup.mem_iff.1 hM.2]

/-- The lower blocks of a unitary symplectic matrix `(A, B; C, D)`: `D` is the conjugate of `A` and
`C` is minus the conjugate of `B`. -/
lemma lower_blocks {M : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hM : M ∈ unitarySymplectic l) (i j : l) :
    M (.inr i) (.inr j) = star (M (.inl i) (.inl j)) ∧
      M (.inr i) (.inl j) = -star (M (.inl i) (.inr j)) := by
  constructor
  · have h := congrFun (congrFun (mul_J_eq hM) (.inr i)) (.inl j)
    simpa [Matrix.mul_apply, J, Matrix.one_apply, Fintype.sum_sum_type] using h
  · have h := congrFun (congrFun (mul_J_eq hM) (.inr i)) (.inr j)
    refine neg_eq_iff_eq_neg.1 ?_
    simpa [Matrix.mul_apply, J, Matrix.one_apply, Fintype.sum_sum_type] using h

/-- The complex `2 × 2` matrix of an entry of `quaternionMatrix M`. -/
lemma toComplexMatrix_quaternionMatrix {M : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hM : M ∈ unitarySymplectic l) (i j : l) :
    Quaternion.toComplexMatrix (quaternionMatrix M i j) =
      !![M (.inl i) (.inl j), M (.inl i) (.inr j); M (.inr i) (.inl j), M (.inr i) (.inr j)] := by
  rw [(lower_blocks hM i j).1, (lower_blocks hM i j).2, Quaternion.toComplexMatrix_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quaternionMatrix, Complex.ext_iff]

/-- On unitary symplectic matrices, `quaternionMatrix` is multiplicative. -/
lemma quaternionMatrix_mul {M N : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hM : M ∈ unitarySymplectic l)
    (hN : N ∈ unitarySymplectic l) :
    quaternionMatrix (M * N) = quaternionMatrix M * quaternionMatrix N := by
  refine Matrix.ext fun i j ↦ Quaternion.toComplexMatrix_injective ?_
  rw [toComplexMatrix_quaternionMatrix (mul_mem hM hN),
    Matrix.mul_apply (M := quaternionMatrix M), map_sum]
  simp only [map_mul, toComplexMatrix_quaternionMatrix hM, toComplexMatrix_quaternionMatrix hN]
  ext a b
  rw [Matrix.sum_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- On unitary symplectic matrices, `quaternionMatrix` commutes with the conjugate transpose. -/
lemma quaternionMatrix_star {M : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hM : M ∈ unitarySymplectic l) :
    quaternionMatrix (star M) = star (quaternionMatrix M) := by
  refine Matrix.ext fun i j ↦ Quaternion.toComplexMatrix_injective ?_
  rw [toComplexMatrix_quaternionMatrix (star_mem_unitarySymplectic hM),
    star_apply (quaternionMatrix M), map_star, toComplexMatrix_quaternionMatrix hM]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [star_apply]

/-- The quaternionic matrix of a unitary symplectic matrix is unitary. -/
lemma quaternionMatrix_mem_unitary {M : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hM : M ∈ unitarySymplectic l) : quaternionMatrix M ∈ unitary (Matrix l l ℍ[ℝ]) := by
  have hM' := star_mem_unitarySymplectic hM
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [← quaternionMatrix_star hM, ← quaternionMatrix_mul hM' hM,
      Unitary.star_mul_self_of_mem hM.1, quaternionMatrix_one]
  · rw [← quaternionMatrix_star hM, ← quaternionMatrix_mul hM hM',
      Unitary.mul_star_self_of_mem hM.1, quaternionMatrix_one]

/-- A symplectic matrix as an invertible matrix. -/
abbrev spToGL (A : symplecticGroup l ℂ) : GL (l ⊕ l) ℂ := SpecialLinearGroup.toGL (spToSl A)

/-- The unitary factor of a symplectic matrix is symplectic. -/
lemma polarUnitary_spToGL_mem (A : symplecticGroup l ℂ) :
    ((spToGL A).polarUnitary : Matrix (l ⊕ l) (l ⊕ l) ℂ) ∈ unitarySymplectic l :=
  ⟨(spToGL A).polarUnitary.property, SymplecticGroup.polarUnitary_mem (A := spToGL A) A.property⟩

/-- The unitary factor of a unitary symplectic matrix is the matrix itself. -/
lemma polarUnitary_spToGL_of_unitary (A : symplecticGroup l ℂ)
    (hA : A.val ∈ unitary (Matrix (l ⊕ l) (l ⊕ l) ℂ)) : ((spToGL A).polarUnitary).val = A.val :=
  congrArg Subtype.val (Units.polarUnitary_eq_of_mul_eq (spToGL A) zero_le_one (v := ⟨A.val, hA⟩)
    (one_mul _))

attribute [local instance] Matrix.l2OpNormedAlgebraReal in
/-- The unitary factor is continuous in the matrix. -/
lemma continuous_coe_polarUnitary {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous fun A : GL ι ℂ ↦ (A.polarUnitary : Matrix ι ι ℂ) :=
  (GeneralLinearGroup.contMDiff_coe_polarUnitary (n := ι) (𝕜 := ℂ) (k := 0)).continuous

/-- The unitary factor of a symplectic matrix, read as a quaternionic matrix. -/
def spRetraction (A : symplecticGroup l ℂ) : unitary (Matrix l l ℍ[ℝ]) :=
  ⟨quaternionMatrix (spToGL A).polarUnitary,
    quaternionMatrix_mem_unitary (polarUnitary_spToGL_mem A)⟩

omit [Fintype l] [DecidableEq l] in
/-- The quaternionic matrix is continuous in the complex matrix. -/
lemma continuous_quaternionMatrix :
    Continuous (quaternionMatrix : Matrix (l ⊕ l) (l ⊕ l) ℂ → Matrix l l ℍ[ℝ]) := by
  refine continuous_matrix fun i j ↦ Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_ : Continuous
      fun M : Matrix (l ⊕ l) (l ⊕ l) ℂ ↦ ![(M (.inl i) (.inl j)).re, (M (.inl i) (.inl j)).im,
        (M (.inl i) (.inr j)).re, (M (.inl i) (.inr j)).im]))
  fin_cases k
  · exact Complex.continuous_re.comp (continuous_id.matrix_elem _ _)
  · exact Complex.continuous_im.comp (continuous_id.matrix_elem _ _)
  · exact Complex.continuous_re.comp (continuous_id.matrix_elem _ _)
  · exact Complex.continuous_im.comp (continuous_id.matrix_elem _ _)

/-- The retraction is continuous in the entries of the matrix. -/
lemma continuous_spRetraction (n : ℕ) :
    Continuous[.induced Subtype.val inferInstance, inferInstance]
      (spRetraction : symplecticGroup (Fin n) ℂ → CompactSp n) := by
  let _ : TopologicalSpace (symplecticGroup (Fin n) ℂ) := .induced Subtype.val inferInstance
  have h₁ : Continuous fun A : symplecticGroup (Fin n) ℂ ↦ spToSl A :=
    continuous_induced_dom.subtype_mk _
  exact (continuous_quaternionMatrix.comp (continuous_coe_polarUnitary.comp
    (SpecialLinearGroup.continuous_toGL.comp h₁))).subtype_mk _

end Symplectic

/-- *The retraction `Sp₂ₙ(ℂ) → Sp(n)`*: the unitary factor of the polar decomposition, read as a
quaternionic matrix. -/
def spTarget (n : ℕ) : GroupTarget (spFunctor (Fin n)) (CompactSp n) 1 where
  ι := Fin n ⊕ Fin n
  ρ _ A := A.val
  ρ_map _ _ := rfl
  r := spRetraction
  r_one := Subtype.ext ((congrArg quaternionMatrix
    (polarUnitary_spToGL_of_unitary 1 (one_mem _))).trans quaternionMatrix_one)
  continuous_r := continuous_spRetraction n

/-- On a unitary symplectic matrix the retraction only reads it as a quaternionic matrix. -/
lemma spTarget_r_of_unitary (n : ℕ) (A : symplecticGroup (Fin n) ℂ)
    (hA : A.val ∈ unitary (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) :
    ((spTarget n).r A).val = quaternionMatrix A.val :=
  congrArg quaternionMatrix (polarUnitary_spToGL_of_unitary A hA)

end AtlasOfSpheres
