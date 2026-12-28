import AtlasOfSpheres.Theory.Realization.CompactRetraction
import TauCeti.Analysis.Matrix.Polar.Orthogonal

/-!
# Complex orthogonal matrices and their real unitary factors

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The unitary factor `U` of a complex matrix `A` with `Aᵀ A = 1` is again orthogonal (TauCeti). A
matrix that is unitary and orthogonal is real. So `A ↦ U` retracts the complex orthogonal group
`O_n(ℂ)` onto `O(n)`, and `SO_n(ℂ)` onto `SO(n)`.

## Main definitions

* `orthogonalUnit A h`: the matrix `A` with `Aᵀ A = 1` as an invertible matrix.
* `realFactor A h`: the unitary factor of `A`, as a real matrix.

## Main results

* `map_realFactor`: its entries, read in `ℂ`, are those of the unitary factor.
* `transpose_realFactor_mul`, `det_realFactor`: it is orthogonal, and of determinant `1` if `A` is.
* `realFactor_map_ofReal`: a real orthogonal matrix is its own factor.
* `continuous_realFactor`: it is continuous in `A`.

## References

None read for this file: the polar decomposition is TauCeti's.
-/

open Matrix TauCeti
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace AtlasOfSpheres

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A complex matrix with `Aᵀ A = 1` as an invertible matrix; the inverse is `Aᵀ`. -/
def orthogonalUnit (A : Matrix ι ι ℂ) (h : Aᵀ * A = 1) : GL ι ℂ :=
  ⟨A, Aᵀ, mul_eq_one_comm.1 h, h⟩

/-- The unitary factor of a complex orthogonal matrix, as a real matrix. -/
def realFactor (A : Matrix ι ι ℂ) (h : Aᵀ * A = 1) : Matrix ι ι ℝ :=
  ((orthogonalUnit A h).polarUnitary : Matrix ι ι ℂ).map Complex.re

variable {A : Matrix ι ι ℂ} (h : Aᵀ * A = 1)

/-- The unitary factor of an orthogonal matrix is orthogonal. -/
lemma transpose_polarUnitary_mul :
    (orthogonalUnit A h).polarUnitary.valᵀ * (orthogonalUnit A h).polarUnitary.val = 1 := by
  have h₁ : orthogonalUnit A h ∈ GLOrthogonal ι ℂ := GLOrthogonal.mem_iff.2 h
  have h₂ := GLOrthogonal.mem_iff.1 (GLOrthogonal.toUnits_polarUnitary_mem h₁)
  rwa [Unitary.val_toUnits_apply] at h₂

/-- *The unitary factor of a complex orthogonal matrix is real*: its transpose and its conjugate
transpose are both its inverse. -/
lemma map_realFactor :
    (realFactor A h).map Complex.ofReal = (orthogonalUnit A h).polarUnitary := by
  set U := (orthogonalUnit A h).polarUnitary with hU
  have h₁ : (U : Matrix ι ι ℂ)ᵀ = star (U : Matrix ι ι ℂ) :=
    left_inv_eq_right_inv (transpose_polarUnitary_mul h) (Unitary.mul_star_self_of_mem U.property)
  ext i j
  exact Complex.conj_eq_iff_re.1 (congrFun (congrFun h₁ j) i).symm

/-- The real factor is an orthogonal matrix. -/
lemma transpose_realFactor_mul : (realFactor A h)ᵀ * realFactor A h = 1 := by
  apply Matrix.map_injective Complex.ofReal_injective
  have h₁ := transpose_polarUnitary_mul h
  rw [← map_realFactor h, ← transpose_map] at h₁
  exact (Matrix.map_mul (f := Complex.ofRealHom)).trans
    (h₁.trans (Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one).symm)

/-- The real factor of a matrix of determinant `1` has determinant `1`. -/
lemma det_realFactor (hd : A.det = 1) : (realFactor A h).det = 1 := by
  apply Complex.ofReal_injective
  refine (Complex.ofRealHom.map_det _).trans ?_
  refine (congrArg det (map_realFactor h)).trans ?_
  exact GeneralLinearGroup.det_polarUnitary_of_det_eq_one _ hd

/-- A real matrix with `Bᵀ B = 1` of determinant `1` is in the special orthogonal group. -/
lemma mem_specialUnitaryGroup_real {B : Matrix ι ι ℝ} (hB : Bᵀ * B = 1) (hd : B.det = 1) :
    B ∈ specialUnitaryGroup ι ℝ :=
  mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; exact hB), hd⟩

/-- A real orthogonal matrix is its own real factor. -/
lemma realFactor_map_ofReal {B : Matrix ι ι ℝ}
    (hB : (B.map Complex.ofReal)ᵀ * B.map Complex.ofReal = 1) :
    realFactor (B.map Complex.ofReal) hB = B := by
  have hs : star (B.map Complex.ofReal) = (B.map Complex.ofReal)ᵀ := by
    ext i j
    exact Complex.conj_ofReal _
  have hu : B.map Complex.ofReal ∈ unitary (Matrix ι ι ℂ) :=
    Unitary.mem_iff.2 ⟨hs ▸ hB, hs ▸ mul_eq_one_comm.1 hB⟩
  have h₁ : (orthogonalUnit _ hB).polarUnitary = ⟨B.map Complex.ofReal, hu⟩ :=
    Units.polarUnitary_eq_of_mul_eq _ zero_le_one (one_mul _)
  rw [realFactor, h₁]
  ext i j
  exact Complex.ofReal_re _

/-- The real factor of the unit matrix is the unit matrix. -/
lemma realFactor_one (h₁ : (1 : Matrix ι ι ℂ)ᵀ * 1 = 1) : realFactor 1 h₁ = 1 := by
  have h₂ : (orthogonalUnit _ h₁).polarUnitary = 1 :=
    Units.polarUnitary_eq_of_mul_eq _ zero_le_one (one_mul _)
  rw [realFactor, h₂]
  exact Matrix.map_one _ Complex.zero_re Complex.one_re

/-- The real factor is continuous in the matrix. -/
lemma continuous_realFactor {T : Type*} [TopologicalSpace T] {F : T → Matrix ι ι ℂ}
    (hF : Continuous F) (h : ∀ t, (F t)ᵀ * F t = 1) :
    Continuous fun t ↦ realFactor (F t) (h t) := by
  have h₁ : Continuous fun t ↦ orthogonalUnit (F t) (h t) :=
    Units.continuous_iff.2 ⟨hF, hF.matrix_transpose⟩
  exact (continuous_coe_polarUnitary.comp h₁).matrix_map Complex.continuous_re

/-- A matrix that preserves the sum of the squares of the coordinates is orthogonal. -/
lemma transpose_mul_eq_one_of_sum_sq (h : ∀ v, ∑ i, (A *ᵥ v) i ^ 2 = ∑ i, v i ^ 2) :
    Aᵀ * A = 1 := by
  have hd (v : ι → ℂ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
    simpa only [dotProduct, ← pow_two] using h v
  have hp (v w : ι → ℂ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
    have h₁ := hd (v + w)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hd] at h₁
    rw [dotProduct_comm (A *ᵥ w), dotProduct_comm w v] at h₁
    linear_combination h₁ / 2
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  refine dotProduct_eq _ _ fun w ↦ ?_
  rw [← mulVec_mulVec, one_mulVec, ← hp (Pi.single j 1) w, mulVec_transpose, ← dotProduct_mulVec]

end AtlasOfSpheres
