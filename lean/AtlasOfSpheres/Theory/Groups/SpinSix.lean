/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
import AtlasOfSpheres.Theory.Groups.SpinFive
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The covering `SU(4) → SO(6)`

The group $SU(4)$ acts on the antisymmetric $4 \times 4$ complex matrices, $\Lambda^2 \mathbb{C}^4$,
by $Z \mapsto A Z A^{\mathsf T}$. This action preserves the Pfaffian, because $\det A = 1$, and the
Hermitian form $\operatorname{tr}(Z W^*)$, because $A$ is unitary; so it preserves the real form
$$V = \{ Z : \tilde Z = -Z^* \}, \qquad
  Z = \begin{pmatrix} 0 & a & b & c \\ -a & 0 & \bar c & -\bar b \\ -b & -\bar c & 0 & \bar a \\
    -c & \bar b & -\bar a & 0 \end{pmatrix},$$
where $\tilde Z$ is the Pfaffian adjugate, $Z \tilde Z = -\operatorname{Pf}(Z)$. On $V \cong
\mathbb{R}^6$ the Pfaffian is the square of the norm, $Z Z^* = |Z|^2$, so $SU(4)$ acts by
rotations. This is the map $SU(4) = \operatorname{Spin}(6) \to SO(6)$ of the atlas
(`spin_cover_su`).

## Main definitions

* `SpinSix.vecMat`: the matrix of $V$ with the six real coordinates $v$.
* `SpinSix.rot`: the matrix of $Z \mapsto A Z A^{\mathsf T}$ on $V$.
* `SpinSix.rotSO`: the homomorphism $SU(4) \to SO(6)$.

## Main results

* `SpinSix.vecMat_conjLin`: $A Z A^{\mathsf T}$ is in $V$ for $Z$ in $V$ and $A$ in $SU(4)$.
* `SpinSix.rot_mem_orthogonalGroup`, `SpinSix.det_rot`: the action is by rotations.

## Generality

The compact form only: the matrices are over $\mathbb{C}$ and the real form is the one on which
the Pfaffian is positive definite. Over a field with a polarized quadratic form of dimension six
TauCeti has $\operatorname{Spin}(Q) \cong SL_4$ (`TauCeti.spinGroupEquivSpecialLinearGroupOfFinrankEqSix`);
the form of the compact group has no polarization over $\mathbb{R}$, so that statement does not
apply here.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, 6.17 (the coverings in
  low rank): read for the atlas (`docs/VERIFICATION.md`), not again for this file. The model on
  $\Lambda^2 \mathbb{C}^4$ is the classical one and was written down directly.
-/

open Matrix Complex TauCeti
open scoped ComplexConjugate

noncomputable section

namespace AtlasOfSpheres.SpinSix

/-- The `4 × 4` complex matrices. -/
abbrev M4 : Type := Matrix (Fin 4) (Fin 4) ℂ

/-! ## Antisymmetric matrices and the Pfaffian adjugate -/

/-- The antisymmetric matrix with the entries `a, b, c, d, e, f` above the diagonal. -/
def skew (a b c d e f : ℂ) : M4 :=
  !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

/-- `skew` is antisymmetric. -/
lemma transpose_skew (a b c d e f : ℂ) : (skew a b c d e f)ᵀ = -skew a b c d e f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

/-- An antisymmetric matrix is the `skew` of its entries above the diagonal. -/
lemma eq_skew {X : M4} (hX : Xᵀ = -X) :
    X = skew (X 0 1) (X 0 2) (X 0 3) (X 1 2) (X 1 3) (X 2 3) := by
  have h (i j : Fin 4) : X j i = -X i j := congrFun (congrFun hX i) j
  have h0 (i : Fin 4) : X i i = 0 := self_eq_neg.1 (h i i)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, h0, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

/-- The conjugate transpose of `skew`. -/
lemma star_skew (a b c d e f : ℂ) :
    star (skew a b c d e f) = -skew (conj a) (conj b) (conj c) (conj d) (conj e) (conj f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, Matrix.star_apply]

/-- **The Pfaffian adjugate**: $Z \tilde Z = -\operatorname{Pf}(Z)$ for an antisymmetric
$4 \times 4$ matrix $Z$, with $\tilde Z$ the matrix of the complementary entries. -/
theorem skew_mul_adjugate (a b c d e f : ℂ) :
    skew a b c d e f * skew f (-e) d c (-b) a = -(a * f - b * e + c * d) • (1 : M4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The Pfaffian adjugate on the other side: $\tilde Z Z = -\operatorname{Pf}(Z)$. -/
theorem adjugate_mul_skew (a b c d e f : ℂ) :
    skew f (-e) d c (-b) a * skew a b c d e f = -(a * f - b * e + c * d) • (1 : M4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The Pfaffian of `skew`. -/
lemma pfaffian_skew (a b c d e f : ℂ) :
    (skew a b c d e f).pfaffian = a * f - b * e + c * d := by
  rw [pfaffian_fin_four]
  simp [skew]

/-- The determinant of an antisymmetric `4 × 4` matrix is the square of its Pfaffian. -/
lemma det_skew (a b c d e f : ℂ) : (skew a b c d e f).det = (a * f - b * e + c * d) ^ 2 := by
  rw [det_fin_four]
  simp [skew]
  ring

/-- **An antisymmetric matrix $Z$ with $Z Z^* = s$ and $\operatorname{Pf}(Z) = s \ne 0$ is in the
real form**: $Z \tilde Z = -s = -Z Z^*$ and $Z$ is invertible, so $\tilde Z = -Z^*$. -/
theorem adjugate_eq_of_mul_star {a b c d e f : ℂ} {s : ℂ} (hs : s ≠ 0)
    (h1 : skew a b c d e f * star (skew a b c d e f) = s • (1 : M4))
    (h2 : a * f - b * e + c * d = s) : f = conj a ∧ e = -conj b ∧ d = conj c := by
  have hD : skew a b c d e f * skew f (-e) d c (-b) a = -s • (1 : M4) := by
    rw [skew_mul_adjugate, h2]
  have hL : (s⁻¹ • star (skew a b c d e f)) * skew a b c d e f = 1 := by
    rw [mul_eq_one_comm, mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h : skew f (-e) d c (-b) a = -star (skew a b c d e f) := by
    calc skew f (-e) d c (-b) a
        = (s⁻¹ • star (skew a b c d e f)) * (skew a b c d e f * skew f (-e) d c (-b) a) := by
          rw [← mul_assoc, hL, one_mul]
      _ = (s⁻¹ • star (skew a b c d e f)) * (skew a b c d e f * -star (skew a b c d e f)) := by
          rw [hD, mul_neg, h1, neg_smul]
      _ = -star (skew a b c d e f) := by rw [← mul_assoc, hL, one_mul]
  rw [star_skew, neg_neg] at h
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h03 := congrFun (congrFun h 0) 3
  refine ⟨by simpa [skew] using h01, ?_, by simpa [skew] using h03⟩
  have : -e = conj b := by simpa [skew] using h02
  rw [← this, neg_neg]

/-! ## The real form -/

/-- **The matrix of the real form with the six real coordinates `v`**: the antisymmetric matrix
with first row `(0, a, b, c)`, `a = v₀ + v₁ i`, `b = v₂ + v₃ i`, `c = v₄ + v₅ i`, and with
$\tilde Z = -Z^*$. -/
def vecMat (v : Fin 6 → ℝ) : M4 :=
  skew (v 0 + v 1 * I) (v 2 + v 3 * I) (v 4 + v 5 * I) (conj (v 4 + v 5 * I : ℂ))
    (-conj (v 2 + v 3 * I : ℂ)) (conj (v 0 + v 1 * I : ℂ))

/-- The six real coordinates of a matrix: the real and imaginary parts of the first row. -/
def coord (X : M4) : Fin 6 → ℝ :=
  ![(X 0 1).re, (X 0 1).im, (X 0 2).re, (X 0 2).im, (X 0 3).re, (X 0 3).im]

/-- The coordinates of `vecMat v` are `v`. -/
lemma coord_vecMat (v : Fin 6 → ℝ) : coord (vecMat v) = v := by
  ext a
  fin_cases a <;> simp [coord, vecMat, skew]

/-- `vecMat v` is antisymmetric. -/
lemma transpose_vecMat (v : Fin 6 → ℝ) : (vecMat v)ᵀ = -vecMat v := transpose_skew _ _ _ _ _ _

/-- A matrix of the real form is the matrix of its coordinates. -/
lemma vecMat_coord {X : M4} (hX : Xᵀ = -X) (hf : X 2 3 = conj (X 0 1))
    (he : X 1 3 = -conj (X 0 2)) (hd : X 1 2 = conj (X 0 3)) : vecMat (coord X) = X := by
  refine Eq.trans ?_ (eq_skew hX).symm
  rw [hf, he, hd]
  simp [vecMat, coord]

/-- The sum of the three norm squares is the dot product. -/
lemma pfaffian_coords (v : Fin 6 → ℝ) :
    (v 0 + v 1 * I : ℂ) * conj (v 0 + v 1 * I : ℂ) -
        (v 2 + v 3 * I : ℂ) * -conj (v 2 + v 3 * I : ℂ) +
      (v 4 + v 5 * I : ℂ) * conj (v 4 + v 5 * I : ℂ) = ((v ⬝ᵥ v : ℝ) : ℂ) := by
  simp only [mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.normSq_add_mul_I, dotProduct,
    Fin.sum_univ_six]
  push_cast
  ring

/-- **The Clifford relation**: $Z Z^* = |v|^2$ for the matrix $Z$ of the real form with
coordinates $v$. -/
theorem vecMat_mul_star (v : Fin 6 → ℝ) : vecMat v * star (vecMat v) = (v ⬝ᵥ v) • (1 : M4) := by
  have h := skew_mul_adjugate (v 0 + v 1 * I) (v 2 + v 3 * I) (v 4 + v 5 * I)
    (conj (v 4 + v 5 * I : ℂ)) (-conj (v 2 + v 3 * I : ℂ)) (conj (v 0 + v 1 * I : ℂ))
  rw [neg_neg, pfaffian_coords] at h
  rw [vecMat, star_skew, mul_neg]
  simp only [map_neg, Complex.conj_conj]
  rw [h, neg_smul, neg_neg, Complex.coe_smul]

/-- The Clifford relation on the other side: $Z^* Z = |v|^2$. -/
theorem star_vecMat_mul (v : Fin 6 → ℝ) : star (vecMat v) * vecMat v = (v ⬝ᵥ v) • (1 : M4) := by
  have h := adjugate_mul_skew (v 0 + v 1 * I) (v 2 + v 3 * I) (v 4 + v 5 * I)
    (conj (v 4 + v 5 * I : ℂ)) (-conj (v 2 + v 3 * I : ℂ)) (conj (v 0 + v 1 * I : ℂ))
  rw [neg_neg, pfaffian_coords] at h
  rw [vecMat, star_skew, neg_mul]
  simp only [map_neg, Complex.conj_conj]
  rw [h, neg_smul, neg_neg, Complex.coe_smul]

/-- The Pfaffian of the real form is the square of the norm. -/
lemma pfaffian_vecMat (v : Fin 6 → ℝ) : (vecMat v).pfaffian = ((v ⬝ᵥ v : ℝ) : ℂ) := by
  rw [vecMat, pfaffian_skew, pfaffian_coords]

/-- `v ↦ vecMat v` as a linear map. -/
def vecMatLin : (Fin 6 → ℝ) →ₗ[ℝ] M4 where
  toFun := vecMat
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMat, skew] <;> ring
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMat, skew] <;> ring

/-- The coordinates as a linear map. -/
def coordLin : M4 →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := coord
  map_add' X Y := by
    ext a
    fin_cases a <;> simp [coord]
  map_smul' r X := by
    ext a
    fin_cases a <;> simp [coord]

/-- The diagonal of `vecMat v` is zero. -/
lemma vecMat_apply_self (v : Fin 6 → ℝ) (i : Fin 4) : vecMat v i i = 0 := by
  fin_cases i <;> simp [vecMat, skew]

/-- **An antisymmetric matrix $X$ with $X X^* = s \ne 0$ and $\operatorname{Pf}(X) = s$ is the
matrix of its coordinates** (`adjugate_eq_of_mul_star`, `vecMat_coord`). -/
theorem vecMat_coord_of_mul_star {X : M4} (hX : Xᵀ = -X) {s : ℂ} (hs : s ≠ 0)
    (h1 : X * star X = s • (1 : M4)) (h2 : X.pfaffian = s) : vecMat (coord X) = X := by
  obtain ⟨hf, he, hd⟩ := adjugate_eq_of_mul_star (a := X 0 1) (b := X 0 2) (c := X 0 3)
    (d := X 1 2) (e := X 1 3) (f := X 2 3) hs (by rw [← eq_skew hX]; exact h1)
    (by rw [← pfaffian_skew, ← eq_skew hX]; exact h2)
  exact vecMat_coord hX hf he hd

/-! ## The action of `SU(4)` -/

/-- The transpose of a unitary matrix is unitary. -/
lemma transpose_mul_star_transpose {A : M4} (hA : A ∈ unitary M4) : Aᵀ * star Aᵀ = 1 := by
  have h : star Aᵀ = (star A)ᵀ := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_transpose,
      transpose_conjTranspose]
  rw [h, ← transpose_mul, Unitary.star_mul_self_of_mem hA, transpose_one]

/-- The action of a matrix on the antisymmetric matrices, $Z \mapsto A Z A^{\mathsf T}$, in the
coordinates of the real form. -/
def conjLin (A : M4) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
  coordLin ∘ₗ (LinearMap.mulLeft ℝ A ∘ₗ LinearMap.mulRight ℝ Aᵀ) ∘ₗ vecMatLin

lemma conjLin_apply (A : M4) (v : Fin 6 → ℝ) :
    conjLin A v = coord (A * (vecMat v * Aᵀ)) := rfl

/-- $A Z A^{\mathsf T}$ is antisymmetric if $Z$ is. -/
lemma transpose_mul_mul_transpose (A : M4) {Z : M4} (hZ : Zᵀ = -Z) :
    (A * (Z * Aᵀ))ᵀ = -(A * (Z * Aᵀ)) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hZ, mul_assoc, neg_mul, mul_neg]

/-- For unitary $A$ and $W = A Z A^{\mathsf T}$: $W W^* = A (Z Z^*) A^*$. -/
theorem mul_mul_transpose_mul_star {A : M4} (hA : A ∈ unitary M4) (Z : M4) :
    A * (Z * Aᵀ) * star (A * (Z * Aᵀ)) = A * (Z * star Z) * star A := by
  rw [star_mul, star_mul]
  calc A * (Z * Aᵀ) * (star Aᵀ * star Z * star A)
      = A * (Z * (Aᵀ * star Aᵀ) * star Z) * star A := by simp only [mul_assoc]
    _ = A * (Z * star Z) * star A := by rw [transpose_mul_star_transpose hA, mul_one]

/-- For unitary $A$ and $Z$ in the real form with coordinates $v$: $W W^* = |v|^2$ for
$W = A Z A^{\mathsf T}$. -/
theorem mul_mul_transpose_mul_star_vecMat {A : M4} (hA : A ∈ unitary M4) (v : Fin 6 → ℝ) :
    A * (vecMat v * Aᵀ) * star (A * (vecMat v * Aᵀ)) = (v ⬝ᵥ v) • (1 : M4) := by
  rw [mul_mul_transpose_mul_star hA, vecMat_mul_star, mul_smul_comm, mul_one, smul_mul_assoc,
    Unitary.mul_star_self_of_mem hA]

/-- **The action of $SU(4)$ preserves the real form**: for $Z$ in the real form,
$W = A Z A^{\mathsf T}$ is antisymmetric, $W W^* = |v|^2$ because $A$ is unitary
(`mul_mul_transpose_mul_star_vecMat`), and $\operatorname{Pf}(W) = \det(A) \operatorname{Pf}(Z) =
|v|^2$ because $\det A = 1$ (TauCeti, `Matrix.pfaffian_mul_mul_transpose`); so $W$ is in the real
form (`vecMat_coord_of_mul_star`). -/
theorem vecMat_conjLin {A : M4} (hA : A ∈ specialUnitaryGroup (Fin 4) ℂ) (v : Fin 6 → ℝ) :
    vecMat (conjLin A v) = A * (vecMat v * Aᵀ) := by
  obtain ⟨hU, hdet⟩ := mem_specialUnitaryGroup_iff.1 hA
  by_cases hv : v ⬝ᵥ v = 0
  · have h0 : vecMat (0 : Fin 6 → ℝ) = 0 := vecMatLin.map_zero
    rw [dotProduct_self_eq_zero.1 hv, map_zero, h0, zero_mul, mul_zero]
  · rw [conjLin_apply]
    refine vecMat_coord_of_mul_star (transpose_mul_mul_transpose A (transpose_vecMat v))
      (s := ((v ⬝ᵥ v : ℝ) : ℂ)) (Complex.ofReal_ne_zero.2 hv) ?_ ?_
    · rw [mul_mul_transpose_mul_star_vecMat hU, Complex.coe_smul]
    · rw [← mul_assoc, pfaffian_mul_mul_transpose _ _ (transpose_vecMat v) (vecMat_apply_self v),
        hdet, one_mul, pfaffian_vecMat]

theorem conjLin_one : conjLin 1 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  simp [conjLin_apply, coord_vecMat]

theorem conjLin_mul {A B : M4} (hB : B ∈ specialUnitaryGroup (Fin 4) ℂ) :
    conjLin (A * B) = conjLin A ∘ₗ conjLin B := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, conjLin_apply, conjLin_apply, vecMat_conjLin hB]
  simp only [transpose_mul, mul_assoc]

/-- The action of $SU(4)$ preserves the norm: $|w|^2 = W W^* = |v|^2$. -/
theorem dotProduct_conjLin {A : M4} (hA : A ∈ specialUnitaryGroup (Fin 4) ℂ) (v : Fin 6 → ℝ) :
    conjLin A v ⬝ᵥ conjLin A v = v ⬝ᵥ v := by
  have h : ((conjLin A v ⬝ᵥ conjLin A v) • (1 : M4)) = (v ⬝ᵥ v) • (1 : M4) := by
    rw [← vecMat_mul_star, vecMat_conjLin hA,
      mul_mul_transpose_mul_star_vecMat (mem_specialUnitaryGroup_iff.1 hA).1]
  simpa using congrArg (fun X : M4 ↦ (X 0 0).re) h

/-! ## The rotation of a matrix of `SU(4)` -/

/-- The matrix of $Z \mapsto A Z A^{\mathsf T}$ on the real form: a rotation of $\mathbb{R}^6$ for
$A$ in $SU(4)$. -/
def rot (A : M4) : Matrix (Fin 6) (Fin 6) ℝ := LinearMap.toMatrix' (conjLin A)

lemma rot_mulVec (A : M4) (v : Fin 6 → ℝ) : rot A *ᵥ v = conjLin A v :=
  LinearMap.toMatrix'_mulVec _ _

theorem rot_one : rot 1 = 1 := by rw [rot, conjLin_one, LinearMap.toMatrix'_id]

theorem rot_mul {A B : M4} (hB : B ∈ specialUnitaryGroup (Fin 4) ℂ) :
    rot (A * B) = rot A * rot B := by
  rw [rot, conjLin_mul hB, LinearMap.toMatrix'_comp, rot, rot]

lemma rot_eq_of_conjLin {A : M4} {R : Matrix (Fin 6) (Fin 6) ℝ}
    (h : ∀ x, conjLin A x = R *ᵥ x) : rot A = R := by
  have : conjLin A = R.mulVecLin :=
    LinearMap.ext fun x ↦ (h x).trans (Matrix.mulVecLin_apply R x).symm
  rw [rot, this, Matrix.toMatrix'_mulVecLin]

/-- The rotation of a matrix of $SU(4)$ is orthogonal: it preserves the norm
(`dotProduct_conjLin`), so the inner product. -/
theorem rot_mem_orthogonalGroup {A : M4} (hA : A ∈ specialUnitaryGroup (Fin 4) ℂ) :
    rot A ∈ Matrix.orthogonalGroup (Fin 6) ℝ := by
  refine Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.2 fun x y ↦ ?_
  have h := dotProduct_conjLin hA (x + y)
  have hx := dotProduct_conjLin hA x
  have hy := dotProduct_conjLin hA y
  rw [map_add] at h
  simp only [add_dotProduct, dotProduct_add] at h
  rw [rot_mulVec, rot_mulVec]
  linarith [dotProduct_comm (conjLin A y) (conjLin A x), dotProduct_comm y x]

lemma rot_apply (A : M4) (a b : Fin 6) :
    rot A a b = coord (A * (vecMat (Pi.single b 1) * Aᵀ)) a := by
  have : rot A a b = (rot A *ᵥ Pi.single b 1) a := by simp
  rw [this, rot_mulVec, conjLin_apply]

lemma continuous_coord : Continuous coord :=
  coordLin.continuous_of_finiteDimensional

theorem continuous_rot : Continuous rot := by
  refine continuous_matrix fun a b ↦ ?_
  have h1 : Continuous fun A : M4 ↦ A * (vecMat (Pi.single b 1) * Aᵀ) :=
    Continuous.matrix_mul continuous_id
      (Continuous.matrix_mul continuous_const continuous_id.matrix_transpose)
  have h : Continuous fun A : M4 ↦ coord (A * (vecMat (Pi.single b 1) * Aᵀ)) a :=
    (continuous_apply a).comp (continuous_coord.comp h1)
  exact h.congr fun A ↦ (rot_apply A a b).symm

/-- **The rotation of a matrix of $SU(4)$ has determinant one**: the determinant is continuous
with values $\pm 1$, it is $1$ at the identity, and $SU(4)$ is connected (TauCeti). -/
theorem det_rot (A : SU 4) : (rot A.1).det = 1 := by
  have hc : Continuous fun B : SU 4 ↦ (rot B.1).det :=
    (continuous_rot.comp continuous_subtypeVal).matrix_det
  have hsq (B : SU 4) : (rot B.1).det * (rot B.1).det = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 6) ℝ).1 (rot_mem_orthogonalGroup B.2)
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at this
  by_contra hne
  have hneg : (rot A.1).det = -1 := by
    have : ((rot A.1).det - 1) * ((rot A.1).det + 1) = 0 := by linear_combination hsq A
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have h1 : (rot (1 : SU 4).1).det = 1 := by
    rw [OneMemClass.coe_one, rot_one, Matrix.det_one]
  obtain ⟨B, hB⟩ := intermediate_value_univ A (1 : SU 4) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [hneg, h1]; constructor <;> norm_num)
  have := hsq B
  simp only at hB
  rw [hB] at this
  norm_num at this

/-- **The homomorphism $SU(4) \to SO(6)$**: the action of $SU(4)$ on the real form of
$\Lambda^2 \mathbb{C}^4$ by $Z \mapsto A Z A^{\mathsf T}$. This is the map `spin_cover_su` of the
atlas. -/
def rotSO : SU 4 →* SO 6 where
  toFun A := ⟨rot A.1,
    Matrix.mem_specialOrthogonalGroup_iff.2 ⟨rot_mem_orthogonalGroup A.2, det_rot A⟩⟩
  map_one' := Subtype.ext rot_one
  map_mul' _ B := Subtype.ext (rot_mul B.2)

theorem continuous_rotSO : Continuous rotSO :=
  (continuous_rot.comp continuous_subtypeVal).subtype_mk _

end AtlasOfSpheres.SpinSix
