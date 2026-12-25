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

The group $`SU(4)` acts on the antisymmetric $`4 \times 4` complex matrices,
$`\Lambda^2 \mathbb{C}^4`, by $`Z \mapsto A Z A^{\mathsf T}`. This action preserves the Pfaffian,
because $`\det A = 1`, and the Hermitian form $`\operatorname{tr}(Z W^*)`, because $`A` is unitary;
so it preserves the real form $$`V = \{ Z : \tilde Z = -Z^* \}, \qquad
  Z = \begin{pmatrix} 0 & a & b & c \\ -a & 0 & \bar c & -\bar b \\ -b & -\bar c & 0 & \bar a \\
    -c & \bar b & -\bar a & 0 \end{pmatrix},`
where $`\tilde Z` is the Pfaffian adjugate, $`Z \tilde Z = -\operatorname{Pf}(Z)`. On $`V \cong
\mathbb{R}^6` the Pfaffian is the square of the norm, $`Z Z^* = |Z|^2`, so $`SU(4)` acts by
rotations. This is the map $`SU(4) = \operatorname{Spin}(6) \to SO(6)` of the atlas
(`spin_cover_su`).

## Main definitions

* `SpinSix.vecMat`: the matrix of $`V` with the six real coordinates $`v`.
* `SpinSix.rot`: the matrix of $`Z \mapsto A Z A^{\mathsf T}` on $`V`.
* `SpinSix.rotSO`: the homomorphism $`SU(4) \to SO(6)`.

* `spinCoverSU`: the homomorphism $`\pi_i(SU(4)) \to \pi_i(SO(6))`.

## Main results

* `SpinSix.vecMat_conjLin`: $`A Z A^{\mathsf T}` is in $`V` for $`Z` in $`V` and $`A` in $`SU(4)`.
* `SpinSix.rot_mem_orthogonalGroup`, `SpinSix.det_rot`: the action is by rotations.
* `SpinSix.coe_ker_rotSO`: the kernel is $`\{\pm 1\}`
  (`SpinSix.eq_one_or_neg_one_of_rot_eq_one`, `SpinSix.rot_neg_one`). A matrix in the kernel
  has $`A Z = Z \bar A` for every antisymmetric $`Z`, so it is a real multiple of the identity.
* `SpinSix.rot_pairMat`, `SpinSix.exists_rot_eq`: the map is onto. For nonzero $`x`, $`y` the
  matrix $`X Y^* / (|x| |y|)` is in $`SU(4)` and acts as the product of the reflections in the
  hyperplanes of $`x` and $`y`; these products generate $`SO(6)` (TauCeti).
* `SpinSix.isCoveringMap_rotSO`: so it is a covering map
  (`MonoidHom.isCoveringMap_of_finite_ker`).
* `spinCoverSU_bijective`: $`\pi_i(SU(4)) \cong \pi_i(SO(6))` for $`i \ge 2`, the map rule
  `spin_cover_su_iso` of the atlas.

## Generality

The compact form only: the matrices are over $`\mathbb{C}` and the real form is the one on which
the Pfaffian is positive definite. Over a field with a polarized quadratic form of dimension six
TauCeti has $`\operatorname{Spin}(Q) \cong SL_4`
(`TauCeti.spinGroupEquivSpecialLinearGroupOfFinrankEqSix`); the form of the compact group has no
polarization over $`\mathbb{R}`, so that statement does not apply here.

## References

* M. Mimura, H. Toda, _Topology of Lie groups, I and II_, AMS 1991, Ch. IV, 6.17 (the coverings in
  low rank): read for the atlas (`docs/VERIFICATION.md`), not again for this file. The model on
  $`\Lambda^2 \mathbb{C}^4` is the classical one and was written down directly.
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

/-- *The Pfaffian adjugate*: $`Z \tilde Z = -\operatorname{Pf}(Z)` for an antisymmetric
$`4 \times 4` matrix $`Z`, with $`\tilde Z` the matrix of the complementary entries. -/
theorem skew_mul_adjugate (a b c d e f : ℂ) :
    skew a b c d e f * skew f (-e) d c (-b) a = -(a * f - b * e + c * d) • (1 : M4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The Pfaffian adjugate on the other side: $`\tilde Z Z = -\operatorname{Pf}(Z)`. -/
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

/-- *An antisymmetric matrix $`Z` with $`Z Z^* = s` and $`\operatorname{Pf}(Z) = s \ne 0` is in the
real form*: $`Z \tilde Z = -s = -Z Z^*` and $`Z` is invertible, so $`\tilde Z = -Z^*`. -/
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

/-- *The matrix of the real form with the six real coordinates `v`*: the antisymmetric matrix
with first row `(0, a, b, c)`, `a = v₀ + v₁ i`, `b = v₂ + v₃ i`, `c = v₄ + v₅ i`, and with
$`\tilde Z = -Z^*`. -/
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

/-- *The Clifford relation*: $`Z Z^* = |v|^2` for the matrix $`Z` of the real form with
coordinates $`v`. -/
theorem vecMat_mul_star (v : Fin 6 → ℝ) : vecMat v * star (vecMat v) = (v ⬝ᵥ v) • (1 : M4) := by
  have h := skew_mul_adjugate (v 0 + v 1 * I) (v 2 + v 3 * I) (v 4 + v 5 * I)
    (conj (v 4 + v 5 * I : ℂ)) (-conj (v 2 + v 3 * I : ℂ)) (conj (v 0 + v 1 * I : ℂ))
  rw [neg_neg, pfaffian_coords] at h
  rw [vecMat, star_skew, mul_neg]
  simp only [map_neg, Complex.conj_conj]
  rw [h, neg_smul, neg_neg, Complex.coe_smul]

/-- The Clifford relation on the other side: $`Z^* Z = |v|^2`. -/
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

/-- *An antisymmetric matrix $`X` with $`X X^* = s \ne 0` and $`\operatorname{Pf}(X) = s` is the
matrix of its coordinates* (`adjugate_eq_of_mul_star`, `vecMat_coord`). -/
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

/-- The action of a matrix on the antisymmetric matrices, $`Z \mapsto A Z A^{\mathsf T}`, in the
coordinates of the real form. -/
def conjLin (A : M4) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
  coordLin ∘ₗ (LinearMap.mulLeft ℝ A ∘ₗ LinearMap.mulRight ℝ Aᵀ) ∘ₗ vecMatLin

/-- `conjLin A v` is the vector of coordinates of $`A Z A^{\mathsf T}`, for $`Z` the matrix of `v`. -/
lemma conjLin_apply (A : M4) (v : Fin 6 → ℝ) :
    conjLin A v = coord (A * (vecMat v * Aᵀ)) := rfl

/-- $`A Z A^{\mathsf T}` is antisymmetric if $`Z` is. -/
lemma transpose_mul_mul_transpose (A : M4) {Z : M4} (hZ : Zᵀ = -Z) :
    (A * (Z * Aᵀ))ᵀ = -(A * (Z * Aᵀ)) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hZ, mul_assoc, neg_mul, mul_neg]

/-- For unitary $`A` and $`W = A Z A^{\mathsf T}`: $`W W^* = A (Z Z^*) A^*`. -/
theorem mul_mul_transpose_mul_star {A : M4} (hA : A ∈ unitary M4) (Z : M4) :
    A * (Z * Aᵀ) * star (A * (Z * Aᵀ)) = A * (Z * star Z) * star A := by
  rw [star_mul, star_mul]
  calc A * (Z * Aᵀ) * (star Aᵀ * star Z * star A)
      = A * (Z * (Aᵀ * star Aᵀ) * star Z) * star A := by simp only [mul_assoc]
    _ = A * (Z * star Z) * star A := by rw [transpose_mul_star_transpose hA, mul_one]

/-- For unitary $`A` and $`Z` in the real form with coordinates $`v`: $`W W^* = |v|^2` for
$`W = A Z A^{\mathsf T}`. -/
theorem mul_mul_transpose_mul_star_vecMat {A : M4} (hA : A ∈ unitary M4) (v : Fin 6 → ℝ) :
    A * (vecMat v * Aᵀ) * star (A * (vecMat v * Aᵀ)) = (v ⬝ᵥ v) • (1 : M4) := by
  rw [mul_mul_transpose_mul_star hA, vecMat_mul_star, mul_smul_comm, mul_one, smul_mul_assoc,
    Unitary.mul_star_self_of_mem hA]

/-- *The action of $`SU(4)` preserves the real form*: for $`Z` in the real form,
$`W = A Z A^{\mathsf T}` is antisymmetric, $`W W^* = |v|^2` because $`A` is unitary
(`mul_mul_transpose_mul_star_vecMat`), and $`\operatorname{Pf}(W) = \det(A) \operatorname{Pf}(Z) =
|v|^2` because $`\det A = 1` (TauCeti, `Matrix.pfaffian_mul_mul_transpose`); so $`W` is in the real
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

/-- The identity matrix acts as the identity. -/
theorem conjLin_one : conjLin 1 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  simp [conjLin_apply, coord_vecMat]

/-- The action is multiplicative: $`(AB) Z (AB)^{\mathsf T} = A (B Z B^{\mathsf T}) A^{\mathsf T}`,
and $`B Z B^{\mathsf T}` is again in the real form (`vecMat_conjLin`). -/
theorem conjLin_mul {A B : M4} (hB : B ∈ specialUnitaryGroup (Fin 4) ℂ) :
    conjLin (A * B) = conjLin A ∘ₗ conjLin B := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, conjLin_apply, conjLin_apply, vecMat_conjLin hB]
  simp only [transpose_mul, mul_assoc]

/-- The action of $`SU(4)` preserves the norm: $`|w|^2 = W W^* = |v|^2`. -/
theorem dotProduct_conjLin {A : M4} (hA : A ∈ specialUnitaryGroup (Fin 4) ℂ) (v : Fin 6 → ℝ) :
    conjLin A v ⬝ᵥ conjLin A v = v ⬝ᵥ v := by
  have h : ((conjLin A v ⬝ᵥ conjLin A v) • (1 : M4)) = (v ⬝ᵥ v) • (1 : M4) := by
    rw [← vecMat_mul_star, vecMat_conjLin hA,
      mul_mul_transpose_mul_star_vecMat (mem_specialUnitaryGroup_iff.1 hA).1]
  simpa using congrArg (fun X : M4 ↦ (X 0 0).re) h

/-! ## The rotation of a matrix of `SU(4)` -/

/-- The matrix of $`Z \mapsto A Z A^{\mathsf T}` on the real form: a rotation of $`\mathbb{R}^6` for
$`A` in $`SU(4)`. -/
def rot (A : M4) : Matrix (Fin 6) (Fin 6) ℝ := LinearMap.toMatrix' (conjLin A)

/-- The matrix `rot A` acts as `conjLin A`. -/
lemma rot_mulVec (A : M4) (v : Fin 6 → ℝ) : rot A *ᵥ v = conjLin A v :=
  LinearMap.toMatrix'_mulVec _ _

/-- The rotation of the identity matrix is the identity. -/
theorem rot_one : rot 1 = 1 := by rw [rot, conjLin_one, LinearMap.toMatrix'_id]

/-- The rotation is multiplicative (`conjLin_mul`). -/
theorem rot_mul {A B : M4} (hB : B ∈ specialUnitaryGroup (Fin 4) ℂ) :
    rot (A * B) = rot A * rot B := by
  rw [rot, conjLin_mul hB, LinearMap.toMatrix'_comp, rot, rot]

/-- A matrix that acts as `conjLin A` is `rot A`. -/
lemma rot_eq_of_conjLin {A : M4} {R : Matrix (Fin 6) (Fin 6) ℝ}
    (h : ∀ x, conjLin A x = R *ᵥ x) : rot A = R := by
  have : conjLin A = R.mulVecLin :=
    LinearMap.ext fun x ↦ (h x).trans (Matrix.mulVecLin_apply R x).symm
  rw [rot, this, Matrix.toMatrix'_mulVecLin]

/-- The rotation of a matrix of $`SU(4)` is orthogonal: it preserves the norm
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

/-- The entries of `rot A`: the coordinates of the images of the basis vectors. -/
lemma rot_apply (A : M4) (a b : Fin 6) :
    rot A a b = coord (A * (vecMat (Pi.single b 1) * Aᵀ)) a := by
  have : rot A a b = (rot A *ᵥ Pi.single b 1) a := by simp
  rw [this, rot_mulVec, conjLin_apply]

/-- The coordinates are continuous: a linear map of finite-dimensional spaces. -/
lemma continuous_coord : Continuous coord :=
  coordLin.continuous_of_finiteDimensional

/-- The rotation depends continuously on the matrix: its entries are coordinates of products of
matrices (`rot_apply`). -/
theorem continuous_rot : Continuous rot := by
  refine continuous_matrix fun a b ↦ ?_
  have h1 : Continuous fun A : M4 ↦ A * (vecMat (Pi.single b 1) * Aᵀ) :=
    Continuous.matrix_mul continuous_id
      (Continuous.matrix_mul continuous_const continuous_id.matrix_transpose)
  have h : Continuous fun A : M4 ↦ coord (A * (vecMat (Pi.single b 1) * Aᵀ)) a :=
    (continuous_apply a).comp (continuous_coord.comp h1)
  exact h.congr fun A ↦ (rot_apply A a b).symm

/-- *The rotation of a matrix of $`SU(4)` has determinant one*: the determinant is continuous
with values $`\pm 1`, it is $`1` at the identity, and $`SU(4)` is connected (TauCeti). -/
theorem det_rot (A : SU 4) : (rot A.val).det = 1 := by
  have hc : Continuous fun B : SU 4 ↦ (rot B.val).det :=
    (continuous_rot.comp continuous_subtypeVal).matrix_det
  have hsq (B : SU 4) : (rot B.val).det * (rot B.val).det = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 6) ℝ).1 (rot_mem_orthogonalGroup B.property)
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at this
  by_contra hne
  have hneg : (rot A.val).det = -1 := by
    have : ((rot A.val).det - 1) * ((rot A.val).det + 1) = 0 := by linear_combination hsq A
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have h1 : (rot (1 : SU 4).val).det = 1 := by
    rw [OneMemClass.coe_one, rot_one, Matrix.det_one]
  obtain ⟨B, hB⟩ := intermediate_value_univ A (1 : SU 4) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [hneg, h1]; constructor <;> norm_num)
  have := hsq B
  simp only at hB
  rw [hB] at this
  norm_num at this

/-- *The homomorphism $`SU(4) \to SO(6)`*: the action of $`SU(4)` on the real form of
$`\Lambda^2 \mathbb{C}^4` by $`Z \mapsto A Z A^{\mathsf T}`. This is the map `spin_cover_su` of the
atlas. -/
def rotSO : SU 4 →* SO 6 where
  toFun A := ⟨rot A.val,
    Matrix.mem_specialOrthogonalGroup_iff.2 ⟨rot_mem_orthogonalGroup A.property, det_rot A⟩⟩
  map_one' := Subtype.ext rot_one
  map_mul' _ B := Subtype.ext (rot_mul B.property)

/-- $`SU(4) \to SO(6)` is continuous (`continuous_rot`). -/
theorem continuous_rotSO : Continuous rotSO :=
  (continuous_rot.comp continuous_subtypeVal).subtype_mk _

/-! ## The kernel -/

/-- A unitary matrix $`A` with $`A Z A^{\mathsf T} = Z` has $`A Z = Z \bar A`. -/
lemma mul_eq_mul_star_transpose {A : M4} (hA : A ∈ unitary M4) {Z : M4}
    (h : A * (Z * Aᵀ) = Z) : A * Z = Z * star Aᵀ := by
  calc A * Z = A * (Z * (Aᵀ * star Aᵀ)) := by rw [transpose_mul_star_transpose hA, mul_one]
    _ = A * (Z * Aᵀ) * star Aᵀ := by simp only [mul_assoc]
    _ = Z * star Aᵀ := by rw [h]

/-- *A matrix $`A` with $`A Z = Z \bar A` for four antisymmetric matrices $`Z` is a real multiple of
the identity*: $`Z = E_{01} - E_{10}` and $`Z = E_{02} - E_{20}` give that $`A` is diagonal, and
with $`E_{03} - E_{30}` and $`E_{23} - E_{32}` that the diagonal entries are equal and real. -/
theorem eq_smul_one_of_mul_skew {A : M4}
    (h1 : A * skew 1 0 0 0 0 0 = skew 1 0 0 0 0 0 * star Aᵀ)
    (h2 : A * skew 0 1 0 0 0 0 = skew 0 1 0 0 0 0 * star Aᵀ)
    (h3 : A * skew 0 0 1 0 0 0 = skew 0 0 1 0 0 0 * star Aᵀ)
    (h4 : A * skew 0 0 0 0 0 1 = skew 0 0 0 0 0 1 * star Aᵀ) :
    A = A 0 0 • (1 : M4) ∧ conj (A 0 0) = A 0 0 := by
  have e1 (i j : Fin 4) := congrFun (congrFun h1 i) j
  have e2 (i j : Fin 4) := congrFun (congrFun h2 i) j
  have e3 := congrFun (congrFun h3 0) 3
  have e4 := congrFun (congrFun h4 2) 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply, transpose_apply]
    at e1 e2 e3 e4
  have a20 : A 2 0 = 0 := by simpa [skew] using e1 2 1
  have a30 : A 3 0 = 0 := by simpa [skew] using e1 3 1
  have a21 : A 2 1 = 0 := by simpa [skew] using e1 2 0
  have a31 : A 3 1 = 0 := by simpa [skew] using e1 3 0
  have a12 : A 1 2 = 0 := by simpa [skew] using (e1 0 2).symm
  have a13 : A 1 3 = 0 := by simpa [skew] using (e1 0 3).symm
  have a02 : A 0 2 = 0 := by simpa [skew] using (e1 1 2).symm
  have a03 : A 0 3 = 0 := by simpa [skew] using (e1 1 3).symm
  have a10 : A 1 0 = 0 := by simpa [skew] using e2 1 2
  have a32 : A 3 2 = 0 := by simpa [skew] using e2 3 0
  have a23 : A 2 3 = 0 := by simpa [skew] using (e2 0 3).symm
  have a01 : A 0 1 = 0 := by simpa [skew] using (e2 2 1).symm
  have d1 : A 0 0 = conj (A 1 1) := by simpa [skew] using e1 0 1
  have d2 : A 0 0 = conj (A 2 2) := by simpa [skew] using e2 0 2
  have d3 : A 0 0 = conj (A 3 3) := by simpa [skew] using e3
  have d4 : A 2 2 = conj (A 3 3) := by simpa [skew] using e4
  have b2 : A 2 2 = A 0 0 := d4.trans d3.symm
  have hr : conj (A 0 0) = A 0 0 := by rw [← b2, ← d2, b2]
  have b1 : A 1 1 = A 0 0 := by rw [← Complex.conj_conj (A 1 1), ← d1, hr]
  have b3 : A 3 3 = A 0 0 := by rw [← Complex.conj_conj (A 3 3), ← d3, hr]
  refine ⟨?_, hr⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a20, a30, a21, a31, a12, a13, a02, a03, a10, a32, a23,
    a01, b1, b2, b3]

/-- The four matrices of `eq_smul_one_of_mul_skew` are complex combinations of matrices of the
real form. -/
lemma skew_eq_vecMat_add :
    skew 1 0 0 0 0 0 = vecMat ![1 / 2, 0, 0, 0, 0, 0] + I • vecMat ![0, -1 / 2, 0, 0, 0, 0] ∧
    skew 0 1 0 0 0 0 = vecMat ![0, 0, 1 / 2, 0, 0, 0] + I • vecMat ![0, 0, 0, -1 / 2, 0, 0] ∧
    skew 0 0 1 0 0 0 = vecMat ![0, 0, 0, 0, 1 / 2, 0] + I • vecMat ![0, 0, 0, 0, 0, -1 / 2] ∧
    skew 0 0 0 0 0 1 = vecMat ![1 / 2, 0, 0, 0, 0, 0] + I • vecMat ![0, 1 / 2, 0, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vecMat, skew, Complex.ext_iff, Complex.conj_ofNat] <;> norm_num

/-- *A matrix of $`SU(4)` with trivial rotation is $`\pm 1`*: it has $`A Z = Z \bar A` for $`Z` in
the real form, so for every antisymmetric $`Z`, since both sides are complex linear in $`Z`; then it
is a real multiple of the identity (`eq_smul_one_of_mul_skew`), and unitary. -/
theorem eq_one_or_neg_one_of_rot_eq_one {A : M4} (hA : A ∈ specialUnitaryGroup (Fin 4) ℂ)
    (h : rot A = 1) : A = 1 ∨ A = -1 := by
  have hU := (mem_specialUnitaryGroup_iff.1 hA).1
  have hc (v : Fin 6 → ℝ) : A * vecMat v = vecMat v * star Aᵀ := by
    refine mul_eq_mul_star_transpose hU ?_
    rw [← vecMat_conjLin hA, ← rot_mulVec, h, Matrix.one_mulVec]
  have hcC (v w : Fin 6 → ℝ) :
      A * (vecMat v + I • vecMat w) = (vecMat v + I • vecMat w) * star Aᵀ := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hc, hc]
  obtain ⟨p1, p2, p3, p4⟩ := skew_eq_vecMat_add
  obtain ⟨hs, hr⟩ := eq_smul_one_of_mul_skew (A := A) (by rw [p1]; exact hcC _ _)
    (by rw [p2]; exact hcC _ _) (by rw [p3]; exact hcC _ _) (by rw [p4]; exact hcC _ _)
  obtain ⟨c, rfl, hcr⟩ : ∃ c : ℂ, A = c • (1 : M4) ∧ conj c = c := ⟨_, hs, hr⟩
  have hu0 : star (c • (1 : M4)) * (c • (1 : M4)) = 1 := Unitary.star_mul_self_of_mem hU
  rw [star_smul, star_one, smul_mul_smul_comm, mul_one] at hu0
  have hu := congrFun (congrFun hu0 0) 0
  have hsq : c * c = 1 := by simpa [hcr] using hu
  rcases mul_self_eq_one_iff.1 hsq with h1 | h1
  · exact Or.inl (by rw [h1, one_smul])
  · exact Or.inr (by rw [h1, neg_smul, one_smul])

/-- The matrix $`-1` acts trivially: $`(-1) Z (-1)^{\mathsf T} = Z`. -/
theorem rot_neg_one : rot (-1 : M4) = 1 := by
  refine rot_eq_of_conjLin fun v ↦ ?_
  rw [conjLin_apply, transpose_neg, transpose_one, mul_neg, mul_one, neg_mul, one_mul, neg_neg,
    coord_vecMat, one_mulVec]

/-- *A matrix of $`SU(4)` has trivial rotation exactly if it is $`\pm 1`*
(`eq_one_or_neg_one_of_rot_eq_one`, `rot_one`, `rot_neg_one`). -/
theorem rot_eq_one_iff {A : M4} (hA : A ∈ specialUnitaryGroup (Fin 4) ℂ) :
    rot A = 1 ↔ A = 1 ∨ A = -1 :=
  ⟨eq_one_or_neg_one_of_rot_eq_one hA, by rintro (rfl | rfl); exacts [rot_one, rot_neg_one]⟩

/-- *The kernel of $`SU(4) \to SO(6)` is $`\{\pm 1\}`* (`rot_eq_one_iff`). -/
theorem coe_ker_rotSO : (rotSO.ker : Set (SU 4)) = Subtype.val ⁻¹' ({1, -1} : Set M4) :=
  Set.ext fun A ↦ (MonoidHom.mem_ker.trans Subtype.ext_iff).trans (rot_eq_one_iff A.property)

/-- The kernel of $`SU(4) \to SO(6)` is contained in $`\{\pm 1\}` (`coe_ker_rotSO`). -/
lemma ker_rotSO_subset :
    (rotSO.ker : Set (SU 4)) ⊆ Subtype.val ⁻¹' ({1, -1} : Set M4) := coe_ker_rotSO.subset

/-! ## Reflections -/

/-- `vecMat` is additive. -/
lemma vecMat_add (x z : Fin 6 → ℝ) : vecMat (x + z) = vecMat x + vecMat z := vecMatLin.map_add x z

/-- `vecMat` commutes with differences. -/
lemma vecMat_sub (x z : Fin 6 → ℝ) : vecMat (x - z) = vecMat x - vecMat z := vecMatLin.map_sub x z

/-- `vecMat` is homogeneous over the real numbers. -/
lemma vecMat_smul (r : ℝ) (x : Fin 6 → ℝ) : vecMat (r • x) = r • vecMat x :=
  vecMatLin.map_smul r x

/-- The coordinates are homogeneous over the real numbers. -/
lemma coord_smul (r : ℝ) (X : M4) : coord (r • X) = r • coord X := coordLin.map_smul r X

/-- The conjugate transpose of a matrix of the real form is antisymmetric. -/
lemma transpose_star_vecMat (v : Fin 6 → ℝ) : (star (vecMat v))ᵀ = -star (vecMat v) := by
  rw [vecMat, star_skew, transpose_neg, transpose_skew]

/-- $`|x + z|^2 = |x|^2 + 2 \langle x, z \rangle + |z|^2`. -/
lemma dotProduct_add_self (x z : Fin 6 → ℝ) :
    (x + z) ⬝ᵥ (x + z) = x ⬝ᵥ x + 2 * (x ⬝ᵥ z) + z ⬝ᵥ z := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm z x]
  ring

/-- *The polarized Clifford relation* $`X Z^* + Z X^* = 2 \langle x, z \rangle`, from
`vecMat_mul_star` for $`x + z`. -/
theorem vecMat_mul_star_add (x z : Fin 6 → ℝ) :
    vecMat x * star (vecMat z) + vecMat z * star (vecMat x) = (2 * (x ⬝ᵥ z)) • (1 : M4) := by
  have h := vecMat_mul_star (x + z)
  rw [vecMat_add, star_add, mul_add, add_mul, add_mul, vecMat_mul_star, vecMat_mul_star,
    dotProduct_add_self, add_smul, add_smul] at h
  have h' : (x ⬝ᵥ x) • (1 : M4) + (vecMat x * star (vecMat z) + vecMat z * star (vecMat x)) +
      (z ⬝ᵥ z) • (1 : M4) =
      (x ⬝ᵥ x) • (1 : M4) + (2 * (x ⬝ᵥ z)) • (1 : M4) + (z ⬝ᵥ z) • (1 : M4) := by
    rw [← h]
    abel
  exact add_left_cancel (add_right_cancel h')

/-- The polarized Clifford relation on the other side: $`X^* Z + Z^* X = 2 \langle x, z \rangle`. -/
theorem star_vecMat_mul_add (x z : Fin 6 → ℝ) :
    star (vecMat x) * vecMat z + star (vecMat z) * vecMat x = (2 * (x ⬝ᵥ z)) • (1 : M4) := by
  have h := star_vecMat_mul (x + z)
  rw [vecMat_add, star_add, add_mul, mul_add, mul_add, star_vecMat_mul, star_vecMat_mul,
    dotProduct_add_self, add_smul, add_smul] at h
  have h' : (x ⬝ᵥ x) • (1 : M4) + (star (vecMat x) * vecMat z + star (vecMat z) * vecMat x) +
      (z ⬝ᵥ z) • (1 : M4) =
      (x ⬝ᵥ x) • (1 : M4) + (2 * (x ⬝ᵥ z)) • (1 : M4) + (z ⬝ᵥ z) • (1 : M4) := by
    rw [← h]
    abel
  exact add_left_cancel (add_right_cancel h')

/-- $`Y^* Z Y^* = U^*` for $`u = 2 \langle y, z \rangle y - |y|^2 z`: by the polarized relation
$`Y^* Z = 2 \langle y, z \rangle - Z^* Y`, and $`Y Y^* = |y|^2`. -/
theorem star_mul_vecMat_mul_star (y z : Fin 6 → ℝ) :
    star (vecMat y) * (vecMat z * star (vecMat y)) =
      star (vecMat ((2 * (y ⬝ᵥ z)) • y - (y ⬝ᵥ y) • z)) := by
  have h : star (vecMat y) * vecMat z =
      (2 * (y ⬝ᵥ z)) • (1 : M4) - star (vecMat z) * vecMat y :=
    eq_sub_of_add_eq (star_vecMat_mul_add y z)
  rw [← mul_assoc, h, sub_mul, smul_mul_assoc, one_mul, mul_assoc, vecMat_mul_star,
    mul_smul_comm, mul_one, vecMat_sub, vecMat_smul, vecMat_smul, star_sub, star_smul, star_smul,
    star_trivial (2 * (y ⬝ᵥ z)), star_trivial (y ⬝ᵥ y)]

/-- $`X U^* X = W` for $`w = 2 \langle x, u \rangle x - |x|^2 u`: by the polarized relation
$`U^* X = 2 \langle x, u \rangle - X^* U`, and $`X X^* = |x|^2`. -/
theorem vecMat_mul_star_mul_vecMat (x u : Fin 6 → ℝ) :
    vecMat x * (star (vecMat u) * vecMat x) = vecMat ((2 * (x ⬝ᵥ u)) • x - (x ⬝ᵥ x) • u) := by
  have h : star (vecMat u) * vecMat x =
      (2 * (x ⬝ᵥ u)) • (1 : M4) - star (vecMat x) * vecMat u := by
    rw [dotProduct_comm]
    exact eq_sub_of_add_eq (star_vecMat_mul_add u x)
  rw [h, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, vecMat_mul_star, smul_mul_assoc, one_mul,
    vecMat_sub, vecMat_smul, vecMat_smul]

/-- The determinant of a matrix of the real form is $`|v|^4`. -/
lemma det_vecMat (v : Fin 6 → ℝ) : (vecMat v).det = ((v ⬝ᵥ v : ℝ) : ℂ) ^ 2 := by
  rw [vecMat, det_skew, pfaffian_coords]

/-- $`(X Y^*)(X Y^*)^* = |x|^2 |y|^2`. -/
lemma pair_mul_star (x y : Fin 6 → ℝ) :
    vecMat x * star (vecMat y) * star (vecMat x * star (vecMat y)) =
      (((x ⬝ᵥ x) * (y ⬝ᵥ y) : ℝ) : ℂ) • (1 : M4) := by
  rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (vecMat y)), star_vecMat_mul,
    smul_mul_assoc, one_mul, mul_smul_comm, vecMat_mul_star, smul_smul, mul_comm,
    Complex.coe_smul]

/-- *A multiple $`c X Y^*` with $`c` real and $`c^2 |x|^2 |y|^2 = 1` is in $`SU(4)`*: it is unitary
by the Clifford relation, and its determinant is $`c^4 |x|^4 |y|^4` (`det_vecMat`). -/
theorem smul_pair_mem {x y : Fin 6 → ℝ} {c : ℂ} (hc : star c = c)
    (hcc : c * c * (((x ⬝ᵥ x) * (y ⬝ᵥ y) : ℝ) : ℂ) = 1) :
    c • (vecMat x * star (vecMat y)) ∈ specialUnitaryGroup (Fin 4) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_smul, hc, smul_mul_smul_comm, pair_mul_star, smul_smul, hcc, one_smul]
  · have hd : (star (vecMat y)).det = ((y ⬝ᵥ y : ℝ) : ℂ) ^ 2 := by
      rw [star_eq_conjTranspose, det_conjTranspose, det_vecMat, Complex.star_def, map_pow,
        Complex.conj_ofReal]
    rw [det_smul, det_mul, det_vecMat, hd, Fintype.card_fin]
    rw [Complex.ofReal_mul] at hcc
    linear_combination (c * c * ((x ⬝ᵥ x : ℝ) : ℂ) * ((y ⬝ᵥ y : ℝ) : ℂ) + 1) * hcc

/-- The action of $`c X Y^*`: $`Z \mapsto c^2 W` with $`u = 2 \langle y, z \rangle y - |y|^2 z` and
$`w = 2 \langle x, u \rangle x - |x|^2 u`, since $`(X Y^*)^{\mathsf T} = Y^* X`
(`star_mul_vecMat_mul_star`, `vecMat_mul_star_mul_vecMat`). -/
theorem smul_pair_mul_mul_transpose (x y z : Fin 6 → ℝ) (c : ℂ) :
    c • (vecMat x * star (vecMat y)) * (vecMat z * (c • (vecMat x * star (vecMat y)))ᵀ) =
      (c * c) • vecMat ((2 * (x ⬝ᵥ ((2 * (y ⬝ᵥ z)) • y - (y ⬝ᵥ y) • z))) • x -
        (x ⬝ᵥ x) • ((2 * (y ⬝ᵥ z)) • y - (y ⬝ᵥ y) • z)) := by
  have ht : (c • (vecMat x * star (vecMat y)))ᵀ = c • (star (vecMat y) * vecMat x) := by
    rw [transpose_smul, transpose_mul, transpose_star_vecMat, transpose_vecMat, neg_mul_neg]
  have hm : vecMat x * star (vecMat y) * (vecMat z * (star (vecMat y) * vecMat x)) =
      vecMat x * (star (vecMat y) * (vecMat z * star (vecMat y)) * vecMat x) := by
    simp only [mul_assoc]
  rw [ht, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, hm, star_mul_vecMat_mul_star,
    vecMat_mul_star_mul_vecMat]

/-- $`|v|^2 \ge 0`. -/
lemma dotProduct_self_nonneg' (v : Fin 6 → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- The matrix $`X Y^* / (|x| |y|)` of two nonzero vectors. -/
def pairMat (x y : Fin 6 → ℝ) : M4 :=
  ((Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) : ℝ) : ℂ)⁻¹ • (vecMat x * star (vecMat y))

/-- The square of the scalar of `pairMat`. -/
lemma inv_sqrt_mul_self {x y : Fin 6 → ℝ} :
    ((Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) : ℝ) : ℂ)⁻¹ * ((Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) : ℝ) : ℂ)⁻¹ =
      ((((x ⬝ᵥ x) * (y ⬝ᵥ y))⁻¹ : ℝ) : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt
    (mul_nonneg (dotProduct_self_nonneg' x) (dotProduct_self_nonneg' y)), Complex.ofReal_inv]

/-- *$`X Y^* / (|x| |y|)` is in $`SU(4)`* for nonzero $`x` and $`y` (`smul_pair_mem`). -/
theorem pairMat_mem {x y : Fin 6 → ℝ} (hx : x ⬝ᵥ x ≠ 0) (hy : y ⬝ᵥ y ≠ 0) :
    pairMat x y ∈ specialUnitaryGroup (Fin 4) ℂ := by
  refine smul_pair_mem ?_ ?_
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · rw [inv_sqrt_mul_self, ← Complex.ofReal_mul, inv_mul_cancel₀ (mul_ne_zero hx hy),
      Complex.ofReal_one]

/-- *The rotation of $`X Y^* / (|x| |y|)` is the product of the reflections in the hyperplanes of
$`x` and of $`y`* (`smul_pair_mul_mul_transpose`). -/
theorem rot_pairMat {x y : Fin 6 → ℝ} (hx : x ⬝ᵥ x ≠ 0) (hy : y ⬝ᵥ y ≠ 0) :
    rot (pairMat x y) =
      reflectionMatrix x (2 / (x ⬝ᵥ x)) * reflectionMatrix y (2 / (y ⬝ᵥ y)) := by
  refine rot_eq_of_conjLin fun z ↦ ?_
  rw [conjLin_apply, pairMat, smul_pair_mul_mul_transpose, inv_sqrt_mul_self, Complex.coe_smul,
    coord_smul, coord_vecMat, ← mulVec_mulVec]
  simp only [reflectionMatrix_mulVec]
  ext a
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul]
  field_simp
  ring

/-! ## The covering -/

/-- The rotation, as a homomorphism from $`SU(4)` to the matrices. -/
def rotHom : SU 4 →* Matrix (Fin 6) (Fin 6) ℝ where
  toFun A := rot A.val
  map_one' := rot_one
  map_mul' _ B := rot_mul B.property

/-- *Every rotation of $`\mathbb{R}^6` is the rotation of a matrix of $`SU(4)`*: the rotations
are generated by the products of two reflections (TauCeti), and these are reached
(`rot_pairMat`). -/
theorem exists_rot_eq {S : Matrix (Fin 6) (Fin 6) ℝ}
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ) : ∃ A : SU 4, rot A.val = S := by
  have hgen := closure_reflection_mul_eq_matrixSpecialOrthogonalGroup (n := Fin 6) (K := ℝ)
  simp only at hgen
  rw [← hgen] at hS
  refine (Submonoid.closure_le (S := MonoidHom.mrange rotHom)).2 ?_ hS
  rintro _ ⟨v, w, hv, hw, rfl⟩
  rw [toMatrix'_reflection, toMatrix'_reflection]
  have hv0 : v ⬝ᵥ v ≠ 0 := by
    rw [← toQuadraticForm'_one_apply]
    exact (isUnit_of_invertible _).ne_zero
  have hw0 : w ⬝ᵥ w ≠ 0 := by
    rw [← toQuadraticForm'_one_apply]
    exact (isUnit_of_invertible _).ne_zero
  refine ⟨⟨pairMat v w, pairMat_mem hv0 hw0⟩, ?_⟩
  change rot (pairMat v w) = _
  rw [rot_pairMat hv0 hw0]
  congr 2 <;> simp [toQuadraticForm'_one_apply, div_eq_mul_inv]

/-- $`SU(4) \to SO(6)` is onto (`exists_rot_eq`). -/
theorem surjective_rotSO : Function.Surjective rotSO := fun S ↦ by
  obtain ⟨A, hA⟩ := exists_rot_eq S.property
  exact ⟨A, Subtype.ext hA⟩

/-- *$`SU(4) \to SO(6)` is a covering map*: a continuous surjective homomorphism of a compact
group with a finite kernel (`MonoidHom.isCoveringMap_of_finite_ker`). -/
theorem isCoveringMap_rotSO : IsCoveringMap rotSO :=
  rotSO.isCoveringMap_of_finite_ker continuous_rotSO surjective_rotSO
    ((Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)).subset ker_rotSO_subset)

end AtlasOfSpheres.SpinSix

namespace AtlasOfSpheres

/-- The map of $`\pi_i` induced by the covering $`SU(4) \to SO(6)`, a homomorphism of the additive
groups. The hypothesis `h` says that `(n, m)` is `(4, 6)`, the one pair of the atlas map
`spin_cover_su`. -/
def spinCoverSU (n m i : ℕ) [NeZero i] (h : n = 4 ∧ m = 6) :
    Additive (SUPi n i) →+ Additive (SOPi m i) := by
  obtain ⟨rfl, rfl⟩ := h
  exact (HomotopyGroup.mapHom (N := Fin i) ⟨SpinSix.rotSO, SpinSix.continuous_rotSO⟩
    (map_one SpinSix.rotSO)).toAdditive

/-- *$`\pi_i(SU(4)) \cong \pi_i(SO(6))` for $`i \ge 2`*: a covering map induces isomorphisms on
the higher homotopy groups (TauCeti, `HomotopyGroup.map_bijective`), and $`SU(4) \to SO(6)` is one
(`SpinSix.isCoveringMap_rotSO`). -/
theorem spinCoverSU_bijective (n m i : ℕ) [NeZero i] (h : n = 4 ∧ m = 6) (hi : 2 ≤ i) :
    Function.Bijective (spinCoverSU n m i h) := by
  obtain ⟨rfl, rfl⟩ := h
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 hi
  exact HomotopyGroup.map_bijective (N := Fin i) SpinSix.isCoveringMap_rotSO
    (map_one SpinSix.rotSO)

end AtlasOfSpheres
