import AtlasOfSpheres.Theory.Motivic.SplitAlbertAutomorphisms
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The automorphisms of the split Albert algebra are transitive on the plane, Zariski-locally

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* Automorphisms in `F4 R`: `gRot`, the cyclic permutation of the indices; `gMul a`, for an
  octonion `a` of norm one, `(x₀, x₁, x₂) ↦ (a x₀, x₁ a, ā x₂ ā)` (by the Moufang identities);
  `gUpper` and `gLower`, the elementary matrices in the indices `1` and `2`.
* `near`: for a point `A` of the plane over `R` and a homomorphism `φ` from `R` to a field there is
  an `f` with `φ f ≠ 0` such that `A` is conjugate to `diag (1, 0, 0)` over every `R`-algebra in
  which `f` is invertible.
* `exists_apply_eq_baseE`: *over a local ring the action on the points of the plane is transitive.*

## The proof

If `1 - d 0` is invertible at `φ`, the point `polarPt A` lies on the line `d 0 = 0`,
`x 1 = x 2 = 0` and is incident with `A`. A point of this line is a Hermitian matrix of
size two over the octonions. Multiplications by octonions of norm one bring its octonion entry into
the subring `R × R`, and elementary matrices then make the matrix `diag (0, 1, 0)` or
`diag (0, 0, 1)`. Once `polarPt A` is the base point, `A` lies on the line itself. If all
`d i` are one at `φ`, an elementary matrix changes this.

## Generality

Every commutative ring, `2` and `3` invertible or not. Transitivity is claimed over local
rings only.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

section Families

variable {R : Type*} [CommRing R]

/-! ## Three families of automorphisms -/

omit [CommRing R] in
/-- Equality of octonions by coordinates. -/
lemma oct_ext {x y : Octonion R} (ha : x.a = y.a) (hb : x.b = y.b) (hv : ∀ i, x.v i = y.v i)
    (hw : ∀ i, x.w i = y.w i) : x = y := Octonion.ext ha hb (funext hv) (funext hw)

/-- The cyclic permutation, as an automorphism. -/
def gRot : F4 R :=
  F4.mk' ⟨⟨rot, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    ⟨⟨fun A ↦ rot (rot A), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ rot_rot_rot rot_rot_rot rfl fun x ↦ by
      refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

lemma gRot_apply (A : AlbertAlgebra R) : (gRot (R := R)).1 A = rot A := rfl

/-- Multiplication by `a`: on the left at `0`, on the right at `1`, by the conjugate on both sides
at `2`. -/
def mulL (a : Octonion R) : AlbertAlgebra R →ₗ[R] AlbertAlgebra R where
  toFun A := ⟨A.diag, ![a * A.offDiag 0, A.offDiag 1 * a,
    Octonion.conj a * A.offDiag 2 * Octonion.conj a]⟩
  map_add' x y := by
    refine AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
    fin_cases i
    · exact mul_add _ _ _
    · exact add_mul _ _ _
    · exact (congrArg (· * _) (mul_add _ _ _)).trans (add_mul _ _ _)
  map_smul' r x := by
    refine AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
    fin_cases i
    · exact mul_smul_comm r a (x.offDiag 0)
    · exact smul_mul_assoc r (x.offDiag 1) a
    · exact (congrArg (· * _) (mul_smul_comm r (Octonion.conj a) (x.offDiag 2))).trans
        (smul_mul_assoc r _ _)

lemma conj_mulL_mulL {a : Octonion R} (h : Octonion.norm a = 1) (x : AlbertAlgebra R) :
    mulL (Octonion.conj a) (mulL a x) = x := by
  have h' : Octonion.norm (Octonion.conj a) = 1 := (Octonion.norm_conj a).trans h
  refine AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  fin_cases i
  · change Octonion.conj a * (a * _) = _
    rw [Octonion.conj_mul_mul, h, one_smul]
    rfl
  · change _ * a * Octonion.conj a = _
    rw [Octonion.mul_mul_conj, h, one_smul]
    rfl
  · change Octonion.conj (Octonion.conj a) * (Octonion.conj a * _ * Octonion.conj a) *
      Octonion.conj (Octonion.conj a) = _
    rw [Octonion.flexible (Octonion.conj a), Octonion.conj_mul_mul, h', one_smul,
      Octonion.mul_mul_conj, h', one_smul]
    rfl

lemma mulL_sharp {a : Octonion R} (h : Octonion.norm a = 1) (x : AlbertAlgebra R) :
    mulL a (sharp x) = sharp (mulL a x) := by
  have h' : Octonion.norm (Octonion.conj a) = 1 := (Octonion.norm_conj a).trans h
  have r (y z : Octonion R) : z * a * (Octonion.conj a * y * Octonion.conj a) =
      z * y * Octonion.conj a := by
    have := Octonion.moufang_right (z * a) y (Octonion.conj a)
    rw [this, Octonion.mul_mul_conj, h, one_smul]
  have l (y z : Octonion R) : Octonion.conj a * y * Octonion.conj a * (a * z) =
      Octonion.conj a * (y * z) := by
    rw [Octonion.moufang_left, Octonion.conj_mul_mul, h, one_smul]
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · change _ - Octonion.norm (x.offDiag 0) = _ - Octonion.norm (a * x.offDiag 0)
      rw [Octonion.norm_mul, h, one_mul]
      rfl
    · change _ - Octonion.norm (x.offDiag 1) = _ - Octonion.norm (x.offDiag 1 * a)
      rw [Octonion.norm_mul, h, mul_one]
      rfl
    · change _ - Octonion.norm (x.offDiag 2) =
        _ - Octonion.norm (Octonion.conj a * x.offDiag 2 * Octonion.conj a)
      rw [Octonion.norm_mul, Octonion.norm_mul, h', mul_one, one_mul]
      rfl
  · fin_cases i
    · change a * (Octonion.conj (x.offDiag 1 * x.offDiag 2) - x.diag 0 • x.offDiag 0) =
        Octonion.conj (x.offDiag 1 * a * (Octonion.conj a * x.offDiag 2 * Octonion.conj a)) -
          x.diag 0 • (a * x.offDiag 0)
      rw [r, mul_sub, mul_smul_comm, Octonion.conj_mul (_ * _), Octonion.conj_conj]
    · change (Octonion.conj (x.offDiag 2 * x.offDiag 0) - x.diag 1 • x.offDiag 1) * a =
        Octonion.conj (Octonion.conj a * x.offDiag 2 * Octonion.conj a * (a * x.offDiag 0)) -
          x.diag 1 • (x.offDiag 1 * a)
      rw [l, sub_mul, smul_mul_assoc, Octonion.conj_mul (Octonion.conj a), Octonion.conj_conj]
    · change Octonion.conj a * (Octonion.conj (x.offDiag 0 * x.offDiag 1) -
          x.diag 2 • x.offDiag 2) * Octonion.conj a =
        Octonion.conj (a * x.offDiag 0 * (x.offDiag 1 * a)) -
          x.diag 2 • (Octonion.conj a * x.offDiag 2 * Octonion.conj a)
      rw [Octonion.moufang_middle, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        Octonion.conj_mul (_ * _), Octonion.conj_mul a, Octonion.flexible]

/-- Multiplication by an octonion of norm one, as an automorphism. -/
def gMul (a : Octonion R) (h : Octonion.norm a = 1) : F4 R :=
  F4.mk' (mulL a) (mulL (Octonion.conj a))
    (fun x ↦ by
      have := conj_mulL_mulL ((Octonion.norm_conj a).trans h) x
      rwa [Octonion.conj_conj] at this)
    (conj_mulL_mulL h)
    (AlbertAlgebra.ext rfl (funext fun i ↦ by
      fin_cases i
      · exact mul_zero _
      · exact zero_mul _
      · exact (congrArg (· * _) (mul_zero _)).trans (zero_mul _)))
    (mulL_sharp h)

/-- The upper transvection of the indices `1` and `2`. -/
def upper (t : R) : AlbertAlgebra R →ₗ[R] AlbertAlgebra R where
  toFun A := ⟨![A.diag 0, A.diag 1 + t * (A.offDiag 0).b, A.diag 2 - t * (A.offDiag 0).b],
    ![⟨(A.offDiag 0).a + t * A.diag 2 - t * A.diag 1 - t * t * (A.offDiag 0).b, (A.offDiag 0).b,
        (A.offDiag 0).v, (A.offDiag 0).w⟩,
      ⟨(A.offDiag 1).a, (A.offDiag 1).b - t * (A.offDiag 2).a, (A.offDiag 1).v,
        (A.offDiag 1).w + t • (A.offDiag 2).w⟩,
      ⟨(A.offDiag 2).a, (A.offDiag 2).b + t * (A.offDiag 1).a,
        (A.offDiag 2).v - t • (A.offDiag 1).v, (A.offDiag 2).w⟩]⟩
  map_add' x y := by
    refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      first
      | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp <;> ring)
      | (simp; ring)
      | simp
  map_smul' r x := by
    refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      first
      | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp <;> ring)
      | (simp; ring)
      | simp

/-- The lower transvection of the indices `1` and `2`. -/
def lower (t : R) : AlbertAlgebra R →ₗ[R] AlbertAlgebra R where
  toFun A := ⟨![A.diag 0, A.diag 1 - t * (A.offDiag 0).a, A.diag 2 + t * (A.offDiag 0).a],
    ![⟨(A.offDiag 0).a, (A.offDiag 0).b + t * A.diag 1 - t * A.diag 2 - t * t * (A.offDiag 0).a,
        (A.offDiag 0).v, (A.offDiag 0).w⟩,
      ⟨(A.offDiag 1).a + t * (A.offDiag 2).b, (A.offDiag 1).b,
        (A.offDiag 1).v - t • (A.offDiag 2).v, (A.offDiag 1).w⟩,
      ⟨(A.offDiag 2).a - t * (A.offDiag 1).b, (A.offDiag 2).b, (A.offDiag 2).v,
        (A.offDiag 2).w + t • (A.offDiag 1).w⟩]⟩
  map_add' x y := by
    refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      first
      | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp <;> ring)
      | (simp; ring)
      | simp
  map_smul' r x := by
    refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
      first
      | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp <;> ring)
      | (simp; ring)
      | simp

lemma upper_upper (t : R) (x : AlbertAlgebra R) : upper t (upper (-t) x) = x := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
    first
    | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [upper]; ring)
    | (simp [upper])

lemma lower_lower (t : R) (x : AlbertAlgebra R) : lower t (lower (-t) x) = x := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
    first
    | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [lower]; ring)
    | (simp [lower])

private lemma upper_sharp_diag0 (t : R) (x : AlbertAlgebra R) :
    (upper t (sharp x)).diag 0 = (sharp (upper t x)).diag 0 := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_diag1 (t : R) (x : AlbertAlgebra R) :
    (upper t (sharp x)).diag 1 = (sharp (upper t x)).diag 1 := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_diag2 (t : R) (x : AlbertAlgebra R) :
    (upper t (sharp x)).diag 2 = (sharp (upper t x)).diag 2 := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_a0 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 0).a = ((sharp (upper t x)).offDiag 0).a := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_b0 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 0).b = ((sharp (upper t x)).offDiag 0).b := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]

private lemma upper_sharp_v0 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 0).v = ((sharp (upper t x)).offDiag 0).v := by
  funext j
  fin_cases j <;> simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma upper_sharp_w0 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 0).w = ((sharp (upper t x)).offDiag 0).w := by
  funext j
  fin_cases j <;> simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma upper_sharp_a1 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 1).a = ((sharp (upper t x)).offDiag 1).a := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_b1 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 1).b = ((sharp (upper t x)).offDiag 1).b := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_v1 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 1).v = ((sharp (upper t x)).offDiag 1).v := by
  funext j
  fin_cases j <;> simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma upper_sharp_w1 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 1).w = ((sharp (upper t x)).offDiag 1).w := by
  funext j
  fin_cases j <;> simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma upper_sharp_a2 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 2).a = ((sharp (upper t x)).offDiag 2).a := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_b2 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 2).b = ((sharp (upper t x)).offDiag 2).b := by
  simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma upper_sharp_v2 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 2).v = ((sharp (upper t x)).offDiag 2).v := by
  funext j
  fin_cases j <;> simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma upper_sharp_w2 (t : R) (x : AlbertAlgebra R) :
    ((upper t (sharp x)).offDiag 2).w = ((sharp (upper t x)).offDiag 2).w := by
  funext j
  fin_cases j <;> simp [upper, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

lemma upper_sharp (t : R) (x : AlbertAlgebra R) : upper t (sharp x) = sharp (upper t x) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · exact upper_sharp_diag0 t x
  · exact upper_sharp_diag1 t x
  · exact upper_sharp_diag2 t x
  · exact Octonion.ext (upper_sharp_a0 t x) (upper_sharp_b0 t x) (upper_sharp_v0 t x)
      (upper_sharp_w0 t x)
  · exact Octonion.ext (upper_sharp_a1 t x) (upper_sharp_b1 t x) (upper_sharp_v1 t x)
      (upper_sharp_w1 t x)
  · exact Octonion.ext (upper_sharp_a2 t x) (upper_sharp_b2 t x) (upper_sharp_v2 t x)
      (upper_sharp_w2 t x)

private lemma lower_sharp_diag0 (t : R) (x : AlbertAlgebra R) :
    (lower t (sharp x)).diag 0 = (sharp (lower t x)).diag 0 := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_diag1 (t : R) (x : AlbertAlgebra R) :
    (lower t (sharp x)).diag 1 = (sharp (lower t x)).diag 1 := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_diag2 (t : R) (x : AlbertAlgebra R) :
    (lower t (sharp x)).diag 2 = (sharp (lower t x)).diag 2 := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_a0 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 0).a = ((sharp (lower t x)).offDiag 0).a := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]

private lemma lower_sharp_b0 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 0).b = ((sharp (lower t x)).offDiag 0).b := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_v0 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 0).v = ((sharp (lower t x)).offDiag 0).v := by
  funext j
  fin_cases j <;> simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma lower_sharp_w0 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 0).w = ((sharp (lower t x)).offDiag 0).w := by
  funext j
  fin_cases j <;> simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma lower_sharp_a1 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 1).a = ((sharp (lower t x)).offDiag 1).a := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_b1 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 1).b = ((sharp (lower t x)).offDiag 1).b := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_v1 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 1).v = ((sharp (lower t x)).offDiag 1).v := by
  funext j
  fin_cases j <;> simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma lower_sharp_w1 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 1).w = ((sharp (lower t x)).offDiag 1).w := by
  funext j
  fin_cases j <;> simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma lower_sharp_a2 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 2).a = ((sharp (lower t x)).offDiag 2).a := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_b2 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 2).b = ((sharp (lower t x)).offDiag 2).b := by
  simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  ring

private lemma lower_sharp_v2 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 2).v = ((sharp (lower t x)).offDiag 2).v := by
  funext j
  fin_cases j <;> simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

private lemma lower_sharp_w2 (t : R) (x : AlbertAlgebra R) :
    ((lower t (sharp x)).offDiag 2).w = ((sharp (lower t x)).offDiag 2).w := by
  funext j
  fin_cases j <;> simp [lower, sharp, Octonion.norm_def, dotProduct, Fin.sum_univ_three,
    cross_apply, vecHead, vecTail]
  all_goals ring

lemma lower_sharp (t : R) (x : AlbertAlgebra R) : lower t (sharp x) = sharp (lower t x) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · exact lower_sharp_diag0 t x
  · exact lower_sharp_diag1 t x
  · exact lower_sharp_diag2 t x
  · exact Octonion.ext (lower_sharp_a0 t x) (lower_sharp_b0 t x) (lower_sharp_v0 t x)
      (lower_sharp_w0 t x)
  · exact Octonion.ext (lower_sharp_a1 t x) (lower_sharp_b1 t x) (lower_sharp_v1 t x)
      (lower_sharp_w1 t x)
  · exact Octonion.ext (lower_sharp_a2 t x) (lower_sharp_b2 t x) (lower_sharp_v2 t x)
      (lower_sharp_w2 t x)

lemma upper_one (t : R) : upper t 1 = 1 := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
    first
    | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [upper])
    | (simp [upper])

lemma lower_one (t : R) : lower t 1 = 1 := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;>
    first
    | (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [lower])
    | (simp [lower])

/-- The upper transvection, as an automorphism. -/
def gUpper (t : R) : F4 R :=
  F4.mk' (upper t) (upper (-t)) (upper_upper t)
    (fun x ↦ by simpa only [neg_neg] using upper_upper (-t) x) (upper_one t) (upper_sharp t)

/-- The lower transvection, as an automorphism. -/
def gLower (t : R) : F4 R :=
  F4.mk' (lower t) (lower (-t)) (lower_lower t)
    (fun x ↦ by simpa only [neg_neg] using lower_lower (-t) x) (lower_one t) (lower_sharp t)

end Families

/-! ## Points that are conjugate to the base point near a point of the spectrum -/

section Near

variable {R K : Type u} [CommRing R] [Field K]

variable (R) in
/-- The base point `diag (1, 0, 0)` of the plane. -/
def baseE : AlbertAlgebra R := ⟨![1, 0, 0], 0⟩

lemma map_baseE {T : Type*} [CommRing T] (f : R →+* T) : OP2.map f (baseE R) = baseE T := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun _ ↦ map_zero (Octonion.map f))
  fin_cases i
  · exact map_one f
  · exact map_zero f
  · exact map_zero f

/-- `A` is conjugate to the base point over a neighbourhood `D(f)` of the point `φ` of the
spectrum: over every ring in which `f` is invertible. -/
def Near (φ : R →+* K) (A : AlbertAlgebra R) : Prop :=
  ∃ f : R, φ f ≠ 0 ∧ ∀ (T : Type u) [CommRing T] (h : R →+* T), IsUnit (h f) →
    ∃ g : F4 T, g.1 (OP2.map h A) = baseE T

variable {φ : R →+* K} {A : AlbertAlgebra R}

lemma near_of_eq (h : A = baseE R) : Near φ A :=
  ⟨1, by rw [map_one]; exact one_ne_zero, fun T _ k _ ↦ ⟨1, by rw [h, map_baseE]; rfl⟩⟩

lemma near_of_apply (g : F4 R) (h : Near φ (g.1 A)) : Near φ A := by
  obtain ⟨f, hf, k⟩ := h
  refine ⟨f, hf, fun T _ h hu ↦ ?_⟩
  obtain ⟨g', hg'⟩ := k T h hu
  exact ⟨g' * F4.map h g, by rw [F4.mul_apply, F4.map_apply, hg']⟩

/-- It suffices to work where a given function, not zero at the point, is invertible. -/
lemma near_of_unit {s : R} (hs : φ s ≠ 0)
    (H : ∀ (R' : Type u) [CommRing R'] (i : R →+* R') (φ' : R' →+* K), φ'.comp i = φ →
      IsUnit (i s) → Near φ' (OP2.map i A)) : Near φ A := by
  let i := algebraMap R (Localization.Away s)
  let φ' : Localization.Away s →+* K := IsLocalization.Away.lift s (Ne.isUnit hs)
  have hφ : φ'.comp i = φ := IsLocalization.Away.lift_comp s (Ne.isUnit hs)
  have hu : IsUnit (i s) := IsLocalization.Away.algebraMap_isUnit s
  obtain ⟨f', hf', k⟩ := H _ i φ' hφ hu
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s f'
  refine ⟨s * a, ?_, fun T _ h hsa ↦ ?_⟩
  · have e : φ a = φ' f' * φ s ^ n := by
      rw [← hφ, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      exact congrArg φ' ha.symm
    rw [map_mul, e]
    exact mul_ne_zero hs (mul_ne_zero hf' (pow_ne_zero _ hs))
  · rw [map_mul] at hsa
    have us := isUnit_of_mul_isUnit_left hsa
    have ua := isUnit_of_mul_isUnit_right hsa
    let h' : Localization.Away s →+* T := IsLocalization.Away.lift s us
    have hh : h'.comp i = h := IsLocalization.Away.lift_comp s us
    have u' : IsUnit (h' f') := by
      have e : h' f' * h s ^ n = h a := by
        rw [← hh, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
        exact congrArg h' ha
      exact isUnit_of_mul_isUnit_left (e ▸ ua)
    obtain ⟨g, hg⟩ := k T h' u'
    refine ⟨g, ?_⟩
    rw [← hg, ← hh]
    rfl

/-! ## Making a coordinate invertible, and removing the others -/

lemma norm_upperVec (v : Fin 3 → R) : Octonion.norm (⟨1, 1, v, 0⟩ : Octonion R) = 1 := by
  simp [Octonion.norm_def]

lemma norm_lowerVec (w : Fin 3 → R) : Octonion.norm (⟨1, 1, 0, w⟩ : Octonion R) = 1 := by
  simp [Octonion.norm_def]

/-- The automorphism that multiplies the entry `0` on the right by `a`. -/
def gMulR (a : Octonion R) (h : Octonion.norm a = 1) : F4 R := gRot * gRot * gMul a h * gRot

/-- The points of the line of the plane polar to the base point. -/
structure OnLine (A : AlbertAlgebra R) : Prop where
  /-- The first diagonal entry vanishes. -/
  diag : A.diag 0 = 0
  /-- The entry `1` vanishes. -/
  one : A.offDiag 1 = 0
  /-- The entry `2` vanishes. -/
  two : A.offDiag 2 = 0

lemma OnLine.map {T : Type u} [CommRing T] (f : R →+* T) (h : OnLine A) : OnLine (OP2.map f A) where
  diag := by rw [map_diag, h.diag, map_zero]
  one := by rw [map_offDiag, h.one, map_zero]
  two := by rw [map_offDiag, h.two, map_zero]

lemma gMul_diag (a : Octonion R) (h) : ((gMul a h).1 A).diag = A.diag := rfl

lemma gMul_zero (a : Octonion R) (h) : ((gMul a h).1 A).offDiag 0 = a * A.offDiag 0 := rfl

lemma OnLine.gMul (hA : OnLine A) (a : Octonion R) (h) : OnLine ((gMul a h).1 A) where
  diag := hA.diag
  one := by
    change A.offDiag 1 * a = 0
    rw [hA.one, zero_mul]
  two := by
    change Octonion.conj a * A.offDiag 2 * Octonion.conj a = 0
    rw [hA.two, mul_zero, zero_mul]

lemma gMulR_diag (a : Octonion R) (h) : ((gMulR a h).1 A).diag = A.diag := by
  funext i
  fin_cases i <;> rfl

lemma gMulR_zero (a : Octonion R) (h) : ((gMulR a h).1 A).offDiag 0 = A.offDiag 0 * a := rfl

lemma OnLine.gMulR (hA : OnLine A) (a : Octonion R) (h) : OnLine ((gMulR a h).1 A) where
  diag := by rw [gMulR_diag, hA.diag]
  one := by
    change Octonion.conj a * A.offDiag 1 * Octonion.conj a = 0
    rw [hA.one, mul_zero, zero_mul]
  two := by
    change a * A.offDiag 2 = 0
    rw [hA.two, mul_zero]

/-- The coordinate `b` of the entry `0` can be made nonzero at the point if the entry is. -/
lemma exists_b_ne (h : ∃ j, φ (octCrd (A.offDiag 0) j) ≠ 0) :
    ∃ g : F4 R, (g.1 A).diag = A.diag ∧ φ ((g.1 A).offDiag 0).b ≠ 0 ∧
      (OnLine A → OnLine (g.1 A)) := by
  -- each step: either `b` is nonzero already, or one multiplication makes it so
  have hw (A : AlbertAlgebra R) (i : Fin 3) (h : φ ((A.offDiag 0).w i) ≠ 0) :
      ∃ g : F4 R, (g.1 A).diag = A.diag ∧ φ ((g.1 A).offDiag 0).b ≠ 0 ∧
        (OnLine A → OnLine (g.1 A)) := by
    by_cases hb : φ (A.offDiag 0).b = 0
    · refine ⟨gMulR _ (norm_upperVec (Pi.single i 1)), gMulR_diag _ _, ?_, fun k ↦ k.gMulR _ _⟩
      rw [gMulR_zero]
      simpa [hb] using h
    · exact ⟨1, rfl, hb, id⟩
  have hv (i : Fin 3) (h : φ ((A.offDiag 0).v i) ≠ 0) :
      ∃ g : F4 R, (g.1 A).diag = A.diag ∧ φ ((g.1 A).offDiag 0).b ≠ 0 ∧
        (OnLine A → OnLine (g.1 A)) := by
    by_cases hb : φ (A.offDiag 0).b = 0
    · refine ⟨gMul _ (norm_lowerVec (Pi.single i 1)), rfl, ?_, fun k ↦ k.gMul _ _⟩
      rw [gMul_zero]
      simpa [hb] using h
    · exact ⟨1, rfl, hb, id⟩
  have ha (h : φ (A.offDiag 0).a ≠ 0) :
      ∃ g : F4 R, (g.1 A).diag = A.diag ∧ φ ((g.1 A).offDiag 0).b ≠ 0 ∧
        (OnLine A → OnLine (g.1 A)) := by
    by_cases h0 : φ ((A.offDiag 0).w 0) = 0
    · let g₁ : F4 R := gMul _ (norm_lowerVec (Pi.single 0 1))
      obtain ⟨g, e, k, l⟩ := hw (g₁.1 A) 0 (by
        rw [gMul_zero]
        simpa [h0] using h)
      exact ⟨g * g₁, e, k, fun m ↦ l (m.gMul _ _)⟩
    · exact hw A 0 h0
  obtain ⟨j, hj⟩ := h
  fin_cases j
  · exact ha hj
  · exact ⟨1, rfl, hj, id⟩
  · exact hv 0 hj
  · exact hv 1 hj
  · exact hv 2 hj
  · exact hw A 0 hj
  · exact hw A 1 hj
  · exact hw A 2 hj

/-! ## The points of the line -/

lemma near_rot (h : Near φ (rot A)) : Near φ A := near_of_apply gRot h

/-- The case of a matrix of size two. -/
lemma near_of_matrix (hA : IsRankOne A) (l : OnLine A) (v : (A.offDiag 0).v = 0)
    (w : (A.offDiag 0).w = 0) : Near φ A := by
  have ht : A.diag 1 + A.diag 2 = 1 := by
    have := hA.trace
    rwa [l.diag, zero_add] at this
  have hn : A.diag 1 * A.diag 2 = (A.offDiag 0).a * (A.offDiag 0).b := by
    have := hA.diag 0
    rw [Octonion.norm_def, v, zero_dotProduct, sub_zero] at this
    exact this
  by_cases h : φ (A.diag 1) = 0
  · have h2 : φ (A.diag 2) ≠ 0 := by
      intro h2
      have := congrArg φ ht
      rw [map_add, h, h2, add_zero, map_one] at this
      exact zero_ne_one this
    refine near_of_unit h2 fun R' _ i φ' _ hu ↦ ?_
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have ht' := congrArg i ht
    have hn' := congrArg i hn
    rw [map_add, map_one] at ht'
    rw [map_mul, map_mul] at hn'
    refine near_of_apply (gLower (i (A.offDiag 0).b) * gUpper (-(i (A.offDiag 0).a * c))) ?_
    refine near_rot (near_of_eq ?_)
    rw [F4.mul_apply]
    set a := i (A.offDiag 0).a
    set b := i (A.offDiag 0).b
    set d := i (A.diag 1)
    set e := i (A.diag 2)
    have e₁ : d + -(a * c) * b = 0 := by linear_combination c * hn' - d * hc
    have e₂ : e - -(a * c) * b = 1 := by linear_combination ht' - e₁
    have e₃ : a + -(a * c) * e - -(a * c) * d - -(a * c) * -(a * c) * b = 0 := by
      linear_combination (-a) * hc + a * c * e₁
    have key : (gUpper (-(a * c))).1 (OP2.map i A) = ⟨![0, 0, 1], ![⟨0, b, 0, 0⟩, 0, 0]⟩ := by
      refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
      · exact (congrArg i l.diag).trans (map_zero i)
      · exact e₁
      · exact e₂
      · refine oct_ext e₃ rfl (fun j ↦ ?_) fun j ↦ ?_
        · exact (congrArg i (congrFun v j)).trans (map_zero i)
        · exact (congrArg i (congrFun w j)).trans (map_zero i)
      · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gUpper, F4.mk', upper, l.one, l.two]
      · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gUpper, F4.mk', upper, l.one, l.two]
    rw [key]
    refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
    · simp [gLower, F4.mk', lower, baseE, rot]
    · simp [gLower, F4.mk', lower, baseE, rot]
    · simp [gLower, F4.mk', lower, baseE, rot]
    all_goals
      refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, baseE, rot]
  · refine near_of_unit h fun R' _ i φ' _ hu ↦ ?_
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have ht' := congrArg i ht
    have hn' := congrArg i hn
    rw [map_add, map_one] at ht'
    rw [map_mul, map_mul] at hn'
    refine near_of_apply (gUpper (i (A.offDiag 0).a) * gLower (-(i (A.offDiag 0).b * c))) ?_
    refine near_rot (near_rot (near_of_eq ?_))
    rw [F4.mul_apply]
    set a := i (A.offDiag 0).a
    set b := i (A.offDiag 0).b
    set d := i (A.diag 1)
    set e := i (A.diag 2)
    have e₁ : e + -(b * c) * a = 0 := by linear_combination c * hn' - e * hc
    have e₂ : d - -(b * c) * a = 1 := by linear_combination ht' - e₁
    have e₃ : b + -(b * c) * d - -(b * c) * e - -(b * c) * -(b * c) * a = 0 := by
      linear_combination (-b) * hc + b * c * e₁
    have key : (gLower (-(b * c))).1 (OP2.map i A) = ⟨![0, 1, 0], ![⟨a, 0, 0, 0⟩, 0, 0]⟩ := by
      refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
      · exact (congrArg i l.diag).trans (map_zero i)
      · exact e₂
      · exact e₁
      · refine oct_ext rfl e₃ (fun j ↦ ?_) fun j ↦ ?_
        · exact (congrArg i (congrFun v j)).trans (map_zero i)
        · exact (congrArg i (congrFun w j)).trans (map_zero i)
      · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, l.one, l.two]
      · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, l.one, l.two]
    rw [key]
    refine AlbertAlgebra.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
    · simp [gUpper, F4.mk', upper, baseE, rot]
    · simp [gUpper, F4.mk', upper, baseE, rot]
    · simp [gUpper, F4.mk', upper, baseE, rot]
    all_goals
      refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gUpper, F4.mk', upper, baseE, rot]

lemma near_of_b (hA : IsRankOne A) (l : OnLine A) (h : φ (A.offDiag 0).b ≠ 0) : Near φ A := by
  refine near_of_unit h fun R' _ i φ' _ hu ↦ ?_
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hA' := hA.map i
  have l' := l.map i
  change (OP2.map i A |>.offDiag 0).b * c = 1 at hc
  generalize OP2.map i A = B at hA' l' hc ⊢
  let g₁ : F4 R' := gMulR _ (norm_lowerVec (-c • (B.offDiag 0).w))
  let g₂ : F4 R' := gMul _ (norm_upperVec (-c • (B.offDiag 0).v))
  have hw : ((g₁.1 B).offDiag 0).w = 0 := by
    funext j
    rw [gMulR_zero]
    simp only [Octonion.mul_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
      Pi.zero_apply, map_zero]
    linear_combination (-(B.offDiag 0).w j) * hc
  have hv : ((g₁.1 B).offDiag 0).v = (B.offDiag 0).v := by
    funext j
    rw [gMulR_zero]
    simp [cross_self]
  have hb : ((g₁.1 B).offDiag 0).b = (B.offDiag 0).b := by
    rw [gMulR_zero]
    simp
  refine near_of_apply (g₂ * g₁) (near_of_matrix ?_ ?_ ?_ ?_)
  · exact F4.isRankOne (g₂ * g₁).2 hA'
  · exact (l'.gMulR _ (norm_lowerVec _)).gMul _ (norm_upperVec _)
  · rw [F4.mul_apply, gMul_zero]
    funext j
    simp only [Octonion.mul_v, hw, hv, hb, map_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, one_mul, Pi.zero_apply, sub_zero]
    linear_combination (-(B.offDiag 0).v j) * hc
  · rw [F4.mul_apply, gMul_zero]
    simp [hw, hv]

/-- Every point of the line is conjugate to the base point near every point of the spectrum. -/
lemma near_of_onLine (hA : IsRankOne A) (l : OnLine A) : Near φ A := by
  by_cases h : ∃ j, φ (octCrd (A.offDiag 0) j) ≠ 0
  · obtain ⟨g, -, hb, k⟩ := exists_b_ne h
    exact near_of_apply g (near_of_b (F4.isRankOne g.2 hA) (k l) hb)
  · push Not at h
    have ha : φ (A.offDiag 0).a = 0 := h 0
    have hb : φ (A.offDiag 0).b = 0 := h 1
    have ht : φ (A.diag 1) + φ (A.diag 2) = 1 := by
      have := congrArg φ hA.trace
      rwa [l.diag, zero_add, map_add, map_one] at this
    have hn : φ (A.diag 1) * φ (A.diag 2) = 0 := by
      have := congrArg φ (hA.diag 0)
      rw [Octonion.norm_def, dotProduct, Fin.sum_univ_three] at this
      have h2 : φ ((A.offDiag 0).v 0) = 0 := h 2
      have h3 : φ ((A.offDiag 0).v 1) = 0 := h 3
      have h4 : φ ((A.offDiag 0).v 2) = 0 := h 4
      simpa [ha, h2, h3, h4] using this
    refine near_of_apply (gLower 1) (near_of_b (F4.isRankOne (gLower 1).2 hA) ⟨l.diag, ?_, ?_⟩ ?_)
    · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, l.one, l.two]
    · refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp [gLower, F4.mk', lower, l.one, l.two]
    · change φ ((A.offDiag 0).b + 1 * A.diag 1 - 1 * A.diag 2 - 1 * 1 * (A.offDiag 0).a) ≠ 0
      intro e
      simp only [one_mul, map_sub, map_add, ha, hb, zero_add, sub_zero] at e
      have : (1 : K) = 0 := by
        linear_combination (φ (A.diag 1) - φ (A.diag 2)) * e + 4 * hn -
          (φ (A.diag 1) + φ (A.diag 2) + 1) * ht
      exact one_ne_zero this

/-! ## All points -/

/-- The point of the line that is incident with `A`, for `c` inverse to `1 - d 0`. -/
def polarPt (A : AlbertAlgebra R) (c : R) : AlbertAlgebra R :=
  ⟨![0, c * A.diag 2, c * A.diag 1], ![-(c • A.offDiag 0), 0, 0]⟩

lemma polarPt_onLine (c : R) : OnLine (polarPt A c) := ⟨rfl, rfl, rfl⟩

lemma polarPt_isRankOne (hA : IsRankOne A) {c : R} (hc : (1 - A.diag 0) * c = 1) :
    IsRankOne (polarPt A c) := by
  have ht := hA.trace
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · change 0 + c * A.diag 2 + c * A.diag 1 = 1
    linear_combination c * ht + hc
  · fin_cases i
    · change c * A.diag 2 * (c * A.diag 1) = Octonion.norm (-(c • A.offDiag 0))
      rw [← neg_smul, Octonion.norm_smul]
      have : A.diag 1 * A.diag 2 = Octonion.norm (A.offDiag 0) := hA.diag 0
      linear_combination c * c * this
    · change c * A.diag 1 * 0 = Octonion.norm (0 : Octonion R)
      simp [Octonion.norm_def]
    · change 0 * (c * A.diag 2) = Octonion.norm (0 : Octonion R)
      simp [Octonion.norm_def]
  · fin_cases i
    · change Octonion.conj (0 * 0) = (0 : R) • _
      simp
    · change Octonion.conj (0 * _) = _ • (0 : Octonion R)
      simp
    · change Octonion.conj (_ * 0) = _ • (0 : Octonion R)
      simp

/-- `A` and the point `polarPt A c` are incident. -/
lemma cross_polarPt (hA : IsRankOne A) {c : R} (hc : (1 - A.diag 0) * c = 1) :
    cross (polarPt A c) A = 1 - polarPt A c - A := by
  have ht := hA.trace
  have hn : A.diag 1 * A.diag 2 = Octonion.norm (A.offDiag 0) := hA.diag 0
  have o1 : Octonion.conj (A.offDiag 2 * A.offDiag 0) = A.diag 1 • A.offDiag 1 := hA.off 1
  have o2 : Octonion.conj (A.offDiag 0 * A.offDiag 1) = A.diag 2 • A.offDiag 2 := hA.off 2
  have n0 (z : Octonion R) : normB 0 z = 0 := by simp [normB]
  have nn (z : Octonion R) : normB z z = 2 * Octonion.norm z := by
    rw [normB, Octonion.norm_def]
    ring
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [cross_diag]
    fin_cases i
    · change c * A.diag 2 * A.diag 2 + A.diag 1 * (c * A.diag 1) -
        normB (-(c • A.offDiag 0)) (A.offDiag 0) = 1 - 0 - A.diag 0
      rw [← neg_smul, normB_smul, nn, ← hn]
      linear_combination c * (A.diag 1 + A.diag 2 + 1 - A.diag 0) * ht + (1 - A.diag 0) * hc
    · change c * A.diag 1 * A.diag 0 + A.diag 2 * 0 - normB 0 _ = 1 - c * A.diag 2 - A.diag 1
      rw [n0]
      linear_combination c * ht + (1 - A.diag 1) * hc
    · change 0 * A.diag 1 + A.diag 0 * (c * A.diag 2) - normB 0 _ = 1 - c * A.diag 1 - A.diag 2
      rw [n0]
      linear_combination c * ht + (1 - A.diag 2) * hc
  · rw [cross_offDiag]
    fin_cases i
    · change Octonion.conj (0 * _) + Octonion.conj (_ * 0) - (0 : R) • _ -
        A.diag 0 • (-(c • A.offDiag 0)) = 0 - -(c • A.offDiag 0) - A.offDiag 0
      rw [zero_mul, mul_zero, map_zero, zero_smul]
      linear_combination (norm := module) (-1 : R) • hc • A.offDiag 0
    · change Octonion.conj (0 * _) + Octonion.conj (A.offDiag 2 * -(c • A.offDiag 0)) -
        (c * A.diag 2) • A.offDiag 1 - A.diag 1 • 0 = 0 - 0 - A.offDiag 1
      rw [mul_neg, mul_smul_comm, map_neg, map_smul, o1, zero_mul, map_zero, smul_zero]
      have k : c * (A.diag 1 + A.diag 2) = 1 := by linear_combination c * ht + hc
      linear_combination (norm := module) (-1 : R) • k • A.offDiag 1
    · change Octonion.conj (-(c • A.offDiag 0) * A.offDiag 1) + Octonion.conj (_ * 0) -
        (c * A.diag 1) • A.offDiag 2 - A.diag 2 • 0 = 0 - 0 - A.offDiag 2
      rw [neg_mul, smul_mul_assoc, map_neg, map_smul, o2, mul_zero, map_zero, smul_zero]
      have k : c * (A.diag 1 + A.diag 2) = 1 := by linear_combination c * ht + hc
      linear_combination (norm := module) (-1 : R) • k • A.offDiag 2

/-- A point incident with the base point lies on the line. -/
lemma onLine_of_cross {B : AlbertAlgebra R} (h : cross (baseE R) B = 1 - baseE R - B) :
    OnLine B := by
  have d := congrFun (congrArg AlbertAlgebra.diag h) 0
  have o1 := congrFun (congrArg AlbertAlgebra.offDiag h) 1
  have o2 := congrFun (congrArg AlbertAlgebra.offDiag h) 2
  rw [cross_diag] at d
  rw [cross_offDiag] at o1 o2
  refine ⟨?_, ?_, ?_⟩
  · change 0 * _ + _ * 0 - normB 0 _ = 1 - 1 - B.diag 0 at d
    simpa [normB] using d.symm
  · change Octonion.conj (0 * _) + Octonion.conj (_ * 0) - (0 : R) • B.offDiag 1 -
      B.diag 1 • (0 : Octonion R) = 0 - 0 - B.offDiag 1 at o1
    simpa using o1.symm
  · change Octonion.conj (0 * _) + Octonion.conj (_ * 0) - (0 : R) • B.offDiag 2 -
      B.diag 2 • (0 : Octonion R) = 0 - 0 - B.offDiag 2 at o2
    simpa using o2.symm

lemma near_of_diag (hA : IsRankOne A) (h : φ (A.diag 0) ≠ 1) : Near φ A := by
  have h' : φ (1 - A.diag 0) ≠ 0 := by
    rw [map_sub, map_one]
    exact sub_ne_zero.2 h.symm
  refine near_of_unit h' fun R' _ i φ' _ hu ↦ ?_
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  have hA' := hA.map i
  rw [map_sub, map_one] at hc
  change (1 - (OP2.map i A).diag 0) * c = 1 at hc
  generalize OP2.map i A = B at hA' hc ⊢
  obtain ⟨f, hf, k⟩ := near_of_onLine (φ := φ') (polarPt_isRankOne hA' hc) (polarPt_onLine c)
  refine near_of_unit hf fun R₂ _ j φ₂ _ hj ↦ ?_
  obtain ⟨g, hg⟩ := k R₂ j hj
  refine near_of_apply g (near_of_onLine (F4.isRankOne g.2 (hA'.map j)) (onLine_of_cross ?_))
  have e := congrArg (fun x ↦ g.1 (mapL j x)) (cross_polarPt hA' hc)
  simp only [map_sub, mapL_apply, map_cross', map_one'] at e
  rwa [F4.map_cross g.2, hg, g.2.1] at e

/-- *Transitivity, Zariski-locally*: every point of the plane over `R` is conjugate to the base
point over a neighbourhood of every point of the spectrum of `R`. -/
theorem near (hA : IsRankOne A) : Near φ A := by
  by_cases h0 : φ (A.diag 0) = 1
  swap
  · exact near_of_diag hA h0
  by_cases h1 : φ (A.diag 1) = 1
  swap
  · exact near_rot (near_rot (near_of_diag hA.rot.rot h1))
  by_cases h2 : φ (A.diag 2) = 1
  swap
  · exact near_rot (near_of_diag hA.rot h2)
  -- all three are one, in characteristic two
  have hx : ∃ j, φ (octCrd (A.offDiag 0) j) ≠ 0 := by
    by_contra h
    push Not at h
    have e : φ (A.diag 1 * A.diag 2) = φ (Octonion.norm (A.offDiag 0)) := congrArg φ (hA.diag 0)
    rw [Octonion.norm_def, dotProduct, Fin.sum_univ_three, map_mul, h1, h2] at e
    have a0 : φ (A.offDiag 0).a = 0 := h 0
    have a2 : φ ((A.offDiag 0).v 0) = 0 := h 2
    have a3 : φ ((A.offDiag 0).v 1) = 0 := h 3
    have a4 : φ ((A.offDiag 0).v 2) = 0 := h 4
    simp [a0, a2, a3, a4] at e
  obtain ⟨g, hd, hb, -⟩ := exists_b_ne hx
  refine near_of_apply (gUpper 1 * g) (near_rot (near_rot (near_of_diag ?_ ?_)))
  · exact (F4.isRankOne (gUpper 1 * g).2 hA).rot.rot
  · change φ ((g.1 A).diag 1 + 1 * ((g.1 A).offDiag 0).b) ≠ 1
    rw [hd, one_mul, map_add, h1]
    intro e
    exact hb (by linear_combination e)

/-- *Transitivity over local rings*: over a local ring, for example a field, the automorphisms of
the split Albert algebra act transitively on the points of the plane. -/
theorem exists_apply_eq_baseE [IsLocalRing R] (hA : IsRankOne A) :
    ∃ g : F4 R, g.1 A = baseE R := by
  obtain ⟨f, hf, k⟩ := near (φ := IsLocalRing.residue R) hA
  have hu : IsUnit f := (IsLocalRing.residue_ne_zero_iff_isUnit f).1 hf
  exact k R (RingHom.id R) hu

end Near

end AtlasOfSpheres.OP2
