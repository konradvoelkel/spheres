import AtlasOfSpheres.Theory.Realization.OrthogonalRetraction
import AtlasOfSpheres.Theory.Motivic.MotivicGroups
import AtlasOfSpheres.Theory.Groups.G2Stabilizer
import TauCeti.Algebra.Octonion.Automorphism

/-!
# The complex points of the split `G₂` and the compact group `G₂`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The complex points of the split `G₂` are the automorphisms of the split octonions over `ℂ`. These
are the complexification of the division octonions `𝕆`: with coordinates `(w, z) ∈ ℂ × ℂ³` on `𝕆`,
the vector matrix with entries `w, w̄` and `-z, z̄` (`complexOctonion`, `complexOctonion_mul`). An
automorphism over `ℂ` preserves the norm, so its matrix in an orthonormal basis of `𝕆` is complex
orthogonal. Its unitary factor is real, and is again an automorphism; so it is an automorphism
of `𝕆`.

## Main definitions

* `octonionCoord`: coordinates on the split octonions over `ℂ` in which the norm is the sum of the
  squares, and the division octonions are the vectors with real coordinates.
* `octonionMatrix g`: the matrix of an automorphism in these coordinates.
* `g2Target`: `Aut(𝕆_ℂ) → G₂`, the unitary factor.

## Main results

* `isOctonionMul_polar`: the unitary factor of an automorphism is multiplicative.

## What is and is not proved

Not proved: that the retraction is a homotopy equivalence.

## References

None read for this file: the argument is the usual one for the Cartan decomposition of an algebraic
group, written out for `G₂`.
-/

open Matrix TauCeti
open scoped Topology MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace AtlasOfSpheres

/-! ### Coordinates -/

/-- The indices of the eight coordinates: the real parts and the imaginary parts of
`(w, z) ∈ ℂ × ℂ³`. -/
abbrev OctIndex : Type := (Unit ⊕ Fin 3) ⊕ (Unit ⊕ Fin 3)

/-- *Coordinates on the split octonions over `ℂ`* in which the norm is the sum of the squares. -/
def octonionCoord : Octonion ℂ ≃ₗ[ℂ] (OctIndex → ℂ) where
  toFun x := Sum.elim
    (Sum.elim (fun _ ↦ (x.a + x.b) / 2) fun m ↦ (x.w m - x.v m) / 2)
    (Sum.elim (fun _ ↦ -Complex.I * (x.a - x.b) / 2) fun m ↦ Complex.I * (x.v m + x.w m) / 2)
  invFun c := ⟨c (.inl (.inl ())) + Complex.I * c (.inr (.inl ())),
    c (.inl (.inl ())) - Complex.I * c (.inr (.inl ())),
    fun m ↦ -(c (.inl (.inr m)) + Complex.I * c (.inr (.inr m))),
    fun m ↦ c (.inl (.inr m)) - Complex.I * c (.inr (.inr m))⟩
  map_add' x y := by
    ext ((i | i) | (i | i)) <;> simp <;> ring
  map_smul' r x := by
    ext ((i | i) | (i | i)) <;> simp <;> ring
  left_inv x := by
    refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  right_inv c := by
    ext ((i | i) | (i | i)) <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- The norm is the sum of the squares of the coordinates. -/
lemma sum_octonionCoord_sq (x : Octonion ℂ) :
    ∑ i, octonionCoord x i ^ 2 = Octonion.norm x := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [octonionCoord, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
    Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three,
    Octonion.norm_def, dotProduct]
  linear_combination ((x.a - x.b) ^ 2 + (x.v 0 + x.w 0) ^ 2 + (x.v 1 + x.w 1) ^ 2 +
    (x.v 2 + x.w 2) ^ 2) / 4 * Complex.I_sq

/-- The product of the split octonions over `ℂ` in the coordinates. -/
def octMul (x y : OctIndex → ℂ) : OctIndex → ℂ :=
  octonionCoord (octonionCoord.symm x * octonionCoord.symm y)

/-- The conjugate-linear involution of the split octonions whose fixed points are the division
octonions. -/
def octonionBar (x : Octonion ℂ) : Octonion ℂ :=
  ⟨conj x.b, conj x.a, fun m ↦ -conj (x.w m), fun m ↦ -conj (x.v m)⟩

/-- The involution is multiplicative. -/
lemma octonionBar_mul (x y : Octonion ℂ) :
    octonionBar (x * y) = octonionBar x * octonionBar y := by
  refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [octonionBar, dotProduct, Fin.sum_univ_three]
  · simp [octonionBar, dotProduct, Fin.sum_univ_three]
  · fin_cases i <;> simp [octonionBar, _root_.cross_apply] <;> ring
  · fin_cases i <;> simp [octonionBar, _root_.cross_apply] <;> ring

/-- In the coordinates the involution is the conjugation of the coordinates. -/
lemma octonionCoord_symm_conj (c : OctIndex → ℂ) :
    octonionCoord.symm (fun i ↦ conj (c i)) = octonionBar (octonionCoord.symm c) := by
  refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp [octonionCoord, octonionBar, sub_eq_add_neg]

/-- The product of the coordinates is compatible with conjugation: its coefficients are real. -/
lemma octMul_conj (x y : OctIndex → ℂ) :
    octMul (fun i ↦ conj (x i)) (fun i ↦ conj (y i)) = fun i ↦ conj (octMul x y i) := by
  refine octonionCoord.symm.injective ?_
  rw [octonionCoord_symm_conj, octMul, octMul, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, octonionBar_mul, octonionCoord_symm_conj, octonionCoord_symm_conj]

/-- The product is additive on the left. -/
lemma octMul_add_left (x x' y : OctIndex → ℂ) :
    octMul (x + x') y = octMul x y + octMul x' y := by simp [octMul, add_mul]

/-- The product is additive on the right. -/
lemma octMul_add_right (x y y' : OctIndex → ℂ) :
    octMul x (y + y') = octMul x y + octMul x y' := by simp [octMul, mul_add]

/-- The product is linear on the left. -/
lemma octMul_smul_left (r : ℂ) (x y : OctIndex → ℂ) :
    octMul (r • x) y = r • octMul x y := by simp [octMul, smul_mul_assoc]

/-- The product is linear on the right. -/
lemma octMul_smul_right (r : ℂ) (x y : OctIndex → ℂ) :
    octMul x (r • y) = r • octMul x y := by simp [octMul, mul_smul_comm]

/-! ### Matrices that respect the product -/

/-- The matrix `A` respects the product of the octonions. -/
def IsOctonionMul (A : Matrix OctIndex OctIndex ℂ) : Prop :=
  ∀ x y, A *ᵥ octMul x y = octMul (A *ᵥ x) (A *ᵥ y)

/-- A product of matrices that respect the product respects it. -/
lemma IsOctonionMul.mul {A B : Matrix OctIndex OctIndex ℂ} (hA : IsOctonionMul A)
    (hB : IsOctonionMul B) : IsOctonionMul (A * B) := fun x y ↦ by
  rw [← mulVec_mulVec, hB, hA, mulVec_mulVec, mulVec_mulVec]

/-- A one-sided inverse of a matrix that respects the product respects it. -/
lemma IsOctonionMul.of_mul_eq_one {A B : Matrix OctIndex OctIndex ℂ} (hA : IsOctonionMul A)
    (h : B * A = 1) : IsOctonionMul B := fun x y ↦ by
  have h' : A * B = 1 := mul_eq_one_comm.1 h
  have e (v : OctIndex → ℂ) : A *ᵥ (B *ᵥ v) = v := by rw [mulVec_mulVec, h', one_mulVec]
  conv_lhs => rw [← e x, ← e y, ← hA, mulVec_mulVec, h, one_mulVec]

/-- The conjugate of a matrix that respects the product respects it. -/
lemma IsOctonionMul.conj {A : Matrix OctIndex OctIndex ℂ} (hA : IsOctonionMul A) :
    IsOctonionMul (A.map star) := fun x y ↦ by
  have e (v : OctIndex → ℂ) : A.map star *ᵥ v = fun i ↦ conj ((A *ᵥ fun j ↦ conj (v j)) i) := by
    ext i
    simp [mulVec, dotProduct]
  rw [e, e x, e y, octMul_conj, ← hA, octMul_conj]

/-- An eigenvector of `P²` for `ν²` is an eigenvector of `P` for `ν`, for `P` positive definite and
`ν > 0`. -/
lemma mulVec_eq_smul_of_sq {P : Matrix OctIndex OctIndex ℂ} (hP : P.PosDef) {ν : ℝ} (hν : 0 < ν)
    {z : OctIndex → ℂ} (hz : (P * P) *ᵥ z = ((ν : ℂ) * ν) • z) : P *ᵥ z = (ν : ℂ) • z := by
  have h₁ : (P + (ν : ℂ) • 1).PosDef :=
    hP.add_posSemidef (PosSemidef.one.smul (by exact_mod_cast hν.le))
  have h₂ : (P + (ν : ℂ) • 1) *ᵥ (P *ᵥ z - (ν : ℂ) • z) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, add_mul, add_mulVec, hz, add_mulVec]
    simp only [smul_mul_assoc, one_mul, smul_mulVec, one_mulVec, mulVec_smul, smul_smul]
    module
  have h₃ := (mulVec_injective_of_isUnit h₁.isUnit) (h₂.trans (mulVec_zero _).symm)
  exact sub_eq_zero.1 h₃

/-- *The positive square root of a matrix that respects the product respects it*: the product of
eigenvectors for `λ` and `μ` is an eigenvector for `λ μ`. -/
lemma IsOctonionMul.of_mul_self {P : Matrix OctIndex OctIndex ℂ} (hP : P.PosDef)
    (h : IsOctonionMul (P * P)) : IsOctonionMul P := by
  let b := hP.1.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℂ (OctIndex → ℂ))
  have hb (i : OctIndex) : P *ᵥ b i = (hP.1.eigenvalues i : ℂ) • b i := by
    simpa [b] using hP.1.mulVec_eigenvectorBasis i
  have hbb (i j : OctIndex) : P *ᵥ octMul (b i) (b j) = octMul (P *ᵥ b i) (P *ᵥ b j) := by
    rw [hb, hb, octMul_smul_left, octMul_smul_right, smul_smul]
    have := mulVec_eq_smul_of_sq hP (mul_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j))
      (z := octMul (b i) (b j)) (by
        rw [h, ← mulVec_mulVec, hb, mulVec_smul, hb, ← mulVec_mulVec, hb, mulVec_smul, hb]
        simp only [octMul_smul_left, octMul_smul_right, smul_smul]
        congr 1
        push_cast
        ring)
    rw [this]
    push_cast
    rfl
  let m := LinearMap.mk₂ ℂ octMul octMul_add_left octMul_smul_left octMul_add_right
    octMul_smul_right
  have e : m.compr₂ P.mulVecLin = m.compl₁₂ P.mulVecLin P.mulVecLin :=
    LinearMap.ext_basis b b hbb
  exact fun x y ↦ LinearMap.congr_fun₂ e x y

/-! ### The matrix of an automorphism -/

section Matrix

universe u

variable {R : Type u} [CommRing R]

variable (R) in
/-- The entries `a, v, b, w` of a vector matrix as one family. -/
def zornCoord : Octonion R ≃ₗ[R] (OctIndex → R) where
  toFun x := Sum.elim (Sum.elim (fun _ ↦ x.a) x.v) (Sum.elim (fun _ ↦ x.b) x.w)
  invFun c := ⟨c (.inl (.inl ())), c (.inr (.inl ())), fun m ↦ c (.inl (.inr m)),
    fun m ↦ c (.inr (.inr m))⟩
  map_add' x y := by ext ((i | i) | (i | i)) <;> simp
  map_smul' r x := by ext ((i | i) | (i | i)) <;> simp
  left_inv _ := rfl
  right_inv c := by ext ((i | i) | (i | i)) <;> rfl

/-- The matrix of an automorphism of the split octonions, in the entries of the vector matrices. -/
def zornMatrix (g : OctonionAut R) : Matrix OctIndex OctIndex R :=
  fun i j ↦ zornCoord R (g.val ((zornCoord R).symm (Pi.single j 1))) i

/-- The matrix is natural in the ring. -/
lemma zornMatrix_map {A : Type u} [CommRing A] (f : R →+* A) (g : OctonionAut R) :
    zornMatrix (octonionAutMap f g) = (zornMatrix g).map f := by
  ext i j
  have h₁ (c : OctIndex → R) : Octonion.map f ((zornCoord R).symm c) =
      (zornCoord A).symm (f ∘ c) :=
    Octonion.ext (Octonion.map_a _ _) (Octonion.map_b _ _) (Octonion.map_v _ _)
      (Octonion.map_w _ _)
  have h : (zornCoord A).symm (Pi.single j 1) =
      Octonion.map f ((zornCoord R).symm (Pi.single j 1)) := by
    rw [h₁]
    refine congrArg _ (funext fun k ↦ ?_)
    by_cases hk : k = j <;> simp [hk]
  rw [zornMatrix, h, octonionAutMap_map, Matrix.map_apply, zornMatrix]
  rcases i with (i | i) | (i | i)
  · exact Octonion.map_a f _
  · exact congrFun (Octonion.map_v f _) i
  · exact Octonion.map_b f _
  · exact congrFun (Octonion.map_w f _) i

/-- The matrix describes the automorphism. -/
lemma mulVecLin_zornMatrix (g : OctonionAut R) :
    (zornMatrix g).mulVecLin = (zornCoord R).conj g.val.toLinearMap := by
  refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (funext fun i ↦ ?_)
  simp [zornMatrix, LinearEquiv.conj_apply]

end Matrix

/-- The change of coordinates from `zornCoord` to `octonionCoord`. -/
def octonionChange : (OctIndex → ℂ) ≃ₗ[ℂ] (OctIndex → ℂ) :=
  (zornCoord ℂ).symm.trans octonionCoord

/-- The matrix of a linear map in the coordinates `octonionCoord`, from its matrix in the
coordinates `zornCoord`. -/
def toOrthonormal (A : Matrix OctIndex OctIndex ℂ) : Matrix OctIndex OctIndex ℂ :=
  LinearMap.toMatrix' octonionChange * A * LinearMap.toMatrix' octonionChange.symm

/-- `toOrthonormal` is continuous. -/
lemma continuous_toOrthonormal : Continuous toOrthonormal :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- The matrix of an automorphism of the split octonions over `ℂ` in the coordinates
`octonionCoord`. -/
def octonionMatrix (g : OctonionAut ℂ) : Matrix OctIndex OctIndex ℂ := toOrthonormal (zornMatrix g)

/-- The matrix describes the automorphism. -/
lemma octonionMatrix_mulVec (g : OctonionAut ℂ) (x : Octonion ℂ) :
    octonionMatrix g *ᵥ octonionCoord x = octonionCoord (g.val x) := by
  have h : zornMatrix g *ᵥ zornCoord ℂ x = zornCoord ℂ (g.val x) := by
    have := LinearMap.congr_fun (mulVecLin_zornMatrix g) (zornCoord ℂ x)
    simpa [LinearEquiv.conj_apply] using this
  have h₁ : LinearMap.toMatrix' octonionChange.symm.toLinearMap *ᵥ octonionCoord x =
      zornCoord ℂ x := by
    rw [LinearMap.toMatrix'_mulVec]
    simp [octonionChange]
  have h₂ : LinearMap.toMatrix' octonionChange.toLinearMap *ᵥ zornCoord ℂ (g.val x) =
      octonionCoord (g.val x) := by
    rw [LinearMap.toMatrix'_mulVec]
    simp [octonionChange]
  rw [octonionMatrix, toOrthonormal, ← mulVec_mulVec, h₁, ← mulVec_mulVec, h, h₂]

/-- The matrix of an automorphism respects the product. -/
lemma isOctonionMul_octonionMatrix (g : OctonionAut ℂ) : IsOctonionMul (octonionMatrix g) := by
  intro x y
  obtain ⟨x, rfl⟩ := octonionCoord.surjective x
  obtain ⟨y, rfl⟩ := octonionCoord.surjective y
  rw [octonionMatrix_mulVec, octonionMatrix_mulVec, octMul, octonionMatrix_mulVec, octMul]
  simp only [LinearEquiv.symm_apply_apply]
  exact congrArg _ (mem_automorphismGroup_iff_map_mul.1 g.property x y)

/-- The matrix of an automorphism is orthogonal, since automorphisms preserve the norm. -/
lemma transpose_octonionMatrix_mul (g : OctonionAut ℂ) :
    (octonionMatrix g)ᵀ * octonionMatrix g = 1 := by
  refine transpose_mul_eq_one_of_sum_sq fun c ↦ ?_
  obtain ⟨x, rfl⟩ := octonionCoord.surjective c
  rw [octonionMatrix_mulVec, sum_octonionCoord_sq, sum_octonionCoord_sq,
    Octonion.norm_map_of_mem_automorphismGroup g.property]

/-- *The unitary factor of an automorphism respects the product.* For the matrix `A` of the
automorphism, `Aᵀ = A⁻¹` and its conjugate respect the product, hence `A A*`, hence its positive
square root `P`, hence `P⁻¹ A`. -/
lemma isOctonionMul_polar {A : Matrix OctIndex OctIndex ℂ} (h : Aᵀ * A = 1)
    (hA : IsOctonionMul A) : IsOctonionMul ((realFactor A h).map Complex.ofReal) := by
  set a := orthogonalUnit A h
  set P := CFC.sqrt ((a : Matrix OctIndex OctIndex ℂ) * star (a : Matrix OctIndex OctIndex ℂ))
    with hPdef
  have hP : P.PosDef := GeneralLinearGroup.posDef_sqrt_mul_star a
  have hPP : P * P = A * star A := CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg _)
  have hs : IsOctonionMul (star A) := (hA.of_mul_eq_one h).conj
  have hPm : IsOctonionMul P := .of_mul_self hP (hPP ▸ hA.mul hs)
  have hPU : P * a.polarUnitary.val = A := Units.sqrt_mul_star_mul_polarUnitary a
  have hinv : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP.isUnit)
  rw [map_realFactor]
  have hU : a.polarUnitary.val = P⁻¹ * A := by rw [← hPU, ← mul_assoc, hinv, one_mul]
  rw [hU]
  exact (hPm.of_mul_eq_one hinv).mul hA

/-! ### The division octonions -/

/-- The eight real coordinates of a division octonion. -/
def realOctCoord : DivisionOctonionReal ≃ₗ[ℝ] (OctIndex → ℝ) where
  toFun x := Sum.elim (Sum.elim (fun _ ↦ (octW x).re) fun m ↦ (octZ x m).re)
    (Sum.elim (fun _ ↦ (octW x).im) fun m ↦ (octZ x m).im)
  invFun c := octOfC ⟨c (.inl (.inl ())), c (.inr (.inl ()))⟩
    fun m ↦ ⟨c (.inl (.inr m)), c (.inr (.inr m))⟩
  map_add' x y := by ext ((i | i) | (i | i)) <;> simp [octW_add, octZ_add]
  map_smul' r x := by ext ((i | i) | (i | i)) <;> simp [octW_smul, octZ_smul]
  left_inv x := octOfC_octW_octZ x
  right_inv c := by ext ((i | i) | (i | i)) <;> simp

/-- *The division octonions in the split octonions over `ℂ`*: `(w, z)` is the vector matrix with
the entries `w, w̄` and `-z, z̄`. -/
def complexOctonion (x : DivisionOctonionReal) : Octonion ℂ :=
  ⟨octW x, conj (octW x), fun m ↦ -octZ x m, fun m ↦ conj (octZ x m)⟩

/-- The embedding is multiplicative. -/
lemma complexOctonion_mul (x y : DivisionOctonionReal) :
    complexOctonion (x * y) = complexOctonion x * complexOctonion y := by
  have hc : star (octZ x) ⨯₃ star (octZ y) =
      (fun m ↦ conj (octZ x m)) ⨯₃ fun m ↦ conj (octZ y m) := rfl
  have hd (i : Fin 3) : conj (((fun m ↦ conj (octZ x m)) ⨯₃ fun m ↦ conj (octZ y m)) i) =
      ((fun m ↦ -octZ x m) ⨯₃ fun m ↦ -octZ y m) i := by
    fin_cases i <;> simp [_root_.cross_apply]
  rw [mul_eq_octOfC x y, hc]
  refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [complexOctonion, dotProduct, Fin.sum_univ_three]
    ring
  · simp [complexOctonion, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [complexOctonion, octW_octOfC, octZ_octOfC, Octonion.mul_v, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [complexOctonion, octW_octOfC, octZ_octOfC, Octonion.mul_w, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_conj, hd]
    ring

/-- The division octonions are the vectors with real coordinates. -/
lemma octonionCoord_complexOctonion (x : DivisionOctonionReal) :
    octonionCoord (complexOctonion x) = fun i ↦ (realOctCoord x i : ℂ) := by
  refine octonionCoord.symm.injective ((octonionCoord.symm_apply_apply _).trans ?_)
  refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change octW x = ((octW x).re : ℂ) + Complex.I * ((octW x).im : ℂ)
    exact Complex.ext (by simp) (by simp)
  · change conj (octW x) = ((octW x).re : ℂ) - Complex.I * ((octW x).im : ℂ)
    exact Complex.ext (by simp) (by simp)
  · change -octZ x i = -(((octZ x i).re : ℂ) + Complex.I * ((octZ x i).im : ℂ))
    exact Complex.ext (by simp) (by simp)
  · change conj (octZ x i) = ((octZ x i).re : ℂ) - Complex.I * ((octZ x i).im : ℂ)
    exact Complex.ext (by simp) (by simp)

/-- The product of the division octonions in the coordinates. -/
lemma ofReal_realOctCoord_mul (x y : DivisionOctonionReal) :
    (fun i ↦ (realOctCoord (x * y) i : ℂ)) =
      octMul (fun i ↦ (realOctCoord x i : ℂ)) fun i ↦ (realOctCoord y i : ℂ) := by
  simp only [← octonionCoord_complexOctonion, octMul, LinearEquiv.symm_apply_apply,
    complexOctonion_mul]

/-- The linear map of the division octonions given by a real matrix. -/
def realOctLin : Matrix OctIndex OctIndex ℝ →ₗ[ℝ]
    (DivisionOctonionReal →L[ℝ] DivisionOctonionReal) :=
  LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ realOctCoord.symm.conj.toLinearMap ∘ₗ
    (toLin' (R := ℝ)).toLinearMap

/-- The coordinates of the values. -/
lemma realOctCoord_realOctLin (B : Matrix OctIndex OctIndex ℝ) (x : DivisionOctonionReal) :
    realOctCoord (realOctLin B x) = B *ᵥ realOctCoord x := by
  simp [realOctLin, LinearEquiv.conj_apply]

/-- The automorphism of the division octonions given by an orthogonal real matrix that respects
the product. -/
def g2OfMatrix (B : Matrix OctIndex OctIndex ℝ) (h : Bᵀ * B = 1)
    (hB : IsOctonionMul (B.map Complex.ofReal)) : G2 :=
  ⟨realOctCoord.trans ((toLin'OfInv h (mul_eq_one_comm.1 h)).trans realOctCoord.symm),
    mem_automorphismGroup_iff_map_mul.2 fun x y ↦ by
      have e (v : OctIndex → ℝ) : (fun i ↦ ((B *ᵥ v) i : ℂ)) =
          B.map Complex.ofReal *ᵥ fun i ↦ (v i : ℂ) := by
        ext i
        simp [mulVec, dotProduct]
      have hval (z : DivisionOctonionReal) : realOctCoord ((realOctCoord.trans
          ((toLin'OfInv h (mul_eq_one_comm.1 h)).trans realOctCoord.symm)) z) =
          B *ᵥ realOctCoord z := realOctCoord.apply_symm_apply (B *ᵥ realOctCoord z)
      have key := ofReal_realOctCoord_mul
        ((realOctCoord.trans ((toLin'OfInv h (mul_eq_one_comm.1 h)).trans realOctCoord.symm)) x)
        ((realOctCoord.trans ((toLin'OfInv h (mul_eq_one_comm.1 h)).trans realOctCoord.symm)) y)
      rw [hval, hval, e, e, ← hB, ← ofReal_realOctCoord_mul, ← e, ← hval] at key
      exact realOctCoord.injective (funext fun i ↦ Complex.ofReal_injective (congrFun key i).symm)⟩

/-- The coordinates of the values of `g2OfMatrix`. -/
lemma realOctCoord_g2OfMatrix {B : Matrix OctIndex OctIndex ℝ} (h : Bᵀ * B = 1)
    (hB : IsOctonionMul (B.map Complex.ofReal)) (x : DivisionOctonionReal) :
    realOctCoord ((g2OfMatrix B h hB).val x) = B *ᵥ realOctCoord x :=
  realOctCoord.apply_symm_apply (B *ᵥ realOctCoord x)

/-- The coordinates of the values of the inverse of `g2OfMatrix`. -/
lemma realOctCoord_g2OfMatrix_symm {B : Matrix OctIndex OctIndex ℝ} (h : Bᵀ * B = 1)
    (hB : IsOctonionMul (B.map Complex.ofReal)) (x : DivisionOctonionReal) :
    realOctCoord ((g2OfMatrix B h hB).val.symm x) = Bᵀ *ᵥ realOctCoord x :=
  realOctCoord.apply_symm_apply (Bᵀ *ᵥ realOctCoord x)

/-- *The retraction `Aut(𝕆_ℂ) → G₂`*: the unitary factor of the matrix of an automorphism. -/
def g2Retraction (g : OctonionAut ℂ) : G2 :=
  g2OfMatrix (realFactor (octonionMatrix g) (transpose_octonionMatrix_mul g))
    (transpose_realFactor_mul _) (isOctonionMul_polar _ (isOctonionMul_octonionMatrix g))

/-- *The retraction is the identity on `G₂`*: if an automorphism `g` over `ℂ` extends an
automorphism `h` of the division octonions, it goes to `h`. -/
lemma g2Retraction_eq {g : OctonionAut ℂ} {h : G2}
    (H : ∀ x, g.val (complexOctonion x) = complexOctonion (h.val x)) : g2Retraction g = h := by
  set B : Matrix OctIndex OctIndex ℝ := LinearMap.toMatrix' (realOctCoord.conj h.val.toLinearMap)
  have hB (x : DivisionOctonionReal) : B *ᵥ realOctCoord x = realOctCoord (h.val x) := by
    rw [LinearMap.toMatrix'_mulVec]
    simp [LinearEquiv.conj_apply]
  have hM : octonionMatrix g = B.map Complex.ofReal := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    obtain ⟨x, hx⟩ := realOctCoord.surjective (Pi.single j 1)
    have hj : (Pi.single j 1 : OctIndex → ℂ) = octonionCoord (complexOctonion x) := by
      rw [octonionCoord_complexOctonion, hx]
      ext k
      by_cases hk : k = j <;> simp [hk]
    rw [hj, octonionMatrix_mulVec, H, octonionCoord_complexOctonion,
      octonionCoord_complexOctonion, ← hB]
    ext i
    simp [mulVec, dotProduct]
  have hr : ∀ (M : Matrix OctIndex OctIndex ℂ) (h₁ : Mᵀ * M = 1), M = B.map Complex.ofReal →
      realFactor M h₁ = B := by
    rintro _ h₁ rfl
    exact realFactor_map_ofReal h₁
  refine Subtype.ext (LinearEquiv.ext fun x ↦ realOctCoord.injective ?_)
  exact (realOctCoord_g2OfMatrix _ _ x).trans (by rw [hr _ _ hM, hB])

/-- The retraction takes `1` to `1`. -/
lemma g2Retraction_one : g2Retraction 1 = 1 := g2Retraction_eq fun _ ↦ rfl

/-- The retraction is continuous in the entries of the matrix of the automorphism. -/
lemma continuous_g2Retraction : Continuous[.induced zornMatrix inferInstance, inferInstance]
    (g2Retraction : OctonionAut ℂ → G2) := by
  let _ : TopologicalSpace (OctonionAut ℂ) := .induced zornMatrix inferInstance
  have h : Continuous fun g : OctonionAut ℂ ↦
      realFactor (octonionMatrix g) (transpose_octonionMatrix_mul g) :=
    continuous_realFactor (continuous_toOrthonormal.comp continuous_induced_dom) _
  have hL : Continuous realOctLin := realOctLin.continuous_of_finiteDimensional
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · refine (hL.comp h).congr fun g ↦ ContinuousLinearMap.ext fun x ↦ ?_
    refine realOctCoord.injective ((realOctCoord_realOctLin _ x).trans ?_)
    exact (realOctCoord_g2OfMatrix (transpose_realFactor_mul _)
      (isOctonionMul_polar _ (isOctonionMul_octonionMatrix g)) x).symm
  · refine (hL.comp h.matrix_transpose).congr fun g ↦ ContinuousLinearMap.ext fun x ↦ ?_
    refine realOctCoord.injective ((realOctCoord_realOctLin _ x).trans ?_)
    exact (realOctCoord_g2OfMatrix_symm (transpose_realFactor_mul _)
      (isOctonionMul_polar _ (isOctonionMul_octonionMatrix g)) x).symm

/-- *The map `G₂(ℂ) → G₂`* from the complex points of the split group to the compact group. -/
def g2Target : GroupTarget g2Functor G2 1 where
  ι := OctIndex
  ρ _ g := zornMatrix g
  ρ_map f g := zornMatrix_map f.hom g
  r := g2Retraction
  r_one := g2Retraction_one
  continuous_r := continuous_g2Retraction

end AtlasOfSpheres
