import AtlasOfSpheres.Theory.Groups.G2Sphere
import AtlasOfSpheres.Theory.Groups.ClassicalGroups

/-!
# The stabilizer of a point of `S⁶` in `G₂` is `SU(3)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

Write an octonion `(a, b)` of `𝕆 = CayleyDickson ℍ[ℝ]` in coordinates `(w, z) ∈ ℂ × ℂ³`, with
`w = a₀ + i b₀` and `z_m = a_m - i b_m` (`octW`, `octZ`, `octOfC`). Then `ℓ = (0, 1)` is `(i, 0)`,
left multiplication by `ℓ` is multiplication by `i` on `0 × ℂ³`, and the product is
(`mul_eq_octOfC`)
$$`(w, z)(w', z') = \Bigl(w w' - \sum_m z_m \overline{z'_m},\;
  w z' + \overline{w'} z + \bar z \times \bar z'\Bigr).`

* *`SU(3)` acts by automorphisms fixing `ℓ`*: $`(w, z) \mapsto (w, U z)` preserves the Hermitian
  form (unitary) and the conjugated cross product, since
  $`\overline{U z} \times \overline{U z'} = \overline{\det U}\, U (\bar z \times \bar z')` for
  unitary `U` (`star_mulVec_cross_star_mulVec`), and $`\det U = 1` (`unitaryOctLinearEquiv_mem`).
* *Every automorphism fixing `ℓ` is of this form*: it fixes `ℂ × 0` and preserves the
  `ℂ`-coordinate (it maps `x ℓ + ℓ x = (2 i w, 0)` to `g x ℓ + ℓ g x`), and commutes with left
  multiplication by `ℓ`, so it acts `ℂ`-linearly on `ℂ³` (`octZ_map_of_stab`); its matrix is
  unitary, by the `ℂ`-coordinate of a product, and has determinant `1`, by the cross product
  (`star_stabMatrix_mul`, `det_stabMatrix`).

So the stabilizer of `ℓ` in `G₂` is `SU(3)` as a topological group
(`SU3.continuousMulEquivG2Stab`), and `SU(3) → G₂ → S⁶` is a fibre sequence
(`isFiberSequence_SU3_G2_imOctonionSphere`).

## Main definitions

* `octW`, `octZ`, `octOfC`: the coordinates `ℂ × ℂ³` of the octonions.
* `SU3.toG2`, `SU3.toG2Stab`: `SU(3)` in `G₂`, in the stabilizer of `ℓ`.
* `stabMatrix`, `G2Stab.toSU3`: the matrix of an automorphism fixing `ℓ`.

## Main results

* `SU3.continuousMulEquivG2Stab : SU 3 ≃ₜ* G2Stab` and its inverse `g2StabContinuousMulEquivSU3`.
* `isFiberSequence_SU3_G2_imOctonionSphere`: `SU(3) → G₂ → S⁶` is a fibre sequence.

## Generality

The coordinates and the product formula are special to the Cayley–Dickson double of the real
quaternions with the base point `ℓ = (0, 1)`; any other imaginary unit has an isomorphic
stabilizer, by transitivity (`surjective_G2_smul_imOctonionSphereBase`), but that is not stated.
The cross-product identities (`mulVec_cross_mulVec` over any commutative ring,
`star_mulVec_cross_star_mulVec` for unitary complex matrices) are general and could go to mathlib
beside `crossProduct`; they are proved here by comparing coordinates.

## References

* M. Mimura, H. Toda, _Topology of Lie groups, I and II_, AMS 1991: the stabilizer of a unit
  imaginary octonion in `G₂` is `SU(3)`; not read for this file. The coordinates and the proof were
  written for this file.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson Matrix ComplexConjugate
open scoped Quaternion

/-! ## The octonions as `ℂ × ℂ³` -/

/-- The `ℂ`-coordinate of an octonion `(a, b)`: `a₀ + i b₀`. -/
def octW (x : DivisionOctonionReal) : ℂ := ⟨x.fst.re, x.snd.re⟩

/-- The `ℂ³`-coordinates of an octonion `(a, b)`: `a_m - i b_m` for `m = 1, 2, 3`. -/
def octZ (x : DivisionOctonionReal) : Fin 3 → ℂ :=
  ![⟨x.fst.imI, -x.snd.imI⟩, ⟨x.fst.imJ, -x.snd.imJ⟩, ⟨x.fst.imK, -x.snd.imK⟩]

/-- The octonion with coordinates `w ∈ ℂ`, `z ∈ ℂ³`. -/
def octOfC (w : ℂ) (z : Fin 3 → ℂ) : DivisionOctonionReal :=
  ⟨⟨w.re, (z 0).re, (z 1).re, (z 2).re⟩, ⟨w.im, -(z 0).im, -(z 1).im, -(z 2).im⟩⟩

/-- An octonion is the octonion with its coordinates $`w \in \mathbb{C}`, $`z \in \mathbb{C}^3`. -/
@[simp] lemma octOfC_octW_octZ (x : DivisionOctonionReal) : octOfC (octW x) (octZ x) = x := by
  ext <;> simp [octOfC, octW, octZ]

/-- The $`\mathbb{C}`-coordinate of the octonion with coordinates $`(w, z)` is $`w`. -/
@[simp] lemma octW_octOfC (w : ℂ) (z : Fin 3 → ℂ) : octW (octOfC w z) = w := by
  apply Complex.ext <;> simp [octOfC, octW]

/-- The $`\mathbb{C}^3`-coordinate of the octonion with coordinates $`(w, z)` is $`z`. -/
@[simp] lemma octZ_octOfC (w : ℂ) (z : Fin 3 → ℂ) : octZ (octOfC w z) = z := by
  funext m
  fin_cases m <;> apply Complex.ext <;> simp [octOfC, octZ]

/-- The octonion with coordinates $`(w, z)` determines $`w` and $`z`. -/
lemma octOfC_injective {w w' : ℂ} {z z' : Fin 3 → ℂ} (h : octOfC w z = octOfC w' z') :
    w = w' ∧ z = z' :=
  ⟨by simpa using congrArg octW h, by simpa using congrArg octZ h⟩

/-- The coordinates $`\mathbb{C} \times \mathbb{C}^3 \to \mathbb{O}` are additive. -/
lemma octOfC_add (w w' : ℂ) (z z' : Fin 3 → ℂ) :
    octOfC (w + w') (z + z') = octOfC w z + octOfC w' z' := by
  ext <;> simp [octOfC] <;> ring

/-- The coordinates $`\mathbb{C} \times \mathbb{C}^3 \to \mathbb{O}` commute with real scalars. -/
lemma octOfC_smul (r : ℝ) (w : ℂ) (z : Fin 3 → ℂ) :
    octOfC ((r : ℂ) * w) ((r : ℂ) • z) = r • octOfC w z := by
  ext <;> simp [octOfC]

/-- The $`\mathbb{C}`-coordinate is additive. -/
lemma octW_add (x y : DivisionOctonionReal) : octW (x + y) = octW x + octW y := by
  apply Complex.ext <;> simp [octW]

/-- The $`\mathbb{C}`-coordinate commutes with real scalars. -/
lemma octW_smul (r : ℝ) (x : DivisionOctonionReal) : octW (r • x) = (r : ℂ) * octW x := by
  apply Complex.ext <;> simp [octW]

/-- The $`\mathbb{C}^3`-coordinate is additive. -/
lemma octZ_add (x y : DivisionOctonionReal) : octZ (x + y) = octZ x + octZ y := by
  funext m
  fin_cases m <;> apply Complex.ext <;> simp [octZ] <;> ring

/-- The $`\mathbb{C}^3`-coordinate commutes with real scalars. -/
lemma octZ_smul (r : ℝ) (x : DivisionOctonionReal) : octZ (r • x) = (r : ℂ) • octZ x := by
  funext m
  fin_cases m <;> apply Complex.ext <;> simp [octZ]

/-! ## Unitary matrices and the cross product -/

/-- A unitary matrix preserves the Hermitian form $`\sum_m z_m \overline{z'_m}`. -/
lemma sum_mulVec_mul_conj {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : star U * U = 1) (z z' : n → ℂ) :
    ∑ m, (U *ᵥ z) m * conj ((U *ᵥ z') m) = ∑ m, z m * conj (z' m) := by
  have h : ∀ v v' : n → ℂ, ∑ m, v m * conj (v' m) = star v' ⬝ᵥ v := fun v v' ↦ by
    simp [dotProduct, mul_comm]
  rw [h, h, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hU,
    vecMul_one]

/-- The cross product of two images under a `3 × 3` matrix:
$`A x \times A y = \operatorname{adj}(A)^T (x \times y)`. Proof: compare the coordinates. -/
lemma mulVec_cross_mulVec {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (x y : Fin 3 → R) : (A *ᵥ x) ⨯₃ (A *ᵥ y) = (adjugate A)ᵀ *ᵥ (x ⨯₃ y) := by
  funext i
  fin_cases i <;>
    simp [_root_.cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

/-- *A unitary matrix and the conjugated cross product*: for a unitary `U`,
$`\overline{U z} \times \overline{U z'} = \overline{\det U}\; U (\bar z \times \bar z')`.

Proof: $`\overline{U z} = A \bar z` for $`A = (U^*)^T`, so by `mulVec_cross_mulVec` the left side is
$`\operatorname{adj}(A)^T (\bar z \times \bar z')`; since $`U^T` is the inverse of $`A`,
$`\operatorname{adj}(A) = \det A \cdot U^T`, and $`\det A = \overline{\det U}`. -/
lemma star_mulVec_cross_star_mulVec {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (z z' : Fin 3 → ℂ) :
    star (U *ᵥ z) ⨯₃ star (U *ᵥ z') = star U.det • (U *ᵥ (star z ⨯₃ star z')) := by
  set A : Matrix (Fin 3) (Fin 3) ℂ := (star U)ᵀ
  have hA : ∀ v : Fin 3 → ℂ, star (U *ᵥ v) = A *ᵥ star v := fun v ↦ by
    rw [star_mulVec, mulVec_transpose, star_eq_conjTranspose]
  have hUA : Uᵀ * A = 1 := by
    rw [← transpose_mul, mem_unitaryGroup_iff'.1 hU, transpose_one]
  have hAU : A * Uᵀ = 1 := by
    rw [← transpose_mul, mem_unitaryGroup_iff.1 hU, transpose_one]
  have hadj : adjugate A = A.det • Uᵀ := by
    calc adjugate A = Uᵀ * A * adjugate A := by rw [hUA, one_mul]
      _ = A.det • Uᵀ := by rw [mul_assoc, mul_adjugate, mul_smul_comm, mul_one]
  have hdet : A.det = star U.det := by
    rw [det_transpose, star_eq_conjTranspose, det_conjTranspose]
  rw [hA, hA, mulVec_cross_mulVec, hadj, transpose_smul, transpose_transpose, hdet, smul_mulVec]

/-- *The product in coordinates*: for `x = (w, z)` and `y = (w', z')`,
$$`x y = \Bigl(w w' - \sum_m z_m \overline{z'_m},\;
  w z' + \overline{w'} z + \bar z \times \bar z'\Bigr).`

Proof: both sides are bilinear in the sixteen real coordinates; compare them one by one. -/
lemma mul_eq_octOfC (x y : DivisionOctonionReal) :
    x * y = octOfC (octW x * octW y - ∑ m, octZ x m * conj (octZ y m))
      (octW x • octZ y + conj (octW y) • octZ x + star (octZ x) ⨯₃ star (octZ y)) := by
  ext <;> simp [octOfC, octW, octZ, Fin.sum_univ_three, _root_.cross_apply] <;> ring

/-! ## `SU(3)` acting on the octonions -/

/-- For a unitary `U`, the linear automorphism $`(w, z) \mapsto (w, U z)` of `𝕆`. -/
noncomputable def unitaryOctLinearEquiv (U : unitaryGroup (Fin 3) ℂ) :
    DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal where
  toFun x := octOfC (octW x) ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ x)
  invFun x := octOfC (octW x) (star (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ x)
  map_add' x y := by rw [octW_add, octZ_add, mulVec_add, octOfC_add]
  map_smul' r x := by rw [octW_smul, octZ_smul, mulVec_smul, octOfC_smul]; rfl
  left_inv x := by
    simp [mulVec_mulVec, mem_unitaryGroup_iff'.1 U.property]
  right_inv x := by
    simp [mulVec_mulVec, mem_unitaryGroup_iff.1 U.property]

/-- $`(w, z) \mapsto (w, U z)` preserves the $`\mathbb{C}`-coordinate. -/
@[simp] lemma octW_unitaryOctLinearEquiv (U : unitaryGroup (Fin 3) ℂ) (x : DivisionOctonionReal) :
    octW (unitaryOctLinearEquiv U x) = octW x :=
  octW_octOfC _ _

/-- $`(w, z) \mapsto (w, U z)` acts on the $`\mathbb{C}^3`-coordinate by $`U`. -/
@[simp] lemma octZ_unitaryOctLinearEquiv (U : unitaryGroup (Fin 3) ℂ) (x : DivisionOctonionReal) :
    octZ (unitaryOctLinearEquiv U x) = (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ x :=
  octZ_octOfC _ _

/-- A matrix of `SU(3)` is unitary. -/
lemma SU3.mem_unitaryGroup (U : SU 3) : (U : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ :=
  (mem_specialUnitaryGroup_iff.1 U.property).1

/-- *A matrix of `SU(3)` is an automorphism of the octonions.*

Proof: by `mul_eq_octOfC`, the `ℂ`-coordinate of a product involves `z` only through the Hermitian
form, which `U` preserves (`sum_mulVec_mul_conj`); the `ℂ³`-coordinate is `ℂ`-linear in `z, z'`
except for $`\bar z \times \bar z'`, which `U` preserves since $`\det U = 1`
(`star_mulVec_cross_star_mulVec`). -/
lemma unitaryOctLinearEquiv_mem (U : SU 3) :
    unitaryOctLinearEquiv ⟨U, SU3.mem_unitaryGroup U⟩ ∈
      automorphismGroup ℝ DivisionOctonionReal := by
  have hU1 := SU3.mem_unitaryGroup U
  have hU : star (U : Matrix (Fin 3) (Fin 3) ℂ) * U = 1 := mem_unitaryGroup_iff'.1 hU1
  refine mem_automorphismGroup_iff_map_mul.2 fun x y ↦ ?_
  rw [mul_eq_octOfC (unitaryOctLinearEquiv _ x), mul_eq_octOfC x y]
  simp only [octW_unitaryOctLinearEquiv, octZ_unitaryOctLinearEquiv]
  change octOfC (octW (octOfC _ _)) (_ *ᵥ octZ (octOfC _ _)) = _
  rw [octW_octOfC, octZ_octOfC, sum_mulVec_mul_conj hU, mulVec_add, mulVec_add, mulVec_smul,
    mulVec_smul, star_mulVec_cross_star_mulVec hU1]
  simp only [(mem_specialUnitaryGroup_iff.1 U.property).2, star_one, one_smul]

/-- The imaginary unit `ℓ = (0, 1)` has coordinates `(i, 0)`. -/
lemma octOfC_I_zero : octOfC Complex.I 0 = ⟨0, 1⟩ := by
  ext <;> simp [octOfC]

/-- A matrix of `SU(3)` as an element of the stabilizer of `ℓ` in `G₂`. -/
noncomputable def SU3.toG2 (U : SU 3) : G2 :=
  (⟨unitaryOctLinearEquiv ⟨U, SU3.mem_unitaryGroup U⟩, unitaryOctLinearEquiv_mem U⟩ :
    automorphismGroup ℝ DivisionOctonionReal)

/-- A matrix $`U` of $`\mathrm{SU}(3)` acts on $`\mathbb{O} = \mathbb{C} \times \mathbb{C}^3` by $`(w,
z) \mapsto (w, U z)`. -/
lemma SU3.toG2_apply (U : SU 3) (x : DivisionOctonionReal) :
    (SU3.toG2 U).toLinearEquiv x = octOfC (octW x) ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ x) :=
  rfl

/-- The image of $`\mathrm{SU}(3)` in $`G_2` fixes the base point of $`S^6`. -/
lemma SU3.toG2_mem_stabilizer (U : SU 3) :
    SU3.toG2 U ∈ MulAction.stabilizer G2 imOctonionSphereBase := by
  refine Subtype.ext (Subtype.ext ?_)
  change (SU3.toG2 U).toLinearEquiv ⟨0, 1⟩ = ⟨0, 1⟩
  rw [SU3.toG2_apply, ← octOfC_I_zero, octW_octOfC, octZ_octOfC, mulVec_zero]

/-- `SU(3) → Stab`, a homomorphism. -/
noncomputable def SU3.toG2Stab : SU 3 →* G2Stab where
  toFun U := ⟨SU3.toG2 U, SU3.toG2_mem_stabilizer U⟩
  map_one' := Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ by
    change octOfC (octW x) ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ x) = x
    simp))
  map_mul' U V := Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ by
    change octOfC (octW x)
        (((U : Matrix (Fin 3) (Fin 3) ℂ) * (V : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ octZ x) =
      octOfC (octW (octOfC (octW x) ((V : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ x)))
        ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ (octOfC (octW x) (_ *ᵥ octZ x)))
    rw [octW_octOfC, octZ_octOfC, mulVec_mulVec]))

/-! ## The stabilizer acting on `ℂ³` -/

/-- The basis vector `e_j` of `ℂ³ ⊂ 𝕆`. -/
def octE (j : Fin 3) : DivisionOctonionReal := octOfC 0 (Pi.single j 1)

/-- Left multiplication by `ℓ` on `0 × ℂ³` is multiplication by `i`. -/
lemma ell_mul_octOfC_zero (v : Fin 3 → ℂ) :
    (⟨0, 1⟩ : DivisionOctonionReal) * octOfC 0 v = octOfC 0 (Complex.I • v) := by
  rw [← octOfC_I_zero, mul_eq_octOfC]
  simp

/-- `ℓ x + x ℓ` records the `ℂ`-coordinate of `x`: it is `(2 i w, 0)`. -/
lemma mul_ell_add_ell_mul (x : DivisionOctonionReal) :
    x * ⟨0, 1⟩ + (⟨0, 1⟩ : DivisionOctonionReal) * x = octOfC (2 * Complex.I * octW x) 0 := by
  rw [← octOfC_I_zero, mul_eq_octOfC, mul_eq_octOfC, ← octOfC_add]
  congr 1
  · simp only [octW_octOfC, octZ_octOfC]
    simp
    ring
  · simp only [octW_octOfC, octZ_octOfC]
    simp

/-- An octonion as `w₀ 1 + w₁ ℓ + ∑ⱼ (Re zⱼ eⱼ + Im zⱼ ℓ eⱼ)`. -/
lemma octOfC_eq_sum (w : ℂ) (z : Fin 3 → ℂ) :
    octOfC w z = w.re • (1 : DivisionOctonionReal) + w.im • ⟨0, 1⟩ +
      ∑ j, ((z j).re • octE j + (z j).im • ((⟨0, 1⟩ : DivisionOctonionReal) * octE j)) := by
  simp only [octE, ell_mul_octOfC_zero]
  ext <;> simp [octOfC, Fin.sum_univ_three, Pi.single_apply]

section Stabilizer

variable {g : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal}

/-- The matrix of an automorphism fixing `ℓ` on `ℂ³`: its `j`-th column is the `ℂ³`-coordinate of
`g eⱼ`. -/
def stabMatrix (g : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ octZ (g (octE j)) i

variable (hg : g ∈ automorphismGroup ℝ DivisionOctonionReal) (hℓ : g ⟨0, 1⟩ = ⟨0, 1⟩)
include hg hℓ

/-- An automorphism fixing `ℓ` fixes `ℂ × 0`. -/
lemma map_octOfC_zero (w : ℂ) : g (octOfC w 0) = octOfC w 0 := by
  have h := octOfC_eq_sum w 0
  simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
    Finset.sum_const_zero] at h
  rw [h, map_add, map_smul, map_smul, map_one_of_mem_automorphismGroup hg, hℓ]

/-- An automorphism fixing `ℓ` preserves the `ℂ`-coordinate.

Proof: it maps `x ℓ + ℓ x = (2 i w, 0)` to `g x ℓ + ℓ g x`, and fixes `ℂ × 0`. -/
lemma octW_map_of_stab (x : DivisionOctonionReal) : octW (g x) = octW x := by
  have h := congrArg g (mul_ell_add_ell_mul x)
  rw [map_add, map_mul_of_mem_automorphismGroup hg, map_mul_of_mem_automorphismGroup hg, hℓ,
    mul_ell_add_ell_mul, map_octOfC_zero hg hℓ] at h
  have := (octOfC_injective h).1
  have h2 : (2 * Complex.I) ≠ 0 := by simp
  exact mul_left_cancel₀ h2 this

/-- *An automorphism fixing `ℓ` is `ℂ`-linear on `ℂ³`*, with matrix `stabMatrix g`.

Proof: write `x` as in `octOfC_eq_sum`; `g` fixes `1` and `ℓ`, and $`g(\ell e_j) = \ell\, g(e_j)`
has `ℂ³`-coordinate `i` times that of `g eⱼ`. -/
lemma octZ_map_of_stab (x : DivisionOctonionReal) : octZ (g x) = stabMatrix g *ᵥ octZ x := by
  have hℓz : ∀ y : DivisionOctonionReal,
      octZ ((⟨0, 1⟩ : DivisionOctonionReal) * y) = Complex.I • octZ y := fun y ↦ by
    rw [← octOfC_I_zero, mul_eq_octOfC]
    simp
  have hx := octOfC_eq_sum (octW x) (octZ x)
  rw [octOfC_octW_octZ] at hx
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, Fin.sum_univ_three, map_mul_of_mem_automorphismGroup hg, hℓ,
    map_one_of_mem_automorphismGroup hg, octZ_add, octZ_smul, hℓz]
  funext i
  have h1 : octZ (1 : DivisionOctonionReal) = 0 := by
    funext m
    fin_cases m <;> apply Complex.ext <;> simp [octZ]
  have hℓ0 : octZ (⟨0, 1⟩ : DivisionOctonionReal) = 0 := by
    rw [← octOfC_I_zero, octZ_octOfC]
  simp [mulVec, dotProduct, Fin.sum_univ_three, stabMatrix, h1, hℓ0, mul_comm]

/-- An automorphism fixing $`\ell` maps $`(0, z)` to $`(0, M z)`, where $`M` is its matrix on
$`\mathbb{C}^3`. -/
lemma map_octOfC_zero_left (z : Fin 3 → ℂ) : g (octOfC 0 z) = octOfC 0 (stabMatrix g *ᵥ z) := by
  rw [← octOfC_octW_octZ (g _), octW_map_of_stab hg hℓ, octZ_map_of_stab hg hℓ, octW_octOfC,
    octZ_octOfC]

/-- *The matrix of an automorphism fixing `ℓ` is unitary.*

Proof: the `ℂ`-coordinate of `(0, z)(0, z')` is $`-\sum_m z_m \overline{z'_m}` (`mul_eq_octOfC`),
and `g` preserves products and `ℂ`-coordinates; take `z, z'` basis vectors. -/
lemma star_stabMatrix_mul : star (stabMatrix g) * stabMatrix g = 1 := by
  have key : ∀ z z' : Fin 3 → ℂ, ∑ m, (stabMatrix g *ᵥ z) m * conj ((stabMatrix g *ᵥ z') m) =
      ∑ m, z m * conj (z' m) := by
    intro z z'
    have h := congrArg octW (map_mul_of_mem_automorphismGroup hg (octOfC 0 z) (octOfC 0 z'))
    rw [octW_map_of_stab hg hℓ, map_octOfC_zero_left hg hℓ, map_octOfC_zero_left hg hℓ,
      mul_eq_octOfC, mul_eq_octOfC] at h
    simpa using h.symm
  ext i j
  have h := key (Pi.single j 1) (Pi.single i 1)
  simp only [mulVec_single_one] at h
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simpa [Fin.sum_univ_three, Pi.single_apply, mul_comm] using h

/-- *The matrix of an automorphism fixing `ℓ` has determinant `1`.*

Proof: `g` maps $`(0, e_0)(0, e_1) = (0, \bar e_0 \times \bar e_1) = (0, e_2)` to
$`(0, \overline{M e_0} \times \overline{M e_1}) = (0, \overline{\det M}\, M e_2)`
(`star_mulVec_cross_star_mulVec`), and also to $`(0, M e_2)`; and $`M e_2 \ne 0`. -/
lemma det_stabMatrix : (stabMatrix g).det = 1 := by
  have hM := star_stabMatrix_mul hg hℓ
  have hU : stabMatrix g ∈ unitaryGroup (Fin 3) ℂ := mem_unitaryGroup_iff'.2 hM
  have h := congrArg octZ (map_mul_of_mem_automorphismGroup hg (octE 0) (octE 1))
  rw [octZ_map_of_stab hg hℓ, octE, octE, map_octOfC_zero_left hg hℓ,
    map_octOfC_zero_left hg hℓ, mul_eq_octOfC, mul_eq_octOfC] at h
  simp only [octW_octOfC, octZ_octOfC, zero_smul, map_zero, zero_add, add_zero] at h
  have he : star (Pi.single 0 1 : Fin 3 → ℂ) ⨯₃ star (Pi.single 1 1) = Pi.single 2 1 := by
    funext m
    fin_cases m <;> simp [_root_.cross_apply]
  rw [star_mulVec_cross_star_mulVec hU, he] at h
  have hv : stabMatrix g *ᵥ Pi.single 2 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (star (stabMatrix g) *ᵥ ·) h0
    simp only [mulVec_mulVec, hM, one_mulVec, mulVec_zero] at h1
    simpa using congrFun h1 2
  have hc : star (stabMatrix g).det = 1 :=
    smul_left_injective ℂ hv (h.symm.trans (one_smul ℂ _).symm)
  simpa using congrArg star hc

end Stabilizer

/-! ## The isomorphism -/

/-- An element of the stabilizer fixes `ℓ = (0, 1)`. -/
lemma G2Stab.map_ell (g : G2Stab) :
    (g : G2).toLinearEquiv (⟨0, 1⟩ : DivisionOctonionReal) = ⟨0, 1⟩ :=
  congrArg (fun u : ImOctonionSphere ↦ (u.val.val : DivisionOctonionReal))
    (MulAction.mem_stabilizer_iff.1 g.property)

/-- The matrix of an element of the stabilizer on `ℂ³`, an element of `SU(3)`. -/
noncomputable def G2Stab.toSU3 (g : G2Stab) : SU 3 :=
  ⟨stabMatrix (g : G2).toLinearEquiv, mem_specialUnitaryGroup_iff.2
    ⟨mem_unitaryGroup_iff'.2 (star_stabMatrix_mul (g : G2).toLinearEquiv_mem g.map_ell),
      det_stabMatrix (g : G2).toLinearEquiv_mem g.map_ell⟩⟩

/-- *The stabilizer of a point of `S⁶` in `G₂` is `SU(3)`*, as groups: `SU3.toG2Stab` and
`G2Stab.toSU3` are inverse to each other.

Proof: the matrix of $`(w, z) \mapsto (w, U z)` is `U`; and an automorphism fixing `ℓ` preserves the
`ℂ`-coordinate and acts on the `ℂ³`-coordinate by its matrix (`octW_map_of_stab`,
`octZ_map_of_stab`). -/
noncomputable def SU3.mulEquivG2Stab : SU 3 ≃* G2Stab where
  toFun := SU3.toG2Stab
  invFun := G2Stab.toSU3
  left_inv U := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    change octZ (octOfC (octW (octE j)) ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ octZ (octE j))) i =
      (U : Matrix (Fin 3) (Fin 3) ℂ) i j
    simp [octE]
  right_inv g := by
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_))
    change octOfC (octW x) (stabMatrix (g : G2).toLinearEquiv *ᵥ octZ x) =
      (g : G2).toLinearEquiv x
    rw [← octZ_map_of_stab (g : G2).toLinearEquiv_mem g.map_ell,
      ← octW_map_of_stab (g : G2).toLinearEquiv_mem g.map_ell, octOfC_octW_octZ]
  map_mul' := SU3.toG2Stab.map_mul

/-- `octOfC w z` is continuous in `z`. -/
lemma continuous_octOfC_right {X : Type*} [TopologicalSpace X] {f : X → Fin 3 → ℂ}
    (hf : Continuous f) (w : ℂ) : Continuous fun t ↦ octOfC w (f t) := by
  have h : ∀ m : Fin 3, Continuous fun t ↦ f t m := fun m ↦ (continuous_apply m).comp hf
  exact continuous_octonion_mk
    (continuous_quaternion_mk continuous_const (Complex.continuous_re.comp (h 0))
      (Complex.continuous_re.comp (h 1)) (Complex.continuous_re.comp (h 2)))
    (continuous_quaternion_mk continuous_const (Complex.continuous_im.comp (h 0)).neg
      (Complex.continuous_im.comp (h 1)).neg (Complex.continuous_im.comp (h 2)).neg)

/-- The `ℂ³`-coordinates are continuous. -/
lemma continuous_octZ : Continuous octZ := by
  have hfst := CayleyDickson.continuous_fst (A := ℍ[ℝ])
  have hsnd := CayleyDickson.continuous_snd (A := ℍ[ℝ])
  have hc : ∀ {a b : DivisionOctonionReal → ℝ}, Continuous a → Continuous b →
      Continuous fun x ↦ (⟨a x, b x⟩ : ℂ) := fun ha hb ↦
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  refine continuous_pi fun m ↦ ?_
  fin_cases m
  · exact hc (Quaternion.continuous_imI.comp hfst) (Quaternion.continuous_imI.comp hsnd).neg
  · exact hc (Quaternion.continuous_imJ.comp hfst) (Quaternion.continuous_imJ.comp hsnd).neg
  · exact hc (Quaternion.continuous_imK.comp hfst) (Quaternion.continuous_imK.comp hsnd).neg

/-- *The stabilizer of a point of `S⁶` in `G₂` is `SU(3)`*, as topological groups.

Proof: `SU3.mulEquivG2Stab`; both maps are continuous, since `G₂` and `SU(3)` carry the topologies
of their linear maps and matrices, and the entries of each are continuous in the other. -/
noncomputable def SU3.continuousMulEquivG2Stab : SU 3 ≃ₜ* G2Stab where
  toMulEquiv := SU3.mulEquivG2Stab
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)) _
    · exact continuous_clm_apply.2 fun x ↦ continuous_octOfC_right
        (continuous_subtypeVal.matrix_mulVec continuous_const) _
    · exact continuous_clm_apply.2 fun x ↦ continuous_octOfC_right
        (continuous_subtypeVal.star.matrix_mulVec continuous_const) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    exact (continuous_apply i).comp (continuous_octZ.comp
      ((continuous_toContinuousLinearMap_G2.comp continuous_subtypeVal).clm_apply
        continuous_const))

/-- The stabilizer of the base point of `S⁶` in `G₂` is isomorphic to `SU(3)` as a topological
group (`SU3.continuousMulEquivG2Stab`). -/
noncomputable def g2StabContinuousMulEquivSU3 : G2Stab ≃ₜ* SU 3 :=
  SU3.continuousMulEquivG2Stab.symm

/-- *The fibre sequence `SU(3) → G₂ → S⁶`*: `SU(3)` embedded in `G₂` as
$`(w, z) \mapsto (w, U z)`, followed by the orbit map of `ℓ = (0, 1)`.

Proof: `TauCeti.isFiberSequence_orbitMap` with the embedding `SU(3) ≅ Stab ⊆ G₂`
(`SU3.continuousMulEquivG2Stab`), whose image is the stabilizer; transitivity and the local section
are those of `isFiberSequence_G2_imOctonionSphere`. -/
theorem isFiberSequence_SU3_G2_imOctonionSphere :
    IsFiberSequence (⟨fun U : SU 3 ↦ SU3.toG2 U,
        continuous_subtypeVal.comp SU3.continuousMulEquivG2Stab.continuous⟩ : C(SU 3, G2))
      ⟨fun g : G2 ↦ g • imOctonionSphereBase, by fun_prop⟩ imOctonionSphereBase := by
  refine isFiberSequence_orbitMap _
    (Topology.IsEmbedding.subtypeVal.comp SU3.continuousMulEquivG2Stab.toHomeomorph.isEmbedding)
    (fun g ↦ ⟨?_, fun hg ↦ ?_⟩) surjective_G2_smul_imOctonionSphereBase
    ⟨g2SectionDomain, isOpen_g2SectionDomain, imOctonionSphereBase_mem_g2SectionDomain,
      g2Section, continuousOn_g2Section, fun _ ↦ g2Section_smul⟩
  · rintro ⟨U, rfl⟩
    exact SU3.toG2_mem_stabilizer U
  · obtain ⟨U, hU⟩ := SU3.mulEquivG2Stab.surjective ⟨g, MulAction.mem_stabilizer_iff.2 hg⟩
    exact ⟨U, congrArg Subtype.val hU⟩

end AtlasOfSpheres
