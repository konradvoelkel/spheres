import AtlasOfSpheres.Theory.Groups.ExceptionalFreudenthal

/-!
# The adjoint identity of the complex Albert algebra, and `A ∨ B ∈ 𝔢₆^ℂ`

The identities of the complex Albert algebra `𝔍 = H₃(𝕆) ⊗ ℂ` that the Jacobi identity of `𝔢₈^ℂ`
(`ExceptionalGroups.lean`) needs beyond the symmetry of `(X × Y, Z)`:

* `albertCross_albertCross_self`, **the adjoint identity** `(X × X) × (X × X) = det X · X`. It is
  derived from TauCeti's cubic equation `X³ = T(X) X² − S(X) X + det X · 1` and the associativity of
  the trace form: `X × X = X² − T(X) X + S(X) 1`, then `X² ∘ X² = X ∘ X³`
  (`mul_self_mul_mul_self`), then the square of `X × X` by the cubic equation;
* `albertCross_albertCross_polar`, its full polarization
  `(A × B) × (C × D) + (A × C) × (B × D) + (A × D) × (B × C)
    = ¼ ((B, C × D) A + (A, C × D) B + (A, B × D) C + (A, B × C) D)`, by inclusion and exclusion
  over the fifteen partial sums of `A + B + C + D`;
* `eq_zero_of_albertForm`: the trace form is nondegenerate, because `(τX, X)` is the positive
  definite Hermitian form;
* `albertVee_derivation`: `A ∨ B` is a derivation of the cubic form `(X, Y × Z)`, so it lies in
  `𝔢₆^ℂ` (Yokota, §3.4); in vector form (`albertVee_albertCross_add`)
  `(A ∨ B) X × Y + X × (A ∨ B) Y + (B ∨ A)(X × Y) = 0`;
* `albertVee_albertVee`: `[A ∨ B, X ∨ W] = ((A ∨ B) X) ∨ W − X ∨ ((B ∨ A) W)`, from the vector form
  and the transpose alone;
* `albertVee_albertCross_cycle`: `A ∨ (X × Z) + Z ∨ (A × X) + X ∨ (A × Z) = 0`.

## Main definitions

None beyond the private normal forms `tri` and `pent` of the trace forms `(X, Y × Z)` and
`(C, (A × B) × (D × E))`, used to compare terms; the objects are those of `ExceptionalGroups.lean`.

## Main results

`albertCross_albertCross_self` (the adjoint identity), `albertCross_albertCross_polar`,
`eq_zero_of_albertForm`, `albertVee_derivation`, `albertVee_albertVee`,
`albertVee_albertCross_cycle`.

## Generality

Every identity is stated for the complex Albert algebra `J`, the case the atlas needs. The proofs
use the cubic equation, the associativity of the trace form, and its nondegeneracy, which is
proved through the positive definite Hermitian form and so is special to `ℂ`.

## References

* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431v1, §2.1 (`X × Y`, the determinant), §3.4
  (`A ∨ B`, Lemma 3.4.1).
* K. McCrimmon, *A Taste of Jordan Algebras*, Springer (2004), on cubic norm structures and the
  adjoint identity `(X#)# = N(X) X`.
-/

namespace AtlasOfSpheres

open TauCeti CompactAlbertAlgebra
open scoped Quaternion

local notation "J" => CompactAlbertAlgebra ℂ

/-- `T(X ∘ X) = T(X)² − 2 S(X)`, where `S` is the quadratic coefficient `spur`. -/
theorem trace_mul_self_eq (X : J) : trace (X * X) = trace X ^ 2 - 2 * spur X := by
  linear_combination two_mul_spur X

/-- `T(X ∘ X²) = T(X)³ − 3 T(X) S(X) + 3 det X`. -/
theorem trace_mul_mul_self (X : J) :
    trace (X * (X * X)) = trace X ^ 3 - 3 * trace X * spur X + 3 * det X := by
  rw [mul_mul_self, map_add, map_sub, map_smul, map_smul, map_smul, trace_mul_self_eq, trace_one,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- `X ∘ X³ = (T² − S) X² + (N − T S) X + T N`, from the cubic equation. -/
theorem mul_mul_mul_self (X : J) : X * (X * (X * X)) = (trace X ^ 2 - spur X) • (X * X)
    + (det X - trace X * spur X) • X + (trace X * det X) • 1 := by
  rw [mul_mul_self, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
    mul_mul_self]
  module

/-- `X² ∘ X² = X ∘ X³`: power-associativity in degree four, from the linearized cubic equation at
`(X, X²)` and the associativity of the trace form (it is also a case of the Jordan identity). -/
theorem mul_self_mul_mul_self (X : J) : X * X * (X * X) = X * (X * (X * X)) := by
  have h := mul_mul_self_add_two_smul_mul_mul X (X * X)
  have ht : trace (X * X * (X * X)) = (trace X ^ 2 - spur X) * (trace X ^ 2 - 2 * spur X)
      + (det X - trace X * spur X) * trace X + trace X * det X * 3 := by
    rw [trace_mul_assoc, mul_mul_mul_self, map_add, map_add, map_smul, map_smul, map_smul,
      trace_mul_self_eq, trace_one, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [ht, trace_mul_mul_self, mul_mul_mul_self, mul_mul_self, trace_mul_self_eq] at h
  rw [mul_mul_mul_self]
  linear_combination (norm := module) h

/-- `X × X = X² − T(X) X + S(X) 1` in the complex Albert algebra. -/
theorem albertCross_self (X : J) : albertCross X X = X * X - trace X • X + spur X • 1 := by
  rw [albertCross, albertForm, trace_mul_self_eq]
  module

/-- `T(X × X) = S(X)`. -/
theorem trace_albertCross_self (X : J) : trace (albertCross X X) = spur X := by
  rw [albertCross_self, map_add, map_sub, map_smul, map_smul, trace_mul_self_eq, trace_one,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `X ∘ (X × X) = det X · 1` (Hamilton–Cayley). -/
theorem mul_albertCross_self (X : J) : X * albertCross X X = det X • 1 := by
  rw [albertCross_self, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, mul_mul_self]
  module

/-- `(X, X × X) = 3 det X`. -/
theorem albertForm_albertCross_self (X : J) : albertForm X (albertCross X X) = 3 * det X := by
  rw [albertForm, mul_albertCross_self, map_smul, trace_one, smul_eq_mul, mul_comm]

/-- `(X × X)² = S(X) X² + (det X − T(X) S(X)) X + (S(X)² − T(X) det X) 1`. -/
theorem albertCross_self_mul_albertCross_self (X : J) :
    albertCross X X * albertCross X X =
      spur X • (X * X) + (det X - trace X * spur X) • X + (spur X ^ 2 - trace X * det X) • 1 := by
  have h4 := mul_self_mul_mul_self X
  have hc : X * X * X = X * (X * X) := mul_comm _ _
  rw [albertCross_self]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hc, h4]
  simp only [mul_mul_self, mul_add, mul_sub, mul_smul_comm, mul_one]
  module

/-- `S(X × X) = T(X) det X`. -/
theorem spur_albertCross_self (X : J) : spur (albertCross X X) = trace X * det X := by
  have h := two_mul_spur (albertCross X X)
  rw [trace_albertCross_self, albertCross_self_mul_albertCross_self, map_add, map_add, map_smul,
    map_smul, map_smul, trace_mul_self_eq, trace_one, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  linear_combination (2⁻¹ : ℂ) * h

/-- **The adjoint identity** `(X × X) × (X × X) = det X · X`. -/
theorem albertCross_albertCross_self (X : J) :
    albertCross (albertCross X X) (albertCross X X) = det X • X := by
  rw [albertCross_self (albertCross X X), albertCross_self_mul_albertCross_self,
    trace_albertCross_self, spur_albertCross_self, albertCross_self]
  module

/-- `det X = ⅓ (X, X × X)`. -/
theorem det_eq_albertForm (X : J) : det X = 3⁻¹ * albertForm X (albertCross X X) := by
  rw [albertForm_albertCross_self]
  ring

/-- **The adjoint identity, fully polarized**:
`(A × B) × (C × D) + (A × C) × (B × D) + (A × D) × (B × C)
  = ¼ ((B, C × D) A + (A, C × D) B + (A, B × D) C + (A, B × C) D)`. -/
theorem albertCross_albertCross_polar (A B C D : J) :
    albertCross (albertCross A B) (albertCross C D)
      + albertCross (albertCross A C) (albertCross B D)
      + albertCross (albertCross A D) (albertCross B C) =
      (4⁻¹ : ℂ) • (albertForm B (albertCross C D) • A + albertForm A (albertCross C D) • B
        + albertForm A (albertCross B D) • C + albertForm A (albertCross B C) • D) := by
  have h : ∀ X : J, albertCross (albertCross X X) (albertCross X X)
      - (3⁻¹ * albertForm X (albertCross X X)) • X = 0 := fun X => by
    rw [albertCross_albertCross_self, det_eq_albertForm, sub_self]
  -- Inclusion and exclusion: the alternating sum of `h` over the partial sums of `A + B + C + D`
  -- is the sum of the twenty-four permuted terms, eight times the left side minus the right side.
  linear_combination (norm := skip) (8⁻¹ : ℂ) • (-h A - h B - h C - h D + h (A + B) + h (A + C)
    + h (A + D) + h (B + C) + h (B + D) + h (C + D) - h (A + B + C) - h (A + B + D) - h (A + C + D)
    - h (B + C + D) + h (A + B + C + D))
  simp only [albertCross_add_left, albertCross_add_right, albertForm_add_left,
    albertForm_add_right, mul_add]
  simp only [albertCross_comm, albertForm_albertCross_swap]
  module

/-! ### The trace form is nondegenerate -/

/-- An octonion over `ℂ` whose coefficients have sum of squared absolute values `0` is zero. -/
theorem octonion_eq_zero_of_octonionNormSq_eq_zero {x : CayleyDickson ℍ[ℂ]}
    (h : octonionNormSq x = 0) : x = 0 := by
  unfold octonionNormSq at h
  have h0 := Complex.normSq_nonneg x.fst.re
  have h1 := Complex.normSq_nonneg x.fst.imI
  have h2 := Complex.normSq_nonneg x.fst.imJ
  have h3 := Complex.normSq_nonneg x.fst.imK
  have h4 := Complex.normSq_nonneg x.snd.re
  have h5 := Complex.normSq_nonneg x.snd.imI
  have h6 := Complex.normSq_nonneg x.snd.imJ
  have h7 := Complex.normSq_nonneg x.snd.imK
  have e : ∀ z : ℂ, Complex.normSq z = 0 → z = 0 := fun z hz => Complex.normSq_eq_zero.1 hz
  refine CayleyDickson.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;>
    · apply e; linarith

/-- An element `X` of the complex Albert algebra with `⟨X, X⟩ = 0` is zero. -/
theorem eq_zero_of_albertHermitian_self_eq_zero {X : J} (h : albertHermitian X X = 0) : X = 0 := by
  rw [albertHermitian_self] at h
  have h' : (∑ i, Complex.normSq (X.diag i) + 2 * ∑ i, octonionNormSq (X.offDiag i) : ℝ) = 0 := by
    exact_mod_cast h
  have hd : ∀ i ∈ Finset.univ, 0 ≤ Complex.normSq (X.diag i) := fun i _ => Complex.normSq_nonneg _
  have ho : ∀ i ∈ Finset.univ, 0 ≤ octonionNormSq (X.offDiag i) := fun i _ => by
    unfold octonionNormSq
    have := Complex.normSq_nonneg
    linarith [this (X.offDiag i).fst.re, this (X.offDiag i).fst.imI, this (X.offDiag i).fst.imJ,
      this (X.offDiag i).fst.imK, this (X.offDiag i).snd.re, this (X.offDiag i).snd.imI,
      this (X.offDiag i).snd.imJ, this (X.offDiag i).snd.imK]
  have s1 := Finset.sum_nonneg hd
  have s2 := Finset.sum_nonneg ho
  have e1 : ∑ i, Complex.normSq (X.diag i) = 0 := by linarith
  have e2 : ∑ i, octonionNormSq (X.offDiag i) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hd] at e1
  rw [Finset.sum_eq_zero_iff_of_nonneg ho] at e2
  refine CompactAlbertAlgebra.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact Complex.normSq_eq_zero.1 (e1 i (Finset.mem_univ i))
  · exact octonion_eq_zero_of_octonionNormSq_eq_zero (e2 i (Finset.mem_univ i))

/-- The trace form `(0, Y)` is zero. -/
theorem albertForm_zero_left (Y : J) : albertForm 0 Y = 0 := by
  rw [albertForm, zero_mul, map_zero]

/-- **The trace form `(X, Y) = T(X ∘ Y)` is nondegenerate**: pair with the complex conjugate `τX`,
which gives the positive definite Hermitian form. -/
theorem eq_zero_of_albertForm {X : J} (h : ∀ Y, albertForm X Y = 0) : X = 0 :=
  eq_zero_of_albertHermitian_self_eq_zero (by
    rw [albertHermitian, ← albertForm, albertForm_comm]; exact h _)

/-! ### Normal forms of the trace forms of cross products

As in `ExceptionalFreudenthal.lean`: auxiliary names for the shapes `(X, Y × Z)` and
`(C, (A × B) × (D × E))`, with their symmetries as rewriting rules. -/

/-- `(X, Y × Z)`, as a normal form. -/
private noncomputable def tri (X Y Z : J) : ℂ := albertForm X (albertCross Y Z)

/-- `(C, (A × B) × (D × E))`, as a normal form. -/
private noncomputable def pent (C A B D E : J) : ℂ :=
  albertForm C (albertCross (albertCross A B) (albertCross D E))

/-- `(X, Y × Z)` is `tri X Y Z`. -/
private theorem tri_of_right (X Y Z : J) : albertForm X (albertCross Y Z) = tri X Y Z := rfl

/-- `(Y × Z, X)` is `tri X Y Z`, by the symmetry of the trace form. -/
private theorem tri_of_left (X Y Z : J) : albertForm (albertCross Y Z) X = tri X Y Z :=
  albertForm_comm _ _

/-- `(X, Y × Z) = (Y, X × Z)`: the trace form is associative for `×`. -/
private theorem tri_swap (X Y Z : J) : tri X Y Z = tri Y X Z := albertForm_albertCross_swap X Y Z

/-- `(X, Y × Z) = (X, Z × Y)`, because `×` is commutative. -/
private theorem tri_comm (X Y Z : J) : tri X Y Z = tri X Z Y := by rw [tri, tri, albertCross_comm]

/-- `(C, (A × B) × (D × E))` is `pent C A B D E`. -/
private theorem pent_of_right (C A B D E : J) :
    albertForm C (albertCross (albertCross A B) (albertCross D E)) = pent C A B D E := rfl

/-- `(C, (A × B) × (D × E)) = (C, (B × A) × (D × E))`. -/
private theorem pent_comm (C A B D E : J) : pent C A B D E = pent C B A D E := by
  rw [pent, pent, albertCross_comm A]

/-- `(C, (A × B) × (D × E)) = (C, (A × B) × (E × D))`. -/
private theorem pent_comm' (C A B D E : J) : pent C A B D E = pent C A B E D := by
  rw [pent, pent, albertCross_comm D]

/-- `(C, (A × B) × (D × E)) = (C, (D × E) × (A × B))`. -/
private theorem pent_swap (C A B D E : J) : pent C A B D E = pent C D E A B := by
  rw [pent, pent, albertCross_comm (albertCross A B)]

/-! ### `A ∨ B` lies in `𝔢₆^ℂ` -/

/-- **`A ∨ B` is a derivation of the cubic form**: `((A ∨ B) X, Y × Z) + (X, (A ∨ B) Y × Z)
+ (X, Y × (A ∨ B) Z) = 0`. It is the trace form of `B` with the polarized adjoint identity
(`albertCross_albertCross_polar`). -/
theorem albertVee_derivation (A B X Y Z : J) :
    albertForm (albertVee A B X) (albertCross Y Z) + albertForm X (albertCross (albertVee A B Y) Z)
      + albertForm X (albertCross Y (albertVee A B Z)) = 0 := by
  have hK := congrArg (albertForm B) (albertCross_albertCross_polar A X Y Z)
  have e1 : albertForm X (albertCross (albertCross B (albertCross A Y)) Z) =
      albertForm B (albertCross (albertCross A Y) (albertCross Z X)) := by
    rw [albertForm_comm, albertForm_albertCross, albertForm_albertCross]
  have e2 : albertForm X (albertCross Y (albertCross B (albertCross A Z))) =
      albertForm B (albertCross (albertCross A Z) (albertCross X Y)) := by
    rw [← albertForm_albertCross, albertForm_comm, albertForm_albertCross]
  simp only [albertVee, albertForm_add_left, albertForm_sub_left, albertForm_smul_left,
    albertCross_add_left, albertCross_sub_left, albertCross_smul_left, albertCross_add_right,
    albertCross_sub_right, albertCross_smul_right, albertForm_add_right, albertForm_sub_right,
    albertForm_smul_right]
  rw [albertForm_albertCross B, e1, e2]
  linear_combination (norm := skip) (-2 : ℂ) * hK
  simp only [albertForm_add_right, albertForm_smul_right]
  simp only [pent_of_right]
  simp only [tri_of_right]
  simp only [tri_swap, tri_comm, pent_comm', albertForm_comm]
  ring

/-- `X × (−Y) = −(X × Y)`. -/
theorem albertCross_neg_right (X Y : J) : albertCross X (-Y) = -albertCross X Y := by
  rw [← neg_one_smul ℂ Y, albertCross_smul_right]
  module

/-- `A ∨ B` respects differences: `(A ∨ B)(X − Y) = (A ∨ B) X − (A ∨ B) Y`. -/
theorem albertVee_sub (A B X Y : J) :
    albertVee A B (X - Y) = albertVee A B X - albertVee A B Y := by
  simp only [albertVee, albertForm_sub_right, albertCross_sub_right]
  module

/-- `(A ∨ B)(−X) = −(A ∨ B) X`. -/
theorem albertVee_neg (A B X : J) : albertVee A B (-X) = -albertVee A B X := by
  rw [← neg_one_smul ℂ X, albertVee_smul_right]
  module

/-- The defining formula `(A ∨ B) X = ½ (B, X) A + ⅙ (A, B) X − 2 B × (A × X)`. -/
theorem albertVee_def (A B X : J) : albertVee A B X =
    ((2⁻¹ : ℂ) * albertForm B X) • A + ((6⁻¹ : ℂ) * albertForm A B) • X
      - (2 : ℂ) • albertCross B (albertCross A X) := rfl

/-- **`A ∨ B` acts on cross products through its transpose**:
`(A ∨ B) X × Y + X × (A ∨ B) Y + (B ∨ A)(X × Y) = 0`, the derivation property in vector form. -/
theorem albertVee_albertCross_add (A B X Y : J) :
    albertCross (albertVee A B X) Y + albertCross X (albertVee A B Y)
      + albertVee B A (albertCross X Y) = 0 := by
  refine eq_zero_of_albertForm fun Z => ?_
  rw [albertForm_add_left, albertForm_add_left, albertForm_albertCross (albertVee A B X),
    albertForm_albertCross X (albertVee A B Y), albertForm_albertVee B A,
    albertForm_albertCross X Y]
  exact albertVee_derivation A B X Y Z

/-- `(A ∨ B)(X × Y) = −((B ∨ A) X × Y + X × (B ∨ A) Y)`. -/
theorem albertVee_albertCross (A B X Y : J) :
    albertVee A B (albertCross X Y) = -(albertCross (albertVee B A X) Y
      + albertCross X (albertVee B A Y)) :=
  eq_neg_of_add_eq_zero_right (albertVee_albertCross_add B A X Y)

/-- **The commutator of two `∨`**: `[A ∨ B, X ∨ W] = ((A ∨ B) X) ∨ W − X ∨ ((B ∨ A) W)`, applied to
`U`. It follows from the vector form of the derivation property and the transpose alone. -/
theorem albertVee_albertVee (A B X W U : J) :
    albertVee A B (albertVee X W U) - albertVee X W (albertVee A B U) =
      albertVee (albertVee A B X) W U - albertVee X (albertVee B A W) U := by
  rw [albertVee_def X W U, albertVee_def X W (albertVee A B U), albertVee_def (albertVee A B X) W U,
    albertVee_def X (albertVee B A W) U]
  simp only [albertVee_sub, albertVee_add, albertVee_smul_right, albertVee_albertCross,
    albertCross_neg_right, albertCross_add_right]
  rw [← albertForm_albertVee B A W U, albertForm_albertVee A B X W]
  module

/-- `A ∨ (X × Z) + Z ∨ (A × X) + X ∨ (A × Z) = 0`: the polarized adjoint identity once more. -/
theorem albertVee_albertCross_cycle (A X Z U : J) :
    albertVee A (albertCross X Z) U + albertVee Z (albertCross A X) U
      + albertVee X (albertCross A Z) U = 0 := by
  simp only [albertVee_def]
  linear_combination (norm := skip) (-2 : ℂ) • albertCross_albertCross_polar A X Z U
  simp only [tri_of_left, tri_of_right]
  simp only [albertCross_comm, tri_swap, tri_comm]
  module

end AtlasOfSpheres
