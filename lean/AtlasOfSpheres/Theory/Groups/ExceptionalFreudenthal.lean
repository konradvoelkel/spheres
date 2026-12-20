import AtlasOfSpheres.Theory.Groups.ExceptionalGroups

/-!
# Yokota's Lemma 4.1.1: the identities of Freudenthal's cross product

The group `E₇` of `ExceptionalGroups.lean` is defined through Freudenthal's cross product `P × Q`,
an endomorphism of Freudenthal's space `𝔓 = 𝔍 ⊕ 𝔍 ⊕ ℂ ⊕ ℂ` over the complex Albert algebra `𝔍`,
whose formula is transcribed from Yokota (§4.1). This file proves in general the identities that
Yokota states for it in his Lemma 4.1.1, and two more that the Lie algebra `𝔢₈^ℂ` needs:

* `freudenthalCross_apply_swap`, Lemma 4.1.1 (3):
  `(P × R) Q − (Q × R) P + ⅛ {Q, R} P − ⅛ {P, R} Q − ¼ {P, Q} R = 0`;
* `freudenthalCross_apply_self`, Lemma 4.1.1 (2): `(P × Q) P − (P × P) Q + ⅜ {P, Q} P = 0`, the case
  `(Q, P, P)` of (3) (Lemma 4.1.1 (1), `P × Q = Q × P`, is `freudenthalCross_comm`);
* `albertForm_albertVee`: the transpose of `X ∨ W` for the trace form is `W ∨ X`, which the formula
  of `P × Q` uses;
* `freudenthalSkew_freudenthalCross`: `{(P × Q) R, S} = {(P × Q) S, R}`, so `P × Q` lies in the
  symplectic Lie algebra of the skew form `{·, ·}`.

Before, only special cases were checked in Lean (`freudenthalCross_comm`, `freudenthalCross_scalar`,
`albertVee_one_one`), and the general identities numerically (`lean/numerics/yokota_check.py`).

## The argument

All four identities are multilinear. Give `X`, `Y`, `ξ`, `η` the weights `1`, `−1`, `−3`, `3`: then
`P × Q` raises weights by the sum of the weights of `P` and `Q`, and `{P, Q}` vanishes unless they
add up to `0`. Sorted by weight, every component of the identities is an identity in the complex
Albert algebra of degree at most four, and each one follows from three facts: `X × Y = Y × X`,
`(X, Y) = (Y, X)`, and the symmetry of the trilinear form `(X × Y, Z) = (X, Y × Z)`
(`albertForm_albertCross`), which is the associativity of the trace form
`T((X ∘ Y) ∘ Z) = T(X ∘ (Y ∘ Z))` (TauCeti's `CompactAlbertAlgebra.trace_mul_assoc`). No identity of
higher degree in the Albert algebra, such as `(X × X) × (X × X) = det X · X`, is needed.

The proofs do this without sorting by hand: they expand both sides into trace forms of nested cross
products, bring each of these into a normal form by the symmetries above, and compare coefficients
(`ring`, `module`).

## What is missing

Nothing for the Jacobi identity of `𝔢₈^ℂ`: Lemma 4.1.1 (3) gives its components with two elements
of one copy of `𝔓`, and `freudenthalSkew_freudenthalCross` its scalar components; that `P × Q` acts
on the `R × S` as a derivation, `[P × Q, R × S] = ((P × Q) R) × S + R × ((P × Q) S)`, an identity of
degree five, rests on `(X × X) × (X × X) = det X · X` in the Albert algebra and its polarization
(`ExceptionalAdjoint.lean`), and the identity itself is `e8Bracket_jacobi` in
`ExceptionalJacobi.lean`.

## Main definitions

None beyond the private normal forms `tri` and `quad` of the trace forms `(X, Y × Z)` and
`(A × B, C × D)`; the objects are those of `ExceptionalGroups.lean`.

## Main results

`albertForm_albertCross`, `freudenthalCross_apply_swap`, `freudenthalCross_apply_self`,
`albertForm_albertVee`, `freudenthalSkew_freudenthalCross`.

## Generality

The identities are stated for the complex Albert algebra and its Freudenthal space, the case the
atlas needs. The proofs use the commutativity of `×`, the symmetry of `(·, ·)` and the
associativity of the trace form; a version for other base fields is not formalized.

## References

* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431v1, §4.1 (`𝔓`, `P × Q`, Lemma 4.1.1).
-/

namespace AtlasOfSpheres

open TauCeti

/-- The trace form `(X, Y)` is additive in the first argument. -/
theorem albertForm_add_left (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm (X + Y) Z = albertForm X Z + albertForm Y Z := by
  rw [albertForm_comm, albertForm_add_right, albertForm_comm Z, albertForm_comm Z]

/-- The trace form `(X, Y)` is additive in the second argument, for differences. -/
theorem albertForm_sub_right (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm X (Y - Z) = albertForm X Y - albertForm X Z := by
  rw [albertForm_comm, albertForm_sub_left, albertForm_comm Y, albertForm_comm Z]

/-- `(1, X) = T(X)`. -/
theorem albertForm_one_left (X : CompactAlbertAlgebra ℂ) :
    albertForm 1 X = CompactAlbertAlgebra.trace X := by
  rw [albertForm, one_mul]

/-- Freudenthal's multiplication `X × Y` is additive in the first argument. -/
theorem albertCross_add_left (X Y Z : CompactAlbertAlgebra ℂ) :
    albertCross (X + Y) Z = albertCross X Z + albertCross Y Z := by
  rw [albertCross_comm, albertCross_add_right, albertCross_comm Z, albertCross_comm Z]

/-- Freudenthal's multiplication `X × Y` is additive in the second argument, for differences. -/
theorem albertCross_sub_right (X Y Z : CompactAlbertAlgebra ℂ) :
    albertCross X (Y - Z) = albertCross X Y - albertCross X Z := by
  rw [albertCross_comm, albertCross_sub_left, albertCross_comm Y, albertCross_comm Z]

/-- **The trilinear form `(X × Y, Z)` is symmetric**: `(X × Y, Z) = (X, Y × Z)`. It is the
associativity of the trace form, `T((X ∘ Y) ∘ Z) = T(X ∘ (Y ∘ Z))`; the other terms of `X × Y` are
symmetric as they stand. -/
theorem albertForm_albertCross (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm (albertCross X Y) Z = albertForm X (albertCross Y Z) := by
  have h : albertForm (X * Y) Z = albertForm X (Y * Z) :=
    CompactAlbertAlgebra.trace_mul_assoc X Y Z
  simp only [albertCross, albertForm_smul_left, albertForm_smul_right, albertForm_add_left,
    albertForm_add_right, albertForm_sub_left, albertForm_sub_right, albertForm_one_left, h]
  rw [albertForm_comm X 1, albertForm_one_left]
  ring

/-- `(X, Y × Z) = (Y, X × Z)`: the symmetry of the trilinear form in its first two places. -/
theorem albertForm_albertCross_swap (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm X (albertCross Y Z) = albertForm Y (albertCross X Z) := by
  rw [← albertForm_albertCross, albertCross_comm, albertForm_albertCross]

/-! ### Normal forms of the trace forms of cross products

The proofs below expand both sides into trace forms of nested cross products. Two auxiliary
functions name the two shapes that occur, `(X, Y × Z)` and `(A × B, C × D)`; with their symmetries
as rewriting rules, `simp` brings every term into one normal form. -/

/-- The symmetric trilinear form `(X, Y × Z)`, as a normal form. -/
private noncomputable def tri (X Y Z : CompactAlbertAlgebra ℂ) : ℂ :=
  albertForm X (albertCross Y Z)

/-- The form `(A × B, C × D)`, as a normal form. -/
private noncomputable def quad (A B C D : CompactAlbertAlgebra ℂ) : ℂ :=
  albertForm (albertCross A B) (albertCross C D)

/-- `(Y, A × (B × C))` is `quad Y A B C`. -/
private theorem quad_of_right (Y A B C : CompactAlbertAlgebra ℂ) :
    albertForm Y (albertCross A (albertCross B C)) = quad Y A B C := by
  rw [quad, albertForm_albertCross]

/-- `(Y, (B × C) × A)` is `quad Y A B C`. -/
private theorem quad_of_right' (Y A B C : CompactAlbertAlgebra ℂ) :
    albertForm Y (albertCross (albertCross B C) A) = quad Y A B C := by
  rw [quad, albertCross_comm, albertForm_albertCross]

/-- `(A × (B × C), Y)` is `quad Y A B C`. -/
private theorem quad_of_left (Y A B C : CompactAlbertAlgebra ℂ) :
    albertForm (albertCross A (albertCross B C)) Y = quad Y A B C := by
  rw [quad, albertForm_comm, albertForm_albertCross]

/-- `((B × C) × A, Y)` is `quad Y A B C`. -/
private theorem quad_of_left' (Y A B C : CompactAlbertAlgebra ℂ) :
    albertForm (albertCross (albertCross B C) A) Y = quad Y A B C := by
  rw [quad, albertForm_comm, albertCross_comm, albertForm_albertCross]

/-- `(X, Y × Z)` is `tri X Y Z`. -/
private theorem tri_of_right (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm X (albertCross Y Z) = tri X Y Z :=
  rfl

/-- `(Y × Z, X)` is `tri X Y Z`, by the symmetry of the trace form. -/
private theorem tri_of_left (X Y Z : CompactAlbertAlgebra ℂ) :
    albertForm (albertCross Y Z) X = tri X Y Z :=
  albertForm_comm _ _

/-- `(X, Y × Z) = (Y, X × Z)`. -/
private theorem tri_swap (X Y Z : CompactAlbertAlgebra ℂ) : tri X Y Z = tri Y X Z :=
  albertForm_albertCross_swap X Y Z

/-- `(X, Y × Z) = (X, Z × Y)`. -/
private theorem tri_comm (X Y Z : CompactAlbertAlgebra ℂ) : tri X Y Z = tri X Z Y := by
  rw [tri, tri, albertCross_comm]

/-- `(A × B, C × D) = (B × A, C × D)`. -/
private theorem quad_comm (A B C D : CompactAlbertAlgebra ℂ) : quad A B C D = quad B A C D := by
  rw [quad, quad, albertCross_comm A]

/-- `(A × B, C × D) = (C × D, A × B)`. -/
private theorem quad_swap (A B C D : CompactAlbertAlgebra ℂ) : quad A B C D = quad C D A B :=
  albertForm_comm _ _

/-! ### The identities -/

/-- **The transpose of `X ∨ W` is `W ∨ X`**: `((X ∨ W) U, V) = (U, (W ∨ X) V)` for the trace form.
The formula of `P × Q` (`freudenthalCross`) writes `ᵗφ` with it. -/
theorem albertForm_albertVee (X W U V : CompactAlbertAlgebra ℂ) :
    albertForm (albertVee X W U) V = albertForm U (albertVee W X V) := by
  simp only [albertVee, albertForm_smul_left, albertForm_smul_right, albertForm_add_left,
    albertForm_add_right, albertForm_sub_left, albertForm_sub_right]
  simp only [quad_of_right, quad_of_left]
  simp only [quad_comm, quad_swap, albertForm_comm]
  ring

/-- `{P, Q} = −{Q, P}`. -/
theorem freudenthalSkew_comm (P Q : FreudenthalSpace) :
    freudenthalSkew P Q = -freudenthalSkew Q P := by
  simp only [freudenthalSkew]
  ring

/-- **Yokota's Lemma 4.1.1 (3)**:
`(P × R) Q − (Q × R) P + ⅛ {Q, R} P − ⅛ {P, R} Q − ¼ {P, Q} R = 0`. -/
theorem freudenthalCross_apply_swap (P Q R : FreudenthalSpace) :
    freudenthalCross P R Q - freudenthalCross Q R P + (8⁻¹ * freudenthalSkew Q R) • P
      - (8⁻¹ * freudenthalSkew P R) • Q - (4⁻¹ * freudenthalSkew P Q) • R = 0 := by
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, freudenthalSkew,
    albertVee, albertCross_smul_left, albertCross_sub_left, albertForm_smul_left,
    albertForm_sub_left, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk_eq_zero,
    smul_eq_mul]
  simp only [tri_of_left]
  simp only [tri_swap, albertCross_comm, albertForm_comm]
  refine ⟨by module, by module, by ring, by ring⟩

/-- **Yokota's Lemma 4.1.1 (2)**: `(P × Q) P − (P × P) Q + ⅜ {P, Q} P = 0`, the case `(Q, P, P)` of
(3). -/
theorem freudenthalCross_apply_self (P Q : FreudenthalSpace) :
    freudenthalCross P Q P - freudenthalCross P P Q + (3 / 8 * freudenthalSkew P Q) • P = 0 := by
  have h := freudenthalCross_apply_swap Q P P
  rw [freudenthalCross_comm Q P, freudenthalSkew_self, freudenthalSkew_comm Q P] at h
  rw [← h]
  module

/-- **`P × Q` lies in the symplectic Lie algebra of `{·, ·}`**: `{(P × Q) R, S} = {(P × Q) S, R}`,
that is, `{(P × Q) R, S} + {R, (P × Q) S} = 0`. -/
theorem freudenthalSkew_freudenthalCross (P Q R S : FreudenthalSpace) :
    freudenthalSkew (freudenthalCross P Q R) S = freudenthalSkew (freudenthalCross P Q S) R := by
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  obtain ⟨X₄, Y₄, ξ₄, η₄⟩ := S
  simp only [freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, freudenthalSkew,
    albertVee, albertCross_smul_left, albertCross_sub_left, albertForm_smul_left,
    albertForm_add_left, albertForm_sub_left, albertForm_smul_right, albertForm_add_right,
    albertForm_sub_right]
  simp only [quad_of_right, quad_of_right', quad_of_left, quad_of_left']
  simp only [tri_of_right, tri_of_left]
  simp only [tri_swap, tri_comm, quad_comm, quad_swap, albertForm_comm]
  ring

end AtlasOfSpheres
