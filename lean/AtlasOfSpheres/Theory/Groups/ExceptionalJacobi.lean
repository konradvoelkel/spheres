import AtlasOfSpheres.Theory.Groups.ExceptionalAdjoint

/-!
# The Jacobi identity of `𝔢₈^ℂ`

`e8Bracket_jacobi`: the bracket `e8Bracket` of `ExceptionalGroups.lean` satisfies the Jacobi
identity, so the definitions of `E₇` and `E₈` there no longer rest on the numerical test alone.

The route follows the structure of Yokota's construction (§§4.1, 4.2, 5.1), with a proof a reader
can follow; no component is checked by brute force.

1. `P × Q` is the sum of four parts (`freudenthalCross_eq_sum`): an element `φ` of `𝔢₆^ℂ`
   (`crossPhi`, with `ψ = −ᵗφ`, `crossPsi`; that it lies in `𝔢₆^ℂ` is `isE6Pair_cross`, from
   `ExceptionalAdjoint.lean`), the parts `phiA A`, `phiB B` and the scalar part `phiNu ν`.
2. Each part acts as a derivation of Freudenthal's cross product,
   `[T, R × S] = (T R) × S + R × (T S)` (`IsCrossDerivation`): the `𝔢₆^ℂ`-part because it commutes
   with `∨` up to its action on the arguments (`IsE6Pair.apply_albertVee`), the parts `A` and `B`
   by the polarized adjoint identity (`pent_polar`, paired with a test element through the
   nondegenerate trace form), the scalar part
   by direct computation. So `P × Q` is a derivation (`isCrossDerivation_freudenthalCross`).
3. The endomorphisms that are derivations of the cross product and leave the skew form `{·, ·}`
   invariant form a subspace closed under the commutator (`e7Derivations`); it contains every
   `P × Q` (`ExceptionalFreudenthal.lean`, `freudenthalSkew_freudenthalCross`), so it contains
   `𝔢₇^ℂ` (`e7Algebra_le_e7Derivations`).
4. The Jacobi identity, component by component: on `𝔢₇^ℂ` it is the derivation property, on the two
   copies of `𝔓` Yokota's Lemma 4.1.1 (3) (`freudenthalCross_apply_swap`), on the three scalars the
   invariance of `{·, ·}`.

## Generality

Everything is stated over `ℂ`, for `J = CompactAlbertAlgebra ℂ` and its Freudenthal space, the case
the atlas needs.

## References

* I. Yokota, *Exceptional Lie groups*, arXiv:0902.0431v1, §3.4 (`𝔢₆^ℂ`, `A ∨ B`), §4.1
  (Lemma 4.1.1), §4.2 (`𝔢₇^ℂ`), §5.1 (Theorem 5.1.1, `𝔢₈^ℂ`).
* H. Freudenthal, *Beziehungen der E₇ und E₈ zur Oktavenebene I*, Indag. Math. 16 (1954), 218–230.
-/

namespace AtlasOfSpheres

open TauCeti CompactAlbertAlgebra

local notation "J" => CompactAlbertAlgebra ℂ

/-- A pair `(φ, ψ)` of endomorphisms of the complex Albert algebra that acts on Freudenthal's space
as an element of `𝔢₆^ℂ`: `φ` on the first copy of `𝔍`, `ψ = −ᵗφ` on the second. -/
structure IsE6Pair (φ ψ : J →ₗ[ℂ] J) : Prop where
  cross_left : ∀ X Y, albertCross (φ X) Y + albertCross X (φ Y) = ψ (albertCross X Y)
  cross_right : ∀ X Y, albertCross (ψ X) Y + albertCross X (ψ Y) = φ (albertCross X Y)
  form : ∀ X Y, albertForm (φ X) Y = -albertForm X (ψ Y)

/-- For `(φ, ψ)` in `𝔢₆^ℂ`: `(ψ X, Y) = −(X, φ Y)`, the form relation with the roles swapped. -/
theorem IsE6Pair.form' {φ ψ : J →ₗ[ℂ] J} (h : IsE6Pair φ ψ) (X Y : J) :
    albertForm (ψ X) Y = -albertForm X (φ Y) := by
  have e := h.form Y X
  rw [albertForm_comm (φ Y) X] at e
  rw [albertForm_comm]
  linear_combination e

/-- For `(φ, ψ)` in `𝔢₆^ℂ`: `φ (X × Y) = (ψ X) × Y + X × (ψ Y)`. -/
theorem IsE6Pair.apply_cross {φ ψ : J →ₗ[ℂ] J} (h : IsE6Pair φ ψ) (X Y : J) :
    φ (albertCross X Y) = albertCross (ψ X) Y + albertCross X (ψ Y) := (h.cross_right X Y).symm

/-- For `(φ, ψ)` in `𝔢₆^ℂ`: `ψ (X × Y) = (φ X) × Y + X × (φ Y)`. -/
theorem IsE6Pair.apply_cross' {φ ψ : J →ₗ[ℂ] J} (h : IsE6Pair φ ψ) (X Y : J) :
    ψ (albertCross X Y) = albertCross (φ X) Y + albertCross X (φ Y) := (h.cross_left X Y).symm

/-- An element of `𝔢₆^ℂ` commutes with `X ∨ W` up to its action on `X` and `W`:
`φ ((X ∨ W) U) = (X ∨ W)(φ U) + (φ X ∨ W) U + (X ∨ ψ W) U`. -/
theorem IsE6Pair.apply_albertVee {φ ψ : J →ₗ[ℂ] J} (h : IsE6Pair φ ψ) (X W U : J) :
    φ (albertVee X W U) =
      albertVee X W (φ U) + albertVee (φ X) W U + albertVee X (ψ W) U := by
  simp only [albertVee_def, map_add, map_sub, map_smul, h.apply_cross, h.apply_cross',
    albertCross_add_right]
  have e1 : albertForm W (φ U) = -albertForm (ψ W) U := by
    rw [albertForm_comm, h.form, albertForm_comm]
  have e2 : albertForm (φ X) W = -albertForm X (ψ W) := h.form X W
  rw [e1, e2]
  module

/-- If `(φ, ψ)` is a pair in `𝔢₆^ℂ`, so is `(ψ, φ)`. -/
theorem IsE6Pair.symm {φ ψ : J →ₗ[ℂ] J} (h : IsE6Pair φ ψ) : IsE6Pair ψ φ :=
  ⟨h.cross_right, h.cross_left, h.form'⟩

/-! ### The four parts of `P × Q` -/

/-- The part `(U, V, a, b) ↦ (φ U, ψ V, 0, 0)` of an element of `𝔢₇^ℂ`. -/
def phiE6 (φ ψ : J →ₗ[ℂ] J) (R : FreudenthalSpace) : FreudenthalSpace :=
  (φ R.1, ψ R.2.1, 0, 0)

/-- The part `(U, V, a, b) ↦ (b A, 2 A × U, (A, V), 0)`. -/
noncomputable def phiA (A : J) (R : FreudenthalSpace) : FreudenthalSpace :=
  (R.2.2.2 • A, (2 : ℂ) • albertCross A R.1, albertForm A R.2.1, 0)

/-- The part `(U, V, a, b) ↦ (2 B × V, a B, 0, (B, U))`. -/
noncomputable def phiB (B : J) (R : FreudenthalSpace) : FreudenthalSpace :=
  ((2 : ℂ) • albertCross B R.2.1, R.2.2.1 • B, 0, albertForm B R.1)

/-- The part `(U, V, a, b) ↦ (−⅓ ν U, ⅓ ν V, ν a, −ν b)`. -/
noncomputable def phiNu (ν : ℂ) (R : FreudenthalSpace) : FreudenthalSpace :=
  ((-(3⁻¹ * ν)) • R.1, (3⁻¹ * ν) • R.2.1, ν * R.2.2.1, -(ν * R.2.2.2))

/-- `X ∨ W` as an endomorphism. -/
noncomputable def albertVeeEnd (A B : J) : J →ₗ[ℂ] J where
  toFun := albertVee A B
  map_add' := albertVee_add A B
  map_smul' c X := albertVee_smul_right c A B X

/-- `albertVeeEnd A B X = (A ∨ B) X`. -/
@[simp]
theorem albertVeeEnd_apply (A B X : J) : albertVeeEnd A B X = albertVee A B X := rfl

/-- The `𝔢₆^ℂ`-part `φ = −½ (X ∨ W + Z ∨ Y)` of `P × Q`. -/
noncomputable def crossPhi (P Q : FreudenthalSpace) : J →ₗ[ℂ] J :=
  (-(2⁻¹ : ℂ)) • (albertVeeEnd P.1 Q.2.1 + albertVeeEnd Q.1 P.2.1)

/-- Its partner `ψ = −ᵗφ = ½ (W ∨ X + Y ∨ Z)`. -/
noncomputable def crossPsi (P Q : FreudenthalSpace) : J →ₗ[ℂ] J :=
  (2⁻¹ : ℂ) • (albertVeeEnd Q.2.1 P.1 + albertVeeEnd P.2.1 Q.1)

/-- `P × Q` is the sum of its four parts. -/
theorem freudenthalCross_eq_sum (P Q R : FreudenthalSpace) :
    freudenthalCross P Q R = phiE6 (crossPhi P Q) (crossPsi P Q) R + phiA (freudenthalA P Q) R
      + phiB (freudenthalB P Q) R + phiNu (freudenthalNu P Q) R := by
  simp only [freudenthalCross, phiE6, phiA, phiB, phiNu, crossPhi, crossPsi, LinearMap.smul_apply,
    LinearMap.add_apply, albertVeeEnd_apply, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> module

/-- `T` acts on Freudenthal's cross product as a derivation:
`[T, P × Q] = T P × Q + P × T Q`. -/
def IsCrossDerivation (T : FreudenthalSpace → FreudenthalSpace) : Prop :=
  ∀ P Q R, T (freudenthalCross P Q R) - freudenthalCross P Q (T R) =
    freudenthalCross (T P) Q R + freudenthalCross P (T Q) R

/-- The scalar part `phiNu ν` is a derivation of Freudenthal's cross product. -/
theorem isCrossDerivation_phiNu (ν : ℂ) : IsCrossDerivation (phiNu ν) := by
  intro P Q R
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [phiNu, freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, albertVee_def,
    albertCross_smul_left, albertCross_smul_right, albertCross_sub_left, albertForm_smul_left,
    albertForm_smul_right, albertForm_sub_left, Prod.mk_sub_mk, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> first | module | ring

/-- The part `phiE6 φ ψ` of an `𝔢₆^ℂ`-pair `(φ, ψ)` is a derivation of `P × Q`. -/
theorem isCrossDerivation_phiE6 {φ ψ : J →ₗ[ℂ] J} (h : IsE6Pair φ ψ) :
    IsCrossDerivation (phiE6 φ ψ) := by
  intro P Q R
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [phiE6, freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, map_add, map_sub,
    map_smul, h.apply_cross, h.apply_cross', h.apply_albertVee, h.symm.apply_albertVee,
    albertCross_smul_left, albertCross_sub_left, albertCross_add_left, albertForm_smul_left,
    albertForm_sub_left, h.form, h.form', Prod.mk_sub_mk, Prod.mk_add_mk, zero_mul, mul_zero,
    sub_zero, add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · module
  · module
  · have e : albertForm (albertCross (ψ Y₁) Y₂) Y₃ + albertForm (albertCross Y₁ (ψ Y₂)) Y₃ =
        -albertForm (albertCross Y₁ Y₂) (ψ Y₃) := by
      rw [← albertForm_add_left, h.cross_right, h.form]
    linear_combination (2⁻¹ : ℂ) * e
  · have e : albertForm (albertCross (φ X₁) X₂) X₃ + albertForm (albertCross X₁ (φ X₂)) X₃ =
        -albertForm (albertCross X₁ X₂) (φ X₃) := by
      rw [← albertForm_add_left, h.cross_left, h.form']
    linear_combination (-2⁻¹ : ℂ) * e

/-- `(−X) × Y = −(X × Y)`. -/
theorem albertCross_neg_left (X Y : J) : albertCross (-X) Y = -albertCross X Y := by
  rw [albertCross_comm, albertCross_neg_right, albertCross_comm]

/-! ### Normal forms of the trace forms of cross products

Every scalar built from the trace form and the cross product, up to degree five, is brought to one
of `(X, Y)`, `tri X Y Z = (X, Y × Z)`, `quad A B C D = (A × B, C × D)` and
`pent C A B D E = (C, (A × B) × (D × E))`, by pushing the cross products into the arguments, and
then to a representative of its orbit under the obvious symmetries. -/

/-- `(−X, Y) = −(X, Y)`. -/
theorem albertForm_neg_left (X Y : J) : albertForm (-X) Y = -albertForm X Y := by
  rw [← neg_one_smul ℂ X, albertForm_smul_left]; ring

/-- `(X, −Y) = −(X, Y)`. -/
theorem albertForm_neg_right (X Y : J) : albertForm X (-Y) = -albertForm X Y := by
  rw [albertForm_comm, albertForm_neg_left, albertForm_comm]

/-- `(X, 0) = 0`. -/
theorem albertForm_zero_right (X : J) : albertForm X 0 = 0 := by
  rw [albertForm_comm, albertForm_zero_left]

/-- `X × 0 = 0`. -/
theorem albertCross_zero_right (X : J) : albertCross X 0 = 0 := by
  have h := albertCross_sub_right X 0 0
  rwa [sub_self, sub_self] at h

/-- `0 × X = 0`. -/
theorem albertCross_zero_left (X : J) : albertCross 0 X = 0 := by
  rw [albertCross_comm, albertCross_zero_right]

/-- The trilinear form `tri X Y Z = (X, Y × Z)`. -/
private noncomputable def tri (X Y Z : J) : ℂ := albertForm X (albertCross Y Z)

/-- The quadrilinear form `quad A B C D = (A × B, C × D)`. -/
private noncomputable def quad (A B C D : J) : ℂ := albertForm (albertCross A B) (albertCross C D)

/-- The form `pent C A B D E = (C, (A × B) × (D × E))`. -/
private noncomputable def pent (C A B D E : J) : ℂ :=
  albertForm C (albertCross (albertCross A B) (albertCross D E))

/-- `(X, Y × Z) = tri X Y Z`. -/
private theorem tri_of_right (X Y Z : J) : albertForm X (albertCross Y Z) = tri X Y Z := rfl

/-- `(Y × Z, X) = tri X Y Z`. -/
private theorem tri_of_left (X Y Z : J) : albertForm (albertCross Y Z) X = tri X Y Z :=
  albertForm_comm _ _

/-- `tri (U × V) Y Z = quad U V Y Z`. -/
private theorem tri_cross₁ (U V Y Z : J) : tri (albertCross U V) Y Z = quad U V Y Z := rfl

/-- `tri X Y (U × V) = quad X Y U V`. -/
private theorem tri_cross₃ (X Y U V : J) : tri X Y (albertCross U V) = quad X Y U V :=
  (albertForm_albertCross X Y _).symm

/-- `tri X (U × V) Z = quad X Z U V`. -/
private theorem tri_cross₂ (X U V Z : J) : tri X (albertCross U V) Z = quad X Z U V := by
  rw [tri, albertCross_comm]; exact tri_cross₃ X Z U V

/-- `quad A (U × V) C D = pent A U V C D`. -/
private theorem quad_cross₂ (A U V C D : J) :
    quad A (albertCross U V) C D = pent A U V C D := albertForm_albertCross _ _ _

/-- `quad (U × V) B C D = pent B U V C D`. -/
private theorem quad_cross₁ (U V B C D : J) :
    quad (albertCross U V) B C D = pent B U V C D := by
  rw [quad, albertCross_comm _ B]; exact quad_cross₂ B U V C D

/-- `quad A B C D = quad C D A B`. -/
private theorem quad_swap (A B C D : J) : quad A B C D = quad C D A B := albertForm_comm _ _

/-- `quad A B (U × V) D = pent D U V A B`. -/
private theorem quad_cross₃ (A B U V D : J) :
    quad A B (albertCross U V) D = pent D U V A B := by
  rw [quad_swap]; exact quad_cross₁ U V D A B

/-- `quad A B C (U × V) = pent C U V A B`. -/
private theorem quad_cross₄ (A B C U V : J) :
    quad A B C (albertCross U V) = pent C U V A B := by
  rw [quad_swap, quad, albertCross_comm C]; exact quad_cross₁ U V C A B

/-- `tri X Y Z = tri Y X Z`. -/
private theorem tri_swap (X Y Z : J) : tri X Y Z = tri Y X Z := albertForm_albertCross_swap X Y Z

/-- `tri X Y Z = tri X Z Y`. -/
private theorem tri_comm (X Y Z : J) : tri X Y Z = tri X Z Y := by rw [tri, tri, albertCross_comm]

/-- `quad A B C D = quad B A C D`. -/
private theorem quad_comm (A B C D : J) : quad A B C D = quad B A C D := by
  rw [quad, quad, albertCross_comm A]

/-- `quad A B C D = quad A B D C`. -/
private theorem quad_comm' (A B C D : J) : quad A B C D = quad A B D C := by
  rw [quad, quad, albertCross_comm C]

/-- `pent C A B D E = pent C B A D E`. -/
private theorem pent_comm (C A B D E : J) : pent C A B D E = pent C B A D E := by
  rw [pent, pent, albertCross_comm A]

/-- `pent C A B D E = pent C A B E D`. -/
private theorem pent_comm' (C A B D E : J) : pent C A B D E = pent C A B E D := by
  rw [pent, pent, albertCross_comm D]

/-- `pent C A B D E = pent C D E A B`. -/
private theorem pent_swap (C A B D E : J) : pent C A B D E = pent C D E A B := by
  rw [pent, pent, albertCross_comm (albertCross A B)]

/-- Expand by linearity. -/
local macro "albert_lin" : tactic => `(tactic| simp only [albertVee_def, albertCross_smul_left,
  albertCross_smul_right, albertCross_sub_left, albertCross_neg_right, albertCross_neg_left,
  albertCross_sub_right, albertCross_add_left, albertCross_add_right, albertForm_smul_left,
  albertForm_smul_right, albertForm_sub_left, albertForm_sub_right, albertForm_add_left,
  albertForm_add_right, albertForm_neg_left, albertForm_neg_right, albertForm_zero_left,
  albertForm_zero_right, smul_eq_mul, albertVee_add, albertVee_sub, albertVee_smul_right,
  albertVee_neg, zero_smul, smul_zero, albertCross_zero_left, albertCross_zero_right])

/-- Bring the scalars to normal form. -/
local macro "albert_nf" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [tri_of_right, tri_of_left, tri_cross₁, tri_cross₂, tri_cross₃,
    quad_cross₁, quad_cross₂, quad_cross₃, quad_cross₄, tri_swap, tri_comm, quad_comm, quad_comm',
    quad_swap, pent_comm, pent_comm', pent_swap, albertForm_comm] $(loc)?)

/-- The polarized adjoint identity, paired with `Z`. -/
private theorem pent_polar (Z A B C D : J) :
    pent Z A B C D + pent Z A C B D + pent Z A D B C = 4⁻¹ * (tri B C D * albertForm Z A
      + tri A C D * albertForm Z B + tri A B D * albertForm Z C + tri A B C * albertForm Z D) := by
  have h := congrArg (albertForm Z) (albertCross_albertCross_polar A B C D)
  simp only [albertForm_add_right, albertForm_smul_right] at h
  rw [pent, pent, pent, h, tri, tri, tri, tri]

/-- The part `phiA A` is a derivation of Freudenthal's cross product. -/
theorem isCrossDerivation_phiA (A : J) : IsCrossDerivation (phiA A) := by
  intro P Q R
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [phiA, freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, Prod.mk_sub_mk,
    Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> rw [← sub_eq_zero]
  · refine eq_zero_of_albertForm fun Z => ?_
    have hK := pent_polar Z A X₁ X₂ X₃
    albert_lin
    albert_nf at hK ⊢
    linear_combination (-2 : ℂ) * hK
  · refine eq_zero_of_albertForm fun Z => ?_
    have h₁ := pent_polar Y₁ A X₂ X₃ Z
    have h₂ := pent_polar Y₂ A X₁ X₃ Z
    have h₃ := pent_polar Y₃ A X₁ X₂ Z
    albert_lin
    albert_nf at h₁ h₂ h₃ ⊢
    linear_combination (2 : ℂ) * (h₁ + h₂ + h₃)
  · albert_lin
    albert_nf
    ring
  · albert_lin
    albert_nf
    ring

/-- The part `phiB B` is a derivation of Freudenthal's cross product. -/
theorem isCrossDerivation_phiB (B : J) : IsCrossDerivation (phiB B) := by
  intro P Q R
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [phiB, freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, Prod.mk_sub_mk,
    Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> rw [← sub_eq_zero]
  · refine eq_zero_of_albertForm fun Z => ?_
    have h₁ := pent_polar X₁ B Y₂ Y₃ Z
    have h₂ := pent_polar X₂ B Y₁ Y₃ Z
    have h₃ := pent_polar X₃ B Y₁ Y₂ Z
    albert_lin
    albert_nf at h₁ h₂ h₃ ⊢
    linear_combination (-2 : ℂ) * (h₁ + h₂ + h₃)
  · refine eq_zero_of_albertForm fun Z => ?_
    have hK := pent_polar Z B Y₁ Y₂ Y₃
    albert_lin
    albert_nf at hK ⊢
    linear_combination (2 : ℂ) * hK
  · albert_lin
    albert_nf
    ring
  · albert_lin
    albert_nf
    ring

/-! ### Linearity of Freudenthal's cross product in its first two arguments -/

/-- `(P + P′) × Q = P × Q + P′ × Q`, as endomorphisms applied to `R`. -/
theorem freudenthalCross_add_left (P P' Q R : FreudenthalSpace) :
    freudenthalCross (P + P') Q R = freudenthalCross P Q R + freudenthalCross P' Q R := by
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₁', Y₁', ξ₁', η₁'⟩ := P'
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, Prod.mk_add_mk]
  albert_lin
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> first | module | ring

/-- `(P − P′) × Q = P × Q − P′ × Q`, applied to `R`. -/
theorem freudenthalCross_sub_left (P P' Q R : FreudenthalSpace) :
    freudenthalCross (P - P') Q R = freudenthalCross P Q R - freudenthalCross P' Q R := by
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₁', Y₁', ξ₁', η₁'⟩ := P'
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, Prod.mk_sub_mk]
  albert_lin
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> first | module | ring

/-- `(c P) × Q = c (P × Q)`, applied to `R`. -/
theorem freudenthalCross_smul_left (c : ℂ) (P Q R : FreudenthalSpace) :
    freudenthalCross (c • P) Q R = c • freudenthalCross P Q R := by
  obtain ⟨X₁, Y₁, ξ₁, η₁⟩ := P
  obtain ⟨X₂, Y₂, ξ₂, η₂⟩ := Q
  obtain ⟨X₃, Y₃, ξ₃, η₃⟩ := R
  simp only [freudenthalCross, freudenthalA, freudenthalB, freudenthalNu, Prod.smul_mk]
  albert_lin
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> first | module | ring

/-- `0 × Q = 0`, applied to `R`. -/
theorem freudenthalCross_zero_left (Q R : FreudenthalSpace) : freudenthalCross 0 Q R = 0 := by
  have h := freudenthalCross_sub_left 0 0 Q R
  rwa [sub_self, sub_self] at h

/-- `P × (Q + Q′) = P × Q + P × Q′`, applied to `R`. -/
theorem freudenthalCross_add_right (P Q Q' R : FreudenthalSpace) :
    freudenthalCross P (Q + Q') R = freudenthalCross P Q R + freudenthalCross P Q' R := by
  rw [freudenthalCross_comm, freudenthalCross_add_left, freudenthalCross_comm Q,
    freudenthalCross_comm Q']

/-- The sum of two derivations of the cross product is a derivation. -/
theorem isCrossDerivation_add {T₁ T₂ : FreudenthalSpace → FreudenthalSpace}
    (h₁ : IsCrossDerivation T₁) (h₂ : IsCrossDerivation T₂) :
    IsCrossDerivation (fun R => T₁ R + T₂ R) := by
  intro P Q R
  have e : ∀ R S, freudenthalCross P Q (R + S) = freudenthalCross P Q R + freudenthalCross P Q S :=
    fun R S => map_add (freudenthalCrossEnd P Q) R S
  simp only [e, freudenthalCross_add_left, freudenthalCross_add_right]
  linear_combination (norm := module) h₁ P Q R + h₂ P Q R

/-- `(crossPhi P Q, crossPsi P Q)` is a pair in `𝔢₆^ℂ`. -/
theorem isE6Pair_cross (P Q : FreudenthalSpace) : IsE6Pair (crossPhi P Q) (crossPsi P Q) := by
  refine ⟨fun X Y => ?_, fun X Y => ?_, fun X Y => ?_⟩ <;>
    simp only [crossPhi, crossPsi, LinearMap.smul_apply, LinearMap.add_apply, albertVeeEnd_apply,
      albertCross_smul_left, albertCross_smul_right, albertCross_add_left, albertCross_add_right,
      albertForm_smul_left, albertForm_smul_right, albertForm_add_left, albertForm_add_right]
  · have h₁ := albertVee_albertCross_add P.1 Q.2.1 X Y
    have h₂ := albertVee_albertCross_add Q.1 P.2.1 X Y
    linear_combination (norm := module) (-(2⁻¹ : ℂ)) • (h₁ + h₂)
  · have h₁ := albertVee_albertCross_add Q.2.1 P.1 X Y
    have h₂ := albertVee_albertCross_add P.2.1 Q.1 X Y
    linear_combination (norm := module) (2⁻¹ : ℂ) • (h₁ + h₂)
  · rw [albertForm_albertVee P.1 Q.2.1, albertForm_albertVee Q.1 P.2.1]
    ring

/-- `P × Q` acts as a derivation of Freudenthal's cross product. -/
theorem isCrossDerivation_freudenthalCross (P Q : FreudenthalSpace) :
    IsCrossDerivation (freudenthalCross P Q) := by
  have e : freudenthalCross P Q = fun R => phiE6 (crossPhi P Q) (crossPsi P Q) R
      + phiA (freudenthalA P Q) R + phiB (freudenthalB P Q) R + phiNu (freudenthalNu P Q) R :=
    funext (freudenthalCross_eq_sum P Q)
  rw [e]
  exact isCrossDerivation_add (isCrossDerivation_add (isCrossDerivation_add
    (isCrossDerivation_phiE6 (isE6Pair_cross P Q)) (isCrossDerivation_phiA _))
    (isCrossDerivation_phiB _)) (isCrossDerivation_phiNu _)

/-- `P × (Q − Q′) = P × Q − P × Q′`, applied to `R`. -/
theorem freudenthalCross_sub_right (P Q Q' R : FreudenthalSpace) :
    freudenthalCross P (Q - Q') R = freudenthalCross P Q R - freudenthalCross P Q' R := by
  rw [freudenthalCross_comm, freudenthalCross_sub_left, freudenthalCross_comm Q,
    freudenthalCross_comm Q']

/-- `P × (c Q) = c (P × Q)`, applied to `R`. -/
theorem freudenthalCross_smul_right (c : ℂ) (P Q R : FreudenthalSpace) :
    freudenthalCross P (c • Q) R = c • freudenthalCross P Q R := by
  rw [freudenthalCross_comm, freudenthalCross_smul_left, freudenthalCross_comm Q]

/-- `P × 0 = 0`, applied to `R`. -/
theorem freudenthalCross_zero_right (P R : FreudenthalSpace) : freudenthalCross P 0 R = 0 := by
  rw [freudenthalCross_comm, freudenthalCross_zero_left]

/-- `(P × Q)(R + S) = (P × Q) R + (P × Q) S`. -/
theorem freudenthalCross_add_apply (P Q R S : FreudenthalSpace) :
    freudenthalCross P Q (R + S) = freudenthalCross P Q R + freudenthalCross P Q S := by
  simpa only [freudenthalCrossEnd_apply] using map_add (freudenthalCrossEnd P Q) R S

/-- `(P × Q)(R − S) = (P × Q) R − (P × Q) S`. -/
theorem freudenthalCross_sub_apply (P Q R S : FreudenthalSpace) :
    freudenthalCross P Q (R - S) = freudenthalCross P Q R - freudenthalCross P Q S := by
  simpa only [freudenthalCrossEnd_apply] using map_sub (freudenthalCrossEnd P Q) R S

/-- `(P × Q)(c R) = c ((P × Q) R)`. -/
theorem freudenthalCross_smul_apply (c : ℂ) (P Q R : FreudenthalSpace) :
    freudenthalCross P Q (c • R) = c • freudenthalCross P Q R := by
  simpa only [freudenthalCrossEnd_apply] using map_smul (freudenthalCrossEnd P Q) c R

/-- `(P × Q) 0 = 0`. -/
theorem freudenthalCross_zero_apply (P Q : FreudenthalSpace) : freudenthalCross P Q 0 = 0 := by
  simpa only [freudenthalCrossEnd_apply] using map_zero (freudenthalCrossEnd P Q)

/-! ### The skew form -/

/-- `{P + P′, Q} = {P, Q} + {P′, Q}`. -/
theorem freudenthalSkew_add_left (P P' Q : FreudenthalSpace) :
    freudenthalSkew (P + P') Q = freudenthalSkew P Q + freudenthalSkew P' Q := by
  simp only [freudenthalSkew, Prod.fst_add, Prod.snd_add, albertForm_add_left, albertForm_add_right]
  ring

/-- `{c P, Q} = c {P, Q}`. -/
theorem freudenthalSkew_smul_left (c : ℂ) (P Q : FreudenthalSpace) :
    freudenthalSkew (c • P) Q = c * freudenthalSkew P Q := by
  simp only [freudenthalSkew, Prod.smul_fst, Prod.smul_snd, albertForm_smul_left,
    albertForm_smul_right, smul_eq_mul]
  ring

/-- `{P − P′, Q} = {P, Q} − {P′, Q}`. -/
theorem freudenthalSkew_sub_left (P P' Q : FreudenthalSpace) :
    freudenthalSkew (P - P') Q = freudenthalSkew P Q - freudenthalSkew P' Q := by
  simp only [freudenthalSkew, Prod.fst_sub, Prod.snd_sub, albertForm_sub_left, albertForm_sub_right]
  ring

/-- `{P, Q − Q′} = {P, Q} − {P, Q′}`. -/
theorem freudenthalSkew_sub_right (P Q Q' : FreudenthalSpace) :
    freudenthalSkew P (Q - Q') = freudenthalSkew P Q - freudenthalSkew P Q' := by
  rw [freudenthalSkew_comm, freudenthalSkew_sub_left, freudenthalSkew_comm Q,
    freudenthalSkew_comm Q']
  ring

/-- `{0, Q} = 0`. -/
theorem freudenthalSkew_zero_left (Q : FreudenthalSpace) : freudenthalSkew 0 Q = 0 := by
  simp only [freudenthalSkew, Prod.fst_zero, Prod.snd_zero, albertForm_zero_left,
    albertForm_zero_right]
  ring

/-- `{P, 0} = 0`. -/
theorem freudenthalSkew_zero_right (P : FreudenthalSpace) : freudenthalSkew P 0 = 0 := by
  rw [freudenthalSkew_comm, freudenthalSkew_zero_left, neg_zero]

/-- `Φ` leaves Freudenthal's skew form `{P, Q}` invariant. -/
def IsSkewInvariant (Φ : FreudenthalSpace → FreudenthalSpace) : Prop :=
  ∀ P Q, freudenthalSkew (Φ P) Q + freudenthalSkew P (Φ Q) = 0

/-! ### Every element of `𝔢₇^ℂ` is a derivation of the cross product and preserves `{·, ·}` -/

/-- The endomorphisms of `𝔓` that act as derivations of Freudenthal's cross product and leave the
skew form invariant: a Lie subalgebra that contains every `P × Q`, so it contains `𝔢₇^ℂ`. -/
noncomputable def e7Derivations : Submodule ℂ (Module.End ℂ FreudenthalSpace) where
  carrier := {Φ | IsCrossDerivation Φ ∧ IsSkewInvariant Φ}
  zero_mem' := by
    refine ⟨fun P Q R => ?_, fun P Q => ?_⟩
    · simp only [LinearMap.zero_apply, freudenthalCross_zero_apply, freudenthalCross_zero_left,
        freudenthalCross_zero_right, sub_zero, add_zero]
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, freudenthalSkew_zero_left,
        freudenthalSkew_zero_right, add_zero]
  add_mem' := by
    rintro Φ Ψ ⟨hΦ, hΦ'⟩ ⟨hΨ, hΨ'⟩
    refine ⟨fun P Q R => ?_, fun P Q => ?_⟩
    · have h := hΦ P Q R
      have h' := hΨ P Q R
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        freudenthalCross_add_apply, freudenthalCross_add_left, freudenthalCross_add_right]
      linear_combination (norm := module) h + h'
    · have h := hΦ' P Q
      have h' := hΨ' P Q
      simp only [LinearMap.add_apply, freudenthalSkew_add_left, freudenthalSkew_comm P,
        neg_add] at h h' ⊢
      linear_combination h + h'
  smul_mem' := by
    rintro c Φ ⟨hΦ, hΦ'⟩
    refine ⟨fun P Q R => ?_, fun P Q => ?_⟩
    · have h := hΦ P Q R
      simp only [LinearMap.smul_apply, freudenthalCross_smul_apply, freudenthalCross_smul_left,
        freudenthalCross_smul_right]
      linear_combination (norm := module) c • h
    · have h := hΦ' P Q
      simp only [LinearMap.smul_apply, freudenthalSkew_smul_left, freudenthalSkew_comm P] at h ⊢
      linear_combination c * h

/-- The commutator `Φ Ψ − Ψ Φ` of two cross-product derivations is one. -/
theorem isCrossDerivation_commutator {Φ Ψ : Module.End ℂ FreudenthalSpace}
    (hΦ : IsCrossDerivation Φ) (hΨ : IsCrossDerivation Ψ) : IsCrossDerivation ⇑(Φ * Ψ - Ψ * Φ) := by
  intro P Q R
  have a₁ := congrArg Φ (hΨ P Q R)
  have b₁ := congrArg Ψ (hΦ P Q R)
  simp only [map_add, map_sub] at a₁ b₁
  have a₂ := hΦ P Q (Ψ R)
  have a₃ := hΦ (Ψ P) Q R
  have a₄ := hΦ P (Ψ Q) R
  have b₂ := hΨ P Q (Φ R)
  have b₃ := hΨ (Φ P) Q R
  have b₄ := hΨ P (Φ Q) R
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, freudenthalCross_sub_apply,
    freudenthalCross_sub_left, freudenthalCross_sub_right]
  linear_combination (norm := module) a₁ + a₂ + a₃ + a₄ - (b₁ + b₂ + b₃ + b₄)

/-- Membership in `e7Derivations`: derivation of the cross product and skew-invariant. -/
theorem mem_e7Derivations {Φ : Module.End ℂ FreudenthalSpace} :
    Φ ∈ e7Derivations ↔ IsCrossDerivation Φ ∧ IsSkewInvariant Φ := Iff.rfl

/-- `𝔢₇^ℂ` lies in the derivations of `P × Q` that leave `{·, ·}` invariant. -/
theorem e7Algebra_le_e7Derivations : e7Algebra ≤ e7Derivations := by
  refine sInf_le ⟨fun P Q => mem_e7Derivations.2
    ⟨isCrossDerivation_freudenthalCross P Q, fun R S => ?_⟩, ?_⟩
  · rw [freudenthalCrossEnd_apply, freudenthalCrossEnd_apply, freudenthalSkew_freudenthalCross,
      freudenthalSkew_comm R]
    ring
  · rintro Φ ⟨hΦ, hΦ'⟩ Ψ ⟨hΨ, hΨ'⟩
    refine mem_e7Derivations.2 ⟨isCrossDerivation_commutator hΦ hΨ, fun P Q => ?_⟩
    have h₁ := hΦ' (Ψ P) Q
    have h₂ := hΦ' P (Ψ Q)
    have h₃ := hΨ' (Φ P) Q
    have h₄ := hΨ' P (Φ Q)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, freudenthalSkew_sub_left,
      freudenthalSkew_sub_right]
    linear_combination h₁ + h₂ - h₃ - h₄

/-! ### The Jacobi identity of `𝔢₈^ℂ` -/

/-- The coercion `e7Algebra → End 𝔓` preserves sums. -/
private theorem e7Algebra_coe_add (Φ Ψ : e7Algebra) :
    ((Φ + Ψ : e7Algebra) : Module.End ℂ FreudenthalSpace) = Φ + Ψ := rfl

/-- The coercion `e7Algebra → End 𝔓` preserves differences. -/
private theorem e7Algebra_coe_sub (Φ Ψ : e7Algebra) :
    ((Φ - Ψ : e7Algebra) : Module.End ℂ FreudenthalSpace) = Φ - Ψ := rfl

/-- The coercion `e7Algebra → End 𝔓` sends `0` to `0`. -/
private theorem e7Algebra_coe_zero : ((0 : e7Algebra) : Module.End ℂ FreudenthalSpace) = 0 := rfl

/-- The Jacobiator `[R₁, [R₂, R₃]] + [R₂, [R₃, R₁]] + [R₃, [R₁, R₂]]` of `e8Bracket`. -/
private noncomputable def e8Jacobiator (R₁ R₂ R₃ : E8Space) : E8Space :=
  e8Bracket R₁ (e8Bracket R₂ R₃) + e8Bracket R₂ (e8Bracket R₃ R₁)
    + e8Bracket R₃ (e8Bracket R₁ R₂)

/-- The `𝔢₇`-component of the Jacobiator of `𝔢₈^ℂ` vanishes,
because `𝔢₇` acts by derivations of the cross product. -/
private theorem e8Jacobiator_e7 (R₁ R₂ R₃ : E8Space) : (e8Jacobiator R₁ R₂ R₃).1 = 0 := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R₁
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := R₂
  obtain ⟨Φ₃, P₃, Q₃, r₃, s₃, t₃⟩ := R₃
  obtain ⟨d₁, k₁⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₁.property)
  obtain ⟨d₂, k₂⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₂.property)
  obtain ⟨d₃, k₃⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₃.property)
  simp only [e8Jacobiator, e8Bracket, Prod.mk_add_mk]
  refine Subtype.ext (LinearMap.ext fun R => ?_)
  simp only [e7Algebra_coe_add, e7Algebra_coe_sub, e7Algebra_coe_zero,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp, map_add,
    map_sub, freudenthalCrossEnd_apply, freudenthalCross_add_left, freudenthalCross_sub_left,
    freudenthalCross_smul_left, freudenthalCross_add_right, freudenthalCross_sub_right,
    freudenthalCross_smul_right]
  have e₁ := d₁ P₂ Q₃ R
  have e₂ := d₁ P₃ Q₂ R
  have e₃ := d₂ P₃ Q₁ R
  have e₄ := d₂ P₁ Q₃ R
  have e₅ := d₃ P₁ Q₂ R
  have e₆ := d₃ P₂ Q₁ R
  simp only [freudenthalCross_comm] at e₁ e₂ e₃ e₄ e₅ e₆ ⊢
  linear_combination (norm := module) e₁ - e₂ + e₃ - e₄ + e₅ - e₆

/-- The first Freudenthal component of the Jacobiator of `𝔢₈^ℂ` vanishes,
because of the symmetry of `(P × P′) Q`. -/
private theorem e8Jacobiator_fst (R₁ R₂ R₃ : E8Space) : (e8Jacobiator R₁ R₂ R₃).2.1 = 0 := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R₁
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := R₂
  obtain ⟨Φ₃, P₃, Q₃, r₃, s₃, t₃⟩ := R₃
  simp only [e8Jacobiator, e8Bracket, Prod.mk_add_mk]
  simp only [e7Algebra_coe_add, e7Algebra_coe_sub, LinearMap.add_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, map_add, map_sub, map_smul,
    freudenthalCrossEnd_apply]
  have e₁ := freudenthalCross_apply_swap P₂ P₃ Q₁
  have e₂ := freudenthalCross_apply_swap P₃ P₁ Q₂
  have e₃ := freudenthalCross_apply_swap P₁ P₂ Q₃
  linear_combination (norm := module) e₁ + e₂ + e₃

/-- The second Freudenthal component of the Jacobiator of `𝔢₈^ℂ` vanishes,
because of the symmetry of `(Q × Q′) P`. -/
private theorem e8Jacobiator_snd (R₁ R₂ R₃ : E8Space) : (e8Jacobiator R₁ R₂ R₃).2.2.1 = 0 := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R₁
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := R₂
  obtain ⟨Φ₃, P₃, Q₃, r₃, s₃, t₃⟩ := R₃
  simp only [e8Jacobiator, e8Bracket, Prod.mk_add_mk]
  simp only [e7Algebra_coe_add, e7Algebra_coe_sub, LinearMap.add_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, map_add, map_sub, map_smul,
    freudenthalCrossEnd_apply]
  have e₁ := freudenthalCross_apply_swap Q₂ Q₃ P₁
  have e₂ := freudenthalCross_apply_swap Q₃ Q₁ P₂
  have e₃ := freudenthalCross_apply_swap Q₁ Q₂ P₃
  rw [freudenthalSkew_comm Q₃ P₁, freudenthalSkew_comm Q₂ P₁] at e₁
  rw [freudenthalSkew_comm Q₁ P₂, freudenthalSkew_comm Q₃ P₂] at e₂
  rw [freudenthalSkew_comm Q₂ P₃, freudenthalSkew_comm Q₁ P₃] at e₃
  simp only [freudenthalCross_comm] at e₁ e₂ e₃ ⊢
  linear_combination (norm := module) -(e₁ + e₂ + e₃)

/-- The `r`-component of the Jacobiator of `𝔢₈^ℂ` vanishes,
because `𝔢₇` keeps the skew form `{P, Q}`. -/
private theorem e8Jacobiator_r (R₁ R₂ R₃ : E8Space) : (e8Jacobiator R₁ R₂ R₃).2.2.2.1 = 0 := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R₁
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := R₂
  obtain ⟨Φ₃, P₃, Q₃, r₃, s₃, t₃⟩ := R₃
  obtain ⟨d₁, k₁⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₁.property)
  obtain ⟨d₂, k₂⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₂.property)
  obtain ⟨d₃, k₃⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₃.property)
  simp only [e8Jacobiator, e8Bracket, Prod.mk_add_mk]
  have e₁ := k₁ P₃ Q₂
  have e₂ := k₁ P₂ Q₃
  have e₃ := k₂ P₁ Q₃
  have e₄ := k₂ P₃ Q₁
  have e₅ := k₃ P₂ Q₁
  have e₆ := k₃ P₁ Q₂
  simp only [freudenthalSkew, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, albertForm_add_left, albertForm_add_right,
    albertForm_sub_left, albertForm_sub_right, albertForm_smul_left, albertForm_smul_right,
    smul_eq_mul] at e₁ e₂ e₃ e₄ e₅ e₆ ⊢
  simp only [albertForm_comm] at e₁ e₂ e₃ e₄ e₅ e₆ ⊢
  linear_combination (8⁻¹ : ℂ) * (-e₁ + e₂ - e₃ + e₄ - e₅ + e₆)

/-- The `s`-component of the Jacobiator of `𝔢₈^ℂ` vanishes,
because `𝔢₇` keeps the skew form `{P, Q}`. -/
private theorem e8Jacobiator_s (R₁ R₂ R₃ : E8Space) : (e8Jacobiator R₁ R₂ R₃).2.2.2.2.1 = 0 := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R₁
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := R₂
  obtain ⟨Φ₃, P₃, Q₃, r₃, s₃, t₃⟩ := R₃
  obtain ⟨d₁, k₁⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₁.property)
  obtain ⟨d₂, k₂⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₂.property)
  obtain ⟨d₃, k₃⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₃.property)
  simp only [e8Jacobiator, e8Bracket, Prod.mk_add_mk]
  have e₁ := k₂ P₁ P₃
  have e₂ := k₃ P₂ P₁
  have e₃ := k₁ P₃ P₂
  simp only [freudenthalSkew, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, albertForm_add_left, albertForm_add_right,
    albertForm_sub_left, albertForm_sub_right, albertForm_smul_left, albertForm_smul_right,
    smul_eq_mul] at e₁ e₂ e₃ ⊢
  simp only [albertForm_comm] at e₁ e₂ e₃ ⊢
  linear_combination (4⁻¹ : ℂ) * (e₁ + e₂ + e₃)

/-- The `t`-component of the Jacobiator of `𝔢₈^ℂ` vanishes,
because `𝔢₇` keeps the skew form `{P, Q}`. -/
private theorem e8Jacobiator_t (R₁ R₂ R₃ : E8Space) : (e8Jacobiator R₁ R₂ R₃).2.2.2.2.2 = 0 := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R₁
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := R₂
  obtain ⟨Φ₃, P₃, Q₃, r₃, s₃, t₃⟩ := R₃
  obtain ⟨d₁, k₁⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₁.property)
  obtain ⟨d₂, k₂⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₂.property)
  obtain ⟨d₃, k₃⟩ := mem_e7Derivations.1 (e7Algebra_le_e7Derivations Φ₃.property)
  simp only [e8Jacobiator, e8Bracket, Prod.mk_add_mk]
  have e₁ := k₂ Q₁ Q₃
  have e₂ := k₃ Q₂ Q₁
  have e₃ := k₁ Q₃ Q₂
  simp only [freudenthalSkew, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, albertForm_add_left, albertForm_add_right,
    albertForm_sub_left, albertForm_sub_right, albertForm_smul_left, albertForm_smul_right,
    smul_eq_mul] at e₁ e₂ e₃ ⊢
  simp only [albertForm_comm] at e₁ e₂ e₃ ⊢
  linear_combination (-4⁻¹ : ℂ) * (e₁ + e₂ + e₃)

/-- **The Jacobi identity of `𝔢₈^ℂ`**: the bracket `e8Bracket` makes `E8Space` a Lie algebra.

Proof: componentwise in `𝔢₇ ⊕ V ⊕ V ⊕ ℂ³`; the `𝔢₇`-component holds because `𝔢₇` acts by
derivations of the cross product, the two Freudenthal components by the symmetry of the cross
product, and the three scalar components because `𝔢₇` keeps the skew form. -/
theorem e8Bracket_jacobi (R₁ R₂ R₃ : E8Space) :
    e8Bracket R₁ (e8Bracket R₂ R₃) + e8Bracket R₂ (e8Bracket R₃ R₁)
      + e8Bracket R₃ (e8Bracket R₁ R₂) = 0 :=
  Prod.ext (e8Jacobiator_e7 R₁ R₂ R₃) (Prod.ext (e8Jacobiator_fst R₁ R₂ R₃)
    (Prod.ext (e8Jacobiator_snd R₁ R₂ R₃) (Prod.ext (e8Jacobiator_r R₁ R₂ R₃)
      (Prod.ext (e8Jacobiator_s R₁ R₂ R₃) (e8Jacobiator_t R₁ R₂ R₃)))))

end AtlasOfSpheres
