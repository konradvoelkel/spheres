/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Analysis.Normed.Algebra.StarNormSq
public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.GroupAction.OrbitFiberSequence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Basic
public import TauCeti.Topology.Algebra.Matrix.CornerBlock

/-!
# The first-column fibration `U(n) → U(n + 1) → S(Kⁿ⁺¹)` over `K = ℝ, ℂ, ℍ`

Let $`K` be a real normed division algebra with an involution whose norm form is the norm,
$`\bar a a = \|a\|^2` (`StarNormSqClass K`): the real numbers, the complex numbers or the
quaternions. The unitary group $`U(n)`, in Lean `unitary (Matrix (Fin n) (Fin n) K)`, is then the
orthogonal group $`O(n)`, the unitary group $`U(n)` or the compact symplectic group $`Sp(n)`. A
unitary matrix $`A` of size $`n + 1` has a first column $`A e_0`, a unit vector of
$`K^{n+1}` (`PiLp 2 (fun _ : Fin (n + 1) ↦ K)`), and `TauCeti.unitaryFirstColumn K n` is the map
$`A \mapsto A e_0` from $`U(n+1)` to the unit sphere $`S(K^{n+1})`. This file proves, once for the
three algebras:

* the fibres of the first column are the left cosets of the block subgroup
  $`\operatorname{diag}(1, U(n))`, the image of `Matrix.unitaryOneBlockSucc K n`;
* the first column is surjective and has a continuous section near $`e_0`; so
  $`U(n) \to U(n+1) \to S(K^{n+1})` is a fibre sequence (`TauCeti.IsFiberSequence`);
* the block embedding $`U(n) \to U(n+1)`, $`B \mapsto \operatorname{diag}(1, B)`, is
  $`(d(n+1) - 2)`-connected, where $`d = \dim_{\mathbb{R}} K`: the sphere $`S(K^{n+1})` has
  dimension $`d(n+1) - 1`.

The route. The unitary group acts on the sphere, and the first column is the orbit map of $`e_0`.
An orbit map that is surjective and has a continuous section near one point is a fibre sequence
with the stabilizer as fibre (`TauCeti.isFiberSequence_orbitMap`, on TauCeti's
`TauCeti.orbitMap_mem_serreFibrations`). The section is explicit, on the open set of the unit
vectors $`x` with $`x_0 \neq 0`: let $`u = \|x_0\|^{-1} \bar x_0`, a unit scalar, and $`y = x u`, a
unit vector whose coordinate $`0` is the positive real number $`\|x_0\|`. The Householder matrix
$`H` of $`-y` is unitary and sends $`e_0` to $`-y`, and $`s(x) = H \operatorname{diag}(-\bar u, 1)`
is a unitary matrix that sends $`e_0` to $`(-y)(-\bar u) = x u \bar u = x`; it depends continuously
on $`x`. Scalars act on vectors from the right and matrices from the left, so no commutativity is
used. A unit vector with $`x_0 = 0` is the image of $`e_0` under its own Householder matrix, so the
first column is surjective. The connectivity is then that of the inclusion of the fibre over a
highly connected base (`TauCeti.IsFiberSequence.isNConnected_incl`).

## Main definitions

* `TauCeti.householder i y r`: the Householder matrix $`1 - (1 - r)^{-1} (e_i - y)(e_i - y)^*`.
* `TauCeti.unitarySphereHomeomorph A`: the homeomorphism $`x \mapsto A x` of the unit sphere of
  $`K^n`; `TauCeti.unitarySphereMulAction`: the action it defines (not a global instance).
* `TauCeti.unitaryFirstColumn K n`: the first column $`U(n+1) \to S(K^{n+1})`.

## Main results

* `TauCeti.householder_mem_unitary`, `TauCeti.householder_mulVec_single`: the Householder matrix
  of a unit vector $`y` with real coordinate $`y_i = r` is unitary, and sends $`e_i` to $`y` if
  $`r \neq 1`.
* `TauCeti.unitaryFirstColumn_eq_unitaryFirstColumn_iff`: the fibres are the cosets of
  $`\operatorname{diag}(1, U(n))`.
* `TauCeti.exists_unitaryFirstColumn_localSection`: the section where $`x_0 \neq 0`.
* `TauCeti.surjective_unitaryFirstColumn`: every unit vector is a first column.
* `TauCeti.isFiberSequence_unitaryFirstColumn`: the fibre sequence
  $`U(n) \to U(n+1) \to S(K^{n+1})`, and from it
  `TauCeti.exists_trivialization_unitaryFirstColumn`,
  `TauCeti.unitaryFirstColumn_mem_serreFibrations`.
* `TauCeti.bijective_unitaryFirstColumn_zero`: $`U(1) \to S(K)` is bijective.
* `TauCeti.IsFiberSequence.isNConnected_incl_of_sphere_piLp`: the fibre of a fibre sequence over
  the unit sphere of $`K^\iota` includes by an $`m`-connected map, for $`m + 2 \le d\,|\iota|`.
* `TauCeti.isNConnected_unitaryOneBlockSucc`: the block embedding is $`m`-connected for
  $`m + 2 \le d(n+1)`.

## Generality

Everything is stated for a `NormedDivisionRing K` with `StarRing K`, `NormedAlgebra ℝ K` and
`StarNormSqClass K`; the connectivity theorem also needs $`K` of finite dimension over
$`\mathbb{R}`, to know the dimension of the sphere. The identity $`\bar a a = \|a\|^2` is used in
two places: a matrix with $`A^* A = 1` preserves the norm of $`K^n` (`TauCeti.norm_toLp_mulVec`),
and the scalar $`u` above is unitary. The instances in use are $`\mathbb{R}` (the orthogonal
groups), $`\mathbb{C}` (the unitary groups) and $`\mathbb{H}` (the compact symplectic groups); the
determinant, which exists for $`\mathbb{R}` and $`\mathbb{C}`, comes in afterwards
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.FirstColumn`).

What is special to the unitary group in this file is the section and the surjectivity; that these
give a fibre sequence is a statement about any continuous action
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.GroupAction.OrbitFiberSequence`), and the next instance
would be a group such as $`G_2` acting on $`S^6`.

The action of the unitary group on the sphere is a definition here and a local instance in the
proofs, not a global instance: TauCeti declares this action for $`K = \mathbb{H}`
(`TauCeti.instMulActionUnitaryMatrixQuaternionSphere`), and a second global instance for all $`K`
would give the quaternions two. In TauCeti itself the general instance would replace that one.

TauCeti has this fibration twice: over an `RCLike` field as the case $`r = 1` of the Stiefel
fibration, with a section from the Gram–Schmidt process
(`TauCeti.Topology.Grassmannian.StiefelFibration.Unitary`), and over the quaternions with the
section used here (`TauCeti.Topology.Algebra.Quaternion.Symplectic.FirstColumn`,
`TauCeti.isNConnected_unitaryOneBlockSucc_quaternion`). The proof here is the quaternionic one,
read without the quaternions; the general statements on which it rests are TauCeti's
(`Matrix.unitaryOneBlockSucc`, `Matrix.one_sub_smul_vecMulVec_mem_unitary`,
`TauCeti.orbitMap_mem_serreFibrations`, `TauCeti.subsingleton_homotopyGroup_sphere_of_lt`).

## References

* M. Mimura, H. Toda, _Topology of Lie groups, I and II_, AMS 1991, Ch. IV, (6.11) and (6.12)
  (p. 216): the bundles $`G(n) \to G(n+1) \to S^{d(n+1)-1}` for $`d = 1, 2, 4` and the range in
  which $`\pi_k(G(n)) \to \pi_k(G(n+1))` is bijective. Read for the atlas (the entries
  `stab_so_iso`, `stab_su_iso`, `stab_sp_iso`; `docs/VERIFICATION.md`), not again for this file.
* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951 (the coset
  spaces $`O(n+1)/O(n)`, $`U(n+1)/U(n)`, $`Sp(n+1)/Sp(n)` are spheres), and A. Hatcher, _Algebraic
  Topology_, Cambridge University Press, 2002, §4.2: not read for this file.
-/


@[expose] public section

noncomputable section

open Matrix Metric MulAction MulOpposite Set Topology

namespace TauCeti

universe u v

variable {K : Type u} [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]

attribute [local instance] StarNormSqClass.toStarModule StarNormSqClass.toNormedStarGroup

/-! ### Householder matrices -/

section Householder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {y : ι → K} {r : ℝ}

/-- The *Householder matrix* `1 - (1 - r)⁻¹ (eᵢ - y) (eᵢ - y)ᴴ` of a vector `y` and an index `i`.
If `y` is a unit vector whose `i`-th coordinate is the real number `r ≠ 1`, it is the reflection in
the hyperplane orthogonal to `eᵢ - y`: a unitary matrix that sends `eᵢ` to `y`. -/
def householder (i : ι) (y : ι → K) (r : ℝ) : Matrix ι ι K :=
  1 - (1 - r)⁻¹ • vecMulVec (Pi.single i 1 - y) (star (Pi.single i 1 - y))

/-- For a unit vector `y` with real `i`-th coordinate `r`, the vector `eᵢ - y` has Hermitian square
`2 (1 - r)`. -/
lemma star_dotProduct_single_sub (hy : star y ⬝ᵥ y = 1) (hyi : y i = algebraMap ℝ K r) :
    star (Pi.single i 1 - y) ⬝ᵥ (Pi.single i 1 - y) = algebraMap ℝ K (2 * (1 - r)) := by
  have h : star (Pi.single i 1 - y) ⬝ᵥ (Pi.single i 1 - y) =
      1 - algebraMap ℝ K r - (algebraMap ℝ K r - 1) := by
    simp [sub_dotProduct, dotProduct_sub, hy, hyi, StarNormSqClass.star_algebraMap]
  rw [h, map_mul, map_sub, map_ofNat, map_one]
  noncomm_ring

/-- *The Householder matrix is unitary*: it is a Hermitian involution
(`Matrix.one_sub_smul_vecMulVec_mem_unitary`, TauCeti). For $`r = 1` it is the unit matrix. -/
theorem householder_mem_unitary (hy : star y ⬝ᵥ y = 1) (hyi : y i = algebraMap ℝ K r) :
    householder i y r ∈ unitary (Matrix ι ι K) :=
  Matrix.one_sub_smul_vecMulVec_mem_unitary (star_dotProduct_single_sub hy hyi) (by
    rcases eq_or_ne (1 - r) 0 with h | h
    · rw [h, _root_.inv_zero, mul_zero, zero_mul, mul_zero]
    · field_simp)

/-- *The Householder matrix sends `eᵢ` to `y`*, if the `i`-th coordinate of `y` is the real
number `r ≠ 1`: then `(eᵢ - y)ᴴ eᵢ = 1 - r`. -/
theorem householder_mulVec_single (hyi : y i = algebraMap ℝ K r) (hr : r ≠ 1) :
    householder i y r *ᵥ Pi.single i 1 = y := by
  have hr' : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  unfold householder
  set v : ι → K := Pi.single i 1 - y
  have hvi : star v ⬝ᵥ Pi.single i 1 = algebraMap ℝ K (1 - r) := by
    simp [v, dotProduct_single, hyi, StarNormSqClass.star_algebraMap]
  have hv' : op (algebraMap ℝ K (1 - r)) • v = (1 - r) • v := by
    funext k
    rw [Pi.smul_apply, Pi.smul_apply, op_smul_eq_mul, ← Algebra.commutes, Algebra.smul_def]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hvi, hv',
    smul_smul, inv_mul_cancel₀ hr', one_smul]
  simp [v]

omit [Fintype ι] in
/-- The Householder matrix of `y x` and `r x` depends continuously on `x` where `y` and `r` do and
`r x ≠ 1`. -/
lemma continuousOn_householder {X : Type*} [TopologicalSpace X] {s : Set X} {y : X → ι → K}
    {r : X → ℝ} (hy : ContinuousOn y s) (hr : ContinuousOn r s) (hr1 : ∀ x ∈ s, r x ≠ 1) :
    ContinuousOn (fun x ↦ householder i (y x) (r x)) s := by
  have hc : ContinuousOn (fun x ↦ (1 - r x)⁻¹) s :=
    (continuousOn_const.sub hr).inv₀ fun x hx ↦ sub_ne_zero.2 (hr1 x hx).symm
  have hv (j : ι) : ContinuousOn (fun x ↦ ((Pi.single i 1 : ι → K) - y x) j) s :=
    (continuousOn_const.sub ((continuous_apply j).comp_continuousOn hy)).congr fun x _ ↦
      (Pi.sub_apply (Pi.single i 1 : ι → K) (y x) j).symm
  refine continuousOn_pi.2 fun j ↦ continuousOn_pi.2 fun k ↦ ?_
  simp only [householder, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  exact continuousOn_const.sub (hc.smul ((hv j).mul (hv k).star))

end Householder

/-! ### Unitary matrices act on the unit sphere of `Kⁿ` -/

section Sphere

/-- A matrix with $`A^* A = 1`, square or not, preserves the Hermitian square of a vector, over
any star ring. -/
lemma star_dotProduct_mulVec_self {R κ ι : Type*} [Semiring R] [StarRing R] [Fintype κ]
    [Fintype ι] [DecidableEq ι] {A : Matrix κ ι R} (hA : Aᴴ * A = 1) (v : ι → R) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hA, vecMul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *A matrix with $`A^* A = 1`, square or not, preserves the norm* of $`K^n`, the square root of
the Hermitian square. -/
theorem norm_toLp_mulVec {κ : Type*} [Fintype κ] {A : Matrix κ ι K} (hA : Aᴴ * A = 1)
    (x : PiLp 2 fun _ : ι ↦ K) : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = ‖x‖ := by
  have h := star_dotProduct_mulVec_self hA x.ofLp
  rw [StarNormSqClass.star_dotProduct_self_ofLp x] at h
  have h' := StarNormSqClass.star_dotProduct_self_ofLp (WithLp.toLp 2 (A *ᵥ x.ofLp))
  rw [WithLp.ofLp_toLp, h] at h'
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((algebraMap ℝ K).injective h')).symm

/-- A unitary matrix sends unit vectors to unit vectors. -/
lemma toLp_mulVec_mem_sphere {A : Matrix ι ι K} (hA : star A * A = 1)
    (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    WithLp.toLp 2 (A *ᵥ x.val.ofLp) ∈ sphere (0 : PiLp 2 fun _ : ι ↦ K) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_toLp_mulVec hA, mem_sphere_zero_iff_norm.1 x.property]

/-- The homeomorphism `x ↦ A x` of the unit sphere of `Kⁿ` defined by a unitary matrix `A`. -/
def unitarySphereHomeomorph (A : unitary (Matrix ι ι K)) :
    sphere (0 : PiLp 2 fun _ : ι ↦ K) 1 ≃ₜ sphere (0 : PiLp 2 fun _ : ι ↦ K) 1 where
  toFun x := ⟨WithLp.toLp 2 (A.val *ᵥ x.val.ofLp), toLp_mulVec_mem_sphere A.property.1 x⟩
  invFun x := ⟨WithLp.toLp 2 (star A.val *ᵥ x.val.ofLp),
    toLp_mulVec_mem_sphere ((star_star A.val).symm ▸ A.property.2) x⟩
  left_inv x := Subtype.ext <| by simp [A.property.1]
  right_inv x := Subtype.ext <| by simp [A.property.2]
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_const.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _

/-- The homeomorphism is `x ↦ A x`. -/
@[simp]
lemma coe_unitarySphereHomeomorph_apply (A : unitary (Matrix ι ι K))
    (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    (unitarySphereHomeomorph A x : PiLp 2 fun _ : ι ↦ K) =
      WithLp.toLp 2 (A.val *ᵥ x.val.ofLp) :=
  rfl

/-- The action of a product is the composite of the actions. -/
lemma unitarySphereHomeomorph_mul_apply (A B : unitary (Matrix ι ι K))
    (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    unitarySphereHomeomorph (A * B) x = unitarySphereHomeomorph A (unitarySphereHomeomorph B x) :=
  Subtype.ext <| by simp

/-- The identity matrix acts by the identity. -/
@[simp]
lemma unitarySphereHomeomorph_one_apply (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    unitarySphereHomeomorph (1 : unitary (Matrix ι ι K)) x = x :=
  Subtype.ext <| by simp

/-- The inverse matrix undoes the action. -/
@[simp]
lemma unitarySphereHomeomorph_inv_apply_apply (A : unitary (Matrix ι ι K))
    (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    unitarySphereHomeomorph A⁻¹ (unitarySphereHomeomorph A x) = x := by
  rw [← unitarySphereHomeomorph_mul_apply, inv_mul_cancel, unitarySphereHomeomorph_one_apply]

/-- The action undoes that of the inverse matrix. -/
@[simp]
lemma unitarySphereHomeomorph_apply_inv_apply (A : unitary (Matrix ι ι K))
    (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    unitarySphereHomeomorph A (unitarySphereHomeomorph A⁻¹ x) = x := by
  rw [← unitarySphereHomeomorph_mul_apply, mul_inv_cancel, unitarySphereHomeomorph_one_apply]

/-- The action on a point of the sphere is continuous in the matrix. -/
lemma continuous_unitarySphereHomeomorph_apply (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    Continuous fun A : unitary (Matrix ι ι K) ↦ unitarySphereHomeomorph A x :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_subtypeVal.matrix_mulVec continuous_const)) _

/-- *The unitary group acts on the unit sphere of $`K^n`* by $`A \cdot x = A x`. This is a
definition and not a global instance, because TauCeti declares the action for $`K = \mathbb{H}`
(`TauCeti.instMulActionUnitaryMatrixQuaternionSphere`); use it as a local instance. -/
abbrev unitarySphereMulAction :
    MulAction (unitary (Matrix ι ι K)) (sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) where
  smul A x := unitarySphereHomeomorph A x
  one_smul := unitarySphereHomeomorph_one_apply
  mul_smul := unitarySphereHomeomorph_mul_apply

/-- The action of the unitary group on the unit sphere of $`K^n` is continuous: the product of a
matrix and a vector is continuous in both. -/
lemma continuousSMul_unitarySphere :
    @ContinuousSMul (unitary (Matrix ι ι K)) (sphere (0 : PiLp 2 fun _ : ι ↦ K) 1)
      unitarySphereMulAction.toSMul _ _ :=
  @ContinuousSMul.mk _ _ unitarySphereMulAction.toSMul _ _ <|
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd)))) _

end Sphere

/-! ### The first column, its fibres and the block subgroup -/

section FirstColumn

variable {n : ℕ}

variable (K n) in
/-- *The first column* `U(n + 1) → S(Kⁿ⁺¹)`, `A ↦ A e₀`: a unitary matrix over `K` goes to its
column `0`, a unit vector of `Kⁿ⁺¹`. -/
def unitaryFirstColumn (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
    sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 :=
  unitarySphereHomeomorph A ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩

/-- The first column of `A` is `A e₀`. -/
@[simp]
lemma coe_unitaryFirstColumn (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
    (unitaryFirstColumn K n A : PiLp 2 fun _ : Fin (n + 1) ↦ K) =
      WithLp.toLp 2 (A.val *ᵥ Pi.single 0 1) :=
  rfl

/-- The coordinates of `A e₀` are the entries of the column `0` of `A`. -/
lemma ofLp_unitaryFirstColumn_apply (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (i : Fin (n + 1)) :
    (unitaryFirstColumn K n A : PiLp 2 fun _ : Fin (n + 1) ↦ K).ofLp i = A.val i 0 := by
  simp

/-- The first column of the unit matrix is `e₀`. -/
lemma unitaryFirstColumn_one :
    unitaryFirstColumn K n 1 = ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ :=
  unitarySphereHomeomorph_one_apply _

/-- The first column of a product: `(A B) e₀ = A (B e₀)`. -/
lemma unitaryFirstColumn_mul (A B : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
    unitaryFirstColumn K n (A * B) = unitarySphereHomeomorph A (unitaryFirstColumn K n B) :=
  unitarySphereHomeomorph_mul_apply A B _

variable (K n) in
/-- The first column `U(n + 1) → S(Kⁿ⁺¹)` is continuous. -/
@[fun_prop]
lemma continuous_unitaryFirstColumn : Continuous (unitaryFirstColumn K n) :=
  continuous_unitarySphereHomeomorph_apply _

/-- *The fibre of the first column over `e₀` is the block subgroup `diag(1, U(n))`*: a unitary
matrix fixes `e₀` if and only if it is `diag(1, B)` for a unitary matrix `B`. -/
theorem unitaryFirstColumn_eq_unitaryFirstColumn_one_iff
    {A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)} :
    unitaryFirstColumn K n A = unitaryFirstColumn K n 1 ↔
      A ∈ (Matrix.unitaryOneBlockSucc K n).range := by
  rw [Subtype.ext_iff, coe_unitaryFirstColumn, coe_unitaryFirstColumn,
    Matrix.mem_range_unitaryOneBlockSucc_iff, OneMemClass.coe_one, one_mulVec]
  exact ⟨congrArg WithLp.ofLp, congrArg (WithLp.toLp 2)⟩

/-- *The fibres of the first column are the left cosets of the block subgroup
`diag(1, U(n))`.* -/
theorem unitaryFirstColumn_eq_unitaryFirstColumn_iff
    {A B : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)} :
    unitaryFirstColumn K n A = unitaryFirstColumn K n B ↔
      A⁻¹ * B ∈ (Matrix.unitaryOneBlockSucc K n).range := by
  rw [← unitaryFirstColumn_eq_unitaryFirstColumn_one_iff, unitaryFirstColumn_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← unitaryFirstColumn_mul, inv_mul_cancel]
  · rw [← unitarySphereHomeomorph_apply_inv_apply A (unitaryFirstColumn K n B), h,
      ← unitaryFirstColumn_mul, mul_one]

end FirstColumn

/-! ### A local section by a Householder matrix -/

section LocalSection

variable {n : ℕ}

/-- The `i`-th coordinate of a point of the sphere. -/
private def coord (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) (i : Fin (n + 1)) : K :=
  x.val.ofLp i

omit [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K] in
/-- A coordinate is continuous on the sphere. -/
private lemma continuous_coord (i : Fin (n + 1)) :
    Continuous fun x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 ↦ coord x i :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)

/-- The open set `{x | x₀ ≠ 0}` of the sphere on which the section is defined. -/
private def sectionDomain (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] (n : ℕ) :
    Set (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :=
  {x | coord x 0 ≠ 0}

omit [StarRing K] [StarNormSqClass K] in
/-- The domain of the section is open. -/
private lemma isOpen_sectionDomain : IsOpen (sectionDomain K n) :=
  isOpen_compl_singleton.preimage (continuous_coord 0)

/-- The unit scalar `u(x) = ‖x₀‖⁻¹ x̄₀`, which turns `x₀` into the positive real number `‖x₀‖`. -/
private def phase (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) : K :=
  ‖coord x 0‖⁻¹ • star (coord x 0)

/-- The scalar `u(x)` depends continuously on `x`, where `x₀ ≠ 0`. -/
private lemma continuousOn_phase : ContinuousOn (phase (K := K) (n := n)) (sectionDomain K n) :=
  ((continuous_coord 0).norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.2 hx).smul
    (continuous_coord 0).star.continuousOn

/-- `x₀ u(x) = ‖x₀‖`. -/
private lemma mul_phase {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : coord x 0 * phase x = algebraMap ℝ K ‖coord x 0‖ := by
  have h0 : ‖coord x 0‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [phase, mul_smul_comm, StarNormSqClass.mul_star_self, Algebra.smul_def, ← map_mul, sq,
    inv_mul_cancel_left₀ h0]

/-- The scalar `u(x)` is unitary: `ū u = 1`. -/
private lemma star_phase_mul_phase {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : star (phase x) * phase x = 1 := by
  have h0 : ‖coord x 0‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [phase, star_smul, star_star, star_trivial ‖coord x 0‖⁻¹, smul_mul_smul_comm,
    StarNormSqClass.mul_star_self, Algebra.smul_def, ← map_mul, ← map_one (algebraMap ℝ K)]
  congr 1
  field_simp

/-- The scalar `u(x)` is unitary: `u ū = 1`. -/
private lemma phase_mul_star_phase {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : phase x * star (phase x) = 1 := by
  have h0 : ‖coord x 0‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [phase, star_smul, star_star, star_trivial ‖coord x 0‖⁻¹, smul_mul_smul_comm,
    StarNormSqClass.star_mul_self, Algebra.smul_def, ← map_mul, ← map_one (algebraMap ℝ K)]
  congr 1
  field_simp

/-- The unit vector `y(x) = x u(x)`, whose coordinate `0` is the positive real number `‖x₀‖`. -/
private def aligned (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) : Fin (n + 1) → K :=
  fun i ↦ coord x i * phase x

/-- The vector `y(x)` depends continuously on `x`, where `x₀ ≠ 0`. -/
private lemma continuousOn_aligned :
    ContinuousOn (aligned (K := K) (n := n)) (sectionDomain K n) :=
  continuousOn_pi.2 fun i ↦ (continuous_coord i).continuousOn.mul continuousOn_phase

/-- The vector `y(x)` is a unit vector: `yᴴ y = ū (xᴴ x) u = ū u = 1`. -/
private lemma star_dotProduct_aligned {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : star (aligned x) ⬝ᵥ aligned x = 1 := by
  have hterm (i : Fin (n + 1)) : star (aligned x i) * aligned x i =
      algebraMap ℝ K (‖coord x i‖ ^ 2) := by
    change star (coord x i * phase x) * (coord x i * phase x) = _
    rw [star_mul, mul_assoc, ← mul_assoc (star (coord x i)), StarNormSqClass.star_mul_self,
      Algebra.commutes, ← mul_assoc, star_phase_mul_phase hx, one_mul]
  simp only [dotProduct, Pi.star_apply, hterm]
  rw [← map_sum]
  change algebraMap ℝ K (∑ i, ‖x.val.ofLp i‖ ^ 2) = 1
  rw [← PiLp.norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.1 x.property, one_pow, map_one]

/-- The matrix `H(x) diag(-ū(x), 1)`, with `H(x)` the Householder matrix that sends `e₀` to
`-y(x)`: it sends `e₀` to `x`. -/
private def rawSection (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  householder 0 (-aligned x) (-‖coord x 0‖) * Matrix.cornerBlockSucc (-star (phase x)) 1

/-- The coordinate `0` of `-y(x)` is the real number `-‖x₀‖`. -/
private lemma neg_aligned_zero {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : (-aligned x) 0 = algebraMap ℝ K (-‖coord x 0‖) := by
  rw [Pi.neg_apply, aligned, mul_phase hx, map_neg]

omit [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K] in
/-- A number `-‖a‖` is not `1`. -/
private lemma neg_norm_ne_one (a : K) : -‖a‖ ≠ 1 := by
  linarith [norm_nonneg a]

/-- The matrix of the section is unitary. -/
private lemma rawSection_mem_unitary {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) :
    rawSection x ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
  refine mul_mem (householder_mem_unitary ?_ (neg_aligned_zero hx))
    (Matrix.cornerBlockSucc_mem_unitary_iff.2 ⟨?_, one_mem _⟩)
  · rw [star_neg, neg_dotProduct, dotProduct_neg, neg_neg, star_dotProduct_aligned hx]
  · rw [Unitary.mem_iff, star_neg, star_star, neg_mul_neg, neg_mul_neg]
    exact ⟨phase_mul_star_phase hx, star_phase_mul_phase hx⟩

/-- The matrix of the section depends continuously on `x`, where `x₀ ≠ 0`. -/
private lemma continuousOn_rawSection :
    ContinuousOn (rawSection (K := K) (n := n)) (sectionDomain K n) :=
  (continuousOn_householder continuousOn_aligned.neg (continuous_coord 0).norm.neg.continuousOn
    fun _ _ ↦ neg_norm_ne_one _).mul
    (continuousOn_phase.star.neg.matrix_cornerBlockSucc continuousOn_const)

/-- The section sends `e₀` to `x`: `H(x) e₀ = -y = -x u`, and `(-x u)(-ū) = x u ū = x`. -/
private lemma rawSection_mulVec_single {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : rawSection x *ᵥ Pi.single 0 1 = coord x := by
  have hD : Matrix.cornerBlockSucc (-star (phase x)) (1 : Matrix (Fin n) (Fin n) K) *ᵥ
      Pi.single 0 1 = op (-star (phase x)) • Pi.single 0 (1 : K) := by
    funext i
    rw [Matrix.mulVec_single_one, Pi.smul_apply, op_smul_eq_mul]
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  rw [rawSection, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_smul,
    householder_mulVec_single (neg_aligned_zero hx) (neg_norm_ne_one _)]
  funext i
  simp [aligned, mul_assoc, phase_mul_star_phase hx]

open Classical in
/-- The section as a map to the unitary group, extended by `1` outside its domain. -/
private def firstColumnSection (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :
    unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  if hx : x ∈ sectionDomain K n then ⟨rawSection x, rawSection_mem_unitary hx⟩ else 1

/-- On its domain the section is the matrix `rawSection`. -/
private lemma coe_firstColumnSection {x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1}
    (hx : x ∈ sectionDomain K n) : (firstColumnSection x).val = rawSection x := by
  simp only [firstColumnSection, hx, ↓reduceDIte]

variable (K n) in
/-- *A continuous local section of the first column*: there is an open set $`U` of the sphere
that contains every unit vector $`x` with $`x_0 \neq 0`, in particular $`e_0`, and a map $`s` to
$`U(n+1)`, continuous on $`U`, with $`s(x) e_0 = x` there. (In the proof $`U` is the set of the $`x`
with $`x_0 \neq 0` and $`s(x) = H \operatorname{diag}(-\bar u, 1)`, with
$`u = \|x_0\|^{-1} \bar x_0` and $`H` the Householder matrix of $`-x u`; the statement keeps only
what is used.) -/
theorem exists_unitaryFirstColumn_localSection :
    ∃ U : Set (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1),
      IsOpen U ∧ unitaryFirstColumn K n 1 ∈ U ∧ (∀ x, x.val.ofLp 0 ≠ 0 → x ∈ U) ∧
      ∃ s : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 →
          unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K),
        ContinuousOn s U ∧ ∀ x ∈ U, unitaryFirstColumn K n (s x) = x := by
  refine ⟨sectionDomain K n, isOpen_sectionDomain, by simp [sectionDomain, coord], fun _ hx ↦ hx,
    firstColumnSection, ?_, fun x hx ↦ ?_⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact continuousOn_rawSection.congr fun _ hx ↦ coe_firstColumnSection hx
  · refine Subtype.ext ?_
    rw [coe_unitaryFirstColumn, coe_firstColumnSection hx, rawSection_mulVec_single hx]
    rfl

variable (K n) in
/-- *The first column is surjective*: every unit vector of $`K^{n+1}` is the first column of a
unitary matrix.

Proof: if $`x_0 \neq 0` the section gives one (`exists_unitaryFirstColumn_localSection`); if
$`x_0 = 0` the Householder matrix of $`x` does (`householder_mem_unitary`,
`householder_mulVec_single`). -/
theorem surjective_unitaryFirstColumn : Function.Surjective (unitaryFirstColumn K n) := by
  intro x
  by_cases hx : x.val.ofLp 0 = 0
  · have hy : star x.val.ofLp ⬝ᵥ x.val.ofLp = 1 := by
      rw [StarNormSqClass.star_dotProduct_self_ofLp, mem_sphere_zero_iff_norm.1 x.property,
        one_pow, map_one]
    have h0 : x.val.ofLp 0 = algebraMap ℝ K 0 := by rw [hx, map_zero]
    refine ⟨⟨householder 0 x.val.ofLp 0, householder_mem_unitary hy h0⟩,
      Subtype.ext ?_⟩
    rw [coe_unitaryFirstColumn, householder_mulVec_single h0 zero_ne_one, WithLp.toLp_ofLp]
  · obtain ⟨U, -, -, hU, s, -, hs⟩ := exists_unitaryFirstColumn_localSection K n
    exact ⟨s x, hs x (hU x hx)⟩

end LocalSection

/-! ### The sphere of `Kⁿ` is highly connected -/

section SphereConnectivity

omit [StarRing K] [StarNormSqClass K] in
variable (K) in
/-- The real dimension of $`K^\iota`, with any $`\ell^p` norm, is
$`|\iota| \cdot \dim_{\mathbb{R}} K`. -/
lemma finrank_piLp (p : ENNReal) (ι : Type*) [Fintype ι] [FiniteDimensional ℝ K] :
    Module.finrank ℝ (PiLp p fun _ : ι ↦ K) = Fintype.card ι * Module.finrank ℝ K := by
  rw [(WithLp.linearEquiv p ℝ (ι → K)).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

omit [StarRing K] [StarNormSqClass K] in
variable (K) in
/-- *The unit sphere of $`K^\iota` is $`(d\,|\iota| - 2)`-connected*, with
$`d = \dim_{\mathbb{R}} K`: its homotopy groups vanish in the degrees $`k` with
$`k + 2 \le d\,|\iota|`. This is the connectivity of the sphere of dimension $`d\,|\iota| - 1`
(`TauCeti.subsingleton_homotopyGroup_sphere_of_lt`, TauCeti), for any $`\ell^p` norm with
$`p \ge 1`. -/
theorem subsingleton_homotopyGroup_sphere_piLp [FiniteDimensional ℝ K] {p : ENNReal}
    [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {N : Type*}
    (hN : Nat.card N + 2 ≤ Fintype.card ι * Module.finrank ℝ K)
    (x : sphere (0 : PiLp p fun _ : ι ↦ K) 1) :
    Subsingleton (HomotopyGroup N (sphere (0 : PiLp p fun _ : ι ↦ K) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := Fintype.card ι * Module.finrank ℝ K - 1)
    (by rw [finrank_piLp]; omega) (by omega) x

omit [StarRing K] [StarNormSqClass K] in
/-- *The fibre of a fibre sequence over the unit sphere of $`K^\iota` includes by an
$`m`-connected map*, for $`m + 2 \le d\,|\iota|` with $`d = \dim_{\mathbb{R}} K`.

Proof: the homotopy groups of the sphere vanish up to degree $`m`
(`subsingleton_homotopyGroup_sphere_piLp`), and the inclusion of the fibre over a base whose
homotopy groups vanish up to degree $`m` is $`m`-connected
(`TauCeti.IsFiberSequence.isNConnected_incl`). -/
theorem IsFiberSequence.isNConnected_incl_of_sphere_piLp [FiniteDimensional ℝ K] {p : ENNReal}
    [Fact (1 ≤ p)] {ι : Type v} [Fintype ι] {F : Type*} {E : Type (max u v)} [TopologicalSpace F]
    [TopologicalSpace E] {i : C(F, E)} {q : C(E, sphere (0 : PiLp p fun _ : ι ↦ K) 1)}
    {b : sphere (0 : PiLp p fun _ : ι ↦ K) 1} (S : IsFiberSequence i q b) {m : ℕ}
    (hm : m + 2 ≤ Fintype.card ι * Module.finrank ℝ K) : i.IsNConnected m :=
  S.isNConnected_incl fun k hk ↦
    subsingleton_homotopyGroup_sphere_piLp K (by rw [Nat.card_fin]; omega) b

end SphereConnectivity

/-! ### The fibre sequence `U(n) → U(n + 1) → S(Kⁿ⁺¹)` -/

section Unitary

variable {n : ℕ}

attribute [local instance] unitarySphereMulAction continuousSMul_unitarySphere

variable (K n) in
/-- *The fibre sequence $`U(n) \to U(n+1) \to S(K^{n+1})`*: the block embedding
$`B \mapsto \operatorname{diag}(1, B)`, then the first column $`A \mapsto A e_0`, over the point
$`e_0`.

Proof: the first column is the orbit map of $`e_0` for the action of $`U(n+1)` on the sphere. It is
surjective (`surjective_unitaryFirstColumn`) and has a continuous section near $`e_0`
(`exists_unitaryFirstColumn_localSection`), and the block embedding is an embedding onto the
stabilizer of $`e_0` (`unitaryFirstColumn_eq_unitaryFirstColumn_one_iff`). Such an orbit map is a
fibre sequence (`isFiberSequence_orbitMap`). -/
theorem isFiberSequence_unitaryFirstColumn :
    IsFiberSequence
      (⟨Matrix.unitaryOneBlockSucc K n, Matrix.continuous_unitaryOneBlockSucc⟩ :
        C(unitary (Matrix (Fin n) (Fin n) K), unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)))
      ⟨unitaryFirstColumn K n, continuous_unitaryFirstColumn K n⟩ (unitaryFirstColumn K n 1) := by
  obtain ⟨U, hU, h1, -, s, hs, hsec⟩ := exists_unitaryFirstColumn_localSection K n
  have hrange (g : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
      g ∈ range (Matrix.unitaryOneBlockSucc K n) ↔
        unitaryFirstColumn K n g = unitaryFirstColumn K n 1 :=
    unitaryFirstColumn_eq_unitaryFirstColumn_one_iff.symm
  rw [unitaryFirstColumn_one] at h1 hrange ⊢
  exact isFiberSequence_orbitMap _ Matrix.isEmbedding_unitaryOneBlockSucc hrange
    (surjective_unitaryFirstColumn K n) ⟨U, hU, h1, s, hs, hsec⟩

/-- *The first column is locally trivial*: around every point of the sphere the map
$`U(n+1) \to S(K^{n+1})` has a local trivialization with fibre $`U(n)`
(`exists_trivialization_orbitMap`, with the section carried to that point). -/
theorem exists_trivialization_unitaryFirstColumn
    (b : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :
    ∃ e : Bundle.Trivialization (unitary (Matrix (Fin n) (Fin n) K)) (unitaryFirstColumn K n),
      b ∈ e.baseSet := by
  obtain ⟨U, hU, h1, -, s, hs, hsec⟩ := exists_unitaryFirstColumn_localSection K n
  have hrange (g : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
      g ∈ range (Matrix.unitaryOneBlockSucc K n) ↔
        unitaryFirstColumn K n g = unitaryFirstColumn K n 1 :=
    unitaryFirstColumn_eq_unitaryFirstColumn_one_iff.symm
  rw [unitaryFirstColumn_one] at h1 hrange
  exact exists_trivialization_orbitMap Matrix.isEmbedding_unitaryOneBlockSucc hrange
    (surjective_unitaryFirstColumn K n) ⟨U, hU, h1, s, hs, hsec⟩ b

variable (K n) in
/-- *The first column $`U(n+1) \to S(K^{n+1})` is a Serre fibration*: it is the projection of
the fibre sequence `isFiberSequence_unitaryFirstColumn`. -/
theorem unitaryFirstColumn_mem_serreFibrations :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨unitaryFirstColumn K n, continuous_unitaryFirstColumn K n⟩ :
        _root_.TopCat.of (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) ⟶
          _root_.TopCat.of (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1)) :=
  (isFiberSequence_unitaryFirstColumn K n).mem_serreFibrations

variable (K) in
/-- *The first column $`U(1) \to S(K)` is bijective*: a unitary matrix of size $`1` is a scalar
of norm $`1`.

Proof: it is surjective (`surjective_unitaryFirstColumn`), and two matrices with the same first
column differ by an element of $`\operatorname{diag}(1, U(0))`
(`unitaryFirstColumn_eq_unitaryFirstColumn_iff`), where $`U(0)` is a point. -/
theorem bijective_unitaryFirstColumn_zero : Function.Bijective (unitaryFirstColumn K 0) := by
  refine ⟨fun A B h ↦ ?_, surjective_unitaryFirstColumn K 0⟩
  obtain ⟨C, hC⟩ := unitaryFirstColumn_eq_unitaryFirstColumn_iff.1 h
  rw [Subsingleton.elim C 1, map_one] at hC
  exact inv_mul_eq_one.1 hC.symm

variable (K) in
/-- *The block embedding $`U(n) \to U(n+1)`, $`B \mapsto \operatorname{diag}(1, B)`, is
$`(d(n+1) - 2)`-connected*, with $`d = \dim_{\mathbb{R}} K`. So it is bijective on $`\pi_k` for
$`k + 2 < d(n+1)` and onto for $`k + 2 = d(n+1)`.

Proof: it is the inclusion of the fibre in the fibre sequence
`isFiberSequence_unitaryFirstColumn`, over a sphere of dimension $`d(n+1) - 1`
(`IsFiberSequence.isNConnected_incl_of_sphere_piLp`). -/
theorem isNConnected_unitaryOneBlockSucc [FiniteDimensional ℝ K] (n : ℕ) {m : ℕ}
    (hm : m + 2 ≤ (n + 1) * Module.finrank ℝ K) :
    (⟨Matrix.unitaryOneBlockSucc K n, Matrix.continuous_unitaryOneBlockSucc⟩ :
      C(unitary (Matrix (Fin n) (Fin n) K),
        unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K))).IsNConnected m :=
  IsFiberSequence.isNConnected_incl_of_sphere_piLp (K := K) (ι := Fin (n + 1))
    (isFiberSequence_unitaryFirstColumn K n) (by rwa [Fintype.card_fin])

end Unitary

end TauCeti
