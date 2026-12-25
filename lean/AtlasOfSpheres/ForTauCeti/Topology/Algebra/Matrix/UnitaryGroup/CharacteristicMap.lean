/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn
public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.BoundaryLift

/-!
# The map `x ↦ r_x r_w` and the boundary map of `U(n) → U(n + 1) → S(Kⁿ⁺¹)`

Let $`K` be a real normed division algebra with an involution whose norm form is the norm
(`StarNormSqClass K`): the real numbers, the complex numbers, the quaternions. The first-column
fibration $`U(n) \to U(n+1) \to S(K^{n+1})` (`TauCeti.isFiberSequence_unitaryFirstColumn`) has a
boundary map $`\pi_{N+1}(S(K^{n+1})) \to \pi_N(U(n))`. This file computes it on the cone of a
generalized loop of $`S(K^n)`: it is the map induced by
$$`T_w : S(K^n) \to U(n), \qquad x \mapsto r_x\, r_w, \qquad r_v = 1 - 2\, v v^*,`
the product of the reflections in $`x` and in a fixed unit vector $`w`. For $`K = \mathbb{R}` this
is the *characteristic map* $`S^{n-1} \to O(n)` of the bundle $`O(n+1) \to S^n`.

The statement has content over $`\mathbb{R}` only. Over $`\mathbb{C}` and $`\mathbb{H}` it is true
and says $`1 = 1` (see "Generality"), and $`T_w` is _not_ the characteristic map of
$`U(n+1) \to S^{2n+1}` or of $`Sp(n+1) \to S^{4n+3}`: those are maps $`S^{2n} \to U(n)` and
$`S^{4n+2} \to Sp(n)`, and they are not in this file.

The proof is one explicit lift. Over a point $`z` of the unit disc of $`K^n` lies the unit vector
$`\nu(z) = (-\sqrt{1 - \|z\|^2}, z)` of $`K^{n+1}`, and $`\Phi(z) = r_{\nu(z)}\, r_{(0, w)}` is a
unitary matrix. On the boundary of the disc $`\Phi(z)` is the block
$`\operatorname{diag}(1, T_w(z))`, and $`\Phi(w) = 1`. For a generalized loop $`c` of $`S(K^n)` at
$`w` the cube $`(s, t) \mapsto \Phi((1 - s) w + s\, c(t))` is therefore a lift, to $`U(n+1)`, of a
generalized loop of $`S(K^{n+1})`, the _cone loop_ of $`c`, and the lift ends in the block of
$`T_w \circ c`.

## Main definitions

* `TauCeti.unitaryReflectionMatrix`: the reflection $`r_v = 1 - 2 v v^*`.
* `TauCeti.unitaryCharacteristicMap`: the characteristic map $`T_w : S(K^\iota) \to U(\iota)`.
* `TauCeti.discLiftMatrix`: the matrix $`\Phi(z) = r_{\nu(z)} r_{(0, w)}` over a point of the disc.
* `TauCeti.coneLift`: the cube $`(s, t) \mapsto \Phi((1 - s) w + s\, c(t))` of $`U(n+1)`.
* `TauCeti.coneGenLoop`: the cone loop of $`c`, the first column of `TauCeti.coneLift`.

## Main results

* `TauCeti.unitaryReflectionMatrix_mem_unitary`: the reflection in a unit vector is unitary.
* `TauCeti.discLiftMatrix_coe_sphere`: on the unit sphere, $`\Phi` is the characteristic map in the
  block.
* `TauCeti.boundaryOf_refl_coneGenLoop`: $`\partial\,[\operatorname{cone}(c)] = (T_w)_*[c]`, for
  generalized loops $`c` over every finite index type.

## Generality

The statements are proved for every $`n`, every finite index type of the cube, and
$`K = \mathbb{R}, \mathbb{C}, \mathbb{H}` at once, because the proof does not use which $`K` it is.
They have content for $`K = \mathbb{R}` only. For $`d = \dim_{\mathbb{R}} K \ge 2` both sides of
`TauCeti.boundaryOf_refl_coneGenLoop` are trivial, by an argument on paper that is not in Lean:

* the first column of $`\Phi(z)` is $`r_{\nu(z)} e_0 = (2\|z\|^2 - 1, 2\sqrt{1 - \|z\|^2}\, z)`,
  with a real first entry, so the cone loop lies in a proper subsphere of $`S(K^{n+1})` and is
  null-homotopic;
* $`T_w` is null-homotopic relative to the base point, through
  $`x \mapsto (1 + x (\lambda - 1) x^*)(1 + w (\bar\lambda - 1) w^*)` with $`\lambda` on the unit
  circle of $`\mathbb{C} \subseteq K` from $`-1` to $`1` (each factor is unitary, and the product is
  $`1` at $`x = w`; for $`K = \mathbb{C}` it has determinant $`1`).

The boundary map is `TauCeti.IsFiberSequence.boundaryOf (Equiv.refl (Option N))`: the
coordinate of the cube that is lifted is the cone parameter $`s`, from the constant face at $`s = 0`
to the end at $`s = 1`. The boundary map for another identification of the cube coordinates differs
by a reindexing of the source (`TauCeti.IsFiberSequence.boundaryOf_congrEquiv`), which is a sign
that is not proved here.

For $`K = \mathbb{R}` the cone loop of a generator is a generator: the first column
$`z \mapsto (2\|z\|^2 - 1, 2\sqrt{1 - \|z\|^2}\, z)` collapses the boundary of the disc to $`e_0`
and is injective inside, so the cone loop is a model of the suspension. This is proved, for the
special orthogonal groups and in dimension $`n \ge 3`, as
`TauCeti.exists_generators_boundary_eq_map_characteristicMap`: the boundary of a generator of
$`\pi_n(S^n)` is $`(T_w)_*` of a generator of $`\pi_{n-1}(S^{n-1})`.

The special unitary groups over a commutative $`K` (so $`SO(n)` for $`K = \mathbb{R}`) are in
`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.CharacteristicMap`.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951: named for the
  characteristic map of the bundle $`O(n+1) \to S^n`; not read for this file, the lift used here
  was written down directly.
-/

@[expose] public section

noncomputable section

open Matrix Metric Set Topology unitInterval
open scoped Topology Topology.Homotopy

namespace TauCeti

universe u

variable {K : Type u} [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]

attribute [local instance] StarNormSqClass.toStarModule StarNormSqClass.toNormedStarGroup

/-! ### Reflections -/

section Reflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *reflection* $`r_v = 1 - 2 v v^*` in the hyperplane orthogonal to a unit vector $`v` of
$`K^\iota`, as a matrix. -/
def unitaryReflectionMatrix (v : ι → K) : Matrix ι ι K :=
  1 - (2 : ℝ) • vecMulVec v (star v)

omit [Fintype ι] [StarNormSqClass K] in
/-- The entries of the reflection: $`\delta_{ij} - 2 v_i \bar v_j`. -/
lemma unitaryReflectionMatrix_apply (v : ι → K) (i j : ι) :
    unitaryReflectionMatrix v i j = (1 : Matrix ι ι K) i j - (2 : ℝ) • (v i * star (v j)) := by
  simp [unitaryReflectionMatrix, vecMulVec_apply]

/-- *The reflection in a unit vector is unitary* (`Matrix.one_sub_smul_vecMulVec_mem_unitary`,
TauCeti). -/
theorem unitaryReflectionMatrix_mem_unitary {v : ι → K} (hv : star v ⬝ᵥ v = 1) :
    unitaryReflectionMatrix v ∈ unitary (Matrix ι ι K) :=
  Matrix.one_sub_smul_vecMulVec_mem_unitary (s := 1) (by rw [hv, map_one]) (by norm_num)

omit [Fintype ι] in
/-- The reflection is Hermitian. -/
lemma star_unitaryReflectionMatrix (v : ι → K) :
    star (unitaryReflectionMatrix v) = unitaryReflectionMatrix v := by
  rw [unitaryReflectionMatrix, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, star_trivial, conjTranspose_vecMulVec, star_star]

/-- The reflection in a unit vector is an involution. -/
lemma unitaryReflectionMatrix_mul_self {v : ι → K} (hv : star v ⬝ᵥ v = 1) :
    unitaryReflectionMatrix v * unitaryReflectionMatrix v = 1 := by
  have h := Unitary.star_mul_self_of_mem (unitaryReflectionMatrix_mem_unitary hv)
  rwa [star_unitaryReflectionMatrix] at h

omit [StarNormSqClass K] in
/-- The reflection in the vector $`(0, v)` of $`K^{n+1}` is the block
$`\operatorname{diag}(1, r_v)`. -/
lemma unitaryReflectionMatrix_cons_zero {n : ℕ} (v : Fin n → K) :
    unitaryReflectionMatrix (Fin.cons 0 v : Fin (n + 1) → K) =
      cornerBlockSucc 1 (unitaryReflectionMatrix v) := by
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [unitaryReflectionMatrix_apply, Matrix.one_apply, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

omit [Fintype ι] in
/-- The reflection depends continuously on the vector. -/
lemma continuous_unitaryReflectionMatrix :
    Continuous (unitaryReflectionMatrix : (ι → K) → Matrix ι ι K) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [unitaryReflectionMatrix_apply]
  exact continuous_const.sub (((continuous_apply i).mul (continuous_apply j).star).const_smul _)

omit [DecidableEq ι] in
/-- A unit vector of $`K^\iota` has Hermitian square $`1`. -/
lemma star_dotProduct_ofLp_sphere (x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    star x.val.ofLp ⬝ᵥ x.val.ofLp = 1 := by
  rw [StarNormSqClass.star_dotProduct_self_ofLp, mem_sphere_zero_iff_norm.1 x.property, one_pow,
    map_one]

/-- *The characteristic map* $`T_w : S(K^\iota) \to U(\iota)`, $`x \mapsto r_x r_w`: the product of
the reflections in $`x` and in a fixed unit vector $`w`. It sends $`w` to $`1`. -/
def unitaryCharacteristicMap (w : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    C(sphere (0 : PiLp 2 fun _ : ι ↦ K) 1, unitary (Matrix ι ι K)) where
  toFun x := ⟨unitaryReflectionMatrix x.val.ofLp * unitaryReflectionMatrix w.val.ofLp,
    mul_mem (unitaryReflectionMatrix_mem_unitary (star_dotProduct_ofLp_sphere x))
      (unitaryReflectionMatrix_mem_unitary (star_dotProduct_ofLp_sphere w))⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_unitaryReflectionMatrix.comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)).mul continuous_const) _

/-- The matrix of the characteristic map: $`T_w(x) = r_x r_w`. -/
lemma coe_unitaryCharacteristicMap_apply (w x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    (unitaryCharacteristicMap w x : Matrix ι ι K) =
      unitaryReflectionMatrix x.val.ofLp * unitaryReflectionMatrix w.val.ofLp :=
  rfl

/-- The characteristic map sends $`w` to the unit matrix. -/
@[simp]
lemma unitaryCharacteristicMap_self (w : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    unitaryCharacteristicMap w w = 1 :=
  Subtype.ext (unitaryReflectionMatrix_mul_self (star_dotProduct_ofLp_sphere w))

end Reflection

/-! ### The lift over the disc -/

section Disc

variable {n : ℕ}

/-- The unit vector $`(-\sqrt{1 - \|z\|^2}, z)` of $`K^{n+1}` over a point $`z` of the unit disc of
$`K^n`: the point of the lower hemisphere over $`z`. -/
def discNormal (z : PiLp 2 fun _ : Fin n ↦ K) : Fin (n + 1) → K :=
  Fin.cons (algebraMap ℝ K (-√(1 - ‖z‖ ^ 2))) z.ofLp

/-- The vector over a point of the unit disc is a unit vector. -/
lemma star_dotProduct_discNormal {z : PiLp 2 fun _ : Fin n ↦ K} (hz : ‖z‖ ≤ 1) :
    star (discNormal z) ⬝ᵥ discNormal z = 1 := by
  have h := StarNormSqClass.star_dotProduct_self_ofLp z
  simp only [dotProduct, Pi.star_apply] at h
  simp only [dotProduct, Fin.sum_univ_succ, discNormal, Pi.star_apply, Fin.cons_zero,
    Fin.cons_succ]
  rw [h, StarNormSqClass.star_algebraMap, ← map_mul, ← map_add, neg_mul_neg,
    Real.mul_self_sqrt (by nlinarith [norm_nonneg z]), sub_add_cancel, map_one]

omit [StarRing K] [StarNormSqClass K] in
/-- Over a point of the unit sphere the vector is $`(0, z)`. -/
lemma discNormal_of_norm_eq_one {z : PiLp 2 fun _ : Fin n ↦ K} (hz : ‖z‖ = 1) :
    discNormal z = Fin.cons 0 z.ofLp := by
  rw [discNormal, hz]
  simp

omit [StarRing K] [StarNormSqClass K] in
/-- The vector over a point of the disc depends continuously on the point. -/
lemma continuous_discNormal :
    Continuous (discNormal : (PiLp 2 fun _ : Fin n ↦ K) → Fin (n + 1) → K) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [discNormal, Fin.cons_zero]
    exact (continuous_algebraMap ℝ K).comp (by fun_prop)
  · simp only [discNormal, Fin.cons_succ]
    exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)

/-- *The lift over the disc*: the matrix $`r_{\nu(z)} r_{(0, w)}`, with
$`\nu(z) = (-\sqrt{1 - \|z\|^2}, z)`. For $`z` in the unit disc of $`K^n` it is unitary; its first
column is $`r_{\nu(z)} e_0`, and for $`z` on the unit sphere it is the block
$`\operatorname{diag}(1, T_w(z))`. -/
def discLiftMatrix (w : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1)
    (z : PiLp 2 fun _ : Fin n ↦ K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  unitaryReflectionMatrix (discNormal z) * unitaryReflectionMatrix (Fin.cons 0 w.val.ofLp)

/-- The lift over a point of the unit disc is unitary. -/
lemma discLiftMatrix_mem_unitary (w : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1)
    {z : PiLp 2 fun _ : Fin n ↦ K} (hz : ‖z‖ ≤ 1) :
    discLiftMatrix w z ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
  have hw := mem_sphere_zero_iff_norm.1 w.property
  refine mul_mem (unitaryReflectionMatrix_mem_unitary (star_dotProduct_discNormal hz))
    (unitaryReflectionMatrix_mem_unitary ?_)
  rw [← discNormal_of_norm_eq_one hw]
  exact star_dotProduct_discNormal hw.le

/-- *On the boundary of the disc the lift is the characteristic map*, in the block:
$`r_{(0, x)} r_{(0, w)} = \operatorname{diag}(1, r_x r_w)`. -/
lemma discLiftMatrix_coe_sphere (w x : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1) :
    discLiftMatrix w x.val = cornerBlockSucc 1 (unitaryCharacteristicMap w x : Matrix _ _ K) := by
  rw [discLiftMatrix, discNormal_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.property),
    unitaryReflectionMatrix_cons_zero, unitaryReflectionMatrix_cons_zero,
    cornerBlockSucc_mul_cornerBlockSucc, one_mul, coe_unitaryCharacteristicMap_apply]

/-- The lift depends continuously on the point of the disc. -/
lemma continuous_discLiftMatrix (w : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1) :
    Continuous (discLiftMatrix w) :=
  (continuous_unitaryReflectionMatrix.comp continuous_discNormal).mul continuous_const

end Disc

/-! ### The cone on a generalized loop, and its boundary -/

section Cone

variable {n : ℕ} {N : Type*} (w : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1)
  (c : Ω^ N (sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1) w)

/-- The point $`(1 - s) w + s\,c(t)` of the unit disc of $`K^n`: the cone from $`w` on a generalized
loop $`c` of the unit sphere at $`w`. -/
def conePoint (y : I × I^N) : PiLp 2 fun _ : Fin n ↦ K :=
  (1 - (y.1 : ℝ)) • (w : PiLp 2 fun _ : Fin n ↦ K) + (y.1 : ℝ) • (c y.2 : PiLp 2 fun _ : Fin n ↦ K)

omit [StarRing K] [StarNormSqClass K] in
/-- The cone lies in the unit disc, which is convex. -/
lemma norm_conePoint_le (y : I × I^N) : ‖conePoint w c y‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 y.1.property.2),
    Real.norm_of_nonneg y.1.property.1, mem_sphere_zero_iff_norm.1 w.property,
    mem_sphere_zero_iff_norm.1 (c y.2).property]
  linarith

omit [StarRing K] [StarNormSqClass K] in
/-- The cone starts at $`w`. -/
lemma conePoint_zero (t : I^N) : conePoint w c (0, t) = w := by
  simp [conePoint]

omit [StarRing K] [StarNormSqClass K] in
/-- The cone ends at the loop. -/
lemma conePoint_one (t : I^N) : conePoint w c (1, t) = c t := by
  simp [conePoint]

omit [StarRing K] [StarNormSqClass K] in
/-- The cone is constant at $`w` over the boundary of the cube. -/
lemma conePoint_of_mem_boundary (s : I) {t : I^N} (ht : t ∈ Cube.boundary N) :
    conePoint w c (s, t) = w := by
  rw [conePoint, GenLoop.boundary c t ht, ← add_smul, sub_add_cancel, one_smul]

omit [StarRing K] [StarNormSqClass K] in
/-- The cone is continuous. -/
lemma continuous_conePoint : Continuous (conePoint w c) := by
  unfold conePoint
  fun_prop

/-- *The lift of the cone*: the cube $`(s, t) \mapsto r_{\nu(z)} r_{(0, w)}` of $`U(n+1)`, with
$`z = (1 - s) w + s\,c(t)`. It is $`1` for $`s = 0` and over the boundary of the cube, and for
$`s = 1` it is the block $`\operatorname{diag}(1, T_w(c(t)))`. -/
def coneLift : C(I × I^N, unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :=
  ⟨fun y ↦ ⟨discLiftMatrix w (conePoint w c y),
      discLiftMatrix_mem_unitary w (norm_conePoint_le w c y)⟩,
    Continuous.subtype_mk ((continuous_discLiftMatrix w).comp (continuous_conePoint w c)) _⟩

/-- Where the cone is on the unit sphere, its lift is the characteristic map, in the block. -/
lemma coneLift_of_conePoint_eq {y : I × I^N} {x : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1}
    (h : conePoint w c y = x) :
    coneLift w c y = Matrix.unitaryOneBlockSucc K n (unitaryCharacteristicMap w x) := by
  refine Subtype.ext ?_
  rw [Matrix.coe_unitaryOneBlockSucc]
  exact (congrArg (discLiftMatrix w) h).trans (discLiftMatrix_coe_sphere w x)

variable [Finite N]

/-- *The cone loop*: the generalized loop $`(s, t) \mapsto r_{\nu(z)} e_0` of $`S(K^{n+1})` at
$`e_0`, with $`z = (1 - s) w + s\,c(t)`, for a generalized loop $`c` of $`S(K^n)` at $`w`; the first
column of the lift of the cone. Its cube has one coordinate more than that of $`c`, the cone
parameter $`s`. For $`K = \mathbb{R}` the map $`z \mapsto r_{\nu(z)} e_0` collapses the boundary of
the disc to $`e_0` and is injective inside, so this is a model of the suspension of $`c`. -/
def coneGenLoop :
    Ω^ (Option N) (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) (unitaryFirstColumn K n 1) :=
  (isFiberSequence_unitaryFirstColumn K n).projGenLoop (f := 1) (coneLift w c)
    (fun t ↦ by
      rw [coneLift_of_conePoint_eq w c (conePoint_zero w c t), unitaryCharacteristicMap_self]
      rfl)
    (fun s t ht ↦ by
      rw [coneLift_of_conePoint_eq w c (conePoint_of_mem_boundary w c s ht),
        unitaryCharacteristicMap_self]
      rfl)
    (GenLoop.map (unitaryCharacteristicMap w) (unitaryCharacteristicMap_self w) c)
    (fun t ↦ by
      rw [GenLoop.map_apply, coneLift_of_conePoint_eq w c (conePoint_one w c t)]
      rfl)

omit [Finite N] in
/-- The cone loop is the first column of the lift of the cone. -/
lemma coneGenLoop_apply (z : I^(Option N)) :
    coneGenLoop w c z =
      unitaryFirstColumn K n (coneLift w c (piOptionEquivProdHomeomorph (fun _ ↦ I) z)) :=
  IsFiberSequence.projGenLoop_apply _ _ _ _ _ _ z

/-- *The boundary of the cone loop is the class of the characteristic map.* In the fibre
sequence $`U(n) \to U(n+1) \to S(K^{n+1})`, for every generalized loop $`c` of $`S(K^n)` at $`w`,
in every degree:
$$`\partial\,[\operatorname{cone}(c)] = (T_w)_*[c] \in \pi_N(U(n), 1).`
The boundary map is `boundaryOf (Equiv.refl (Option N))`: the coordinate that is lifted is the
cone parameter, from the constant face at $`s = 0` to the end at $`s = 1`.

Proof: the lift of the cone is a boundary lift of the cone loop, and its end is the block of
$`T_w \circ c` (`coneLift_of_conePoint_eq`); the boundary of a class with a boundary lift is
the class of the end (`IsFiberSequence.boundaryOf_refl_projGenLoop`). -/
theorem boundaryOf_refl_coneGenLoop :
    (isFiberSequence_unitaryFirstColumn K n).boundaryOf (Equiv.refl (Option N)) 1
        (⟦coneGenLoop w c⟧ : HomotopyGroup (Option N) _ _) =
      HomotopyGroup.map (unitaryCharacteristicMap w) (unitaryCharacteristicMap_self w) ⟦c⟧ :=
  ((isFiberSequence_unitaryFirstColumn K n).boundaryOf_refl_projGenLoop _ _ _ _ _).trans
    (HomotopyGroup.map_mk _ _ _).symm

end Cone

end TauCeti
