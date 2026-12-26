import AtlasOfSpheres.Theory.Groups.G2Sphere
import TauCeti.Algebra.CayleyDickson.Artin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Explicit automorphisms of the compact Albert algebra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`F₄` is the group of automorphisms of the compact Albert algebra `H₃(𝕆)`, the Hermitian `3 × 3`
matrices over the octonions with the product `X ∘ Y = ½ (XY + YX)` (`F4`, in
`ExceptionalGroups.lean`). A matrix has a real diagonal `(x₀, x₁, x₂)` and three octonion entries
`(a₀, a₁, a₂)`. This file writes down the automorphisms that the computation of `πᵢ(F₄)` needs:

* the cyclic permutation of the coordinates (`F4.shift`);
* for a unit octonion `z` the _triality element_, which fixes the diagonal and acts on the three
  entries by $`x \mapsto z x`, $`x \mapsto x z` and $`x \mapsto \bar z x \bar z` (`F4.triality`);
  that this is an automorphism is the three Moufang identities;
* the conjugation by a real rotation of two coordinates (`F4.rot`).

A linear map that preserves squares and the trace is already an automorphism (`F4.ofSq`), so only
squares are compared.

## Main results

* `F4.ofSq`: an element of `F₄` from a linear map that preserves squares and the trace.
* `continuousOn_F4_iff`: a map to `F₄` is continuous if it is pointwise.
* `star_trialityMap_mul`: the triality relation; `mul_self_albertRot`: rotations preserve squares.
* `continuousOn_triality`, `continuous_rot`: the elements depend continuously on `z` and the angle.

## Generality

Over `ℝ` only, where the topology of `F₄` is defined. The triality relation uses no more than a
quaternion algebra over a commutative ring and `z` of norm form `1`; the rotations need
`c² + s² = 1`; `F4.ofSq` uses that the trace form is definite. The atlas uses the elements in
`CayleyPlane.lean` and `F4LowHomotopy.lean`.

## References

The proofs were written for this file and follow no source. The Moufang identities are TauCeti's
(`TauCeti.CayleyDickson.moufang_left` and its companions).
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson
open scoped Quaternion

/-- The compact Albert algebra `H₃(𝕆)` over `ℝ`. -/
abbrev Albert : Type := CompactAlbertAlgebra ℝ

/-! ## The action of `F₄` -/

/-- An element of `F₄` as a linear automorphism of the Albert algebra. -/
def F4.toLinearEquiv (g : F4) : Albert ≃ₗ[ℝ] Albert :=
  (g : automorphismGroup ℝ Albert).val

/-- An element of `F₄` preserves the product. -/
lemma F4.map_mul (g : F4) (X Y : Albert) :
    g.toLinearEquiv (X * Y) = g.toLinearEquiv X * g.toLinearEquiv Y :=
  (g : automorphismGroup ℝ Albert).property.2 X Y

/-- `F₄` acts on the Albert algebra. -/
noncomputable instance : MulAction F4 Albert where
  smul g X := g.toLinearEquiv X
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action is the linear automorphism. -/
lemma F4.smul_def (g : F4) (X : Albert) : g • X = g.toLinearEquiv X := rfl

/-- `F₄` acts by multiplicative maps. -/
lemma F4.smul_mul' (g : F4) (X Y : Albert) : g • (X * Y) = (g • X) * (g • Y) := g.map_mul X Y

/-- `F₄` acts by additive maps. -/
lemma F4.smul_add' (g : F4) (X Y : Albert) : g • (X + Y) = g • X + g • Y :=
  map_add g.toLinearEquiv X Y

/-- `F₄` acts by maps that respect differences. -/
lemma F4.smul_sub' (g : F4) (X Y : Albert) : g • (X - Y) = g • X - g • Y :=
  map_sub g.toLinearEquiv X Y

/-- `F₄` fixes `0`. -/
lemma F4.smul_zero' (g : F4) : g • (0 : Albert) = 0 := map_zero g.toLinearEquiv

/-- `F₄` acts by maps that respect real multiples. -/
lemma F4.smul_smul' (g : F4) (r : ℝ) (X : Albert) : g • (r • X) = r • (g • X) :=
  map_smul g.toLinearEquiv r X

/-- `F₄` fixes the unit matrix. -/
lemma F4.smul_one' (g : F4) : g • (1 : Albert) = 1 :=
  (g : automorphismGroup ℝ Albert).property.1

/-- `F₄` preserves the trace. -/
lemma F4.trace_smul (g : F4) (X : Albert) :
    CompactAlbertAlgebra.trace (g • X) = CompactAlbertAlgebra.trace X :=
  CompactAlbertAlgebra.trace_map_of_map_mul g.toLinearEquiv g.map_mul X

/-- Two elements of `F₄` that act in the same way are equal. -/
lemma F4.ext_smul {g h : F4} (H : ∀ X : Albert, g • X = h • X) : g = h :=
  Subtype.ext (LinearEquiv.ext H)

/-- `F₄ → End(H₃(𝕆))` is a topological embedding. -/
lemma isInducing_F4 : Topology.IsInducing fun g : F4 ↦
    ((linearEquivToUnits g.toLinearEquiv : (Albert →L[ℝ] Albert)ˣ) : Albert →L[ℝ] Albert) :=
  Units.isOpenEmbedding_val.isInducing.comp ⟨rfl⟩

/-- *A map to `F₄` is continuous if it is pointwise*: if each `x ↦ s(x) X` is continuous. -/
lemma continuousOn_F4_iff {T : Type*} [TopologicalSpace T] {s : T → F4} {U : Set T} :
    ContinuousOn s U ↔ ∀ X : Albert, ContinuousOn (fun t ↦ s t • X) U := by
  rw [isInducing_F4.continuousOn_iff, continuousOn_clm_apply]
  rfl

/-- The action of `F₄` on the Albert algebra is continuous. -/
instance : ContinuousSMul F4 Albert where
  continuous_smul := (isInducing_F4.continuous.comp continuous_fst).clm_apply continuous_snd

/-- A map to the Albert algebra is continuous if its six coordinates are. -/
lemma continuousOn_albert {T : Type*} [TopologicalSpace T] {f : T → Albert} {U : Set T}
    (hd : ∀ i, ContinuousOn (fun t ↦ (f t).diag i) U)
    (ho : ∀ i, ContinuousOn (fun t ↦ (f t).offDiag i) U) : ContinuousOn f U := by
  have h : ContinuousOn (fun t ↦ ((f t).diag, (f t).offDiag)) U :=
    (continuousOn_pi.2 hd).prodMk (continuousOn_pi.2 ho)
  exact (CompactAlbertAlgebra.continuousLinearEquivProd.symm.continuous.comp_continuousOn h).congr
    fun t _ ↦ by simp

/-- The diagonal entries are continuous. -/
lemma continuous_diag (i : Fin 3) : Continuous fun X : Albert ↦ X.diag i := by
  have h := (continuous_apply i).comp
    (continuous_fst.comp CompactAlbertAlgebra.continuousLinearEquivProd.continuous)
  exact h.congr fun X ↦ by simp

/-- The octonion entries are continuous. -/
lemma continuous_offDiag (i : Fin 3) : Continuous fun X : Albert ↦ X.offDiag i := by
  have h := (continuous_apply i).comp
    (continuous_snd.comp CompactAlbertAlgebra.continuousLinearEquivProd.continuous)
  exact h.congr fun X ↦ by simp

/-- *A linear map that preserves squares and the trace is in `F₄`.*

Proof: it preserves products by polarization, and it is injective because the trace form
`T(X ∘ X)` is positive definite. -/
noncomputable def F4.ofSq (f : Albert →ₗ[ℝ] Albert) (hsq : ∀ X, f (X * X) = f X * f X)
    (htr : ∀ X, CompactAlbertAlgebra.trace (f X) = CompactAlbertAlgebra.trace X) : F4 :=
  ⟨LinearEquiv.ofInjectiveEndo f <| (injective_iff_map_eq_zero f).2 fun X hX ↦ by
    rw [← CompactAlbertAlgebra.trace_mul_self_eq_zero_iff, ← htr, hsq, hX, mul_zero, map_zero],
    mem_automorphismGroup_iff_map_mul.2 fun X Y ↦ by
      have h := hsq (X + Y)
      simp only [add_mul, mul_add, map_add, hsq X, hsq Y, mul_comm Y X,
        mul_comm (f Y) (f X)] at h
      have h2 : (2 : ℝ) • f (X * Y) = (2 : ℝ) • (f X * f Y) := by
        rw [← sub_eq_zero] at h ⊢
        rw [← h]
        module
      exact smul_right_injective _ two_ne_zero h2⟩

@[simp]
lemma F4.ofSq_smul (f : Albert →ₗ[ℝ] Albert) (hsq htr) (X : Albert) :
    F4.ofSq f hsq htr • X = f X := rfl

/-! ## The cyclic permutation of the coordinates -/

/-- The cyclic permutation of the three coordinates. -/
noncomputable def F4.shift : F4 :=
  F4.ofSq
    { toFun X := ⟨fun i ↦ X.diag (i + 1), fun i ↦ X.offDiag (i + 1)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (fun X ↦ by
      refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, CompactAlbertAlgebra.mul_self_diag,
          add_right_comm]
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, CompactAlbertAlgebra.mul_self_offDiag,
          add_right_comm])
    (fun X ↦ by simp [Fin.sum_univ_three]; ring)

/-- The cyclic permutation in coordinates. -/
lemma F4.shift_smul (X : Albert) :
    F4.shift • X = ⟨fun i ↦ X.diag (i + 1), fun i ↦ X.offDiag (i + 1)⟩ := rfl

/-! ## Diagonal automorphisms -/

/-- Three linear maps `A₀, A₁, A₂` of the octonions that preserve the norm and satisfy
$`\overline{A_{i+1}(x) A_{i+2}(y)} = A_i(\overline{xy})` give an element of `F₄`: it fixes the
diagonal and applies `Aᵢ` to the `i`-th octonion entry. -/
noncomputable def F4.diagonal (A : Fin 3 → DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal)
    (hN : ∀ i x, normSq (A i x) = normSq x)
    (hA : ∀ i x y, star (A (i + 1) x * A (i + 2) y) = A i (star (x * y))) : F4 :=
  F4.ofSq
    { toFun X := ⟨X.diag, fun i ↦ A i (X.offDiag i)⟩
      map_add' X Y := CompactAlbertAlgebra.ext rfl (funext fun i ↦ map_add (A i) _ _)
      map_smul' r X := CompactAlbertAlgebra.ext rfl (funext fun i ↦ map_smul (A i) r _) }
    (fun X ↦ by
      refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, CompactAlbertAlgebra.mul_self_diag, hN]
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, CompactAlbertAlgebra.mul_self_offDiag, hA,
          map_add, map_smul])
    (fun _ ↦ rfl)

/-- A diagonal automorphism in coordinates. -/
lemma F4.diagonal_smul (A) (hN) (hA) (X : Albert) :
    F4.diagonal A hN hA • X = ⟨X.diag, fun i ↦ A i (X.offDiag i)⟩ := rfl

open Classical in
/-- The direction of an octonion: `x / ‖x‖`, and `1` for `x = 0`. -/
noncomputable def octDir (x : DivisionOctonionReal) : DivisionOctonionReal :=
  if x = 0 then 1 else ‖x‖⁻¹ • x

/-- A direction has norm `1`. -/
lemma norm_octDir (x : DivisionOctonionReal) : ‖octDir x‖ = 1 := by
  unfold octDir
  split_ifs with h
  · exact norm_one
  · rw [norm_smul, _root_.norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- An octonion is its norm times its direction. -/
lemma norm_smul_octDir (x : DivisionOctonionReal) : ‖x‖ • octDir x = x := by
  unfold octDir
  split_ifs with h
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- A unit octonion is its own direction. -/
lemma octDir_of_norm {x : DivisionOctonionReal} (h : ‖x‖ = 1) : octDir x = x := by
  simpa [h] using norm_smul_octDir x

/-- The direction is continuous away from `0`. -/
lemma continuousOn_octDir : ContinuousOn octDir {0}ᶜ :=
  ContinuousOn.congr (f := fun x : DivisionOctonionReal ↦ ‖x‖⁻¹ • x)
    ((continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.2 hx).smul continuousOn_id)
    fun _ hx ↦ ite_eq_right hx

/-- A unit octonion has norm form `1`. -/
lemma normSq_of_norm {x : DivisionOctonionReal} (h : ‖x‖ = 1) : normSq x = 1 := by
  rw [← norm_sq_eq_normSq, h, one_pow]

/-- The three maps of the triality of a unit octonion `z`: `x ↦ z x`, `x ↦ x z` and
$`x \mapsto \bar z x \bar z`. -/
noncomputable def trialityMap (z : DivisionOctonionReal) :
    Fin 3 → DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal :=
  ![LinearMap.mulLeft ℝ z, LinearMap.mulRight ℝ z,
    LinearMap.mulRight ℝ (star z) ∘ₗ LinearMap.mulLeft ℝ (star z)]

/-- The first triality map is the left multiplication by `z`. -/
@[simp] lemma trialityMap_zero (z x) : trialityMap z 0 x = z * x := rfl

/-- The second triality map is the right multiplication by `z`. -/
@[simp] lemma trialityMap_one (z x) : trialityMap z 1 x = x * z := rfl

/-- The third triality map is $`x \mapsto \bar z x \bar z`. -/
@[simp] lemma trialityMap_two (z x) : trialityMap z 2 x = star z * x * star z := rfl

/-- The triality maps of a unit octonion preserve the norm form. -/
lemma normSq_trialityMap {z : DivisionOctonionReal} (hz : ‖z‖ = 1) (i : Fin 3) (x) :
    normSq (trialityMap z i x) = normSq x := by
  have h := normSq_of_norm hz
  fin_cases i <;> simp [normSq_mul, normSq_star, h]

/-- The triality relation, from the three Moufang identities. -/
lemma star_trialityMap_mul {z : DivisionOctonionReal} (hz : ‖z‖ = 1) (i : Fin 3) (x y) :
    star (trialityMap z (i + 1) x * trialityMap z (i + 2) y) = trialityMap z i (star (x * y)) := by
  have h := normSq_of_norm hz
  fin_cases i
  · change star (x * z * (star z * y * star z)) = z * star (x * y)
    rw [moufang_right, mul_mul_star_right, h, one_smul, star_mul, star_star]
  · change star (star z * x * star z * (z * y)) = star (x * y) * z
    rw [moufang_left, star_mul_mul_left, h, one_smul, star_mul, star_star]
  · change star (z * x * (y * z)) = star z * star (x * y) * star z
    rw [moufang_middle, star_mul, star_mul z, flexible]

/-- The triality element of a unit octonion `z`, with its three maps starting at the entry `k`; an
octonion that is not a unit is replaced by its direction. -/
noncomputable def F4.triality (k : Fin 3) (z : DivisionOctonionReal) : F4 :=
  F4.diagonal (fun i ↦ trialityMap (octDir z) (i - k))
    (fun i ↦ normSq_trialityMap (norm_octDir z) (i - k)) fun i x y ↦ by
      have h := star_trialityMap_mul (norm_octDir z) (i - k) x y
      rwa [sub_add_eq_add_sub, sub_add_eq_add_sub] at h

/-- A triality element in coordinates. -/
lemma F4.triality_smul (k : Fin 3) (z : DivisionOctonionReal) (X : Albert) :
    F4.triality k z • X =
      ⟨X.diag, fun i ↦ trialityMap (octDir z) (i - k) (X.offDiag i)⟩ := rfl

/-- The triality elements depend continuously on `z ≠ 0`. -/
lemma continuousOn_triality (k : Fin 3) : ContinuousOn (F4.triality k) {0}ᶜ := by
  refine continuousOn_F4_iff.2 fun X ↦ continuousOn_albert (fun i ↦ continuousOn_const)
    fun i ↦ ?_
  simp only [F4.triality_smul]
  have h := continuousOn_octDir
  have h' := (contDiff_star (n := 0)).continuous.comp_continuousOn h
  generalize i - k = j
  fin_cases j
  · exact h.mul continuousOn_const
  · exact continuousOn_const.mul h
  · exact (h'.mul continuousOn_const).mul h'

/-! ## Rotations -/

/-- The correction term in `mul_self_albertRot`. -/
private noncomputable def rotDefect (c s : ℝ) (X : Albert) : Albert :=
  let x := X.diag 1; let y := X.diag 2
  let a := X.offDiag 0; let b := X.offDiag 1; let d := X.offDiag 2
  ⟨![normSq b + normSq d,
      c ^ 2 * (x ^ 2 + normSq a) - 2 * c * s * (x + y) * a.fst.re + s ^ 2 * (y ^ 2 + normSq a),
      s ^ 2 * (x ^ 2 + normSq a) + 2 * c * s * (x + y) * a.fst.re + c ^ 2 * (y ^ 2 + normSq a)],
    ![(c * s * (x ^ 2 - y ^ 2)) • (1 : DivisionOctonionReal) + (c ^ 2 * (x + y)) • a
        - (s ^ 2 * (x + y)) • star a,
      s • (x • star d + a * b) + c • (y • b + star (d * a)),
      c • (x • d + star (a * b)) - s • (y • star b + d * a)]⟩

/-- Conjugation by the real matrix with the rows `(1, 0, 0)`, `(0, c, -s)` and `(0, s, c)`. -/
noncomputable def albertRot (c s : ℝ) : Albert →ₗ[ℝ] Albert where
  toFun X :=
    ⟨![X.diag 0,
        c ^ 2 * X.diag 1 - 2 * c * s * (X.offDiag 0).fst.re + s ^ 2 * X.diag 2,
        s ^ 2 * X.diag 1 + 2 * c * s * (X.offDiag 0).fst.re + c ^ 2 * X.diag 2],
      ![(c * s * (X.diag 1 - X.diag 2)) • (1 : DivisionOctonionReal) + c ^ 2 • X.offDiag 0
          - s ^ 2 • star (X.offDiag 0),
        s • star (X.offDiag 2) + c • X.offDiag 1,
        c • X.offDiag 2 - s • star (X.offDiag 1)]⟩
  map_add' X Y := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> simp <;> ring
    · fin_cases i <;> simp [star_add] <;> module
  map_smul' r X := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i <;> simp <;> ring
    · fin_cases i <;> simp [CayleyDickson.star_smul] <;> module

/-- The rotation in coordinates. -/
lemma albertRot_apply (c s : ℝ) (X : Albert) : albertRot c s X =
    ⟨![X.diag 0,
        c ^ 2 * X.diag 1 - 2 * c * s * (X.offDiag 0).fst.re + s ^ 2 * X.diag 2,
        s ^ 2 * X.diag 1 + 2 * c * s * (X.offDiag 0).fst.re + c ^ 2 * X.diag 2],
      ![(c * s * (X.diag 1 - X.diag 2)) • (1 : DivisionOctonionReal) + c ^ 2 • X.offDiag 0
          - s ^ 2 • star (X.offDiag 0),
        s • star (X.offDiag 2) + c • X.offDiag 1,
        c • X.offDiag 2 - s • star (X.offDiag 1)]⟩ := rfl

/-- The diagonal of the square of a rotated matrix, up to `rotDefect`. -/
private lemma mul_self_albertRot_diag (c s : ℝ) (X : Albert) :
    (albertRot c s X * albertRot c s X).diag =
      (albertRot c s (X * X) + (c ^ 2 + s ^ 2 - 1) • rotDefect c s X).diag := by
  ext i
  rw [CompactAlbertAlgebra.mul_self_diag]
  fin_cases i <;>
    simp [albertRot_apply, rotDefect, CompactAlbertAlgebra.mul_self_diag,
      CompactAlbertAlgebra.mul_self_offDiag, -CompactAlbertAlgebra.mul_diag,
      -CompactAlbertAlgebra.mul_offDiag, normSq_def, Quaternion.normSq_def'] <;> ring

/-- The entry `0` of the square of a rotated matrix, up to `rotDefect`. -/
private lemma mul_self_albertRot_offDiag_zero (c s : ℝ) (X : Albert) :
    (albertRot c s X * albertRot c s X).offDiag 0 =
      (albertRot c s (X * X) + (c ^ 2 + s ^ 2 - 1) • rotDefect c s X).offDiag 0 := by
  rw [CompactAlbertAlgebra.mul_self_offDiag]
  ext <;>
    simp [albertRot_apply, rotDefect, CompactAlbertAlgebra.mul_self_diag,
      CompactAlbertAlgebra.mul_self_offDiag, -CompactAlbertAlgebra.mul_diag,
      -CompactAlbertAlgebra.mul_offDiag, normSq_def, Quaternion.normSq_def'] <;> ring

/-- The conjugate of an octonion in terms of its real part. -/
private lemma star_eq_re (a : DivisionOctonionReal) :
    star a = (2 * a.fst.re) • (1 : DivisionOctonionReal) - a := by
  rw [star_eq_trace_smul_one_sub, trace_apply]

/-- The entry `1` of the square of a rotated matrix, up to `rotDefect`. -/
private lemma mul_self_albertRot_offDiag_one (c s : ℝ) (X : Albert) :
    (albertRot c s X * albertRot c s X).offDiag 1 =
      (albertRot c s (X * X) + (c ^ 2 + s ^ 2 - 1) • rotDefect c s X).offDiag 1 := by
  obtain ⟨x, a⟩ := X
  rw [CompactAlbertAlgebra.mul_self_offDiag]
  simp only [albertRot_apply, rotDefect, CompactAlbertAlgebra.mul_self_diag,
    CompactAlbertAlgebra.mul_self_offDiag, CompactAlbertAlgebra.add_offDiag,
    CompactAlbertAlgebra.smul_offDiag, Pi.add_apply, Pi.smul_apply, Fin.reduceAdd, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [star_eq_re (a 0), sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, star_sub, star_add, CayleyDickson.star_smul, star_mul, star_star]
  module

/-- The entry `2` of the square of a rotated matrix, up to `rotDefect`. -/
private lemma mul_self_albertRot_offDiag_two (c s : ℝ) (X : Albert) :
    (albertRot c s X * albertRot c s X).offDiag 2 =
      (albertRot c s (X * X) + (c ^ 2 + s ^ 2 - 1) • rotDefect c s X).offDiag 2 := by
  obtain ⟨x, a⟩ := X
  rw [CompactAlbertAlgebra.mul_self_offDiag]
  simp only [albertRot_apply, rotDefect, CompactAlbertAlgebra.mul_self_diag,
    CompactAlbertAlgebra.mul_self_offDiag, CompactAlbertAlgebra.add_offDiag,
    CompactAlbertAlgebra.smul_offDiag, Pi.add_apply, Pi.smul_apply, Fin.reduceAdd, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [star_eq_re (a 0), sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, star_sub, star_add, CayleyDickson.star_smul, star_mul, star_star]
  module

/-- A rotation preserves squares: a computation in coordinates, in which the two sides differ by a
multiple of `c² + s² - 1`. -/
lemma mul_self_albertRot {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (X : Albert) :
    albertRot c s (X * X) = albertRot c s X * albertRot c s X := by
  have H : albertRot c s X * albertRot c s X =
      albertRot c s (X * X) + (c ^ 2 + s ^ 2 - 1) • rotDefect c s X := by
    refine CompactAlbertAlgebra.ext (mul_self_albertRot_diag c s X) (funext fun i ↦ ?_)
    fin_cases i
    exacts [mul_self_albertRot_offDiag_zero c s X, mul_self_albertRot_offDiag_one c s X,
      mul_self_albertRot_offDiag_two c s X]
  rw [H, h, sub_self, zero_smul, add_zero]

/-- The rotation by the angle `θ` in the last two coordinates, as an element of `F₄`. -/
noncomputable def F4.rot (θ : ℝ) : F4 :=
  F4.ofSq (albertRot (Real.cos θ) (Real.sin θ)) (mul_self_albertRot (Real.cos_sq_add_sin_sq θ))
    fun X ↦ by
      simp only [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three, albertRot_apply]
      simp
      linear_combination (X.diag 1 + X.diag 2) * Real.cos_sq_add_sin_sq θ

/-- The rotation `F4.rot θ` acts as `albertRot`. -/
lemma F4.rot_smul (θ : ℝ) (X : Albert) :
    F4.rot θ • X = albertRot (Real.cos θ) (Real.sin θ) X := rfl

/-- The rotations depend continuously on the angle. -/
lemma continuous_rot : Continuous F4.rot := by
  rw [← continuousOn_univ]
  refine continuousOn_F4_iff.2 fun X ↦ ?_
  rw [continuousOn_univ]
  have hc := Real.continuous_cos
  have hs := Real.continuous_sin
  rw [← continuousOn_univ]
  refine continuousOn_albert (fun i ↦ ?_) (fun i ↦ ?_) <;>
    simp only [F4.rot_smul, albertRot_apply, continuousOn_univ] <;>
    fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

end AtlasOfSpheres
