import AtlasOfSpheres.Theory.Groups.AlbertAutomorphisms

/-!
# A cube root of a unit octonion

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

A unit octonion is `z = cos t + sin t · n` with an imaginary unit `n`, and `cos (t/3) + sin (t/3)
· n` is a cube root (`octCbrt_mul_mul`). It depends continuously on `z` away from `±1`
(`continuousOn_octCbrt`). The cube comes in because the products of triality elements that fix the
entry `1` at one place and stay in the subalgebra of one octonion `v` send `1` to a power of `v³` at
the next place (`F4.twist` in `CayleyPlane.lean`).

## Generality

The formula holds in any algebra in which `n² = -1`; it is stated for the octonions, the only use.

## References

De Moivre's formula; the proof follows no source.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson
open scoped Quaternion

/-- The angle of an octonion `z = cos t + sin t · n` of norm `1`. -/
noncomputable def octAngle (z : DivisionOctonionReal) : ℝ := Real.arccos z.fst.re

/-- A cube root of a unit octonion `z = cos t + sin t · n`: `cos (t/3) + sin (t/3) · n`, and `z`
itself for `z = ±1`. -/
noncomputable def octCbrt (z : DivisionOctonionReal) : DivisionOctonionReal :=
  if Real.sin (octAngle z) = 0 then z else
    Real.cos (octAngle z / 3) • (1 : DivisionOctonionReal) +
      (Real.sin (octAngle z / 3) / Real.sin (octAngle z)) • (z - z.fst.re • 1)

/-- The real part of an octonion of norm `1` lies in `[-1, 1]`. -/
lemma re_sq_le_one {z : DivisionOctonionReal} (hz : ‖z‖ = 1) : z.fst.re ^ 2 ≤ 1 := by
  have h := normSq_of_norm hz
  rw [normSq_def, Quaternion.normSq_def'] at h
  nlinarith [Quaternion.normSq_nonneg (a := z.snd), sq_nonneg z.fst.imI, sq_nonneg z.fst.imJ,
    sq_nonneg z.fst.imK]

/-- The square of the imaginary part of a unit octonion. -/
lemma sub_re_mul_self {z : DivisionOctonionReal} (hz : ‖z‖ = 1) :
    (z - z.fst.re • (1 : DivisionOctonionReal)) * (z - z.fst.re • 1) =
      (z.fst.re ^ 2 - 1) • (1 : DivisionOctonionReal) := by
  have h := mul_self z
  rw [normSq_of_norm hz, trace_apply] at h
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- A unit octonion with real part `±1` is its own cube, since it is `±1`. -/
private lemma mul_self_mul_self_of_re_sq {z : DivisionOctonionReal} (hz : ‖z‖ = 1)
    (h1 : z.fst.re ^ 2 = 1) : z * z * z = z := by
  have hw := sub_re_mul_self hz
  rw [h1, sub_self, zero_smul] at hw
  have h0 : z - z.fst.re • (1 : DivisionOctonionReal) = 0 := by
    have h := congrArg normSq hw
    rw [normSq_mul, map_zero, mul_self_eq_zero] at h
    exact normSq_eq_zero.1 h
  rw [sub_eq_zero] at h0
  have hr (r : ℝ) (h : r ^ 2 = 1) : r • (1 : DivisionOctonionReal) * r • 1 * r • 1 = r • 1 := by
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    congr 1
    linear_combination r * h
  rw [h0]
  exact hr _ h1

/-- **The cube of `octCbrt z` is `z`**, for a unit octonion `z`.

Proof: the imaginary part `w` of `z = cos t + w` has `w² = -sin² t`, so `1` and `w` multiply like
complex numbers, and the formulas for `cos 3x` and `sin 3x` apply. If `sin t = 0`, then `z = ±1`. -/
lemma octCbrt_mul_mul {z : DivisionOctonionReal} (hz : ‖z‖ = 1) :
    octCbrt z * octCbrt z * octCbrt z = z := by
  have hre := re_sq_le_one hz
  have hw := sub_re_mul_self hz
  have hcos : Real.cos (octAngle z) = z.fst.re :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsq := Real.sin_sq_add_cos_sq (octAngle z)
  unfold octCbrt
  split_ifs with hs
  · rw [hs, hcos] at hsq
    exact mul_self_mul_self_of_re_sq hz (by linarith)
  · set w := z - z.fst.re • (1 : DivisionOctonionReal) with hwdef
    have hz' : z = Real.cos (octAngle z) • (1 : DivisionOctonionReal) + w := by
      rw [hcos, hwdef]; abel
    have h3 : 3 * (octAngle z / 3) = octAngle z := by ring
    have hc3 := Real.cos_three_mul (octAngle z / 3)
    have hs3 := Real.sin_three_mul (octAngle z / 3)
    have hsq3 := Real.sin_sq_add_cos_sq (octAngle z / 3)
    rw [h3] at hc3 hs3
    rw [show z.fst.re ^ 2 - 1 = -Real.sin (octAngle z) ^ 2 by rw [← hcos]; linarith] at hw
    generalize Real.cos (octAngle z / 3) = c at *
    generalize Real.sin (octAngle z / 3) = s at *
    generalize Real.sin (octAngle z) = S at *
    generalize Real.cos (octAngle z) = C at *
    conv_rhs => rw [hz']
    have hk : s / S * S = s := div_mul_cancel₀ _ hs
    generalize s / S = k at *
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hw,
      smul_add, smul_smul]
    have e1 : c * c * c + -(3 * c * k ^ 2 * S ^ 2) = C := by
      rw [hc3]; linear_combination (-3 * c * (k * S + s)) * hk - 3 * c * hsq3
    have e2 : 3 * c ^ 2 * k - k ^ 3 * S ^ 2 = 1 := by
      have : (3 * c ^ 2 * k - k ^ 3 * S ^ 2) * S = 1 * S := by
        rw [one_mul]
        nth_rewrite 3 [hs3]
        linear_combination (3 * c ^ 2 - (k * S) ^ 2 - k * S * s - s ^ 2) * hk + 3 * s * hsq3
      exact mul_right_cancel₀ hs this
    trans (c * c * c + -(3 * c * k ^ 2 * S ^ 2)) • (1 : DivisionOctonionReal) +
      (3 * c ^ 2 * k - k ^ 3 * S ^ 2) • w
    · module
    · rw [e1, e2, one_smul]

/-- The cube root of a unit octonion is a unit, since the norm is multiplicative. -/
lemma norm_octCbrt {z : DivisionOctonionReal} (hz : ‖z‖ = 1) : ‖octCbrt z‖ = 1 := by
  have h := congrArg norm (octCbrt_mul_mul hz)
  rw [norm_mul, norm_mul, hz] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 3) (by norm_num)).1 (by linarith)

/-- The real part of an octonion is continuous. -/
lemma continuous_octRe : Continuous fun z : DivisionOctonionReal ↦ z.fst.re :=
  Quaternion.continuous_re.comp
    (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℍ[ℝ] ℍ[ℝ]).comp
      (linearIsometryEquivWithLp ℝ ℍ[ℝ]).continuous))

/-- The angle of an octonion is continuous. -/
lemma continuous_octAngle : Continuous octAngle := Real.continuous_arccos.comp continuous_octRe

/-- The cube root is continuous away from the real octonions. -/
lemma continuousOn_octCbrt : ContinuousOn octCbrt {z | Real.sin (octAngle z) ≠ 0} := by
  have ha3 : Continuous fun z ↦ octAngle z / 3 := continuous_octAngle.div_const 3
  refine ContinuousOn.congr (f := fun z ↦ Real.cos (octAngle z / 3) • (1 : DivisionOctonionReal) +
      (Real.sin (octAngle z / 3) / Real.sin (octAngle z)) • (z - z.fst.re • 1)) ?_
    fun z hz ↦ ite_eq_right hz
  exact ((Real.continuous_cos.comp ha3).smul continuous_const).continuousOn.add
    (((Real.continuous_sin.comp ha3).continuousOn.div
      (Real.continuous_sin.comp continuous_octAngle).continuousOn fun z hz ↦ hz).smul
      (continuous_id.sub (continuous_octRe.smul continuous_const)).continuousOn)

end AtlasOfSpheres
