import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

/-!
# The Hopf fibration of a normed multiplication

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Let `V` be a finite-dimensional real inner product space with a bilinear multiplication `m` that
satisfies `‖m a b‖ = ‖a‖ ‖b‖`, such as `ℂ`, `ℍ` or the octonions; no associativity is assumed. The
Hopf map `(a, b) ↦ (2 m a b, ‖a‖² - ‖b‖²)` from the unit sphere of `V × V` to the unit sphere of
`V × ℝ` is locally trivial with fibre the unit sphere of `V`
(`NormedMul.exists_trivialization`): away from the point `(0, -1)` the direction of `a` is a
coordinate of the fibre, since `b` is then the solution of a linear equation, and away from
`(0, 1)` the direction of `b` is one. So it is a Serre fibration
(`NormedMul.mem_serreFibrations_hopf`).
-/

noncomputable section

open Metric WithLp TauCeti Set

namespace AtlasOfSpheres

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A bilinear multiplication on `V` with `‖a b‖ = ‖a‖ ‖b‖`. -/
structure NormedMul (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The multiplication. -/
  mul : V →L[ℝ] V →L[ℝ] V
  norm_mul a b : ‖mul a b‖ = ‖a‖ * ‖b‖

namespace NormedMul

/-- The opposite multiplication. -/
def flip (m : NormedMul V) : NormedMul V where
  mul := m.mul.flip
  norm_mul a b := by rw [ContinuousLinearMap.flip_apply, m.norm_mul, mul_comm]

/-- The unit sphere of `V × V`, the total space of the Hopf fibration. -/
abbrev Total (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type :=
  sphere (0 : WithLp 2 (V × V)) 1

/-- The unit sphere of `V × ℝ`, its base. -/
abbrev Base (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type :=
  sphere (0 : WithLp 2 (V × ℝ)) 1

/-- A point `(a, b)` of the total space has `‖a‖² + ‖b‖² = 1`. -/
lemma total_norm (p : Total V) : ‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p.val
  rw [norm_eq_of_mem_sphere p] at h
  linarith

/-- A point `(z, t)` of the base has `‖z‖² + t² = 1`. -/
lemma base_norm (q : Base V) : ‖q.val.fst‖ ^ 2 + q.val.snd ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 q.val
  rw [norm_eq_of_mem_sphere q, Real.norm_eq_abs, sq_abs] at h
  linarith

omit [InnerProductSpace ℝ V] in
/-- `(a, b)` lies on the unit sphere of `V × F` when `‖a‖² + ‖b‖² = 1`. -/
lemma mem_sphere_prod {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a : V} {b : F}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : toLp 2 (a, b) ∈ sphere (0 : WithLp 2 (V × F)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2]
  simpa using h

variable (m : NormedMul V)

/-- The Hopf map `(a, b) ↦ (2 m a b, s (‖a‖² - ‖b‖²))`, for a sign `s`. -/
def hopf (s : ℝ) (hs : s ^ 2 = 1) (p : Total V) : Base V :=
  ⟨toLp 2 ((2 : ℝ) • m.mul p.val.fst p.val.snd, s * (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2)), by
    refine mem_sphere_prod ?_
    have h := total_norm p
    rw [norm_smul, m.norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_two, mul_pow _ _ 2,
      mul_pow s, hs]
    linear_combination (‖p.val.fst‖ ^ 2 + ‖p.val.snd‖ ^ 2 + 1) * h⟩

/-- The first component of the Hopf map is `2 a b`. -/
@[simp] lemma hopf_fst (s : ℝ) (hs : s ^ 2 = 1) (p : Total V) :
    (m.hopf s hs p).val.fst = (2 : ℝ) • m.mul p.val.fst p.val.snd := rfl

/-- The second component of the Hopf map is `s (‖a‖² - ‖b‖²)`. -/
@[simp] lemma hopf_snd (s : ℝ) (hs : s ^ 2 = 1) (p : Total V) :
    (m.hopf s hs p).val.snd = s * (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2) := rfl

omit [InnerProductSpace ℝ V] in
/-- The first component of a point of the unit sphere of `V × F` is continuous in the point. -/
lemma continuous_fst_val {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Continuous fun p : sphere (0 : WithLp 2 (V × F)) 1 ↦ p.val.fst :=
  (WithLp.prod_continuous_ofLp 2 V F).fst.comp continuous_subtypeVal

omit [InnerProductSpace ℝ V] in
/-- The second component of a point of the unit sphere of `V × F` is continuous in the point. -/
lemma continuous_snd_val {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Continuous fun p : sphere (0 : WithLp 2 (V × F)) 1 ↦ p.val.snd :=
  (WithLp.prod_continuous_ofLp 2 V F).snd.comp continuous_subtypeVal

/-- The Hopf map is continuous. -/
lemma continuous_hopf (s : ℝ) (hs : s ^ 2 = 1) : Continuous (m.hopf s hs) := by
  refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 V ℝ).comp (.prodMk ?_ ?_)) _
  · exact ((m.mul.continuous.comp continuous_fst_val).clm_apply continuous_snd_val).const_smul _
  · have h₁ := continuous_fst_val (V := V) (F := V)
    have h₂ := continuous_snd_val (V := V) (F := V)
    fun_prop

/-! ### The chart away from a pole -/

section Chart

variable [FiniteDimensional ℝ V]

/-- Multiplication by a unit vector, as an isometry of `V`. -/
def isometry (u : sphere (0 : V) 1) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (m.mul u).toLinearMap
      norm_map' := fun b ↦ by
        simpa using (m.norm_mul u b).trans (by rw [norm_eq_of_mem_sphere u, one_mul]) } rfl

/-- The isometry of a unit vector `u` is `b ↦ u b`. -/
lemma isometry_apply (u : sphere (0 : V) 1) (b : V) : m.isometry u b = m.mul u b := rfl

/-- The inverse of the isometry of `u` is the adjoint of `b ↦ u b`. -/
lemma isometry_symm_eq (u : sphere (0 : V) 1) (z : V) :
    (m.isometry u).symm z = ContinuousLinearMap.adjoint (m.mul u) z := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← (m.isometry u).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, isometry_apply]

/-- The inverse isometry `(z, u) ↦ u⁻¹ z` is continuous in both. -/
lemma continuous_isometry_symm :
    Continuous fun x : V × sphere (0 : V) 1 ↦ (m.isometry x.2).symm x.1 := by
  simp_rw [isometry_symm_eq]
  exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).continuous.comp
    (m.mul.continuous.comp (continuous_subtypeVal.comp continuous_snd))).clm_apply continuous_fst

/-- The vector `(a, b)` over `(z, t)` whose first component has the direction `u`. -/
def chartInv (s : ℝ) (x : Base V × sphere (0 : V) 1) : WithLp 2 (V × V) :=
  toLp 2 (√((1 + s * x.1.val.snd) / 2) • (x.2 : V),
    (2 * √((1 + s * x.1.val.snd) / 2))⁻¹ • (m.isometry x.2).symm x.1.val.fst)

variable {s : ℝ} (hs : s ^ 2 = 1)
include hs

omit [FiniteDimensional ℝ V] in
/-- Where `1 + s t ≠ 0`, the radius `√((1 + s t) / 2)` of the chart is positive and squares to
`(1 + s t) / 2`. -/
lemma radius_sq {q : Base V} (hq : 1 + s * q.val.snd ≠ 0) :
    0 < √((1 + s * q.val.snd) / 2) ∧
      √((1 + s * q.val.snd) / 2) ^ 2 = (1 + s * q.val.snd) / 2 := by
  have h := base_norm q
  have h1 : (s * q.val.snd) ^ 2 ≤ 1 := by rw [mul_pow, hs]; nlinarith [sq_nonneg ‖q.val.fst‖]
  have h2 : 0 ≤ 1 + s * q.val.snd := by nlinarith [abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)]
  have h3 : 0 < (1 + s * q.val.snd) / 2 := by positivity
  exact ⟨Real.sqrt_pos.2 h3, Real.sq_sqrt h3.le⟩

/-- Where `1 + s t ≠ 0`, `chartInv` lands on the unit sphere of `V × V`. -/
lemma chartInv_mem {x : Base V × sphere (0 : V) 1} (hx : 1 + s * x.1.val.snd ≠ 0) :
    m.chartInv s x ∈ sphere (0 : WithLp 2 (V × V)) 1 := by
  obtain ⟨h0, h1⟩ := radius_sq hs hx
  refine mem_sphere_prod ?_
  have hb := base_norm x.1
  rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere x.2, mul_one,
    Real.norm_eq_abs, sq_abs, h1, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, h1]
  field_simp
  linear_combination hb + x.1.val.snd ^ 2 * hs

/-- The point of the total space with given image and direction of the first component. -/
def chartInvFun (e : sphere (0 : WithLp 2 (V × V)) 1) (x : Base V × sphere (0 : V) 1) : Total V :=
  if hx : 1 + s * x.1.val.snd ≠ 0 then ⟨m.chartInv s x, m.chartInv_mem hs hx⟩ else e

/-- Where `1 + s t ≠ 0`, `chartInvFun` is `chartInv`. -/
lemma chartInvFun_val (e : sphere (0 : WithLp 2 (V × V)) 1) {x : Base V × sphere (0 : V) 1}
    (hx : 1 + s * x.1.val.snd ≠ 0) : (m.chartInvFun hs e x).val = m.chartInv s x := by
  rw [chartInvFun, dite_eq_left hx]

omit [FiniteDimensional ℝ V] in
/-- The image of `(a, b)` lies where the chart is defined exactly when `a ≠ 0`. -/
lemma fst_ne_zero_iff (p : Total V) :
    1 + s * (m.hopf s hs p).val.snd ≠ 0 ↔ p.val.fst ≠ 0 := by
  have h := total_norm p
  rw [hopf_snd, ← mul_assoc, ← sq, hs, not_iff_not, ← norm_eq_zero (a := p.val.fst),
    ← sq_eq_zero_iff (a := ‖p.val.fst‖)]
  constructor <;> intro h' <;> linarith

/-- **The chart.** Where `1 + s t ≠ 0`, the direction of the first component trivializes the Hopf
map. -/
def chart (e : Total V) (e' : sphere (0 : V) 1) :
    Bundle.Trivialization (sphere (0 : V) 1) (m.hopf s hs) where
  toFun p := (m.hopf s hs p, sphereDirection e' p.val.fst)
  invFun := m.chartInvFun hs e
  source := {p | 1 + s * (m.hopf s hs p).val.snd ≠ 0}
  target := {x | 1 + s * x.1.val.snd ≠ 0}
  map_source' p hp := hp
  map_target' x hx := by
    have hx' : 1 + s * x.1.val.snd ≠ 0 := hx
    obtain ⟨h0, h1⟩ := radius_sq hs hx'
    change 1 + s * (m.hopf s hs _).val.snd ≠ 0
    rw [fst_ne_zero_iff, chartInvFun_val _ _ _ hx']
    exact smul_ne_zero h0.ne' (ne_zero_of_mem_unit_sphere x.2)
  left_inv' p hp := by
    have hp' : 1 + s * (m.hopf s hs p).val.snd ≠ 0 := hp
    have ha := (m.fst_ne_zero_iff hs p).1 hp'
    have hn := total_norm p
    have hr : √((1 + s * (m.hopf s hs p).val.snd) / 2) = ‖p.val.fst‖ := by
      rw [hopf_snd, ← mul_assoc, ← sq, hs, show (1 + 1 * (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2)) / 2 =
        ‖p.val.fst‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
    refine Subtype.ext ((m.chartInvFun_val hs e (x := (_, _)) hp').trans ?_)
    have h1 := norm_smul_sphereDirection e' p.val.fst
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change √((1 + s * (m.hopf s hs p).val.snd) / 2) • (sphereDirection e' p.val.fst : V) =
        p.val.fst
      rw [hr, h1]
    · change (2 * √((1 + s * (m.hopf s hs p).val.snd) / 2))⁻¹ •
        (m.isometry (sphereDirection e' p.val.fst)).symm ((2 : ℝ) • m.mul p.val.fst p.val.snd) =
          p.val.snd
      rw [hr, ← LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_eq, isometry_apply]
      have h2 : m.mul p.val.fst p.val.snd =
          ‖p.val.fst‖ • m.mul (sphereDirection e' p.val.fst) p.val.snd := by
        rw [← smul_apply, ← map_smul, h1]
      have : ‖p.val.fst‖ ≠ 0 := norm_ne_zero_iff.2 ha
      rw [h2, smul_smul, smul_smul,
        show (2 * ‖p.val.fst‖)⁻¹ * 2 * ‖p.val.fst‖ = 1 by field_simp, one_smul]
  right_inv' x hx := by
    have hx' : 1 + s * x.1.val.snd ≠ 0 := hx
    obtain ⟨h0, h1⟩ := radius_sq hs hx'
    have hv := m.chartInvFun_val hs e hx'
    have hfst : (m.chartInvFun hs e x).val.fst = √((1 + s * x.1.val.snd) / 2) • (x.2 : V) := by
      rw [hv]; rfl
    have hsnd : (m.chartInvFun hs e x).val.snd =
        (2 * √((1 + s * x.1.val.snd) / 2))⁻¹ • (m.isometry x.2).symm x.1.val.fst := by
      rw [hv]; rfl
    have hn := total_norm (m.chartInvFun hs e x)
    have hf2 : ‖(m.chartInvFun hs e x).val.fst‖ ^ 2 = (1 + s * x.1.val.snd) / 2 := by
      rw [hfst, norm_smul, norm_eq_of_mem_sphere x.2, mul_one, Real.norm_eq_abs, sq_abs, h1]
    refine Prod.ext (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))) ?_
    · change (2 : ℝ) • m.mul (m.chartInvFun hs e x).val.fst (m.chartInvFun hs e x).val.snd =
        x.1.val.fst
      rw [hfst, hsnd, map_smul, map_smul, smul_apply, ← isometry_apply,
        LinearIsometryEquiv.apply_symm_apply, smul_smul, smul_smul,
        show 2 * (2 * √((1 + s * x.1.val.snd) / 2))⁻¹ * √((1 + s * x.1.val.snd) / 2) = 1 by
          field_simp, one_smul]
    · change s * (‖(m.chartInvFun hs e x).val.fst‖ ^ 2 - ‖(m.chartInvFun hs e x).val.snd‖ ^ 2) =
        x.1.val.snd
      rw [show ‖(m.chartInvFun hs e x).val.snd‖ ^ 2 = 1 - ‖(m.chartInvFun hs e x).val.fst‖ ^ 2 by
        linarith, hf2]
      linear_combination x.1.val.snd * hs
    · change sphereDirection e' (m.chartInvFun hs e x).val.fst = x.2
      rw [hfst, sphereDirection_smul_of_pos _ h0]
  open_source := isOpen_ne_fun (continuous_const.add (continuous_const.mul
    (continuous_snd_val.comp (m.continuous_hopf s hs)))) continuous_const
  open_target := isOpen_ne_fun (continuous_const.add (continuous_const.mul
    (continuous_snd_val.comp continuous_fst))) continuous_const
  continuousOn_toFun := (m.continuous_hopf s hs).continuousOn.prodMk fun p hp ↦
    (ContinuousAt.comp (f := fun p : Total V ↦ p.val.fst)
      (continuousAt_sphereDirection e' ((m.fst_ne_zero_iff hs p).1 hp))
      continuous_fst_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := m.chartInv s) ?_ fun x hx ↦ m.chartInvFun_val hs e hx
    have hc : Continuous fun x : Base V × sphere (0 : V) 1 ↦ √((1 + s * x.1.val.snd) / 2) :=
      Real.continuous_sqrt.comp ((continuous_const.add (continuous_const.mul
        (continuous_snd_val.comp continuous_fst))).div_const _)
    refine (WithLp.prod_continuous_toLp 2 V V).comp_continuousOn (.prodMk ?_ ?_)
    · exact (hc.smul (continuous_subtypeVal.comp continuous_snd)).continuousOn
    · refine ContinuousOn.smul ((continuous_const.mul hc).continuousOn.inv₀ fun x hx ↦ ?_) ?_
      · exact mul_ne_zero two_ne_zero (radius_sq hs hx).1.ne'
      · exact (m.continuous_isometry_symm.comp ((continuous_fst_val.comp continuous_fst).prodMk
          continuous_snd)).continuousOn
  baseSet := {q | 1 + s * q.val.snd ≠ 0}
  open_baseSet := isOpen_ne_fun (continuous_const.add (continuous_const.mul
    continuous_snd_val)) continuous_const
  source_eq := rfl
  target_eq := by ext; simp
  proj_toFun p hp := rfl

end Chart

/-- Exchanging the two components. -/
def swap : Total V ≃ₜ Total V where
  toFun p := ⟨toLp 2 (p.val.snd, p.val.fst), mem_sphere_prod (by linarith [total_norm p])⟩
  invFun p := ⟨toLp 2 (p.val.snd, p.val.fst), mem_sphere_prod (by linarith [total_norm p])⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((WithLp.prod_continuous_toLp 2 V V).comp
    (continuous_snd_val.prodMk continuous_fst_val)).subtype_mk _
  continuous_invFun := ((WithLp.prod_continuous_toLp 2 V V).comp
    (continuous_snd_val.prodMk continuous_fst_val)).subtype_mk _

/-- **The Hopf map of a normed multiplication is locally trivial.** -/
theorem exists_trivialization [FiniteDimensional ℝ V] [Nontrivial V] (q : Base V) :
    ∃ e : Bundle.Trivialization (sphere (0 : V) 1) (m.hopf 1 (one_pow 2)), q ∈ e.baseSet := by
  obtain ⟨e'⟩ := (NormedSpace.sphere_nonempty (x := (0 : V)) (r := 1)).2 zero_le_one |>.coe_sort
  let e : Total V := ⟨toLp 2 ((e' : V), (0 : V)), mem_sphere_prod (by simp)⟩
  by_cases hq : 1 + 1 * q.val.snd ≠ 0
  · exact ⟨m.chart (one_pow 2) e e', hq⟩
  · have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    refine ⟨(m.flip.chart h1 e e').compHomeomorphOfEq swap fun p ↦ ?_, ?_⟩
    · refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))
      change -1 * (‖p.val.snd‖ ^ 2 - ‖p.val.fst‖ ^ 2) = 1 * (‖p.val.fst‖ ^ 2 - ‖p.val.snd‖ ^ 2)
      ring
    · change 1 + -1 * q.val.snd ≠ 0
      intro h
      push Not at hq
      linarith

/-- The Hopf map as a morphism of spaces. -/
def hopfHom : TopCat.of (Total V) ⟶ TopCat.of (Base V) :=
  TopCat.ofHom ⟨m.hopf 1 (one_pow 2), m.continuous_hopf 1 (one_pow 2)⟩

/-- **The Hopf map of a normed multiplication is a Serre fibration.** -/
theorem mem_serreFibrations_hopf [FiniteDimensional ℝ V] [Nontrivial V] :
    TopCat.serreFibrations m.hopfHom :=
  TopCat.mem_serreFibrations_of_exists_trivialization m.exists_trivialization

end NormedMul

end AtlasOfSpheres
