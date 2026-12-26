import AtlasOfSpheres.Theory.Groups.CayleyPlaneConnectivity
import AtlasOfSpheres.Theory.Groups.OrbitStep
import AtlasOfSpheres.Theory.Groups.G2PiFive

/-!
# The homotopy groups of `F₄` in degrees one to five

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`πᵢ(F₄) ≅ πᵢ(G₂)` for `1 ≤ i ≤ 5` (`nonempty_f4Pi_addEquiv_g2Pi`), so `π₃(F₄) ≅ ℤ` and the other
four groups vanish. The proof goes down a chain of stabilizers in `F₄`, each acting transitively
on a `6`-connected space:

```
| Group | acts on | orbit of |
|---|---|---|
| `F₄` | the Cayley plane `𝕆P²` | `E₀` |
| the stabilizer of `E₀` | the line `x₀ = 0`, an `S⁸` | `E₁` |
| the stabilizer of `E₀`, `E₁` | the unit octonions at the place `0`, an `S⁷` | `1` |
| the stabilizer of `E₀`, `E₁`, `F₀(1)` | the unit octonions at the place `1`, an `S⁷` | `1` |
```

What is left at the end is `G₂`, acting entry by entry (`f4Stab₄Homeomorph`). The groups in between
are `Spin(9)`, `Spin(8)` and `Spin(7)`, which the proof does not need to know and does not show.

## Main results

* `nonempty_pi_f4Stab₁` to `nonempty_pi_f4Stab₄`: the four steps.
* `f4Stab₄Homeomorph`: the last stabilizer is `G₂`.
* `nonempty_f4Pi_addEquiv_g2Pi`: `πᵢ(F₄) ≅ πᵢ(G₂)` for `1 ≤ i ≤ 5`.
* `f4Pi_one` to `f4Pi_five`: the values.

## Generality

The range is that of the chain: the two `S⁷` are `6`-connected and no more. `π₆` is not reached
(`π₆(F₄) = 0`, but `π₆(G₂) ≅ ℤ/3`).

## References

* M. Mimura, _The homotopy groups of Lie groups of low rank_, J. Math. Kyoto Univ. 6 (1967),
  131–176: the values in its table (not read for this file; the atlas cites it). The proof here
  does not follow a source.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson MulAction Metric Set Topology
open scoped Quaternion Topology.Homotopy

/-! ## The chain of stabilizers -/

/-- The stabilizer of `E₀` in `F₄`. -/
noncomputable abbrev f4Stab₁ : Subgroup F4 := ⊤ ⊓ stabilizer F4 albE0

/-- The stabilizer of `E₀` and `E₁`. -/
noncomputable abbrev f4Stab₂ : Subgroup F4 := f4Stab₁ ⊓ stabilizer F4 albE1

/-- The stabilizer of `E₀`, `E₁` and the entry `1` at the place `0`. -/
noncomputable abbrev f4Stab₃ : Subgroup F4 := f4Stab₂ ⊓ stabilizer F4 (albF0 1)

/-- The stabilizer of `E₀`, `E₁` and the entries `1` at the places `0` and `1`. -/
noncomputable abbrev f4Stab₄ : Subgroup F4 := f4Stab₃ ⊓ stabilizer F4 (albF1 1)

/-- The first stabilizer fixes `E₀`. -/
lemma smul_albE0 {g : F4} (h : g ∈ f4Stab₁) : g • albE0 = albE0 := h.2

/-- The second stabilizer fixes `E₁`. -/
lemma smul_albE1 {g : F4} (h : g ∈ f4Stab₂) : g • albE1 = albE1 := h.2

/-! ### Products with the frame -/

/-- The trace form with `E₀` is the first diagonal entry. -/
lemma trace_albE0_mul (X : Albert) : CompactAlbertAlgebra.trace (albE0 * X) = X.diag 0 := by
  rw [CompactAlbertAlgebra.trace_mul]
  simp [albE0, Fin.sum_univ_three]

/-- The trace form with `E₁` is the second diagonal entry. -/
lemma trace_albE1_mul (X : Albert) : CompactAlbertAlgebra.trace (albE1 * X) = X.diag 1 := by
  rw [CompactAlbertAlgebra.trace_mul]
  simp [albE1, Fin.sum_univ_three]

/-- `E₀` halves the entry `1`. -/
lemma albE0_mul_offDiag_one (X : Albert) : (albE0 * X).offDiag 1 = (2⁻¹ : ℝ) • X.offDiag 1 := by
  simp [albE0]

/-- `E₀` halves the entry `2`. -/
lemma albE0_mul_offDiag_two (X : Albert) : (albE0 * X).offDiag 2 = (2⁻¹ : ℝ) • X.offDiag 2 := by
  simp [albE0]

/-- `E₁` halves the entry `0`. -/
lemma albE1_mul_offDiag_zero (X : Albert) : (albE1 * X).offDiag 0 = (2⁻¹ : ℝ) • X.offDiag 0 := by
  simp [albE1]

/-- `E₁` halves the entry `2`. -/
lemma albE1_mul_offDiag_two (X : Albert) : (albE1 * X).offDiag 2 = (2⁻¹ : ℝ) • X.offDiag 2 := by
  simp [albE1]

/-- `E₀` annihilates the entry `0`. -/
lemma albE0_mul_albF0 (a : DivisionOctonionReal) : albE0 * albF0 a = 0 := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    fin_cases i <;> simp [albE0, albF0]

/-- `E₁` annihilates the entry `1`. -/
lemma albE1_mul_albF1 (a : DivisionOctonionReal) : albE1 * albF1 a = 0 := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    fin_cases i <;> simp [albE1, albF1]

/-- An element that fixes `E₀` preserves the first diagonal entry. -/
lemma smul_diag_zero {g : F4} (h : g ∈ f4Stab₁) (X : Albert) : (g • X).diag 0 = X.diag 0 := by
  rw [← trace_albE0_mul, ← trace_albE0_mul, ← g.trace_smul (albE0 * X), F4.smul_mul',
    smul_albE0 h]

/-- An element that fixes `E₁` preserves the second diagonal entry. -/
lemma smul_diag_one {g : F4} (h : g ∈ f4Stab₂) (X : Albert) : (g • X).diag 1 = X.diag 1 := by
  rw [← trace_albE1_mul, ← trace_albE1_mul, ← g.trace_smul (albE1 * X), F4.smul_mul',
    smul_albE1 h]

/-- An element that fixes `E₀` and `E₁` fixes the diagonal entries. -/
lemma smul_diag {g : F4} (h : g ∈ f4Stab₂) (X : Albert) : (g • X).diag = X.diag := by
  have ht := g.trace_smul X
  simp only [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three] at ht
  have h0 := smul_diag_zero h.1 X
  have h1 := smul_diag_one h X
  funext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => linarith

/-- An element that fixes `E₀` and `E₁` maps the `0`-th entry to itself. -/
lemma smul_albF0 {g : F4} (h : g ∈ f4Stab₂) (a : DivisionOctonionReal) :
    g • albF0 a = albF0 ((g • albF0 a).offDiag 0) := by
  have h0 : albE0 * (g • albF0 a) = 0 := by
    conv_lhs => rw [← smul_albE0 h.1]
    rw [← F4.smul_mul', albE0_mul_albF0, F4.smul_zero']
  refine CompactAlbertAlgebra.ext (smul_diag h _) (funext fun i ↦ ?_)
  match i with
  | 0 => rfl
  | 1 =>
    have := albE0_mul_offDiag_one (g • albF0 a)
    rw [h0] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)
  | 2 =>
    have := albE0_mul_offDiag_two (g • albF0 a)
    rw [h0] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)

/-- An element that fixes `E₀` and `E₁` maps the first entry to itself. -/
lemma smul_albF1 {g : F4} (h : g ∈ f4Stab₂) (a : DivisionOctonionReal) :
    g • albF1 a = albF1 ((g • albF1 a).offDiag 1) := by
  have h0 : albE1 * (g • albF1 a) = 0 := by
    conv_lhs => rw [← smul_albE1 h]
    rw [← F4.smul_mul', albE1_mul_albF1, F4.smul_zero']
  refine CompactAlbertAlgebra.ext (smul_diag h _) (funext fun i ↦ ?_)
  match i with
  | 0 =>
    have := albE1_mul_offDiag_zero (g • albF1 a)
    rw [h0] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)
  | 1 => rfl
  | 2 =>
    have := albE1_mul_offDiag_two (g • albF1 a)
    rw [h0] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)

/-- The norm of a matrix with one octonion entry. -/
lemma trace_albF0 (a : DivisionOctonionReal) :
    CompactAlbertAlgebra.trace (albF0 a * albF0 a) = 2 * ‖a‖ ^ 2 := by
  rw [CompactAlbertAlgebra.trace_mul_self, norm_sq_eq_normSq]
  simp [albF0, Fin.sum_univ_three]

/-- The norm of a matrix with one octonion entry, at the place `1`. -/
lemma trace_albF1 (a : DivisionOctonionReal) :
    CompactAlbertAlgebra.trace (albF1 a * albF1 a) = 2 * ‖a‖ ^ 2 := by
  rw [CompactAlbertAlgebra.trace_mul_self, norm_sq_eq_normSq]
  simp [albF1, Fin.sum_univ_three]

/-- The second stabilizer preserves the norm of the entry `0`. -/
lemma norm_smul_albF0 {g : F4} (h : g ∈ f4Stab₂) (a : DivisionOctonionReal) :
    ‖(g • albF0 a).offDiag 0‖ = ‖a‖ := by
  have h1 := g.trace_smul (albF0 a * albF0 a)
  rw [F4.smul_mul', smul_albF0 h, trace_albF0, trace_albF0] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- The second stabilizer preserves the norm of the entry `1`. -/
lemma norm_smul_albF1 {g : F4} (h : g ∈ f4Stab₂) (a : DivisionOctonionReal) :
    ‖(g • albF1 a).offDiag 1‖ = ‖a‖ := by
  have h1 := g.trace_smul (albF1 a * albF1 a)
  rw [F4.smul_mul', smul_albF1 h, trace_albF1, trace_albF1] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-! ### The explicit elements in the chain -/

/-- The triality elements fix `E₀` and `E₁`. -/
lemma triality_mem (k z) : F4.triality k z ∈ f4Stab₂ := by
  refine ⟨⟨trivial, ?_⟩, ?_⟩ <;>
    exact CompactAlbertAlgebra.ext rfl (funext fun i ↦ map_zero _)

/-- The elements `twist k v` fix `E₀` and `E₁`. -/
lemma twist_mem (k v) : F4.twist k v ∈ f4Stab₂ := mul_mem (triality_mem _ _) (triality_mem _ _)

/-- The rotations fix `E₀`. -/
lemma rot_mem (θ : ℝ) : F4.rot θ ∈ f4Stab₁ := by
  refine ⟨trivial, CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;>
    fin_cases i <;> simp [F4.rot_smul, albertRot_apply, albE0]

/-- The orbit of `E₁` under the rotations. -/
lemma rot_smul_albE1 (θ : ℝ) : F4.rot θ • albE1 =
    ⟨![0, Real.cos θ ^ 2, Real.sin θ ^ 2], ![(Real.cos θ * Real.sin θ) • 1, 0, 0]⟩ := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    fin_cases i <;> simp [F4.rot_smul, albertRot_apply, albE1]

/-- The triality element of `a` sends `1` to `a` at the place `0`. -/
lemma triality_smul_albF0 {a : DivisionOctonionReal} (ha : ‖a‖ = 1) :
    F4.triality 0 a • albF0 1 = albF0 a := by
  rw [smul_albF0 (triality_mem _ _), F4.triality_smul_offDiag 0 ha]
  change albF0 (a * 1) = _
  rw [mul_one]

/-- `twist 0 v` also fixes the entry `1` at the place `0`. -/
lemma twist_mem_stab₃ {v : DivisionOctonionReal} (hv : ‖v‖ = 1) : F4.twist 0 v ∈ f4Stab₃ := by
  refine ⟨twist_mem _ _, ?_⟩
  change _ • _ = _
  rw [smul_albF0 (twist_mem _ _), F4.twist_smul_offDiag_self 0 hv (r := 1) (one_smul ℝ _).symm,
    one_smul]

/-- The twist by a cube root of `b` sends `1` to `b` at the place `1`. -/
lemma twist_smul_albF1 {b : DivisionOctonionReal} (hb : ‖b‖ = 1) :
    F4.twist 0 (octCbrt b) • albF1 1 = albF1 b := by
  rw [smul_albF1 (twist_mem _ _), F4.twist_smul_offDiag_succ (k := 0) (j := 1) rfl
    (norm_octCbrt hb) (r := 1) (one_smul ℝ _).symm, one_smul, octCbrt_mul_mul hb]

/-! ### The four steps -/

section Steps

variable {i : ℕ} [NeZero i]

/-- The octonion `1` is not `0`. -/
lemma oct_one_ne_zero : (1 : DivisionOctonionReal) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_one]; exact one_ne_zero)

/-- The unit octonions are an `S⁷`, so `πₖ` vanishes for `k ≤ 6`. -/
lemma subsingleton_pi_octSphere {k : ℕ} (hk : k ≤ 6) (x : sphere (0 : DivisionOctonionReal) 1) :
    Subsingleton (π_ k (sphere (0 : DivisionOctonionReal) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := 7) DivisionOctonionReal.finrank_eq_eight
    (by rw [Nat.card_fin]; omega) x

/-- The quotient of the directions of the entries `2` and `1`. -/
private noncomputable def planeQuot (X : Albert) : DivisionOctonionReal :=
  octDir (X.offDiag 2) * star (octDir (X.offDiag 1))

/-- The matrices whose entries `1` and `2` do not vanish. -/
private def planeEntries : Set Albert := {X | X.offDiag 1 ≠ 0} ∩ {X | X.offDiag 2 ≠ 0}

/-- The set on which `cayleySection` is continuous: `x₀` and `1 - x₀` and the entries `1` and `2` do
not vanish, and `planeQuot` is not real. -/
private noncomputable def planeOpen : Set Albert :=
  (planeEntries ∩ (fun X ↦ Real.sin (octAngle (planeQuot X))) ⁻¹' {0}ᶜ) ∩
    ({X | X.diag 0 ≠ 0} ∩ {X | X.diag 0 < 1})

/-- `planeQuot` is continuous where the two entries do not vanish. -/
private lemma continuousOn_planeQuot : ContinuousOn planeQuot planeEntries := by
  have hd1 : ContinuousOn (fun X : Albert ↦ octDir (X.offDiag 1)) planeEntries :=
    continuousOn_octDir.comp (continuous_offDiag 1).continuousOn fun X hX ↦ hX.1
  have hd2 : ContinuousOn (fun X : Albert ↦ octDir (X.offDiag 2)) planeEntries :=
    continuousOn_octDir.comp (continuous_offDiag 2).continuousOn fun X hX ↦ hX.2
  exact hd2.mul ((contDiff_star (n := 0)).continuous.comp_continuousOn hd1)

/-- The set `planeOpen` is open. -/
private lemma isOpen_planeOpen : IsOpen planeOpen := by
  have hW : IsOpen planeEntries := (isOpen_ne.preimage (continuous_offDiag 1)).inter
    (isOpen_ne.preimage (continuous_offDiag 2))
  have ha := (Real.continuous_sin.comp continuous_octAngle).comp_continuousOn continuousOn_planeQuot
  exact (ha.isOpen_inter_preimage hW isOpen_compl_singleton).inter
    ((isOpen_ne.preimage (continuous_diag 0)).inter (isOpen_Iio.preimage (continuous_diag 0)))

/-- The set `planeOpen` meets the Cayley plane, in the point with the homogeneous coordinates
`(1, ℓ, 1)` for an imaginary unit `ℓ`. -/
private lemma cayleyPlane_inter_planeOpen_nonempty : (cayleyPlane ∩ planeOpen).Nonempty := by
  let l : DivisionOctonionReal := ⟨0, 1⟩
  have hl : normSq l = 1 := by simp [l, normSq_def]
  have hln : ‖l‖ = 1 := by rw [norm_eq_sqrt_normSq, hl, Real.sqrt_one]
  have hdir {x : DivisionOctonionReal} (hx : ‖x‖ = 1) : octDir ((3⁻¹ : ℝ) • x) = x := by
    have h0 : (3⁻¹ : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [hx]))
    have hn : ‖(3⁻¹ : ℝ) • x‖ = 3⁻¹ := by rw [norm_smul, hx]; norm_num
    have h := norm_smul_octDir ((3⁻¹ : ℝ) • x)
    rw [hn] at h
    exact smul_right_injective _ (by norm_num : (3⁻¹ : ℝ) ≠ 0) h
  refine ⟨⟨![3⁻¹, 3⁻¹, 3⁻¹], ![(3⁻¹ : ℝ) • star l, (3⁻¹ : ℝ) • 1, (3⁻¹ : ℝ) • l]⟩, ?_, ?_, ?_⟩
  · rw [mem_cayleyPlane_iff]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · change (3⁻¹ : ℝ) + 3⁻¹ + 3⁻¹ = 1; norm_num
    · change normSq ((3⁻¹ : ℝ) • star l) = 3⁻¹ * 3⁻¹
      rw [normSq_smul, normSq_star, hl]; norm_num
    · change normSq ((3⁻¹ : ℝ) • (1 : DivisionOctonionReal)) = 3⁻¹ * 3⁻¹
      rw [normSq_smul, map_one]; norm_num
    · change normSq ((3⁻¹ : ℝ) • l) = 3⁻¹ * 3⁻¹
      rw [normSq_smul, hl]; norm_num
    · change star (((3⁻¹ : ℝ) • (1 : DivisionOctonionReal)) * ((3⁻¹ : ℝ) • l)) =
        (3⁻¹ : ℝ) • (3⁻¹ : ℝ) • star l
      simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, one_mul]
    · change star (((3⁻¹ : ℝ) • l) * ((3⁻¹ : ℝ) • star l)) =
        (3⁻¹ : ℝ) • (3⁻¹ : ℝ) • (1 : DivisionOctonionReal)
      simp only [smul_mul_assoc, mul_smul_comm, CayleyDickson.star_smul, self_mul_star, hl,
        star_one, one_smul]
    · change star (((3⁻¹ : ℝ) • star l) * ((3⁻¹ : ℝ) • (1 : DivisionOctonionReal))) =
        (3⁻¹ : ℝ) • (3⁻¹ : ℝ) • l
      simp only [mul_smul_comm, CayleyDickson.star_smul, mul_one, star_star]
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact smul_ne_zero (by norm_num) oct_one_ne_zero
    · exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [hln]))
    · change Real.sin (octAngle (octDir ((3⁻¹ : ℝ) • l) *
        star (octDir ((3⁻¹ : ℝ) • (1 : DivisionOctonionReal))))) ≠ 0
      rw [hdir hln, hdir norm_one, star_one, mul_one]
      simp [octAngle, l]
  · constructor
    · change (3⁻¹ : ℝ) ≠ 0; norm_num
    · change (3⁻¹ : ℝ) < 1; norm_num
/-- The section of the action on the Cayley plane is continuous on `planeOpen`. -/
private lemma continuousOn_cayleySection :
    ContinuousOn cayleySection (cayleyPlane ∩ planeOpen) := by
  have hsub : cayleyPlane ∩ planeOpen ⊆ planeEntries := fun X hX ↦ hX.2.1.1
  have c1 : ContinuousOn (fun X : Albert ↦ F4.triality 1 (X.offDiag 1))
      (cayleyPlane ∩ planeOpen) :=
    (continuousOn_triality 1).comp (continuous_offDiag 1).continuousOn fun X hX ↦ (hsub hX).1
  have hz (X : Albert) : ‖planeQuot X‖ = 1 := by
    rw [planeQuot, norm_mul, norm_star, norm_octDir, norm_octDir, one_mul]
  have c2 : ContinuousOn (fun X : Albert ↦ F4.twist 1 (octCbrt (planeQuot X)))
      (cayleyPlane ∩ planeOpen) :=
    (continuousOn_twist 1).comp (continuousOn_octCbrt.comp (continuousOn_planeQuot.mono hsub)
      fun X hX ↦ hX.2.1.2) fun X _ ↦ norm_ne_zero_iff.1 (by rw [norm_octCbrt (hz X)]; simp)
  have c3 : ContinuousOn (fun X : Albert ↦ Real.arccos (√(X.diag 1) / √(1 - X.diag 0)))
      (cayleyPlane ∩ planeOpen) :=
    Real.continuous_arccos.comp_continuousOn
      ((Real.continuous_sqrt.comp (continuous_diag 1)).continuousOn.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_diag 0))).continuousOn
        fun X hX ↦ (Real.sqrt_pos.2 (sub_pos.2 hX.2.2.2)).ne')
  have c4 : Continuous fun X : Albert ↦ Real.arccos √(X.diag 0) :=
    Real.continuous_arccos.comp (Real.continuous_sqrt.comp (continuous_diag 0))
  exact (c1.mul c2).mul ((continuous_rot.comp_continuousOn c3).mul
    (((continuous_const.mul (continuous_rot.comp c4)).mul continuous_const).mul
      continuous_const).continuousOn)

/-- First step: `F₄` acts on the Cayley plane. -/
theorem nonempty_pi_f4Stab₁ (hi : i ≤ 5) : Nonempty (HomotopyGroup.Pi i f4Stab₁ 1 ≃*
    HomotopyGroup.Pi i (⊤ : Subgroup F4) 1) :=
  nonempty_pi_inf_stabilizer_mulEquiv ⊤ cayleyPlane albE0_mem
    (fun h _ v hv ↦ smul_mem_cayleyPlane h hv)
    (fun v hv ↦ (exists_smul_albE0 hv).imp fun g hg ↦ ⟨trivial, hg⟩)
    ⟨planeOpen, isOpen_planeOpen, cayleyPlane_inter_planeOpen_nonempty, cayleySection,
      continuousOn_cayleySection, fun z hz ↦ ⟨trivial, cayleySection_smul hz.1 hz.2.2.1⟩⟩
    (n := 6) (fun k hk ↦ subsingleton_pi_cayleyPlane (by omega) _) (by omega)

/-- The section of the action on the line `x₀ = 0`. -/
lemma lineSection_smul {X : Albert} (hX : X ∈ cayleyLine) :
    (F4.triality 0 (X.offDiag 0) * F4.rot (Real.arccos √(X.diag 1))) • albE1 = X := by
  obtain ⟨ht, hn, h1, h2⟩ := cayleyLine_eq hX
  have p1 := diag_nonneg hX.1 1
  have p2 := diag_nonneg hX.1 2
  have hc : Real.cos (Real.arccos √(X.diag 1)) = √(X.diag 1) :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (X.diag 1)]) (Real.sqrt_le_one.2 (by linarith))
  have hs : Real.sin (Real.arccos √(X.diag 1)) = √(X.diag 2) := by
    rw [Real.sin_arccos, Real.sq_sqrt p1]; congr 1; linarith
  have hN : √(X.diag 1) * √(X.diag 2) = ‖X.offDiag 0‖ :=
    (norm_eq_of_normSq (by positivity) (by rw [mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p2, hn])).symm
  rw [mul_smul, rot_smul_albE1, hc, hs, hN, Real.sq_sqrt p1, Real.sq_sqrt p2]
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · match i with
    | 0 => exact hX.2.symm
    | 1 => rfl
    | 2 => rfl
  · match i with
    | 0 =>
      change octDir (X.offDiag 0) * (‖X.offDiag 0‖ • 1) = X.offDiag 0
      rw [mul_smul_comm, mul_one, norm_smul_octDir]
    | 1 => exact (map_zero _).trans h1.symm
    | 2 => exact (map_zero _).trans h2.symm

/-- Second step: the stabilizer of `E₀` acts on the line `x₀ = 0`, an `S⁸`. -/
theorem nonempty_pi_f4Stab₂ (hi : i ≤ 5) :
    Nonempty (HomotopyGroup.Pi i f4Stab₂ 1 ≃* HomotopyGroup.Pi i f4Stab₁ 1) := by
  have hmem (X : Albert) : F4.triality 0 (X.offDiag 0) * F4.rot (Real.arccos √(X.diag 1)) ∈
      f4Stab₁ := mul_mem (triality_mem _ _).1 (rot_mem _)
  refine nonempty_pi_inf_stabilizer_mulEquiv f4Stab₁ cayleyLine ⟨albE1_mem, rfl⟩
    (fun h hh v hv ↦ ⟨smul_mem_cayleyPlane h hv.1, (smul_diag_zero hh v).trans hv.2⟩)
    (fun v hv ↦ ⟨_, hmem v, lineSection_smul hv⟩)
    ⟨{X | X.offDiag 0 ≠ 0}, isOpen_ne.preimage (continuous_offDiag 0), ?_,
      fun X ↦ F4.triality 0 (X.offDiag 0) * F4.rot (Real.arccos √(X.diag 1)), ?_,
      fun z hz ↦ ⟨hmem z, lineSection_smul hz.1⟩⟩ (n := 6)
    (fun k hk ↦ subsingleton_pi_cayleyLine (by omega) _) (by omega)
  · refine ⟨_, mem_cayleyLine (x := 2⁻¹) (y := 2⁻¹) (a := (2⁻¹ : ℝ) • 1) (by norm_num) ?_, ?_⟩
    · rw [normSq_smul, map_one]; norm_num
    · exact smul_ne_zero (by norm_num) oct_one_ne_zero
  · have c1 : ContinuousOn (fun X : Albert ↦ F4.triality 0 (X.offDiag 0))
        (cayleyLine ∩ {X | X.offDiag 0 ≠ 0}) :=
      (continuousOn_triality 0).comp (continuous_offDiag 0).continuousOn fun X hX ↦ hX.2
    exact c1.mul (continuous_rot.comp (Real.continuous_arccos.comp
        (Real.continuous_sqrt.comp (continuous_diag 1)))).continuousOn

/-- The unit octonions at the place `0`. -/
noncomputable def unitF0 : Set Albert := albF0 '' sphere 0 1

/-- The unit octonions at the place `1`. -/
noncomputable def unitF1 : Set Albert := albF1 '' sphere 0 1

/-- The entry `0` depends continuously on the octonion. -/
lemma continuous_albF0 : Continuous albF0 := by
  rw [← continuousOn_univ]
  refine continuousOn_albert (fun i ↦ continuousOn_const) (fun i ↦ ?_)
  rw [continuousOn_univ]
  match i with
  | 0 => exact continuous_id
  | 1 => exact continuous_const
  | 2 => exact continuous_const

/-- The entry `1` depends continuously on the octonion. -/
lemma continuous_albF1 : Continuous albF1 := by
  rw [← continuousOn_univ]
  refine continuousOn_albert (fun i ↦ continuousOn_const) (fun i ↦ ?_)
  rw [continuousOn_univ]
  match i with
  | 0 => exact continuous_const
  | 1 => exact continuous_id
  | 2 => exact continuous_const

/-- The unit octonions at the place `0` are an `S⁷`. -/
noncomputable def unitF0Homeomorph : unitF0 ≃ₜ sphere (0 : DivisionOctonionReal) 1 where
  toFun X := ⟨X.val.offDiag 0, by obtain ⟨_, a, ha, rfl⟩ := X; exact ha⟩
  invFun a := ⟨albF0 a, a, a.property, rfl⟩
  left_inv := by rintro ⟨_, a, ha, rfl⟩; rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact ((continuous_offDiag 0).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_albF0.comp continuous_subtypeVal).subtype_mk _

/-- The unit octonions at the place `1` are an `S⁷`. -/
noncomputable def unitF1Homeomorph : unitF1 ≃ₜ sphere (0 : DivisionOctonionReal) 1 where
  toFun X := ⟨X.val.offDiag 1, by obtain ⟨_, a, ha, rfl⟩ := X; exact ha⟩
  invFun a := ⟨albF1 a, a, a.property, rfl⟩
  left_inv := by rintro ⟨_, a, ha, rfl⟩; rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact ((continuous_offDiag 1).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_albF1.comp continuous_subtypeVal).subtype_mk _

/-- The octonion `1` is a unit. -/
lemma one_mem_octSphere : (1 : DivisionOctonionReal) ∈ sphere (0 : DivisionOctonionReal) 1 :=
  mem_sphere_zero_iff_norm.2 norm_one

/-- Third step: the stabilizer of `E₀` and `E₁` acts on the `S⁷` of the unit octonions at the
place `0`. -/
theorem nonempty_pi_f4Stab₃ (hi : i ≤ 5) :
    Nonempty (HomotopyGroup.Pi i f4Stab₃ 1 ≃* HomotopyGroup.Pi i f4Stab₂ 1) := by
  have hsec {X : Albert} (hX : X ∈ unitF0) : F4.triality 0 (X.offDiag 0) • albF0 1 = X := by
    obtain ⟨a, ha, rfl⟩ := hX
    exact triality_smul_albF0 (mem_sphere_zero_iff_norm.1 ha)
  have hne {X : Albert} (hX : X ∈ unitF0) : X.offDiag 0 ≠ 0 := by
    obtain ⟨a, ha, rfl⟩ := hX
    exact norm_ne_zero_iff.1 (by
      change ‖a‖ ≠ 0; rw [mem_sphere_zero_iff_norm.1 ha]; exact one_ne_zero)
  refine nonempty_pi_inf_stabilizer_mulEquiv f4Stab₂ unitF0 ⟨1, one_mem_octSphere, rfl⟩ ?_
    (fun v hv ↦ ⟨_, triality_mem _ _, hsec hv⟩)
    ⟨univ, isOpen_univ, ⟨albF0 1, ⟨1, one_mem_octSphere, rfl⟩, trivial⟩,
      fun X ↦ F4.triality 0 (X.offDiag 0),
      (continuousOn_triality 0).comp (continuous_offDiag 0).continuousOn fun X hX ↦ hne hX.1,
      fun z hz ↦ ⟨triality_mem _ _, hsec hz.1⟩⟩ (n := 6) (fun k hk ↦ ?_) (by omega)
  · rintro h hh _ ⟨a, ha, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 ((norm_smul_albF0 hh a).trans
      (mem_sphere_zero_iff_norm.1 ha)), (smul_albF0 hh a).symm⟩
  · have := subsingleton_pi_octSphere hk (unitF0Homeomorph ⟨albF0 1, 1, one_mem_octSphere, rfl⟩)
    exact (HomotopyGroup.homeomorphEquiv unitF0Homeomorph _).subsingleton

/-- Fourth step: the stabilizer of `E₀`, `E₁` and `1` at the place `0` acts on the `S⁷` of the unit
octonions at the place `1`. -/
theorem nonempty_pi_f4Stab₄ (hi : i ≤ 5) :
    Nonempty (HomotopyGroup.Pi i f4Stab₄ 1 ≃* HomotopyGroup.Pi i f4Stab₃ 1) := by
  have hsec {X : Albert} (hX : X ∈ unitF1) :
      F4.twist 0 (octCbrt (X.offDiag 1)) ∈ f4Stab₃ ∧
        F4.twist 0 (octCbrt (X.offDiag 1)) • albF1 1 = X := by
    obtain ⟨a, ha, rfl⟩ := hX
    have ha' := mem_sphere_zero_iff_norm.1 ha
    exact ⟨twist_mem_stab₃ (norm_octCbrt ha'), twist_smul_albF1 ha'⟩
  have hne {X : Albert} (hX : X ∈ unitF1) : octCbrt (X.offDiag 1) ≠ 0 := by
    obtain ⟨a, ha, rfl⟩ := hX
    have h := norm_octCbrt (mem_sphere_zero_iff_norm.1 ha)
    exact norm_ne_zero_iff.1 (by change ‖octCbrt a‖ ≠ 0; rw [h]; simp)
  refine nonempty_pi_inf_stabilizer_mulEquiv f4Stab₃ unitF1 ⟨1, one_mem_octSphere, rfl⟩ ?_
    (fun v hv ↦ ⟨_, hsec hv⟩)
    ⟨{X | Real.sin (octAngle (X.offDiag 1)) ≠ 0}, isOpen_ne.preimage
      (Real.continuous_sin.comp (continuous_octAngle.comp (continuous_offDiag 1))), ?_,
      fun X ↦ F4.twist 0 (octCbrt (X.offDiag 1)),
      (continuousOn_twist 0).comp (continuousOn_octCbrt.comp (continuous_offDiag 1).continuousOn
        fun X hX ↦ hX.2) fun X hX ↦ hne hX.1,
      fun z hz ↦ hsec hz.1⟩ (n := 6) (fun k hk ↦ ?_) (by omega)
  · rintro h hh _ ⟨a, ha, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 ((norm_smul_albF1 hh.1 a).trans
      (mem_sphere_zero_iff_norm.1 ha)), (smul_albF1 hh.1 a).symm⟩
  · refine ⟨albF1 ⟨0, 1⟩, ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_normSq]
      simp [normSq_def]
    · change Real.sin (octAngle ⟨0, 1⟩) ≠ 0
      simp [octAngle]
  · have := subsingleton_pi_octSphere hk (unitF1Homeomorph ⟨albF1 1, 1, one_mem_octSphere, rfl⟩)
    exact (HomotopyGroup.homeomorphEquiv unitF1Homeomorph _).subsingleton

end Steps

/-! ## The end of the chain is `G₂` -/

/-- An automorphism of the octonions commutes with the conjugation. -/
lemma G2.map_star (g : G2) (x : DivisionOctonionReal) :
    g.toLinearEquiv (star x) = star (g.toLinearEquiv x) := by
  rw [star_eq_trace_smul_one_sub, star_eq_trace_smul_one_sub, map_sub, map_smul,
    g.toLinearEquiv_mem.1, trace_map_of_mem_automorphismGroup g.toLinearEquiv_mem]

/-- An element of `G₂` acts on `H₃(𝕆)` entry by entry. -/
noncomputable def G2.toF4 (g : G2) : F4 :=
  F4.diagonal (fun _ ↦ g.toLinearEquiv.toLinearMap)
    (fun _ x ↦ by
      rw [← norm_sq_eq_normSq, ← norm_sq_eq_normSq]
      exact congrArg (· ^ 2) (norm_map_of_mem_automorphismGroup g.toLinearEquiv_mem x))
    fun _ x y ↦ by
      change star (g.toLinearEquiv x * g.toLinearEquiv y) = g.toLinearEquiv (star (x * y))
      rw [G2.map_star, g.toLinearEquiv_mem.2]

/-- The action of `G₂` in coordinates. -/
lemma G2.toF4_smul (g : G2) (X : Albert) :
    g.toF4 • X = ⟨X.diag, fun i ↦ g.toLinearEquiv (X.offDiag i)⟩ := rfl

/-- `G₂` fixes `E₀`, `E₁` and the entries `1`. -/
lemma G2.toF4_mem (g : G2) : g.toF4 ∈ f4Stab₄ := by
  have h1 : g.toLinearEquiv 1 = 1 := g.toLinearEquiv_mem.1
  refine ⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    refine CompactAlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  · exact map_zero _
  · exact map_zero _
  · match i with
    | 0 => exact h1
    | 1 => exact map_zero _
    | 2 => exact map_zero _
  · match i with
    | 0 => exact map_zero _
    | 1 => exact h1
    | 2 => exact map_zero _

/-- The product of two octonion entries at the places `0` and `1`. -/
lemma albF0_mul_albF1 (a b : DivisionOctonionReal) :
    (albF0 a * albF1 b).offDiag 2 = (2⁻¹ : ℝ) • star (a * b) := by
  simp [albF0, albF1]

/-- The map of the octonion entry at the place `0` of an element of the last stabilizer. -/
noncomputable def f4Entry (g : F4) : DivisionOctonionReal →ₗ[ℝ] DivisionOctonionReal where
  toFun a := (g • albF0 a).offDiag 0
  map_add' a b := by
    have h : albF0 (a + b) = albF0 a + albF0 b :=
      CompactAlbertAlgebra.ext (by simp [albF0]) (funext fun i ↦ by fin_cases i <;> simp [albF0])
    rw [h, F4.smul_add']; rfl
  map_smul' r a := by
    have h : albF0 (r • a) = r • albF0 a :=
      CompactAlbertAlgebra.ext (by simp [albF0]) (funext fun i ↦ by fin_cases i <;> simp [albF0])
    rw [h, F4.smul_smul']; rfl

/-- The definition of `f4Entry`. -/
lemma f4Entry_apply (g : F4) (a : DivisionOctonionReal) :
    f4Entry g a = (g • albF0 a).offDiag 0 := rfl

/-- The product at the places `0` and `1` depends on the product of the octonions only. -/
lemma albF0_mul_albF1_eq (a b : DivisionOctonionReal) :
    albF0 a * albF1 b = albF0 (a * b) * albF1 1 ∧ albF0 a * albF1 b = albF0 1 * albF1 (a * b) := by
  constructor <;>
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      fin_cases i <;> simp [albF0, albF1]

section LastStabilizer

variable {g : F4} (hg : g ∈ f4Stab₄)

include hg

/-- An element of the last stabilizer fixes the octonion `1`. -/
lemma f4Entry_one : f4Entry g 1 = 1 := by
  have h : g • albF0 1 = albF0 1 := hg.1.2
  rw [f4Entry_apply, h]; rfl

/-- The relation between the maps of the three entries. -/
lemma f4Entry_star_mul (a b : DivisionOctonionReal) :
    (g • (albF0 a * albF1 b)).offDiag 2 =
      (2⁻¹ : ℝ) • star (f4Entry g a * (g • albF1 b).offDiag 1) := by
  rw [F4.smul_mul', smul_albF0 hg.1.1 a, smul_albF1 hg.1.1 b, albF0_mul_albF1]; rfl

/-- *An element of the last stabilizer acts on the entries `0` and `1` by the same automorphism
of the octonions.*

Proof: apply it to `F₀(a) ∘ F₁(b)`, whose entry `2` is `½ conj(ab)`, with `a = 1` and with `b =
1`. -/
lemma f4Entry_mul (a b : DivisionOctonionReal) :
    f4Entry g (a * b) = f4Entry g a * f4Entry g b ∧
      (g • albF1 b).offDiag 1 = f4Entry g b := by
  have h1 : (g • albF1 1).offDiag 1 = 1 := by
    have h : g • albF1 1 = albF1 1 := hg.2
    rw [h]; rfl
  have key {x y : DivisionOctonionReal} (h : (2⁻¹ : ℝ) • star x = (2⁻¹ : ℝ) • star y) : x = y :=
    star_injective (smul_right_injective _ (by norm_num : (2⁻¹ : ℝ) ≠ 0) h)
  have hb : (g • albF1 b).offDiag 1 = f4Entry g b := by
    have h := f4Entry_star_mul hg 1 b
    rw [(albF0_mul_albF1_eq 1 b).1, one_mul, f4Entry_star_mul hg, h1, mul_one,
      f4Entry_one hg, one_mul] at h
    exact (key h).symm
  refine ⟨?_, hb⟩
  have h := f4Entry_star_mul hg a b
  rw [(albF0_mul_albF1_eq a b).1, f4Entry_star_mul hg, h1, mul_one, hb] at h
  exact key h

/-- The element of `G₂` of an element of the last stabilizer. -/
noncomputable def f4ToG2 : G2 :=
  ⟨LinearEquiv.ofInjectiveEndo (f4Entry g) ((injective_iff_map_eq_zero _).2 fun a ha ↦ by
      have h := norm_smul_albF0 hg.1.1 a
      rw [← f4Entry_apply, ha, norm_zero] at h
      exact norm_eq_zero.1 h.symm),
    mem_automorphismGroup_iff_map_mul.2 fun a b ↦ (f4Entry_mul hg a b).1⟩

/-- The element `f4ToG2` acts as the element of `F₄` does on the entry `0`. -/
lemma f4ToG2_apply (a : DivisionOctonionReal) :
    (f4ToG2 hg).toLinearEquiv a = (g • albF0 a).offDiag 0 := rfl

/-- *An element of the last stabilizer comes from `G₂`*: a matrix is a combination of `E₀`,
`E₁`, `1`, the entries `0` and `1`, and products of these for the entry `2`. -/
lemma toF4_f4ToG2 : (f4ToG2 hg).toF4 = g := by
  refine F4.ext_smul fun X ↦ CompactAlbertAlgebra.ext (smul_diag hg.1.1 X).symm ?_
  -- `X` minus its diagonal and its three entries, one after the other
  have hE0 := smul_albE0 hg.1.1.1
  have hE1 := smul_albE1 hg.1.1
  have h2 (c : DivisionOctonionReal) : (2 : ℝ) • (albF0 (star c) * albF1 1) =
      ⟨0, ![0, 0, c]⟩ := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      fin_cases i <;> simp [albF0, albF1]
  have hX : X = X.diag 0 • albE0 + X.diag 1 • albE1 + X.diag 2 • (1 - albE0 - albE1) +
      albF0 (X.offDiag 0) + albF1 (X.offDiag 1) +
      (2 : ℝ) • (albF0 (star (X.offDiag 2)) * albF1 1) := by
    have hE2 : (1 - albE0 - albE1 : Albert) = ⟨![0, 0, 1], 0⟩ := by
      refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · match i with
        | 0 => change (1 : ℝ) - 1 - 0 = 0; norm_num
        | 1 => change (1 : ℝ) - 0 - 1 = 0; norm_num
        | 2 => change (1 : ℝ) - 0 - 0 = 1; norm_num
      · change (0 : DivisionOctonionReal) - 0 - 0 = 0
        rw [sub_zero, sub_zero]
    rw [h2, hE2]
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      fin_cases i <;> simp [albF0, albF1, albE0, albE1]
  have hstar (c : DivisionOctonionReal) : f4Entry g (star c) = star (f4Entry g c) :=
    G2.map_star (f4ToG2 hg) c
  have hF1 : g • albF1 1 = albF1 1 := hg.2
  have hg2 : g • X = X.diag 0 • albE0 + X.diag 1 • albE1 + X.diag 2 • (1 - albE0 - albE1) +
      albF0 (f4Entry g (X.offDiag 0)) + albF1 (f4Entry g (X.offDiag 1)) +
      (2 : ℝ) • (albF0 (star (f4Entry g (X.offDiag 2))) * albF1 1) := by
    conv_lhs => rw [hX]
    simp only [F4.smul_add', F4.smul_sub', F4.smul_smul', F4.smul_mul', F4.smul_one', hE0, hE1,
      hF1]
    rw [smul_albF0 hg.1.1 (X.offDiag 0), smul_albF1 hg.1.1 (X.offDiag 1),
      smul_albF0 hg.1.1 (star (X.offDiag 2)), (f4Entry_mul hg 1 (X.offDiag 1)).2,
      ← f4Entry_apply, ← f4Entry_apply, hstar]
  rw [hg2, h2]
  funext i
  change f4Entry g (X.offDiag i) = _
  fin_cases i <;> simp [albF0, albF1, albE0, albE1]

end LastStabilizer

/-- A map to `G₂` is continuous if it is pointwise. -/
lemma continuous_G2_iff {T : Type*} [TopologicalSpace T] {s : T → G2} :
    Continuous s ↔ ∀ x, Continuous fun t ↦ (s t).toLinearEquiv x := by
  have h : IsInducing fun g : G2 ↦ ((linearEquivToUnits g.toLinearEquiv :
      (DivisionOctonionReal →L[ℝ] DivisionOctonionReal)ˣ) :
        DivisionOctonionReal →L[ℝ] DivisionOctonionReal) :=
    Units.isOpenEmbedding_val.isInducing.comp ⟨rfl⟩
  rw [h.continuous_iff, continuous_clm_apply]
  rfl

/-- *What fixes `E₀`, `E₁` and the entries `1` at the places `0` and `1` is `G₂`.* -/
noncomputable def f4Stab₄Homeomorph : G2 ≃ₜ f4Stab₄ where
  toFun g := ⟨g.toF4, g.toF4_mem⟩
  invFun g := f4ToG2 g.property
  left_inv _ := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)
  right_inv g := Subtype.ext (toF4_f4ToG2 g.property)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [← continuousOn_univ]
    refine continuousOn_F4_iff.2 fun X ↦ continuousOn_albert (fun i ↦ continuousOn_const) fun i ↦ ?_
    exact (continuous_toContinuousLinearMap_G2.clm_apply
      (continuous_const (y := X.offDiag i))).continuousOn
  continuous_invFun := continuous_G2_iff.2 fun a ↦
    (continuous_offDiag 0).comp (continuous_subtypeVal.smul continuous_const)

/-! ## The homotopy groups -/

/-- *`πᵢ(F₄) ≅ πᵢ(G₂)` for `1 ≤ i ≤ 5`.*

Proof: go down the chain of stabilizers. The four orbits are `𝕆P²`, `S⁸`, `S⁷` and `S⁷`, all
`6`-connected, so no step changes `πᵢ` for `i ≤ 5`, and the last stabilizer is `G₂`. -/
theorem nonempty_f4Pi_addEquiv_g2Pi {i : ℕ} [NeZero i] (hi : i ≤ 5) :
    Nonempty (Additive (F4Pi i) ≃+ Additive (G2Pi i)) := by
  obtain ⟨e₁⟩ := nonempty_pi_f4Stab₁ hi
  obtain ⟨e₂⟩ := nonempty_pi_f4Stab₂ hi
  obtain ⟨e₃⟩ := nonempty_pi_f4Stab₃ hi
  obtain ⟨e₄⟩ := nonempty_pi_f4Stab₄ hi
  have hone : f4Stab₄Homeomorph 1 = 1 := Subtype.ext (F4.ext_smul fun _ ↦ rfl)
  have e₅ : HomotopyGroup.Pi i G2 1 ≃* HomotopyGroup.Pi i f4Stab₄ 1 := by
    have e := HomotopyGroup.homeomorphMulEquiv (N := Fin i) f4Stab₄Homeomorph 1
    rwa [hone] at e
  let t : (⊤ : Subgroup F4) ≃ₜ F4 := Homeomorph.Set.univ F4
  have e₆ : HomotopyGroup.Pi i (⊤ : Subgroup F4) 1 ≃* HomotopyGroup.Pi i F4 1 :=
    HomotopyGroup.homeomorphMulEquiv (N := Fin i) t 1
  exact ⟨(((((e₅.trans e₄).trans e₃).trans e₂).trans e₁).trans e₆).symm.toAdditive⟩

/-- `π₁(F₄) = 0`. -/
theorem f4Pi_one : Nonempty (Additive (F4Pi 1) ≃+ Unit) := by
  obtain ⟨e⟩ := nonempty_f4Pi_addEquiv_g2Pi (i := 1) (by norm_num)
  exact g2Pi_one.map e.trans

/-- `π₂(F₄) = 0`. -/
theorem f4Pi_two : Nonempty (Additive (F4Pi 2) ≃+ Unit) := by
  obtain ⟨e⟩ := nonempty_f4Pi_addEquiv_g2Pi (i := 2) (by norm_num)
  exact g2Pi_two.map e.trans

/-- `π₃(F₄) ≅ ℤ`. -/
theorem f4Pi_three : Nonempty (Additive (F4Pi 3) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_f4Pi_addEquiv_g2Pi (i := 3) (by norm_num)
  exact g2Pi_three.map e.trans

/-- `π₄(F₄) = 0`. -/
theorem f4Pi_four : Nonempty (Additive (F4Pi 4) ≃+ Unit) := by
  obtain ⟨e⟩ := nonempty_f4Pi_addEquiv_g2Pi (i := 4) (by norm_num)
  exact g2Pi_four.map e.trans

/-- `π₅(F₄) = 0`. -/
theorem f4Pi_five : Nonempty (Additive (F4Pi 5) ≃+ Unit) := by
  obtain ⟨e⟩ := nonempty_f4Pi_addEquiv_g2Pi (i := 5) le_rfl
  exact g2Pi_five.map e.trans

end AtlasOfSpheres
