/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Sphere.ReflectionMap
public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.CharacteristicMap
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The characteristic map `Sᵐ⁻¹ → SO(m) → Sᵐ⁻¹` has degree `1 + (-1)ᵐ` up to sign

Over the real numbers the characteristic map $`T_w : S^{m-1} \to SO(m)`, $`x \mapsto r_x r_w`
(`TauCeti.specialUnitaryCharacteristicMap`), followed by the first column
$`SO(m) \to S^{m-1}`, is the map $`x \mapsto r_x(e_0)` when $`w` is orthogonal to $`e_0`. Its degree
is $`1 + (-1)^m` up to the choice of generators
(`AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Sphere.ReflectionMap`).

Together with `TauCeti.boundaryOf_refl_specialConeGenLoop` this describes the composite
$$`\pi_m(S^m) \xrightarrow{\ \partial\ } \pi_{m-1}(SO(m)) \to \pi_{m-1}(S^{m-1})`
of the bundles $`SO(m+1) \to S^m` and $`SO(m) \to S^{m-1}` on the cone loops: for even $`m` its
image contains every square, for odd $`m` it is trivial on the cone loops. And the cone loop of a
generator is a generator, so the boundary of a generator of $`\pi_m(S^m)` is $`(T_w)_*` of a
generator of $`\pi_{m-1}(S^{m-1})`: the first column $`z \mapsto (2\|z\|^2 - 1,
2\sqrt{1 - \|z\|^2}\, z)` of the lift over the disc sends the boundary of the disc to $`e_0` and the
open disc bijectively onto the rest of the sphere, and the cone on a generalized loop that
collapses the boundary of its cube and is injective inside has the same two properties.

## Main results

* `TauCeti.specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap`: the first column
  of $`T_w(x)` is $`r_x(e_0)`, for $`w` orthogonal to $`e_0`.
* `TauCeti.exists_generators_map_firstColumn_map_characteristicMap`: generators $`a` of
  $`\pi_{m-1}(S^{m-1}, w)` and $`b` of $`\pi_{m-1}(S^{m-1}, e_0)` with
  $`p_* (T_w)_* a = b^{1 + (-1)^m}`.
* `TauCeti.exists_map_firstColumn_map_characteristicMap_eq_mul_self`: for even $`m` every square
  of $`\pi_{m-1}(S^{m-1}, e_0)` is $`p_* (T_w)_* z` for some $`z`.
* `TauCeti.map_firstColumn_map_characteristicMap_eq_one`: for odd $`m` the composite is trivial.
* `TauCeti.exists_generators_boundary_eq_map_characteristicMap`: generators $`y` of
  $`\pi_m(S^m, e_0)` and $`a` of $`\pi_{m-1}(S^{m-1}, w)` with $`\partial y = (T_w)_* a`, for the
  bundle $`SO(m+1) \to S^m`; on the way, `TauCeti.exists_coneGenLoopFin_eq` and
  `TauCeti.eq_or_of_coneGenLoopFin_eq` (the cone loop covers the sphere off $`e_0` and identifies
  only points of the boundary), and two facts on chords of the unit sphere.

## Generality

Every $`m \ge 3`, written $`m = N + 3` (for the boundary of a generator: $`S^m` with
$`m = M + 3`, so $`\pi_{m-1}(S^{m-1})` with $`m - 1 \ge 2`, where the Hurewicz criterion applies).
The two facts on chords hold in every real inner product space. The sign that compares the two
generators is not proved (see the file on the map $`x \mapsto r_x(u)`). The complex case, $`S^{2m-1}
\to SU(m) \to S^{2m-1}`, is not here: there the first column of $`r_x r_w` is $`e_0 - 2 \bar{x}_0 x`
(`TauCeti.coe_specialUnitaryFirstColumn_characteristicMap`), and no degree is proved for it (it is
$`0`, since $`x \mapsto r_x r_w` is null-homotopic over $`\mathbb{C}`; not in Lean).

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951: named for the
  characteristic map; not read for this file.
-/

@[expose] public section

noncomputable section

open Matrix Metric Module Set
open scoped RealInnerProductSpace Topology.Homotopy

namespace TauCeti

variable {n : ℕ}

/-- The first column of the unit matrix is $`e_0`, as a vector. -/
lemma coe_specialUnitaryFirstColumn_one :
    (specialUnitaryFirstColumn ℝ n 1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) =
      WithLp.toLp 2 (Pi.single 0 1) :=
  congrArg Subtype.val specialUnitaryFirstColumn_one

/-- The first column of the unit matrix is a unit vector. -/
lemma norm_coe_specialUnitaryFirstColumn_one :
    ‖(specialUnitaryFirstColumn ℝ n 1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (specialUnitaryFirstColumn ℝ n 1).property

/-- The inner product with the first column of the unit matrix is the first coordinate. -/
lemma inner_coe_specialUnitaryFirstColumn_one (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) :
    ⟪x, (specialUnitaryFirstColumn ℝ n 1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ)⟫ = x.ofLp 0 := by
  rw [coe_specialUnitaryFirstColumn_one]
  simp [PiLp.inner_apply]

/-- *The first column of the characteristic map is $`x \mapsto r_x(e_0)`*, over the real numbers
and for $`w` orthogonal to $`e_0`. -/
theorem specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap
    {w : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1} (hw : w.val.ofLp 0 = 0)
    (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1) :
    specialUnitaryFirstColumn ℝ n (specialUnitaryCharacteristicMap w x) =
      sphereReflectionMap (norm_coe_specialUnitaryFirstColumn_one (n := n)) x := by
  refine Subtype.ext ?_
  rw [coe_specialUnitaryFirstColumn_characteristicMap hw, coe_sphereReflectionMap_apply,
    inner_coe_specialUnitaryFirstColumn_one, coe_specialUnitaryFirstColumn_one]
  ext i
  simp [Pi.single_apply]

variable {N : ℕ} {w : sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1}

/-- *The degree of $`S^{m-1} \xrightarrow{T_w} SO(m) \to S^{m-1}` is $`1 + (-1)^m`, up to the
choice of generators*, $`m = N + 3` and $`w` orthogonal to $`e_0`: there are generators $`a` of
$`\pi_{m-1}(S^{m-1}, w)` and $`b` of $`\pi_{m-1}(S^{m-1}, e_0)` with
$`p_* (T_w)_* a = b^{1 + (-1)^m}`, where $`p` is the first column.

Proof: the composite is $`x \mapsto r_x(e_0)`
(`specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap`), whose degree is
`exists_generators_map_sphereReflectionMap`. -/
theorem exists_generators_map_firstColumn_map_characteristicMap (hw : w.val.ofLp 0 = 0) :
    ∃ (a : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1) w)
      (b : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1)
        (specialUnitaryFirstColumn ℝ (N + 2) 1)),
      (∀ z, ∃ m : ℤ, z = a ^ m) ∧ (∀ y, ∃ m : ℤ, y = b ^ m) ∧
        HomotopyGroup.map ⟨specialUnitaryFirstColumn ℝ (N + 2),
            continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl
          (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
            (specialUnitaryCharacteristicMap_self w) a) = b ^ (1 + (-1) ^ (N + 3) : ℤ) := by
  have hu := norm_coe_specialUnitaryFirstColumn_one (n := N + 2)
  have hw' : ⟪(w : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ),
      (specialUnitaryFirstColumn ℝ (N + 2) 1 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ)⟫ = 0 :=
    (inner_coe_specialUnitaryFirstColumn_one _).trans hw
  obtain ⟨a, b, ha, hb, hab⟩ := exists_generators_map_sphereReflectionMap (n := N)
    (by rw [finrank_euclideanSpace_fin]) hu ⟨w, mem_sphereEquator.2 hw'⟩
    (sphereReflectionMap_of_inner_eq_zero hu hw')
  refine ⟨a, b, ha, hb, ?_⟩
  rw [HomotopyGroup.map_comp_apply, ← hab]
  exact HomotopyGroup.map_congr (ContinuousMap.ext fun x ↦
    specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap hw x) _ _ _

/-- *For even $`m` every square of $`\pi_{m-1}(S^{m-1}, e_0)` comes from the characteristic map*:
$`y^2 = p_* (T_w)_* z` for some $`z \in \pi_{m-1}(S^{m-1}, w)`, $`m = N + 3` even. -/
theorem exists_map_firstColumn_map_characteristicMap_eq_mul_self (hN : Odd N)
    (hw : w.val.ofLp 0 = 0)
    (y : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1)
      (specialUnitaryFirstColumn ℝ (N + 2) 1)) :
    ∃ z, HomotopyGroup.map ⟨specialUnitaryFirstColumn ℝ (N + 2),
          continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl
        (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
          (specialUnitaryCharacteristicMap_self w) z) = y * y := by
  obtain ⟨a, b, -, hb, hab⟩ := exists_generators_map_firstColumn_map_characteristicMap hw
  obtain ⟨m, rfl⟩ := hb y
  refine ⟨a ^ m, ?_⟩
  have h := map_zpow ((HomotopyGroup.mapHom (N := Fin (N + 2))
    ⟨specialUnitaryFirstColumn ℝ (N + 2), continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl).comp
    (HomotopyGroup.mapHom (N := Fin (N + 2)) (specialUnitaryCharacteristicMap w)
      (specialUnitaryCharacteristicMap_self w))) a m
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, HomotopyGroup.mapHom_apply,
    HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply] at h
  rw [h, hab, (Odd.add_odd hN (by decide)).neg_one_pow, ← _root_.zpow_mul, ← _root_.zpow_add]
  congr 1
  ring

/-- *For odd $`m` the composite $`S^{m-1} \xrightarrow{T_w} SO(m) \to S^{m-1}` is trivial on
$`\pi_{m-1}`*, $`m = N + 3` odd. -/
theorem map_firstColumn_map_characteristicMap_eq_one (hN : Even N) (hw : w.val.ofLp 0 = 0)
    (z : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1) w) :
    HomotopyGroup.map ⟨specialUnitaryFirstColumn ℝ (N + 2),
        continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl
      (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
        (specialUnitaryCharacteristicMap_self w) z) = 1 := by
  obtain ⟨a, b, ha, -, hab⟩ := exists_generators_map_firstColumn_map_characteristicMap hw
  obtain ⟨m, rfl⟩ := ha z
  have h := map_zpow ((HomotopyGroup.mapHom (N := Fin (N + 2))
    ⟨specialUnitaryFirstColumn ℝ (N + 2), continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl).comp
    (HomotopyGroup.mapHom (N := Fin (N + 2)) (specialUnitaryCharacteristicMap w)
      (specialUnitaryCharacteristicMap_self w))) a m
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, HomotopyGroup.mapHom_apply,
    HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply] at h
  rw [h, hab, (Even.add_odd hN (by decide)).neg_one_pow]
  simp

/-! ### The cone of a generator is a generator -/

section ConeGenerator

open unitInterval
open scoped Topology

section Chord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w x y z : E}

/-- For unit vectors $`w` and $`x`: $`2 \langle w, x - w \rangle + \|x - w\|^2 = 0`. -/
lemma two_inner_sub_add_norm_sub_sq (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) :
    2 * ⟪w, x - w⟫ + ‖x - w‖ ^ 2 = 0 := by
  have h := norm_add_sq_real w (x - w)
  rw [add_sub_cancel, hx, hw, one_pow] at h
  linarith

/-- *A chord from a point of the unit sphere meets the sphere once more*: if
$`s (x - w) = s' (y - w)` for unit vectors $`w`, $`x \ne w`, $`y` and $`s > 0`, then $`s = s'`.

Proof: $`2 \langle w, v - w \rangle = -\|v - w\|^2` for $`v = x, y`; inserting
$`s' (y - w) = s (x - w)` gives $`s \|x - w\|^2 (s - s') = 0`. -/
theorem eq_of_smul_sub_eq_smul_sub (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxw : x ≠ w) {s s' : ℝ} (hs : 0 < s) (h : s • (x - w) = s' • (y - w)) : s = s' := by
  have hx' := two_inner_sub_add_norm_sub_sq hw hx
  have hy' := two_inner_sub_add_norm_sub_sq hw hy
  have h1 : ⟪w, s • (x - w)⟫ = ⟪w, s' • (y - w)⟫ := by rw [h]
  have h2 : ‖s • (x - w)‖ ^ 2 = ‖s' • (y - w)‖ ^ 2 := by rw [h]
  rw [real_inner_smul_right, real_inner_smul_right] at h1
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h2
  have key : s * ‖x - w‖ ^ 2 * (s - s') = 0 := by
    linear_combination h2 + s' ^ 2 * hy' + 2 * s' * h1 - s * s' * hx'
  rcases mul_eq_zero.1 key with h0 | h0
  · exact absurd h0 (mul_pos hs (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxw)) 2)).ne'
  · linarith

/-- *Every point of the open unit ball lies on a chord from $`w`*: for a unit vector $`w` and
$`\|z\| < 1` there are a unit vector $`x \ne w` and $`0 < s < 1` with $`z = (1 - s) w + s x`.

Proof: $`x = w + l (z - w)` with $`l = -2 \langle w, z - w \rangle / \|z - w\|^2`, which is $`> 1`
because $`\|z\|^2 = 1 + 2 \langle w, z - w \rangle + \|z - w\|^2 < 1`; and $`s = l^{-1}`. -/
theorem exists_eq_smul_add_smul_of_norm_lt_one (hw : ‖w‖ = 1) (hz : ‖z‖ < 1) :
    ∃ x : E, ‖x‖ = 1 ∧ x ≠ w ∧ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ z = (1 - s) • w + s • x := by
  obtain ⟨u, rfl⟩ : ∃ u, z = w + u := ⟨z - w, by abel⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp [hw] at hz
  have hB : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  have hz2 := norm_add_sq_real w u
  rw [hw, one_pow] at hz2
  have hz1 : ‖w + u‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w + u)]
  set l := -2 * ⟪w, u⟫ / ‖u‖ ^ 2 with hl_def
  have hl : 1 < l := by
    rw [hl_def, lt_div_iff₀ hB]
    linarith
  have hl0 : l ≠ 0 := (zero_lt_one.trans hl).ne'
  have hlu : l * ‖u‖ ^ 2 = -2 * ⟪w, u⟫ := div_mul_cancel₀ _ hB.ne'
  refine ⟨w + l • u, ?_, ?_, l⁻¹, inv_pos.2 (zero_lt_one.trans hl), inv_lt_one_of_one_lt₀ hl, ?_⟩
  · have h := norm_add_sq_real w (l • u)
    rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hw, one_pow] at h
    have h' : ‖w + l • u‖ ^ 2 = 1 := by
      rw [h]
      linear_combination l * hlu
    nlinarith [norm_nonneg (w + l • u)]
  · intro h
    exact smul_ne_zero hl0 hu ((add_right_inj w).1 (h.trans (add_zero w).symm))
  · rw [smul_add, smul_smul, inv_mul_cancel₀ hl0, one_smul, sub_smul, one_smul]
    abel

end Chord

variable {n : ℕ}

/-- The first column $`(2\|z\|^2 - 1, 2\sqrt{1 - \|z\|^2}\, z)` of the lift over the disc, over
the real numbers. -/
def discColumn (z : PiLp 2 fun _ : Fin n ↦ ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (2 * ‖z‖ ^ 2 - 1) fun i ↦ 2 * √(1 - ‖z‖ ^ 2) * z.ofLp i

/-- *The first column of the lift over the disc* is `discColumn`: $`r_{\nu(z)} r_{(0, w)} e_0
= r_{\nu(z)} e_0 = e_0 + 2 \sqrt{1 - \|z\|^2}\, \nu(z)`. -/
lemma discLiftMatrix_mulVec_single (w : sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1)
    {z : PiLp 2 fun _ : Fin n ↦ ℝ} (hz : ‖z‖ ≤ 1) :
    discLiftMatrix w z *ᵥ Pi.single 0 1 = discColumn z := by
  have hr := Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg z) hz))
  rw [discLiftMatrix, ← mulVec_mulVec, unitaryReflectionMatrix_mulVec,
    unitaryReflectionMatrix_mulVec]
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [star_trivial, dotProduct_single, Fin.cons_zero, mul_one, smul_eq_mul, mul_zero,
      zero_smul, sub_zero, discNormal, Algebra.algebraMap_self, RingHom.id_apply, mul_neg,
      neg_smul, Pi.sub_apply, Pi.single_eq_same, Pi.neg_apply, Pi.smul_apply, neg_neg,
      discColumn]
    linear_combination (-2) * hr
  · simp [discNormal, discColumn, dotProduct_single, Fin.succ_ne_zero]

/-- Over the unit sphere the first column is $`e_0`. -/
lemma discColumn_of_norm_eq_one {z : PiLp 2 fun _ : Fin n ↦ ℝ} (hz : ‖z‖ = 1) :
    discColumn z = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · norm_num [discColumn, hz]
  · simp [discColumn, hz, Fin.succ_ne_zero]

/-- Inside the unit ball the first column is not $`e_0`: its first entry is $`2\|z\|^2 - 1 < 1`. -/
lemma discColumn_ne_single {z : PiLp 2 fun _ : Fin n ↦ ℝ} (hz : ‖z‖ < 1) :
    discColumn z ≠ Pi.single 0 1 := by
  intro h
  have h0 := congrFun h 0
  simp only [discColumn, Fin.cons_zero, Pi.single_eq_same] at h0
  nlinarith [norm_nonneg z]

/-- *The first column is injective on the open unit ball.*

Proof: the first entries give $`\|z\| = \|z'\|`, and then $`r = \sqrt{1 - \|z\|^2} > 0` can be
cancelled from the other entries $`2 r z`. -/
theorem discColumn_injective {z z' : PiLp 2 fun _ : Fin n ↦ ℝ} (hz : ‖z‖ < 1)
    (h : discColumn z = discColumn z') : z = z' := by
  have h0 := congrFun h 0
  simp only [discColumn, Fin.cons_zero] at h0
  have hn : ‖z‖ = ‖z'‖ :=
    (pow_left_inj₀ (norm_nonneg z) (norm_nonneg z') two_ne_zero).1 (by linarith)
  have hr : 0 < √(1 - ‖z‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg z])
  refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
  have hj := congrFun h j.succ
  simp only [discColumn, Fin.cons_succ, ← hn] at hj
  exact mul_left_cancel₀ (mul_pos two_pos hr).ne' hj

/-- The squared norm of a vector of $`\mathbb{R}^{n+1}` is the square of its first entry plus the
squared norm of the rest. -/
lemma norm_sq_eq_sq_add_norm_tail_sq (q : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) :
    ‖q‖ ^ 2 = q.ofLp 0 ^ 2 +
      ‖(WithLp.toLp 2 fun j ↦ q.ofLp j.succ : PiLp 2 fun _ : Fin n ↦ ℝ)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

/-- *Every point of the unit sphere other than $`e_0` is a first column over the open ball.*

Proof: for $`q = (q_0, q')` with $`q_0 < 1` put $`r = \sqrt{(1 - q_0)/2}` and $`z = q' / (2r)`;
then $`\|z\|^2 = (1 + q_0)/2`, so $`\sqrt{1 - \|z\|^2} = r`. -/
theorem exists_discColumn_eq {q : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ} (hq : ‖q‖ = 1)
    (hq0 : q.ofLp ≠ Pi.single 0 1) : ∃ z, ‖z‖ < 1 ∧ discColumn z = q.ofLp := by
  set T : PiLp 2 fun _ : Fin n ↦ ℝ := WithLp.toLp 2 fun j ↦ q.ofLp j.succ with hT
  have hqT := norm_sq_eq_sq_add_norm_tail_sq q
  rw [hq, one_pow, ← hT] at hqT
  have hlt : q.ofLp 0 < 1 := by
    refine lt_of_le_of_ne (by nlinarith [norm_nonneg T]) fun h1 ↦ hq0 ?_
    have hT0 : T = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg T])
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using h1
    · simpa [Pi.single_apply, Fin.succ_ne_zero] using congrFun (congrArg WithLp.ofLp hT0) j
  set r := √((1 - q.ofLp 0) / 2) with hr_def
  have hr2 : r ^ 2 = (1 - q.ofLp 0) / 2 := Real.sq_sqrt (by linarith)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hz2 : ‖(2 * r)⁻¹ • T‖ ^ 2 = (1 + q.ofLp 0) / 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, hr2]
    have : 1 - q.ofLp 0 ≠ 0 := by linarith
    field_simp
    linear_combination -hqT
  have hs : √(1 - ‖(2 * r)⁻¹ • T‖ ^ 2) = r := by
    rw [hz2, hr_def]
    congr 1
    ring
  refine ⟨(2 * r)⁻¹ • T, by nlinarith [norm_nonneg ((2 * r)⁻¹ • T)], ?_⟩
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [discColumn, Fin.cons_zero, hz2]
    ring
  · simp only [discColumn, Fin.cons_succ]
    rw [hs]
    simp only [_root_.mul_inv_rev, hT, PiLp.smul_apply, smul_eq_mul]
    field_simp

variable {N : Type*} {w : sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1}
  {c : Ω^ N (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w}

/-- *The cone is inside the open ball over the interior of the cube*, if the loop meets $`w`
only on the boundary: $`(1 - s) w + s\,c(t)` is a proper convex combination of two distinct unit
vectors for $`0 < s < 1` and $`t` not on the boundary. -/
lemma norm_conePoint_lt_one (hc : ∀ t, c t = w → t ∈ Cube.boundary N) {s : I} {t : I^N}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (ht : t ∉ Cube.boundary N) : ‖conePoint w c (s, t)‖ < 1 :=
  norm_combo_lt_of_ne (mem_sphere_zero_iff_norm.1 w.property).le
    (mem_sphere_zero_iff_norm.1 (c t).property).le
    (fun h ↦ ht (hc t (Subtype.ext h.symm)))
    (sub_pos.2 (lt_of_le_of_ne s.property.2 fun h ↦ hs1 (Subtype.ext h)))
    (lt_of_le_of_ne s.property.1 fun h ↦ hs0 (Subtype.ext h.symm)) (sub_add_cancel 1 _)

/-- The cone loop, its cube reindexed by `Fin (k + 1)`: the coordinate $`0` is the cone
parameter. -/
abbrev coneGenLoopFin {k : ℕ} (c : Ω^ (Fin k) (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w)
    (hn : n ≠ 0) :
    Ω^ (Fin (k + 1)) (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1)
      (specialUnitaryFirstColumn ℝ n 1) :=
  GenLoop.congr _ (finSuccEquiv k).symm (specialConeGenLoop w c hn)

/-- The value of the reindexed cone loop is the first column over the cone point. -/
lemma coe_coneGenLoopFin_apply {k : ℕ}
    (c : Ω^ (Fin k) (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w) (hn : n ≠ 0)
    (t : I^(Fin (k + 1))) :
    (coneGenLoopFin c hn t : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) =
      WithLp.toLp 2 (discColumn (conePoint w c (t 0, Fin.tail t))) := by
  rw [GenLoop.congr_apply,
    show specialConeGenLoop w c hn _ = specialUnitaryFirstColumn ℝ n (specialConeLift w c _) from
      IsFiberSequence.projGenLoop_apply _ _ _ _ _ _ _,
    coe_specialUnitaryFirstColumn, piOptionEquivProdHomeomorph_apply]
  simp only [finSuccEquiv_symm_none, finSuccEquiv_symm_some]
  exact congrArg (WithLp.toLp 2) (discLiftMatrix_mulVec_single w (norm_conePoint_le w c _))

/-- A point of the cube whose cone point is on the unit sphere is on the boundary. -/
lemma mem_boundary_of_norm_conePoint {k : ℕ}
    {c : Ω^ (Fin k) (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w}
    (hc : ∀ t, c t = w → t ∈ Cube.boundary (Fin k)) {t : I^(Fin (k + 1))}
    (h : ¬ ‖conePoint w c (t 0, Fin.tail t)‖ < 1) : t ∈ Cube.boundary (Fin (k + 1)) := by
  by_contra ht
  exact h (norm_conePoint_lt_one hc (fun h0 ↦ ht ⟨0, Or.inl h0⟩) (fun h1 ↦ ht ⟨0, Or.inr h1⟩)
    fun ⟨j, hj⟩ ↦ ht ⟨j.succ, hj⟩)

/-- *The cone loop covers the sphere off $`e_0`*, if the loop covers $`S(\mathbb{R}^n)` off $`w`.

Proof: a point $`q \ne e_0` is the first column over some $`z` of the open ball
(`exists_discColumn_eq`), $`z` lies on a chord $`(1 - s) w + s x`
(`exists_eq_smul_add_smul_of_norm_lt_one`), and $`x = c(t)`. -/
theorem exists_coneGenLoopFin_eq {k : ℕ}
    {c : Ω^ (Fin k) (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w} (hn : n ≠ 0)
    (hs : ∀ x, x ≠ w → ∃ t, c t = x) (q : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1)
    (hq : q ≠ specialUnitaryFirstColumn ℝ n 1) : ∃ t, coneGenLoopFin c hn t = q := by
  have hq0 : q.val.ofLp ≠ Pi.single 0 1 := fun h ↦ hq (Subtype.ext (by
    rw [coe_specialUnitaryFirstColumn_one, ← h]))
  obtain ⟨z, hz, hzq⟩ := exists_discColumn_eq (mem_sphere_zero_iff_norm.1 q.property) hq0
  obtain ⟨x, hx, hxw, s, hs0, hs1, rfl⟩ :=
    exists_eq_smul_add_smul_of_norm_lt_one (mem_sphere_zero_iff_norm.1 w.property) hz
  obtain ⟨t, ht⟩ := hs ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ fun h ↦ hxw (congrArg Subtype.val h)
  refine ⟨Fin.cons ⟨s, hs0.le, hs1.le⟩ t, Subtype.ext ?_⟩
  rw [coe_coneGenLoopFin_apply, Fin.cons_zero, Fin.tail_cons, conePoint, ht]
  exact congrArg (WithLp.toLp 2) hzq

/-- *The cone loop identifies only points of the boundary*, if the loop identifies only points
of the boundary and meets $`w` only there.

Proof: if the cone point of $`t` is on the unit sphere, both first columns are $`e_0`, so both cone
points are on the sphere and both points on the boundary (`mem_boundary_of_norm_conePoint`).
Otherwise the cone points agree (`discColumn_injective`), the cone parameters agree
(`eq_of_smul_sub_eq_smul_sub`), then the points of the loop and so the points of the cube. -/
theorem eq_or_of_coneGenLoopFin_eq {k : ℕ}
    {c : Ω^ (Fin k) (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w} (hn : n ≠ 0)
    (hc : ∀ t, c t = w → t ∈ Cube.boundary (Fin k))
    (hi : ∀ y z, c y = c z → y = z ∨ y ∈ Cube.boundary (Fin k) ∧ z ∈ Cube.boundary (Fin k))
    {t t' : I^(Fin (k + 1))} (h : coneGenLoopFin c hn t = coneGenLoopFin c hn t') :
    t = t' ∨ t ∈ Cube.boundary (Fin (k + 1)) ∧ t' ∈ Cube.boundary (Fin (k + 1)) := by
  have hd := congrArg (fun q : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1 ↦ q.val.ofLp) h
  simp only [coe_coneGenLoopFin_apply] at hd
  have hw := mem_sphere_zero_iff_norm.1 w.property
  by_cases hz : ‖conePoint w c (t 0, Fin.tail t)‖ < 1
  swap
  · have h1 : ‖conePoint w c (t 0, Fin.tail t)‖ = 1 :=
      le_antisymm (norm_conePoint_le w c _) (not_lt.1 hz)
    refine Or.inr ⟨mem_boundary_of_norm_conePoint hc hz,
      mem_boundary_of_norm_conePoint hc fun hz' ↦ discColumn_ne_single hz' ?_⟩
    rw [← hd, discColumn_of_norm_eq_one h1]
  left
  have he := discColumn_injective hz hd
  have ht0 : Fin.tail t ∉ Cube.boundary (Fin k) := fun hb ↦ by
    rw [conePoint_of_mem_boundary w c _ hb, hw] at hz
    exact lt_irrefl _ hz
  have hs0 : (t 0 : ℝ) ≠ 0 := fun h0 ↦ by
    rw [show t 0 = 0 from Subtype.ext h0, conePoint_zero, hw] at hz
    exact lt_irrefl _ hz
  have hcw : (c (Fin.tail t) : PiLp 2 fun _ : Fin n ↦ ℝ) ≠ w := fun h' ↦
    ht0 (hc _ (Subtype.ext h'))
  have hsm : (t 0 : ℝ) • ((c (Fin.tail t) : PiLp 2 fun _ : Fin n ↦ ℝ) - w) =
      (t' 0 : ℝ) • ((c (Fin.tail t') : PiLp 2 fun _ : Fin n ↦ ℝ) - w) := by
    have := he
    simp only [conePoint] at this
    linear_combination (norm := module) this
  have hss := eq_of_smul_sub_eq_smul_sub hw (mem_sphere_zero_iff_norm.1 (c _).property)
    (mem_sphere_zero_iff_norm.1 (c _).property) hcw
    (lt_of_le_of_ne (t 0).property.1 (Ne.symm hs0)) hsm
  rw [hss] at hsm
  have hcc : c (Fin.tail t) = c (Fin.tail t') := Subtype.ext
    (sub_left_injective (smul_right_injective _ (hss ▸ hs0) hsm))
  rcases hi _ _ hcc with htt | ⟨hb, -⟩
  · rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail t', htt, Subtype.ext hss]
  · exact absurd hb ht0

/-- *The boundary of the reindexed cone loop is the class of the characteristic map*:
`boundaryOf_refl_specialConeGenLoop` read through the reindexing along `finSuccEquiv k`. -/
lemma boundary_coneGenLoopFin {k : ℕ}
    (c : Ω^ (Fin k) (sphere (0 : PiLp 2 fun _ : Fin n ↦ ℝ) 1) w) (hn : n ≠ 0) :
    (isFiberSequence_specialUnitaryFirstColumn ℝ hn).boundary 1 k ⟦coneGenLoopFin c hn⟧ =
      HomotopyGroup.map (specialUnitaryCharacteristicMap w)
        (specialUnitaryCharacteristicMap_self w) ⟦c⟧ := by
  have h := (isFiberSequence_specialUnitaryFirstColumn ℝ hn).boundaryOf_congrEquiv
    (c := finSuccEquiv k) (f := 1) (finSuccEquiv k).symm
    (⟦specialConeGenLoop w c hn⟧ : HomotopyGroup (Option (Fin k)) _ _)
  rw [HomotopyGroup.congrEquiv_mk, Equiv.symm_trans_self] at h
  exact h.trans (boundaryOf_refl_specialConeGenLoop w c hn)

/-- *The boundary of a generator is the image of a generator under the characteristic map.*
In the fibre sequence $`SO(m) \to SO(m+1) \to S^m`, $`m = M + 3`, there are generators $`y` of
$`\pi_m(S^m, e_0)` and $`a` of $`\pi_{m-1}(S^{m-1}, w)` with $`\partial y = (T_w)_* a`.

Proof: take a generalized loop $`c` of $`S^{m-1}` at $`w` that covers the sphere off $`w` and
identifies only points of the boundary (`exists_genLoop_sphere`), and its cone loop. Both have
an invertible Hurewicz class (`GenLoop.isIso_hurewicz_of_forall_ne`, with
`exists_coneGenLoopFin_eq` and `eq_or_of_coneGenLoopFin_eq` for the cone loop), so their classes
generate (`exists_eq_zpow_of_isIso_hurewicz`), and the boundary of the cone loop is
$`(T_w)_*[c]` (`boundary_coneGenLoopFin`). -/
theorem exists_generators_boundary_eq_map_characteristicMap {M : ℕ}
    (w : sphere (0 : PiLp 2 fun _ : Fin (M + 2 + 1) ↦ ℝ) 1) :
    ∃ (y : HomotopyGroup (Fin (M + 2 + 1)) (sphere (0 : PiLp 2 fun _ : Fin (M + 2 + 1 + 1) ↦ ℝ) 1)
        (specialUnitaryFirstColumn ℝ (M + 2 + 1) 1))
      (a : HomotopyGroup (Fin (M + 2)) (sphere (0 : PiLp 2 fun _ : Fin (M + 2 + 1) ↦ ℝ) 1) w),
      (∀ y', ∃ j : ℤ, y' = y ^ j) ∧ (∀ a', ∃ j : ℤ, a' = a ^ j) ∧
        (isFiberSequence_specialUnitaryFirstColumn ℝ (Nat.succ_ne_zero (M + 2))).boundary 1
            (M + 2) y =
          HomotopyGroup.map (specialUnitaryCharacteristicMap w)
            (specialUnitaryCharacteristicMap_self w) a := by
  obtain ⟨c, hcs, hci⟩ := exists_genLoop_sphere (n := M + 2)
    (V := PiLp 2 fun _ : Fin (M + 2 + 1) ↦ ℝ) (by rw [finrank_euclideanSpace_fin]) w
  have hb0 : (0 : I^(Fin (M + 2))) ∈ Cube.boundary (Fin (M + 2)) := ⟨0, Or.inl rfl⟩
  have hc (t) (ht : c t = w) : t ∈ Cube.boundary (Fin (M + 2)) := by
    rcases hci t 0 (ht.trans (GenLoop.boundary c 0 hb0).symm) with rfl | ⟨h, -⟩
    exacts [hb0, h]
  have hn := Nat.succ_ne_zero (M + 2)
  have := GenLoop.isIso_hurewicz_of_forall_ne (ModuleCat.of ℤ ℤ) (p := c) hcs hci
  have := GenLoop.isIso_hurewicz_of_forall_ne (ModuleCat.of ℤ ℤ) (p := coneGenLoopFin c hn)
    (exists_coneGenLoopFin_eq hn hcs) fun _ _ h ↦ eq_or_of_coneGenLoopFin_eq hn hc hci h
  refine ⟨⟦coneGenLoopFin c hn⟧, ⟦c⟧,
    exists_eq_zpow_of_isIso_hurewicz (fun j hj ↦ subsingleton_homotopyGroup_sphere_of_lt
      (n := M + 2 + 1) (by rw [finrank_euclideanSpace_fin]) (by simp; omega) _) _ rfl,
    exists_eq_zpow_of_isIso_hurewicz (fun j hj ↦ subsingleton_homotopyGroup_sphere_of_lt
      (n := M + 2) (by rw [finrank_euclideanSpace_fin]) (by simpa using hj) _) _ rfl,
    boundary_coneGenLoopFin c hn⟩

end ConeGenerator

end TauCeti
