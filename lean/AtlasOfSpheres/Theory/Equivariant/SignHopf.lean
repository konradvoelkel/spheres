import AtlasOfSpheres.Theory.Equivariant.RepCubeSign
import AtlasOfSpheres.Theory.Equivariant.SignHemisphere

/-!
# The Hopf construction on `S^{4σ}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Write a point of `S^{4σ}`, the unit sphere of `ℝ^{4σ} ⊕ ℝ`, as `(z, w, t)` with
$z = x_0 + i x_1$, $w = x_2 + i x_3$ and the trivial coordinate $t$. The map

$$\mathrm{signHopf}(z, w, t) = (2wz,\ 2|w|t,\ 1 - 2|w|^2) \in \mathbb{C} \oplus \mathbb{R} \oplus
\mathbb{R}$$

goes to the unit sphere `S³`, read as the space `S^{3σ}` without its action. On `t = 0` it is the
Hopf map `S³ → S²`, and it does not change under $(z, w) \mapsto
(-z, -w)$, so it is a map of `C₂`-spaces to `S³` with the trivial action. Three properties are
proved, and `EquivariantHopfLift.lean` uses exactly these:

* on the equator `x₃ = 0`, over the upper hemisphere of `S^{3σ}`, it is the projection of the
  hemisphere to the cube followed by TauCeti's cube map `I³ → S³` (`signHopf_equator`): the map
  that the fibre of the restriction `Map_*(S^{3σ}, X)^{C₂} → Map_*(S^{2σ}, X)^{C₂}` is read by;
* complex conjugation of `z` and `w`, a rotation by `π` of the plane of `x₁` and `x₃`, conjugates
  the first coordinate of the value; after a rotation by `π` of `S³` this is the action of `-1` on
  `S^{3σ}`, the reversal of the cube (`signHopf_rot_pi`);
* it is continuous, sends the base point to the base point (`signHopf_pt`) and is constant on the
  orbits (`signHopf_neg_one_smul`).

## Generality

The rotations (`RepSphere.rot`) are defined for every `S^{m + nσ}` and every pair of coordinates.
The map `signHopf` is stated here for `S^{4σ}`, the case `k = 1` of a family: the formula uses
only the action of the complex number `w` on `z` by multiplication, so
$(z_1, \dots, z_k, w, t) \mapsto (2wz_1, \dots, 2wz_k,\ 2|w|t,\ 1 - 2|w|^2)$ is a map
`S^{(2k+2)σ} → S^{2k+1}` with the first and the third property for every `k`. The second
property needs `k` odd: conjugation of all `z_i` and of `w` negates `k + 1` coordinates, and it is
a product of rotations by `π` only then. This is a computation by hand, not in Lean. In fact
`signHopf` is constant on the orbits of the whole circle acting by
$(\lambda z, \bar\lambda w)$; only the subgroup `C₂ = {±1}` is used, because the spheres
`S^{bσ}` are spheres of `C₂`.

## References

No source was read for this file; the formula and the proofs here are ours.
-/

open Metric MulAction Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

namespace RepSphere

variable {m n : ℕ}

/-! ## Rotations in a coordinate plane -/

/-- The coordinates of the rotation by the angle `θ` in the plane of the coordinates `i` and
`j`. -/
def rotCoord (i j : Fin n ⊕ Fin (m + 1)) (θ : ℝ) (v : Fin n ⊕ Fin (m + 1) → ℝ) :
    Fin n ⊕ Fin (m + 1) → ℝ :=
  fun k ↦ if k = i then Real.cos θ * v i - Real.sin θ * v j
    else if k = j then Real.sin θ * v i + Real.cos θ * v j else v k

/-- A rotation does not change the sum of the squares of the coordinates. -/
lemma sum_sq_rotCoord {i j : Fin n ⊕ Fin (m + 1)} (hij : i ≠ j) (θ : ℝ)
    (v : Fin n ⊕ Fin (m + 1) → ℝ) : ∑ k, rotCoord i j θ v k ^ 2 = ∑ k, v k ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have h : ∑ k ∈ (Finset.univ.erase i).erase j, rotCoord i j θ v k ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, v k ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkj := (Finset.mem_erase.1 hk).1
      have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      rw [rotCoord, ite_eq_right hki, ite_eq_right hkj]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj, h,
    ← Finset.add_sum_erase _ (fun k ↦ v k ^ 2) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k ↦ v k ^ 2) hj]
  simp only [rotCoord, ite_true, ite_eq_right hij.symm]
  linear_combination (v i ^ 2 + v j ^ 2) * Real.cos_sq_add_sin_sq θ

/-- **The rotation of `S^{m + nσ}` by the angle `θ` in the plane of the coordinates `i ≠ j`.** -/
def rot (i j : Fin n ⊕ Fin (m + 1)) (hij : i ≠ j) (θ : ℝ) (x : RepSphere m n) : RepSphere m n :=
  ofCoord (rotCoord i j θ fun s ↦ (toSphere x : RepSpace m n) s)
    ((sum_sq_rotCoord hij θ _).trans (sum_sq_eq_one x))

/-- The coordinates of a rotated point. -/
lemma toSphere_rot (i j : Fin n ⊕ Fin (m + 1)) (hij : i ≠ j) (θ : ℝ) (x : RepSphere m n)
    (k : Fin n ⊕ Fin (m + 1)) :
    (toSphere (rot i j hij θ x) : RepSpace m n) k =
      rotCoord i j θ (fun s ↦ (toSphere x : RepSpace m n) s) k := rfl

/-- The rotation is continuous in the angle and the point. -/
lemma continuous_rot {T : Type*} [TopologicalSpace T] {i j : Fin n ⊕ Fin (m + 1)} (hij : i ≠ j)
    {θ : T → ℝ} {x : T → RepSphere m n} (hθ : Continuous θ) (hx : Continuous x) :
    Continuous fun t ↦ rot i j hij (θ t) (x t) :=
  continuous_ofCoord _ fun k ↦ by
    have hc (s : Fin n ⊕ Fin (m + 1)) :
        Continuous fun t ↦ (toSphere (x t) : RepSpace m n) s := (continuous_coord s).comp hx
    unfold rotCoord
    split_ifs
    · exact ((Real.continuous_cos.comp hθ).mul (hc i)).sub ((Real.continuous_sin.comp hθ).mul (hc j))
    · exact ((Real.continuous_sin.comp hθ).mul (hc i)).add ((Real.continuous_cos.comp hθ).mul (hc j))
    · exact hc k

/-- The rotation by the angle `0` is the identity. -/
@[simp]
lemma rot_zero (i j : Fin n ⊕ Fin (m + 1)) (hij : i ≠ j) (x : RepSphere m n) :
    rot i j hij 0 x = x := by
  refine ext_toSphere fun k ↦ ?_
  rw [toSphere_rot, rotCoord]
  split_ifs with hi hj
  · rw [hi, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero]
  · rw [hj, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, zero_add]
  · rfl

/-- The rotation by the angle `π` changes the sign of the two coordinates of its plane. -/
lemma toSphere_rot_pi (i j : Fin n ⊕ Fin (m + 1)) (hij : i ≠ j) (x : RepSphere m n)
    (k : Fin n ⊕ Fin (m + 1)) :
    (toSphere (rot i j hij Real.pi x) : RepSpace m n) k =
      if k = i ∨ k = j then -(toSphere x : RepSpace m n) k else (toSphere x : RepSpace m n) k := by
  rw [toSphere_rot, rotCoord]
  by_cases hi : k = i
  · rw [ite_eq_left hi, ite_eq_left (Or.inl hi), hi, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero,
      neg_one_mul]
  · by_cases hj : k = j
    · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_left (Or.inr hj), hj, Real.cos_pi, Real.sin_pi,
        zero_mul, zero_add, neg_one_mul]
    · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right (not_or.2 ⟨hi, hj⟩)]

/-- The sign coordinates of the base point vanish. -/
@[simp]
lemma toSphere_pt_inl (j : Fin n) : (toSphere (pt m n) : RepSpace m n) (Sum.inl j) = 0 := by
  simp [pt]

/-- The trivial coordinate of the base point of `S^{nσ}` is `1`. -/
@[simp]
lemma toSphere_pt_inr (i : Fin (0 + 1)) : (toSphere (pt 0 n) : RepSpace 0 n) (Sum.inr i) = 1 := by
  obtain rfl : i = 0 := Fin.ext (by omega)
  simp [pt]

/-- A rotation in a plane of two sign coordinates fixes the base point. -/
@[simp]
lemma rot_pt (a b : Fin n) (hab : (Sum.inl a : Fin n ⊕ Fin (m + 1)) ≠ Sum.inl b) (θ : ℝ) :
    rot (Sum.inl a) (Sum.inl b) hab θ (pt m n) = pt m n := by
  refine ext_toSphere fun k ↦ ?_
  rw [toSphere_rot, rotCoord]
  split_ifs with hi hj
  · rw [hi, toSphere_pt_inl, toSphere_pt_inl, mul_zero, mul_zero, sub_zero]
  · rw [hj, toSphere_pt_inl, toSphere_pt_inl, mul_zero, mul_zero, add_zero]
  · rfl

/-- **A rotation in a plane of two sign coordinates is a map of `C₂`-spaces.** -/
theorem rot_neg_one_smul (a b : Fin n) (hab : (Sum.inl a : Fin n ⊕ Fin (m + 1)) ≠ Sum.inl b)
    (θ : ℝ) (x : RepSphere m n) :
    rot (Sum.inl a) (Sum.inl b) hab θ ((-1 : C₂) • x) =
      (-1 : C₂) • rot (Sum.inl a) (Sum.inl b) hab θ x := by
  refine ext_toSphere fun k ↦ ?_
  rcases k with k | k
  · rw [toSphere_neg_one_smul_inl, toSphere_rot, toSphere_rot]
    simp only [rotCoord, toSphere_neg_one_smul_inl]
    split_ifs <;> ring
  · rw [toSphere_neg_one_smul_inr, toSphere_rot, toSphere_rot, rotCoord, rotCoord,
      ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl,
      toSphere_neg_one_smul_inr]

end RepSphere

open RepSphere

/-! ## The map -/

/-- The coordinates of `signHopf`: for `z = x₀ + i x₁`, `w = x₂ + i x₃` and the trivial coordinate
`t` they are the real and the imaginary part of `2wz`, then `2|w|t`, and `1 - 2|w|²` as the trivial
coordinate. -/
def signHopfCoord (x : RepSphere 0 4) : Fin 3 ⊕ Fin (0 + 1) → ℝ :=
  Sum.elim
    ![2 * ((toSphere x : RepSpace 0 4) (Sum.inl 2) * (toSphere x : RepSpace 0 4) (Sum.inl 0) -
        (toSphere x : RepSpace 0 4) (Sum.inl 3) * (toSphere x : RepSpace 0 4) (Sum.inl 1)),
      2 * ((toSphere x : RepSpace 0 4) (Sum.inl 2) * (toSphere x : RepSpace 0 4) (Sum.inl 1) +
        (toSphere x : RepSpace 0 4) (Sum.inl 3) * (toSphere x : RepSpace 0 4) (Sum.inl 0)),
      2 * √((toSphere x : RepSpace 0 4) (Sum.inl 2) ^ 2 +
        (toSphere x : RepSpace 0 4) (Sum.inl 3) ^ 2) * (toSphere x : RepSpace 0 4) (Sum.inr 0)]
    fun _ ↦ 1 - 2 * ((toSphere x : RepSpace 0 4) (Sum.inl 2) ^ 2 +
      (toSphere x : RepSpace 0 4) (Sum.inl 3) ^ 2)

/-- The values of `signHopf` lie on the unit sphere. -/
lemma sum_sq_signHopfCoord (x : RepSphere 0 4) : ∑ s, signHopfCoord x s ^ 2 = 1 := by
  have h := sum_sq_eq_one x
  have hq : 0 ≤ (toSphere x : RepSpace 0 4) (Sum.inl 2) ^ 2 +
      (toSphere x : RepSpace 0 4) (Sum.inl 3) ^ 2 := by positivity
  rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_one] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one]
  simp only [signHopfCoord, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt hq]
  linear_combination (4 * ((toSphere x : RepSpace 0 4) (Sum.inl 2) ^ 2 +
    (toSphere x : RepSpace 0 4) (Sum.inl 3) ^ 2)) * h

/-- The coordinates of `signHopf` are continuous. -/
lemma continuous_signHopfCoord (s : Fin 3 ⊕ Fin (0 + 1)) :
    Continuous fun x : RepSphere 0 4 ↦ signHopfCoord x s := by
  have hc (k : Fin 4 ⊕ Fin (0 + 1)) :
      Continuous fun x : RepSphere 0 4 ↦ (toSphere x : RepSpace 0 4) k := continuous_coord k
  have h0 := hc (Sum.inl 0)
  have h1 := hc (Sum.inl 1)
  have h2 := hc (Sum.inl 2)
  have h3 := hc (Sum.inl 3)
  have ht := hc (Sum.inr 0)
  rcases s with j | j
  · fin_cases j
    · exact continuous_const.mul ((h2.mul h0).sub (h3.mul h1))
    · exact continuous_const.mul ((h2.mul h1).add (h3.mul h0))
    · exact (continuous_const.mul ((h2.pow 2).add (h3.pow 2)).sqrt).mul ht
  · exact continuous_const.sub (continuous_const.mul ((h2.pow 2).add (h3.pow 2)))

/-- **The Hopf construction on `S^{4σ}`**: $(z, w, t) \mapsto (2wz, 2|w|t, 1 - 2|w|^2)$, a map to
`S³`, read as the space `S^{3σ}`. -/
def signHopf : C(RepSphere 0 4, RepSphere 0 3) :=
  ⟨fun x ↦ ofCoord (signHopfCoord x) (sum_sq_signHopfCoord x),
    continuous_ofCoord _ continuous_signHopfCoord⟩

/-- The coordinates of a value of `signHopf`. -/
lemma toSphere_signHopf (x : RepSphere 0 4) (s : Fin 3 ⊕ Fin (0 + 1)) :
    (toSphere (signHopf x) : RepSpace 0 3) s = signHopfCoord x s := rfl

/-- `signHopf` sends the base point to the base point. -/
@[simp]
lemma signHopf_pt : signHopf (pt 0 4) = pt 0 3 := by
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_signHopf]
  rcases s with j | j
  · rw [toSphere_pt_inl]
    fin_cases j <;> simp [signHopfCoord]
  · rw [toSphere_pt_inr]
    simp [signHopfCoord]

/-- **`signHopf` is constant on the orbits of `C₂`**: its coordinates are products of two sign
coordinates, or depend on their squares only. -/
@[simp]
theorem signHopf_neg_one_smul (x : RepSphere 0 4) : signHopf ((-1 : C₂) • x) = signHopf x := by
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_signHopf, toSphere_signHopf]
  rcases s with j | j
  · fin_cases j <;>
      simp [signHopfCoord, toSphere_neg_one_smul_inl, toSphere_neg_one_smul_inr]
  · simp [signHopfCoord, toSphere_neg_one_smul_inl]

/-- **On the equator, over the upper hemisphere of `S^{3σ}`, `signHopf` is the projection to the
cube followed by the cube map `I³ → S³`.** -/
theorem signHopf_equator (y : RepSphere 0 3) (hy : 0 ≤ height y) :
    signHopf (equator y) = repCube 3 (toCube y) := by
  have hb : (cubeBall (toCube y) : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (diskCoord y) :=
    cubeDisk_toCube y
  have hn : ‖(cubeBall (toCube y) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 - height y ^ 2 := by
    rw [hb, EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_diskCoord y
  have hs : √(1 - ‖(cubeBall (toCube y) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) = height y := by
    rw [hn, sub_sub_cancel, Real.sqrt_sq hy]
  have e0 : (toSphere (equator y) : RepSpace 0 4) (Sum.inl 0) =
      (toSphere y : RepSpace 0 3) (Sum.inl 0) := equator_castSucc y 0
  have e1 : (toSphere (equator y) : RepSpace 0 4) (Sum.inl 1) =
      (toSphere y : RepSpace 0 3) (Sum.inl 1) := equator_castSucc y 1
  have e2 : (toSphere (equator y) : RepSpace 0 4) (Sum.inl 2) = height y := equator_castSucc y 2
  have e3 : (toSphere (equator y) : RepSpace 0 4) (Sum.inl 3) = 0 := height_equator y
  have et : (toSphere (equator y) : RepSpace 0 4) (Sum.inr 0) =
      (toSphere y : RepSpace 0 3) (Sum.inr 0) := equator_inr y 0
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_signHopf]
  rcases s with j | j
  · rw [repCube_inl, hs, hb]
    fin_cases j
    · change 2 * (_ * _ - _ * _) = 2 * height y * (toSphere y : RepSpace 0 3) (Sum.inl 0)
      rw [e0, e1, e2, e3]
      ring
    · change 2 * (_ * _ + _ * _) = 2 * height y * (toSphere y : RepSpace 0 3) (Sum.inl 1)
      rw [e0, e1, e2, e3]
      ring
    · change 2 * √(_ ^ 2 + _ ^ 2) * _ = 2 * height y * (toSphere y : RepSpace 0 3) (Sum.inr 0)
      rw [e2, e3, et, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy]
  · rw [repCube_inr, hn]
    change 1 - 2 * (_ ^ 2 + _ ^ 2) = _
    rw [e2, e3]
    ring

/-- **Complex conjugation of the source conjugates the first coordinate of `signHopf`**: after the
rotations by `π` of the plane of `x₁` and `x₃` in `S^{4σ}` and of the plane of the first and the
third coordinate in `S³`, `signHopf` is `signHopf` followed by the action of `-1` on `S^{3σ}`. -/
theorem signHopf_rot_pi (x : RepSphere 0 4) :
    rot (Sum.inl 0) (Sum.inl 2) (by decide) Real.pi
        (signHopf (rot (Sum.inl 1) (Sum.inl 3) (by decide) Real.pi x)) =
      (-1 : C₂) • signHopf x := by
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_rot_pi, toSphere_signHopf]
  rcases s with j | j
  · rw [toSphere_neg_one_smul_inl, toSphere_signHopf]
    fin_cases j
    all_goals simp [signHopfCoord, toSphere_rot_pi]
    ring
  · rw [toSphere_neg_one_smul_inr, toSphere_signHopf]
    simp [signHopfCoord, toSphere_rot_pi]

/-! ## The path from `signHopf` to its composite with the antipodal action -/

/-- **A path of maps `S^{4σ} → S³` from `signHopf` to `signHopf` followed by the action of `-1`
on `S^{3σ}`**: at the time `t` it is $R_{\pi t} \circ \mathrm{signHopf} \circ c_{\pi t}$, where
$c_\theta$ rotates the plane of the coordinates $x_1$, $x_3$ of `S^{4σ}` and $R_\theta$ the plane
of the first and the third coordinate of `S³`. -/
def signHopfPath : C(I × RepSphere 0 4, RepSphere 0 3) :=
  ⟨fun z ↦ rot (Sum.inl 0) (Sum.inl 2) (by decide) (Real.pi * z.1)
      (signHopf (rot (Sum.inl 1) (Sum.inl 3) (by decide) (Real.pi * z.1) z.2)),
    continuous_rot (i := Sum.inl 0) (j := Sum.inl 2) (by decide) (by fun_prop)
      (signHopf.continuous.comp
        (continuous_rot (i := Sum.inl 1) (j := Sum.inl 3) (by decide) (by fun_prop)
          continuous_snd))⟩

/-- The value of a stage of the path. -/
lemma signHopfPath_apply (t : I) (x : RepSphere 0 4) :
    signHopfPath (t, x) = rot (Sum.inl 0) (Sum.inl 2) (by decide) (Real.pi * t)
      (signHopf (rot (Sum.inl 1) (Sum.inl 3) (by decide) (Real.pi * t) x)) := rfl

/-- The path starts at `signHopf`. -/
@[simp]
lemma signHopfPath_zero (x : RepSphere 0 4) : signHopfPath (0, x) = signHopf x := by
  rw [signHopfPath_apply, Set.Icc.coe_zero, mul_zero, rot_zero, rot_zero]

/-- The path ends at `signHopf` followed by the action of `-1` on `S^{3σ}`. -/
@[simp]
lemma signHopfPath_one (x : RepSphere 0 4) : signHopfPath (1, x) = (-1 : C₂) • signHopf x := by
  rw [signHopfPath_apply, Set.Icc.coe_one, mul_one, signHopf_rot_pi]

/-- Every stage of the path sends the base point to the base point. -/
@[simp]
lemma signHopfPath_pt (t : I) : signHopfPath (t, pt 0 4) = pt 0 3 := by
  rw [signHopfPath_apply, rot_pt, signHopf_pt, rot_pt]

/-- Every stage of the path is constant on the orbits of `C₂`: the rotation of the source
commutes with the action, and `signHopf` is constant on the orbits. -/
@[simp]
lemma signHopfPath_smul (t : I) (u : C₂) (x : RepSphere 0 4) :
    signHopfPath (t, u • x) = signHopfPath (t, x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [signHopfPath_apply, signHopfPath_apply, rot_neg_one_smul, signHopf_neg_one_smul]

end AtlasOfSpheres
