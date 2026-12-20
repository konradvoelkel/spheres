module

public import AtlasOfSpheres.Theory.Equivariant.RepCubeSign
public import AtlasOfSpheres.Theory.Equivariant.SignHemisphere

/-!
# The maps `signHopf k : S^{(2k+2)σ} → S^{2k+1}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Write a point of `S^{(2k+2)σ}`, the unit sphere of `ℝ^{(2k+2)σ} ⊕ ℝ`, as
`(z₁, …, z_k, w, t)` with $z_l = x_{2l-2} + i x_{2l-1}$, $w = x_{2k} + i x_{2k+1}$ and the trivial
coordinate $t$. The map

$$\mathrm{signHopf}\,k\,(z, w, t) = (2wz_1, \dots, 2wz_k,\ 2|w|t,\ 1 - 2|w|^2)$$

goes to the unit sphere `S^{2k+1}`, read as the space `S^{(2k+1)σ}` without its action. For
`k = 1` and `t = 0` it is the Hopf map `S³ → S²`. It does not change under
$(z, w) \mapsto (-z, -w)$, so it is a map of `C₂`-spaces to `S^{2k+1}` with the trivial action.
Four properties are proved, and `EquivariantHopfLift.lean` uses exactly these:

* it is continuous, sends the base point to the base point (`signHopf_pt`) and is constant on the
  orbits (`signHopf_neg_one_smul`);
* on the equator `x_{2k+1} = 0`, over the upper hemisphere of `S^{(2k+1)σ}`, it is the projection
  of the hemisphere to the cube followed by TauCeti's cube map `I^{2k+1} → S^{2k+1}`
  (`signHopf_equator`): the map that the fibre of the restriction
  `Map_*(S^{(2k+1)σ}, X)^{C₂} → Map_*(S^{2kσ}, X)^{C₂}` is read by;
* for odd `k`, complex conjugation of all `z_l` and of `w` negates the `k + 1` coordinates
  `x_1, x_3, …, x_{2k+1}`, an even number, so it is the product of the rotations by `π` in the
  planes `(x_{4l+1}, x_{4l+3})` (`signHopfSrcPlanes`); it conjugates the first `2k` coordinates of
  the value, and after the rotations by `π` in the planes `(x_{4l}, x_{4l+2})` of `S^{2k+1}`
  (`signHopfTgtPlanes`) this is the action of `-1` on `S^{(2k+1)σ}` (`signHopf_rotList_pi`). The
  rotations by `πt` give a path `signHopfPath` of `C₂`-invariant based maps from `signHopf k` to
  its composite with the action of `-1`.

## Generality

The rotations (`RepSphere.rot`, `RepSphere.rotList`) are defined for every `S^{m + nσ}` and every
list of planes of sign coordinates. The map and the first two properties are for every `k`, the
third for odd `k` only: for even `k` the conjugation negates an odd number of coordinates and is
not a product of rotations. In fact `signHopf k` is constant on the orbits of the whole circle
acting by $(\lambda z, \bar\lambda w)$; only the subgroup `C₂ = {±1}` is used, because the
spheres `S^{bσ}` are spheres of `C₂`.

## References

No source was read for this file; the formula and the proofs here are ours.
-/

@[expose] public section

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
    · exact ((Real.continuous_cos.comp hθ).mul (hc i)).sub
        ((Real.continuous_sin.comp hθ).mul (hc j))
    · exact ((Real.continuous_sin.comp hθ).mul (hc i)).add
        ((Real.continuous_cos.comp hθ).mul (hc j))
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
      ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl,
      ite_eq_right Sum.inr_ne_inl,
      toSphere_neg_one_smul_inr]

/-! ## Several rotations at once -/

/-- A pair of distinct sign coordinates of `S^{m + nσ}`: the plane of a rotation. -/
abbrev SignPlane (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- **The composite of the rotations by the angle `θ` in the planes of the list `L`.** -/
def rotList (L : List (SignPlane n)) (θ : ℝ) (x : RepSphere m n) : RepSphere m n :=
  L.foldr (fun p y ↦ rot (Sum.inl p.1.1) (Sum.inl p.1.2) (Sum.inl_injective.ne p.2) θ y) x

/-- The rotations of a list with one more plane. -/
lemma rotList_cons (p : SignPlane n) (L : List (SignPlane n)) (θ : ℝ) (x : RepSphere m n) :
    rotList (p :: L) θ x =
      rot (Sum.inl p.1.1) (Sum.inl p.1.2) (Sum.inl_injective.ne p.2) θ (rotList L θ x) := rfl

/-- The rotations of a list are continuous in the angle and the point. -/
lemma continuous_rotList {T : Type*} [TopologicalSpace T] (L : List (SignPlane n)) {θ : T → ℝ}
    {x : T → RepSphere m n} (hθ : Continuous θ) (hx : Continuous x) :
    Continuous fun t ↦ rotList L (θ t) (x t) := by
  induction L with
  | nil => exact hx
  | cons p L ih => exact continuous_rot (Sum.inl_injective.ne p.2) hθ ih

/-- The rotations by the angle `0` are the identity. -/
@[simp]
lemma rotList_zero (L : List (SignPlane n)) (x : RepSphere m n) : rotList L 0 x = x := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [rotList_cons, ih, rot_zero]

/-- The rotations fix the base point. -/
@[simp]
lemma rotList_pt (L : List (SignPlane n)) (θ : ℝ) : rotList L θ (pt m n) = pt m n := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [rotList_cons, ih, rot_pt]

/-- The rotations are maps of `C₂`-spaces. -/
lemma rotList_neg_one_smul (L : List (SignPlane n)) (θ : ℝ) (x : RepSphere m n) :
    rotList L θ ((-1 : C₂) • x) = (-1 : C₂) • rotList L θ x := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [rotList_cons, rotList_cons, ih, rot_neg_one_smul]

/-- The rotations do not change the trivial coordinates. -/
lemma toSphere_rotList_inr (L : List (SignPlane n)) (θ : ℝ) (x : RepSphere m n)
    (i : Fin (m + 1)) :
    (toSphere (rotList L θ x) : RepSpace m n) (Sum.inr i) =
      (toSphere x : RepSpace m n) (Sum.inr i) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [rotList_cons, toSphere_rot, rotCoord, ite_eq_right Sum.inr_ne_inl,
      ite_eq_right Sum.inr_ne_inl, ih]

/-- **The rotations by `π` in pairwise disjoint planes change the sign of the coordinates of the
planes**, and of no other coordinate. -/
lemma toSphere_rotList_pi_inl (L : List (SignPlane n))
    (hL : L.Pairwise fun p q ↦ p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2)
    (x : RepSphere m n) (j : Fin n) :
    (toSphere (rotList L Real.pi x) : RepSpace m n) (Sum.inl j) =
      if ∃ p ∈ L, j = p.1.1 ∨ j = p.1.2 then -(toSphere x : RepSpace m n) (Sum.inl j)
      else (toSphere x : RepSpace m n) (Sum.inl j) := by
  induction L with
  | nil => simp [rotList]
  | cons p L ih =>
    rw [List.pairwise_cons] at hL
    rw [rotList_cons, toSphere_rot_pi, ih hL.2]
    by_cases hj : j = p.1.1 ∨ j = p.1.2
    · have hn : ¬ ∃ q ∈ L, j = q.1.1 ∨ j = q.1.2 := by
        rintro ⟨q, hq, hjq⟩
        have := hL.1 q hq
        rcases hj with rfl | rfl <;> rcases hjq with h | h <;> tauto
      rw [ite_eq_left (by simpa using hj), ite_eq_right hn, ite_eq_left ⟨p, by simp, hj⟩]
    · rw [ite_eq_right (by simpa using hj)]
      simp only [List.mem_cons, exists_eq_or_imp, hj, false_or]

/-! ## Sign coordinates indexed by natural numbers -/

/-- The `i`-th sign coordinate of a point of `S^{m + nσ}`, and `0` for `i ≥ n`. -/
def signCoord (x : RepSphere m n) (i : ℕ) : ℝ :=
  if h : i < n then (toSphere x : RepSpace m n) (Sum.inl ⟨i, h⟩) else 0

/-- A sign coordinate is continuous. -/
lemma continuous_signCoord (i : ℕ) : Continuous fun x : RepSphere m n ↦ signCoord x i := by
  by_cases h : i < n
  · simp only [signCoord, dite_eq_left h]
    exact continuous_coord _
  · simp only [signCoord, dite_eq_right h]
    exact continuous_const

/-- The action of `-1` changes the sign of the sign coordinates. -/
@[simp]
lemma signCoord_neg_one_smul (x : RepSphere m n) (i : ℕ) :
    signCoord ((-1 : C₂) • x) i = -signCoord x i := by
  by_cases h : i < n
  · simp only [signCoord, dite_eq_left h]
    exact toSphere_neg_one_smul_inl x _
  · simp only [signCoord, dite_eq_right h, neg_zero]

/-- The sign coordinates of the base point vanish. -/
@[simp]
lemma signCoord_pt (i : ℕ) : signCoord (pt m n) i = 0 := by
  by_cases h : i < n
  · simp only [signCoord, dite_eq_left h]
    exact toSphere_pt_inl _
  · simp only [signCoord, dite_eq_right h]

/-- The sum of the squares of the sign and the trivial coordinates is `1`. -/
lemma sum_range_sq_signCoord (x : RepSphere m n) :
    ∑ i ∈ Finset.range n, signCoord x i ^ 2 + ∑ i, (toSphere x : RepSpace m n) (Sum.inr i) ^ 2 =
      1 := by
  have h := sum_sq_eq_one x
  rw [Fintype.sum_sum_type] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ signCoord x i ^ 2)]
  simpa [signCoord] using h

/-- The rotations by `π` in the planes of `L` change the sign of the sign coordinates in the
planes, described by a property `P` of their indices. -/
lemma signCoord_rotList_pi (L : List (SignPlane n))
    (hL : L.Pairwise fun p q ↦ p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2)
    {P : ℕ → Prop} [DecidablePred P] (hP : ∀ j : Fin n, (∃ p ∈ L, j = p.1.1 ∨ j = p.1.2) ↔ P j)
    (x : RepSphere m n) (i : ℕ) :
    signCoord (rotList L Real.pi x) i = if P i then -signCoord x i else signCoord x i := by
  by_cases h : i < n
  · simp only [signCoord, dite_eq_left h, toSphere_rotList_pi_inl L hL, hP ⟨i, h⟩]
  · simp [signCoord, h]

/-- The sign coordinates of a point of the equator are those of the point. -/
lemma signCoord_equator (y : RepSphere m n) {i : ℕ} (hi : i < n) :
    signCoord (equator y) i = signCoord y i := by
  rw [signCoord, dite_eq_left (by omega), signCoord, dite_eq_left hi]
  exact equator_castSucc y ⟨i, hi⟩

/-- The last sign coordinate of a point of the equator is `0`. -/
lemma signCoord_equator_self (y : RepSphere m n) : signCoord (equator y) n = 0 := by
  rw [signCoord, dite_eq_left (by omega)]
  exact height_equator y

/-- The height is the last sign coordinate. -/
lemma height_eq_signCoord (y : RepSphere m (n + 1)) : height y = signCoord y n := by
  rw [signCoord, dite_eq_left (by omega)]
  rfl

/-- The coordinates of the projection to the disc: the first sign coordinates, then the trivial
coordinate. -/
lemma diskCoord_apply {b : ℕ} (y : RepSphere 0 (b + 1)) (j : Fin (b + 1)) :
    diskCoord y j =
      if (j : ℕ) = b then (toSphere y : RepSpace 0 (b + 1)) (Sum.inr 0) else signCoord y j := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · rw [diskCoord, Fin.snoc_last, ite_eq_left (Fin.val_last b)]
  · have hj := j.isLt
    rw [diskCoord, Fin.snoc_castSucc, ite_eq_right (by simp only [Fin.val_castSucc]; omega),
      signCoord,
      dite_eq_left (by simp only [Fin.val_castSucc]; omega)]

end RepSphere

open RepSphere

/-! ## The map -/

section Map

variable (k : ℕ)

/-- `|w|²` for the last two sign coordinates `w = x_{2k} + i x_{2k+1}` of a point of
`S^{(2k+2)σ}`. -/
def hopfNormW (x : RepSphere 0 (2 * k + 1 + 1)) : ℝ :=
  signCoord x (2 * k) ^ 2 + signCoord x (2 * k + 1) ^ 2

/-- The sign coordinates of `signHopf k`, indexed by `ℕ`: for `j < 2k` the real part (`j` even)
and the imaginary part (`j` odd) of `2 w z_{⌊j/2⌋}`, where `z_l = x_{2l} + i x_{2l+1}`, and
`2|w|t` for `j = 2k`. -/
def signHopfCoordNat (x : RepSphere 0 (2 * k + 1 + 1)) (j : ℕ) : ℝ :=
  if j = 2 * k then
    2 * √(hopfNormW k x) * (toSphere x : RepSpace 0 (2 * k + 1 + 1)) (Sum.inr 0)
  else if j % 2 = 0 then
    2 * (signCoord x (2 * k) * signCoord x j - signCoord x (2 * k + 1) * signCoord x (j + 1))
  else 2 * (signCoord x (2 * k) * signCoord x j + signCoord x (2 * k + 1) * signCoord x (j - 1))

/-- The coordinates of `signHopf k`: `signHopfCoordNat` and `1 - 2|w|²` as the trivial
coordinate. -/
def signHopfCoord (x : RepSphere 0 (2 * k + 1 + 1)) : Fin (2 * k + 1) ⊕ Fin (0 + 1) → ℝ :=
  Sum.elim (fun j ↦ signHopfCoordNat k x j) fun _ ↦ 1 - 2 * hopfNormW k x

/-- A sum over `2i` terms as a sum over `i` pairs. -/
lemma sum_range_two_mul (f : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (2 * i), f j = ∑ l ∈ Finset.range i, (f (2 * l) + f (2 * l + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- `|2wz|² = 4|w|²|z|²`, summed over the `k` complex coordinates `z_l`. -/
lemma sum_sq_signHopfCoordNat (x : RepSphere 0 (2 * k + 1 + 1)) :
    ∑ j ∈ Finset.range (2 * k), signHopfCoordNat k x j ^ 2 =
      4 * hopfNormW k x * ∑ j ∈ Finset.range (2 * k), signCoord x j ^ 2 := by
  rw [sum_range_two_mul, sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl := Finset.mem_range.1 hl
  have h1 : 2 * l ≠ 2 * k := by omega
  have h2 : 2 * l % 2 = 0 := by omega
  have h3 : 2 * l + 1 ≠ 2 * k := by omega
  have h4 : ¬ (2 * l + 1) % 2 = 0 := by omega
  have h5 : 2 * l + 1 - 1 = 2 * l := by omega
  simp only [signHopfCoordNat, h1, h2, h3, h4, h5, ite_false, ite_true, hopfNormW]
  ring

/-- The values of `signHopf k` lie on the unit sphere. -/
lemma sum_sq_signHopfCoord (x : RepSphere 0 (2 * k + 1 + 1)) :
    ∑ s, signHopfCoord k x s ^ 2 = 1 := by
  have h := sum_range_sq_signCoord x
  rw [Fin.sum_univ_one, Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hw : 0 ≤ hopfNormW k x := by
    unfold hopfNormW
    positivity
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [signHopfCoord, Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ signHopfCoordNat k x j ^ 2), Finset.sum_range_succ,
    sum_sq_signHopfCoordNat, signHopfCoordNat, ite_eq_left rfl, mul_pow, mul_pow, Real.sq_sqrt hw]
  unfold hopfNormW
  linear_combination 4 * (signCoord x (2 * k) ^ 2 + signCoord x (2 * k + 1) ^ 2) * h

/-- `|w|²` is continuous. -/
lemma continuous_hopfNormW : Continuous fun x : RepSphere 0 (2 * k + 1 + 1) ↦ hopfNormW k x :=
  ((continuous_signCoord _).pow 2).add ((continuous_signCoord _).pow 2)

/-- The coordinates of `signHopf k` are continuous. -/
lemma continuous_signHopfCoordNat (j : ℕ) :
    Continuous fun x : RepSphere 0 (2 * k + 1 + 1) ↦ signHopfCoordNat k x j := by
  by_cases h1 : j = 2 * k
  · simp only [signHopfCoordNat, ite_eq_left h1]
    exact (continuous_const.mul (continuous_hopfNormW k).sqrt).mul (continuous_coord _)
  · by_cases h2 : j % 2 = 0
    · simp only [signHopfCoordNat, ite_eq_right h1, ite_eq_left h2]
      exact continuous_const.mul (((continuous_signCoord _).mul (continuous_signCoord _)).sub
        ((continuous_signCoord _).mul (continuous_signCoord _)))
    · simp only [signHopfCoordNat, ite_eq_right h1, ite_eq_right h2]
      exact continuous_const.mul (((continuous_signCoord _).mul (continuous_signCoord _)).add
        ((continuous_signCoord _).mul (continuous_signCoord _)))

/-- **The map `signHopf k : S^{(2k+2)σ} → S^{2k+1}`**:
$(z_1, \dots, z_k, w, t) \mapsto (2wz_1, \dots, 2wz_k,\ 2|w|t,\ 1 - 2|w|^2)$, with the target read
as the space `S^{(2k+1)σ}`. -/
def signHopf : C(RepSphere 0 (2 * k + 1 + 1), RepSphere 0 (2 * k + 1)) :=
  ⟨fun x ↦ ofCoord (signHopfCoord k x) (sum_sq_signHopfCoord k x),
    continuous_ofCoord _ fun s ↦ by
      rcases s with j | j
      · exact continuous_signHopfCoordNat k j
      · exact continuous_const.sub (continuous_const.mul (continuous_hopfNormW k))⟩

/-- The coordinates of a value of `signHopf k`. -/
lemma toSphere_signHopf (x : RepSphere 0 (2 * k + 1 + 1)) (s : Fin (2 * k + 1) ⊕ Fin (0 + 1)) :
    (toSphere (signHopf k x) : RepSpace 0 (2 * k + 1)) s = signHopfCoord k x s := rfl

/-- `signHopf k` sends the base point to the base point. -/
@[simp]
lemma signHopf_pt : signHopf k (pt 0 (2 * k + 1 + 1)) = pt 0 (2 * k + 1) := by
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_signHopf]
  rcases s with j | j
  · rw [toSphere_pt_inl]
    simp [signHopfCoord, signHopfCoordNat, hopfNormW]
  · rw [toSphere_pt_inr]
    simp [signHopfCoord, hopfNormW]

/-- **`signHopf k` is constant on the orbits of `C₂`**: its coordinates are products of two sign
coordinates, or depend on their squares only. -/
@[simp]
theorem signHopf_neg_one_smul (x : RepSphere 0 (2 * k + 1 + 1)) :
    signHopf k ((-1 : C₂) • x) = signHopf k x := by
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_signHopf, toSphere_signHopf]
  rcases s with j | j
  · simp only [signHopfCoord, Sum.elim_inl, signHopfCoordNat, hopfNormW, signCoord_neg_one_smul,
      toSphere_neg_one_smul_inr, neg_sq, neg_mul_neg]
  · simp only [signHopfCoord, Sum.elim_inr, hopfNormW, signCoord_neg_one_smul, neg_sq]

/-- `signHopf k` is constant on the orbits of `C₂`, for every element of `C₂`. -/
lemma signHopf_smul (u : C₂) (x : RepSphere 0 (2 * k + 1 + 1)) :
    signHopf k (u • x) = signHopf k x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · exact signHopf_neg_one_smul k x

/-- **On the equator, over the upper hemisphere of `S^{(2k+1)σ}`, `signHopf k` is the projection
to the cube followed by the cube map `I^{2k+1} → S^{2k+1}`.** On the equator `w = h` is the height
and real, and `(2hz, 2ht, 1 - 2h²)` is the cube map at the point `(z, t)` of the disc, whose
norm is `√(1 - h²)`. -/
theorem signHopf_equator (y : RepSphere 0 (2 * k + 1)) (hy : 0 ≤ height y) :
    signHopf k (equator y) = repCube (2 * k + 1) (toCube y) := by
  have hb : (cubeBall (toCube y) : EuclideanSpace ℝ (Fin (2 * k + 1))) =
      WithLp.toLp 2 (diskCoord y) := cubeDisk_toCube y
  have hn :
      ‖(cubeBall (toCube y) : EuclideanSpace ℝ (Fin (2 * k + 1)))‖ ^ 2 = 1 - height y ^ 2 := by
    rw [hb, EuclideanSpace.real_norm_sq_eq]
    exact sum_sq_diskCoord y
  have hs : √(1 - ‖(cubeBall (toCube y) : EuclideanSpace ℝ (Fin (2 * k + 1)))‖ ^ 2) = height y := by
    rw [hn, sub_sub_cancel, Real.sqrt_sq hy]
  have hh : height y = signCoord y (2 * k) := height_eq_signCoord y
  have hy' : 0 ≤ signCoord y (2 * k) := hh ▸ hy
  have e2 : signCoord (equator y) (2 * k) = signCoord y (2 * k) := signCoord_equator y (by omega)
  have e3 : signCoord (equator y) (2 * k + 1) = 0 := signCoord_equator_self y
  have et : (toSphere (equator y) : RepSpace 0 (2 * k + 1 + 1)) (Sum.inr 0) =
      (toSphere y : RepSpace 0 (2 * k + 1)) (Sum.inr 0) := equator_inr y 0
  refine ext_toSphere fun s ↦ ?_
  rw [toSphere_signHopf]
  rcases s with j | j
  · rw [repCube_inl, hs, hb]
    change signHopfCoordNat k (equator y) j = 2 * height y * diskCoord y j
    rw [diskCoord_apply, hh]
    by_cases h1 : (j : ℕ) = 2 * k
    · rw [ite_eq_left h1, signHopfCoordNat, ite_eq_left h1, hopfNormW, e2, e3, zero_pow two_ne_zero,
        add_zero, Real.sqrt_sq hy', et]
    · have ej : signCoord (equator y) j = signCoord y j := signCoord_equator y (by omega)
      rw [ite_eq_right h1, signHopfCoordNat, ite_eq_right h1, ej, e2, e3]
      split_ifs <;> ring
  · rw [repCube_inr, hn]
    change 1 - 2 * hopfNormW k (equator y) = _
    rw [hopfNormW, e2, e3, ← hh]
    ring

end Map

/-! ## The rotation by `π` for odd `k` -/

section Rotation

variable (k : ℕ) (hk : Odd k)

include hk in
/-- The planes of the rotation of the source: `(x_{4l+1}, x_{4l+3})` for `4l + 3 ≤ 2k + 1`. They
are the imaginary parts of `z_{2l}` and `z_{2l+1}`, the last one `w`; `k + 1` is even. -/
def signHopfSrcPlanes : List (SignPlane (2 * k + 1 + 1)) :=
  (List.finRange (k / 2 + 1)).map fun l : Fin (k / 2 + 1) ↦
    ⟨(⟨4 * (l : ℕ) + 1, by have := l.isLt; have := Nat.odd_iff.1 hk; omega⟩,
      ⟨4 * (l : ℕ) + 3, by have := l.isLt; have := Nat.odd_iff.1 hk; omega⟩), by simp [Fin.ext_iff]⟩

include hk in
/-- The planes of the rotation of the target: `(x_{4l}, x_{4l+2})` for `4l + 2 ≤ 2k`. They are the
real parts of `2wz_l` and the coordinate `2|w|t`. -/
def signHopfTgtPlanes : List (SignPlane (2 * k + 1)) :=
  (List.finRange (k / 2 + 1)).map fun l : Fin (k / 2 + 1) ↦
    ⟨(⟨4 * (l : ℕ), by have := l.isLt; have := Nat.odd_iff.1 hk; omega⟩,
      ⟨4 * (l : ℕ) + 2, by have := l.isLt; have := Nat.odd_iff.1 hk; omega⟩), by simp [Fin.ext_iff]⟩

/-- The source planes of the sign Hopf construction are pairwise disjoint: no two of them share a
coordinate. -/
lemma pairwise_signHopfSrcPlanes : (signHopfSrcPlanes k hk).Pairwise
    fun p q ↦ p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 := by
  rw [signHopfSrcPlanes, List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {a b} hab ↦ ?_
  rw [Fin.lt_def] at hab
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- The target planes of the sign Hopf construction are pairwise disjoint: no two of them share a
coordinate. -/
lemma pairwise_signHopfTgtPlanes : (signHopfTgtPlanes k hk).Pairwise
    fun p q ↦ p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 := by
  rw [signHopfTgtPlanes, List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {a b} hab ↦ ?_
  rw [Fin.lt_def] at hab
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- The coordinates in the planes of the source are the odd ones. -/
lemma mem_signHopfSrcPlanes (j : Fin (2 * k + 1 + 1)) :
    (∃ p ∈ signHopfSrcPlanes k hk, j = p.1.1 ∨ j = p.1.2) ↔ (j : ℕ) % 2 = 1 := by
  have hj := j.isLt
  have := Nat.odd_iff.1 hk
  constructor
  · rintro ⟨p, hp, hjp⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hp
    have hl := l.isLt
    rcases hjp with h | h <;> rw [h] <;> dsimp only <;> omega
  · intro h
    refine ⟨_, List.mem_map.2 ⟨⟨(j : ℕ) / 4, by omega⟩, List.mem_finRange _, rfl⟩, ?_⟩
    dsimp only
    simp only [Fin.ext_iff]
    omega

/-- The coordinates in the planes of the target are the even ones. -/
lemma mem_signHopfTgtPlanes (j : Fin (2 * k + 1)) :
    (∃ p ∈ signHopfTgtPlanes k hk, j = p.1.1 ∨ j = p.1.2) ↔ (j : ℕ) % 2 = 0 := by
  have hj := j.isLt
  have := Nat.odd_iff.1 hk
  constructor
  · rintro ⟨p, hp, hjp⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hp
    have hl := l.isLt
    rcases hjp with h | h <;> rw [h] <;> dsimp only <;> omega
  · intro h
    refine ⟨_, List.mem_map.2 ⟨⟨(j : ℕ) / 4, by omega⟩, List.mem_finRange _, rfl⟩, ?_⟩
    dsimp only
    simp only [Fin.ext_iff]
    omega

/-- **For odd `k`, conjugation of the source conjugates the first coordinates of `signHopf k`**:
after the rotations by `π` of the planes `signHopfSrcPlanes` of `S^{(2k+2)σ}` (they change the
sign of the imaginary parts of the `z_l` and of `w`) and of the planes `signHopfTgtPlanes` of
`S^{2k+1}` (they change the sign of the coordinates that conjugation keeps), `signHopf k` is
`signHopf k` followed by the action of `-1` on `S^{(2k+1)σ}`. -/
theorem signHopf_rotList_pi (x : RepSphere 0 (2 * k + 1 + 1)) :
    rotList (signHopfTgtPlanes k hk) Real.pi
        (signHopf k (rotList (signHopfSrcPlanes k hk) Real.pi x)) =
      (-1 : C₂) • signHopf k x := by
  have hk' := Nat.odd_iff.1 hk
  have hc := signCoord_rotList_pi _ (pairwise_signHopfSrcPlanes k hk) (P := fun i ↦ i % 2 = 1)
    (mem_signHopfSrcPlanes k hk) x
  have e0 : (2 * k) % 2 = 1 ↔ False := iff_false_intro (by omega)
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  refine ext_toSphere fun s ↦ ?_
  rcases s with j | j
  · rw [toSphere_rotList_pi_inl _ (pairwise_signHopfTgtPlanes k hk), toSphere_neg_one_smul_inl,
      toSphere_signHopf, toSphere_signHopf]
    simp only [mem_signHopfTgtPlanes k hk]
    simp only [signHopfCoord, Sum.elim_inl, signHopfCoordNat, hopfNormW, hc, toSphere_rotList_inr,
      e0, e1, ite_true, ite_false, neg_sq]
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
    · have ej : ((j : ℕ) + 1) % 2 = 1 := by omega
      simp only [h, ej, Nat.zero_ne_one, ite_true, ite_false]
      split_ifs <;> ring
    · have ej : ((j : ℕ) - 1) % 2 = 1 ↔ False := iff_false_intro (by omega)
      have h1 : (j : ℕ) ≠ 2 * k := by omega
      simp only [h, ej, h1, Nat.one_ne_zero, ite_true, ite_false]
      ring
  · rw [toSphere_rotList_inr, toSphere_neg_one_smul_inr, toSphere_signHopf, toSphere_signHopf]
    simp only [signHopfCoord, Sum.elim_inr, hopfNormW, hc, e0, e1, ite_true, ite_false, neg_sq]

/-! ## The path from `signHopf k` to its composite with the antipodal action -/

/-- **A path of maps `S^{(2k+2)σ} → S^{2k+1}` from `signHopf k` to `signHopf k` followed by the
action of `-1` on `S^{(2k+1)σ}`**, for odd `k`: at the time `t` it is
$R_{\pi t} \circ \mathrm{signHopf}\,k \circ c_{\pi t}$, where $c_\theta$ and $R_\theta$ are the
rotations by `θ` in the planes `signHopfSrcPlanes` and `signHopfTgtPlanes`. -/
def signHopfPath : C(I × RepSphere 0 (2 * k + 1 + 1), RepSphere 0 (2 * k + 1)) :=
  ⟨fun z ↦ rotList (signHopfTgtPlanes k hk) (Real.pi * z.1)
      (signHopf k (rotList (signHopfSrcPlanes k hk) (Real.pi * z.1) z.2)),
    continuous_rotList _ (by fun_prop)
      ((signHopf k).continuous.comp (continuous_rotList _ (by fun_prop) continuous_snd))⟩

/-- The value of a stage of the path. -/
lemma signHopfPath_apply (t : I) (x : RepSphere 0 (2 * k + 1 + 1)) :
    signHopfPath k hk (t, x) = rotList (signHopfTgtPlanes k hk) (Real.pi * t)
      (signHopf k (rotList (signHopfSrcPlanes k hk) (Real.pi * t) x)) := rfl

/-- The path starts at `signHopf k`. -/
@[simp]
lemma signHopfPath_zero (x : RepSphere 0 (2 * k + 1 + 1)) :
    signHopfPath k hk (0, x) = signHopf k x := by
  rw [signHopfPath_apply, Set.Icc.coe_zero, mul_zero, rotList_zero, rotList_zero]

/-- The path ends at `signHopf k` followed by the action of `-1` on `S^{(2k+1)σ}`. -/
@[simp]
lemma signHopfPath_one (x : RepSphere 0 (2 * k + 1 + 1)) :
    signHopfPath k hk (1, x) = (-1 : C₂) • signHopf k x := by
  rw [signHopfPath_apply, Set.Icc.coe_one, mul_one, signHopf_rotList_pi]

/-- Every stage of the path sends the base point to the base point. -/
@[simp]
lemma signHopfPath_pt (t : I) : signHopfPath k hk (t, pt 0 (2 * k + 1 + 1)) = pt 0 (2 * k + 1) := by
  rw [signHopfPath_apply, rotList_pt, signHopf_pt, rotList_pt]

/-- Every stage of the path is constant on the orbits of `C₂`: the rotations of the source commute
with the action, and `signHopf k` is constant on the orbits. -/
@[simp]
lemma signHopfPath_smul (t : I) (u : C₂) (x : RepSphere 0 (2 * k + 1 + 1)) :
    signHopfPath k hk (t, u • x) = signHopfPath k hk (t, x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [signHopfPath_apply, signHopfPath_apply, rotList_neg_one_smul, signHopf_neg_one_smul]

end Rotation

end AtlasOfSpheres
