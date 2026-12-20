module

public import AtlasOfSpheres.Theory.Equivariant.Equivariant
public import AtlasOfSpheres.Theory.Foundations.CubeLifting

/-!
# The equator and the upper hemisphere of `S^{bσ}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

In the sphere `S^{m+(n+1)σ}` the points whose last sign coordinate (`RepSphere.height`) vanishes are
the sphere `S^{m+nσ}` (`RepSphere.equator`). The generator of `C₂` changes the sign of the height,
so `S^{(b+1)σ}` is the equator `S^{bσ}` with one free cell `C₂ × D^{b+1}` attached: the upper
hemisphere, parametrized by the cube `I^{b+1}` (`RepSphere.hemisphere`, with the projection
`RepSphere.toCube`), and its translate.
-/

@[expose] public section

open Metric MulAction Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

namespace RepSphere

variable {m n : ℕ}

/-- Each coordinate of a point of `S^{m+nσ}` depends continuously on the point. -/
theorem continuous_coord (s : Fin n ⊕ Fin (m + 1)) :
    Continuous fun x : RepSphere m n ↦ (toSphere x : RepSpace m n) s :=
  (PiLp.continuous_apply 2 _ s).comp (continuous_subtypeVal.comp homeomorphSphere.continuous)

/-- A point of `S^{m + nσ}` from its coordinates. -/
noncomputable def ofCoord (v : Fin n ⊕ Fin (m + 1) → ℝ) (hv : ∑ s, v s ^ 2 = 1) : RepSphere m n :=
  toSphere.symm ⟨WithLp.toLp 2 v, by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      EuclideanSpace.real_norm_sq_eq]
    simpa using hv⟩

/-- The coordinates of `ofCoord v hv` are the entries of `v`. -/
@[simp]
theorem toSphere_ofCoord (v : Fin n ⊕ Fin (m + 1) → ℝ) (hv : ∑ s, v s ^ 2 = 1) (s) :
    (toSphere (ofCoord v hv) : RepSpace m n) s = v s := rfl

/-- Two points of `S^{m+nσ}` with the same coordinates are equal. -/
theorem ext_toSphere {x y : RepSphere m n}
    (h : ∀ s, (toSphere x : RepSpace m n) s = (toSphere y : RepSpace m n) s) : x = y := by
  ext1; ext s; exact h s

/-- A family of unit coordinate vectors that is continuous in each coordinate is a continuous family
of points of `S^{m+nσ}`. -/
theorem continuous_ofCoord {T : Type*} [TopologicalSpace T] {v : T → Fin n ⊕ Fin (m + 1) → ℝ}
    (hv : ∀ t, ∑ s, v t s ^ 2 = 1) (hc : ∀ s, Continuous fun t ↦ v t s) :
    Continuous fun t ↦ ofCoord (v t) (hv t) :=
  homeomorphSphere.symm.continuous.comp
    (((PiLp.continuous_toLp 2 _).comp (continuous_pi hc)).subtype_mk _)

/-- The generator of `C₂` changes the sign of every sign coordinate. -/
theorem toSphere_neg_one_smul_inl (x : RepSphere m n) (j : Fin n) :
    (toSphere ((-1 : C₂) • x) : RepSpace m n) (Sum.inl j) =
      -(toSphere x : RepSpace m n) (Sum.inl j) := by
  simp [toSphere_smul, signRep]

/-- The generator of `C₂` fixes every trivial coordinate. -/
theorem toSphere_neg_one_smul_inr (x : RepSphere m n) (i : Fin (m + 1)) :
    (toSphere ((-1 : C₂) • x) : RepSpace m n) (Sum.inr i) =
      (toSphere x : RepSpace m n) (Sum.inr i) := by
  simp [toSphere_smul, signRep]

/-- The last sign coordinate. -/
noncomputable def height (x : RepSphere m (n + 1)) : ℝ :=
  (toSphere x : RepSpace m (n + 1)) (Sum.inl (Fin.last n))

/-- The height is a continuous function on `S^{m+(n+1)σ}`. -/
theorem continuous_height : Continuous (height : RepSphere m (n + 1) → ℝ) := continuous_coord _

/-- The generator of `C₂` changes the sign of the height. -/
@[simp]
theorem height_neg_one_smul (x : RepSphere m (n + 1)) : height ((-1 : C₂) • x) = -height x :=
  toSphere_neg_one_smul_inl _ _

/-- The coordinates of a point of the equator. -/
noncomputable def equatorCoord (x : RepSphere m n) : Fin (n + 1) ⊕ Fin (m + 1) → ℝ :=
  Sum.elim (Fin.snoc (fun j ↦ (toSphere x : RepSpace m n) (Sum.inl j)) 0)
    fun i ↦ (toSphere x : RepSpace m n) (Sum.inr i)

/-- The coordinates of a point of the equator form a unit vector. -/
theorem sum_sq_equatorCoord (x : RepSphere m n) : ∑ s, equatorCoord x s ^ 2 = 1 := by
  have := sum_sq_eq_one x
  rw [Fintype.sum_sum_type] at this ⊢
  simpa [equatorCoord, Fin.sum_univ_castSucc] using this

/-- Each coordinate of the equator point over `x` depends continuously on `x`. -/
theorem continuous_equatorCoord (s : Fin (n + 1) ⊕ Fin (m + 1)) :
    Continuous fun x : RepSphere m n ↦ equatorCoord x s := by
  rcases s with j | i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa [equatorCoord] using continuous_const
    · simpa [equatorCoord] using continuous_coord (Sum.inl j)
  · exact continuous_coord (Sum.inr i)

/-- The inclusion `S^{m + nσ} → S^{m + (n+1)σ}` of the equator, the points whose last sign
coordinate vanishes. -/
noncomputable def equator : C(RepSphere m n, RepSphere m (n + 1)) :=
  ⟨fun x ↦ ofCoord (equatorCoord x) (sum_sq_equatorCoord x),
    continuous_ofCoord _ continuous_equatorCoord⟩

/-- The first `n` sign coordinates of `equator x` are the sign coordinates of `x`. -/
theorem equator_castSucc (x : RepSphere m n) (j : Fin n) :
    (toSphere (equator x) : RepSpace m (n + 1)) (Sum.inl j.castSucc) =
      (toSphere x : RepSpace m n) (Sum.inl j) := by
  refine (toSphere_ofCoord _ (sum_sq_equatorCoord x) _).trans ?_
  simp [equatorCoord]

/-- The trivial coordinates of `equator x` are those of `x`. -/
theorem equator_inr (x : RepSphere m n) (i : Fin (m + 1)) :
    (toSphere (equator x) : RepSpace m (n + 1)) (Sum.inr i) =
      (toSphere x : RepSpace m n) (Sum.inr i) := rfl

/-- Points of the equator have height `0`. -/
@[simp]
theorem height_equator (x : RepSphere m n) : height (equator x) = 0 := by
  refine (toSphere_ofCoord _ (sum_sq_equatorCoord x) _).trans ?_
  simp [equatorCoord]

/-- The points of height `0` lie on the equator. -/
noncomputable def dropHeight (x : {x : RepSphere m (n + 1) // height x = 0}) : RepSphere m n :=
  ofCoord (Sum.elim (fun j ↦ (toSphere x.1 : RepSpace m (n + 1)) (Sum.inl j.castSucc))
      fun i ↦ (toSphere x.1 : RepSpace m (n + 1)) (Sum.inr i)) (by
    have := sum_sq_eq_one x.1
    have h0 : (toSphere x.1 : RepSpace m (n + 1)) (Sum.inl (Fin.last n)) = 0 := x.2
    rw [Fintype.sum_sum_type] at this ⊢
    simpa [Fin.sum_univ_castSucc, h0] using this)

/-- The map `dropHeight` from the points of height `0` to `S^{m+nσ}` is continuous. -/
theorem continuous_dropHeight :
    Continuous (dropHeight : {x : RepSphere m (n + 1) // height x = 0} → RepSphere m n) :=
  continuous_ofCoord _ (by
    rintro (j | i)
    · exact (continuous_coord _).comp continuous_subtypeVal
    · exact (continuous_coord _).comp continuous_subtypeVal)

/-- A point of height `0` is the image under `equator` of its `dropHeight`. -/
theorem equator_dropHeight (x : {x : RepSphere m (n + 1) // height x = 0}) :
    equator (dropHeight x) = x.1 := by
  refine ext_toSphere ?_
  rintro (j | i)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · exact (height_equator _).trans x.2.symm
    · exact equator_castSucc _ _
  · rfl

/-- `dropHeight` is a left inverse of `equator`. -/
theorem dropHeight_equator (x : RepSphere m n) : dropHeight ⟨equator x, height_equator x⟩ = x := by
  refine ext_toSphere ?_
  rintro (j | i)
  · exact equator_castSucc x j
  · rfl

/-- The inclusion of the equator is `C₂`-equivariant. -/
theorem equator_smul (u : C₂) (x : RepSphere m n) : equator (u • x) = u • equator x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · refine ext_toSphere ?_
    rintro (j | i)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · change height _ = height _
        simp
      · rw [equator_castSucc, toSphere_neg_one_smul_inl, toSphere_neg_one_smul_inl,
          equator_castSucc]
    · rw [equator_inr, toSphere_neg_one_smul_inr, toSphere_neg_one_smul_inr, equator_inr]

/-- The inclusion of the equator preserves the base point. -/
theorem equator_pt : equator (pt m n) = pt m (n + 1) := by
  refine ext_toSphere ?_
  rintro (j | i)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · exact (height_equator _).trans (by simp [pt])
    · rw [equator_castSucc]; simp [pt]
  · rw [equator_inr]; simp [pt]

/-- The inclusion of the equator preserves the south pole. -/
theorem equator_southPole : equator (southPole m n) = southPole m (n + 1) := by
  refine ext_toSphere ?_
  rintro (j | i)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · exact (height_equator _).trans (by simp [southPole])
    · rw [equator_castSucc]; simp [southPole]
  · rw [equator_inr]; simp [southPole]

/-! ### The upper hemisphere as a cube -/

section Hemisphere

variable {b : ℕ}

/-- The projection of `S^{(b+1)σ}` to the unit disk of `ℝ^{bσ} ⊕ ℝ`, forgetting the last sign
coordinate. -/
noncomputable def diskCoord (x : RepSphere 0 (b + 1)) : Fin (b + 1) → ℝ :=
  Fin.snoc (fun j ↦ (toSphere x : RepSpace 0 (b + 1)) (Sum.inl j.castSucc))
    ((toSphere x : RepSpace 0 (b + 1)) (Sum.inr 0))

/-- The squared norm of the disk coordinates of a point of `S^{(b+1)σ}` is `1 - height²`. -/
theorem sum_sq_diskCoord (x : RepSphere 0 (b + 1)) :
    ∑ i, diskCoord x i ^ 2 = 1 - height x ^ 2 := by
  have h := sum_sq_eq_one x
  rw [Fintype.sum_sum_type] at h
  simp only [Fin.sum_univ_castSucc, diskCoord, Fin.snoc_castSucc, Fin.snoc_last, height] at h ⊢
  simp at h
  linarith

/-- The projection of `S^{(b+1)σ}` to the disk coordinates is continuous. -/
theorem continuous_diskCoord : Continuous (diskCoord : RepSphere 0 (b + 1) → Fin (b + 1) → ℝ) :=
  continuous_pi fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [diskCoord] using continuous_coord (Sum.inr 0)
    · simpa [diskCoord] using continuous_coord (Sum.inl j.castSucc)

/-- The disk coordinates of a point of `S^{(b+1)σ}` lie in the closed unit ball. -/
theorem diskCoord_mem (x : RepSphere 0 (b + 1)) :
    WithLp.toLp 2 (diskCoord x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (b + 1))) 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  have := sum_sq_diskCoord x
  change ∑ i, diskCoord x i ^ 2 ≤ 1
  nlinarith [sq_nonneg (height x)]

/-- The projection of `S^{(b+1)σ}` to the cube `I^{b+1}`. -/
noncomputable def toCube : C(RepSphere 0 (b + 1), I^(Fin (b + 1))) :=
  ⟨fun x ↦ TauCeti.diskHomeomorphCube.{0} (b + 1) ⟨⟨_, diskCoord_mem x⟩⟩,
    (TauCeti.diskHomeomorphCube.{0} (b + 1)).continuous.comp (continuous_uliftUp.comp
      (((PiLp.continuous_toLp 2 _).comp continuous_diskCoord).subtype_mk _))⟩

/-- The disk point of a cube point. -/
noncomputable def cubeDisk (c : I^(Fin (b + 1))) : EuclideanSpace ℝ (Fin (b + 1)) :=
  ((TauCeti.diskHomeomorphCube.{0} (b + 1)).symm c).down

/-- The disk point of a cube point has norm at most `1`. -/
theorem norm_cubeDisk_le (c : I^(Fin (b + 1))) : ‖cubeDisk c‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 ((TauCeti.diskHomeomorphCube.{0} (b + 1)).symm c).down.2

/-- The disk point of a cube point depends continuously on the cube point. -/
theorem continuous_cubeDisk : Continuous (cubeDisk (b := b)) :=
  continuous_subtypeVal.comp (continuous_uliftDown.comp
    (TauCeti.diskHomeomorphCube.{0} (b + 1)).symm.continuous)

/-- The disk point of a cube point has norm `1` exactly when the cube point lies on the boundary of
the cube. -/
theorem norm_cubeDisk_eq_one_iff (c : I^(Fin (b + 1))) :
    ‖cubeDisk c‖ = 1 ↔ c ∈ Cube.boundary (Fin (b + 1)) := by
  have h := TauCeti.diskHomeomorphCube_mem_boundary_iff
    ((TauCeti.diskHomeomorphCube.{0} (b + 1)).symm c)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h]
  constructor
  · intro hc
    exact ⟨⟨⟨cubeDisk c, mem_sphere_zero_iff_norm.2 hc⟩⟩, rfl⟩
  · rintro ⟨⟨s⟩, hs⟩
    have : cubeDisk c = s.1 := by rw [cubeDisk, ← hs]; rfl
    rw [this]; exact mem_sphere_zero_iff_norm.1 s.2

/-- The coordinates of the point of the upper hemisphere over a point of the cube. -/
noncomputable def hemisphereCoord (c : I^(Fin (b + 1))) : Fin (b + 1) ⊕ Fin (0 + 1) → ℝ :=
  Sum.elim (Fin.snoc (fun j ↦ cubeDisk c j.castSucc) √(1 - ‖cubeDisk c‖ ^ 2))
    fun _ ↦ cubeDisk c (Fin.last b)

/-- The coordinates of the upper hemisphere point over a cube point form a unit vector. -/
theorem sum_sq_hemisphereCoord (c : I^(Fin (b + 1))) : ∑ s, hemisphereCoord c s ^ 2 = 1 := by
  have h1 : (0 : ℝ) ≤ 1 - ‖cubeDisk c‖ ^ 2 := by
    have := norm_cubeDisk_le c
    nlinarith [norm_nonneg (cubeDisk c)]
  have h2 := EuclideanSpace.real_norm_sq_eq (cubeDisk c)
  rw [Fin.sum_univ_castSucc] at h2
  rw [Fintype.sum_sum_type]
  simp only [hemisphereCoord, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Real.sq_sqrt h1]
  simp
  linarith

/-- Each coordinate of the hemisphere point over `c` depends continuously on `c`. -/
theorem continuous_hemisphereCoord (s : Fin (b + 1) ⊕ Fin (0 + 1)) :
    Continuous fun c : I^(Fin (b + 1)) ↦ hemisphereCoord c s := by
  have hc (i : Fin (b + 1)) : Continuous fun c : I^(Fin (b + 1)) ↦ cubeDisk c i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_cubeDisk
  rcases s with j | i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa [hemisphereCoord] using
        (continuous_const.sub (continuous_cubeDisk.norm.pow 2)).sqrt
    · simpa [hemisphereCoord] using hc j.castSucc
  · exact hc _

/-- The cube `I^{b+1}` as the upper hemisphere of `S^{(b+1)σ}`. -/
noncomputable def hemisphere : C(I^(Fin (b + 1)), RepSphere 0 (b + 1)) :=
  ⟨fun c ↦ ofCoord (hemisphereCoord c) (sum_sq_hemisphereCoord c),
    continuous_ofCoord _ continuous_hemisphereCoord⟩

/-- The height of the hemisphere point over `c` is `√(1 - ‖cubeDisk c‖²)`. -/
theorem height_hemisphere (c : I^(Fin (b + 1))) :
    height (hemisphere c) = √(1 - ‖cubeDisk c‖ ^ 2) := by
  refine (toSphere_ofCoord _ (sum_sq_hemisphereCoord c) _).trans ?_
  simp [hemisphereCoord]

/-- The hemisphere point over a cube point has height `0` exactly when the cube point lies on the
boundary. -/
theorem height_hemisphere_eq_zero_iff (c : I^(Fin (b + 1))) :
    height (hemisphere c) = 0 ↔ c ∈ Cube.boundary (Fin (b + 1)) := by
  have := norm_cubeDisk_le c
  rw [height_hemisphere, ← norm_cubeDisk_eq_one_iff, Real.sqrt_eq_zero', sub_nonpos,
    one_le_sq_iff₀ (norm_nonneg _)]
  exact ⟨fun h ↦ le_antisymm this h, fun h ↦ h.ge⟩

/-- The disk point of the cube projection of `x` is the vector of the disk coordinates of `x`. -/
theorem cubeDisk_toCube (x : RepSphere 0 (b + 1)) :
    cubeDisk (toCube x) = WithLp.toLp 2 (diskCoord x) := by
  exact congrArg (fun d : TopCat.disk.{0} (b + 1) ↦ (d.down : EuclideanSpace ℝ (Fin (b + 1))))
    ((TauCeti.diskHomeomorphCube.{0} (b + 1)).symm_apply_apply ⟨⟨_, diskCoord_mem x⟩⟩)

/-- A point of non-negative height is recovered from its cube projection by `hemisphere`. -/
theorem hemisphere_toCube {x : RepSphere 0 (b + 1)} (hx : 0 ≤ height x) :
    hemisphere (toCube x) = x := by
  refine ext_toSphere ?_
  rintro (j | i)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · change height _ = height _
      rw [height_hemisphere, cubeDisk_toCube, EuclideanSpace.real_norm_sq_eq]
      change √(1 - ∑ i, diskCoord x i ^ 2) = _
      rw [sum_sq_diskCoord, sub_sub_cancel, Real.sqrt_sq hx]
    · refine (toSphere_ofCoord _ (sum_sq_hemisphereCoord _) _).trans ?_
      simp [hemisphereCoord, cubeDisk_toCube, diskCoord]
  · refine (toSphere_ofCoord _ (sum_sq_hemisphereCoord _) _).trans ?_
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp [hemisphereCoord, cubeDisk_toCube, diskCoord]

/-- The cube projection of the hemisphere point over `c` is `c`. -/
theorem toCube_hemisphere (c : I^(Fin (b + 1))) : toCube (hemisphere c) = c := by
  have h : WithLp.toLp 2 (diskCoord (hemisphere c)) = cubeDisk c := by
    refine PiLp.ext fun i ↦ ?_
    change diskCoord (hemisphere c) i = cubeDisk c i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [diskCoord, Fin.snoc_last]
      exact toSphere_ofCoord _ (sum_sq_hemisphereCoord c) _
    · rw [diskCoord, Fin.snoc_castSucc]
      refine (toSphere_ofCoord _ (sum_sq_hemisphereCoord c) _).trans ?_
      simp [hemisphereCoord]
  refine (TauCeti.diskHomeomorphCube.{0} (b + 1)).symm.injective
    (ULift.down_injective (Subtype.ext ?_))
  exact (cubeDisk_toCube _).trans h

/-- A point of `S^{(b+1)σ}` projects to the boundary of the cube exactly when its height is `0`. -/
theorem toCube_mem_boundary_iff (x : RepSphere 0 (b + 1)) :
    toCube x ∈ Cube.boundary (Fin (b + 1)) ↔ height x = 0 := by
  rw [← norm_cubeDisk_eq_one_iff, cubeDisk_toCube, ← pow_left_inj₀ (norm_nonneg _) zero_le_one
    two_ne_zero, EuclideanSpace.real_norm_sq_eq]
  change ∑ i, diskCoord x i ^ 2 = 1 ^ 2 ↔ _
  rw [sum_sq_diskCoord]
  constructor <;> intro h
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · rw [h]; norm_num

end Hemisphere

end RepSphere

end AtlasOfSpheres
