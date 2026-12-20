module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantHomotopy

/-!
# The cube map of the sign sphere is equivariant

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

TauCeti's cube map `I^b ⟶ S^b`, read in `S^{bσ}` (`repCube`), sends the reversal of all coordinates
of the cube to the action of `C₂` (`repCube_symm`).
-/

@[expose] public section

open TauCeti Metric unitInterval Topology

noncomputable section

namespace AtlasOfSpheres

variable {n : ℕ}

/-- The radial rescaling of the Euclidean ball to the ball of the sup norm is odd. -/
lemma unitBallHomeomorph_neg (x : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph (-x) =
      -(EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph x := by
  rw [ContinuousLinearEquiv.unitBallHomeomorph_apply,
    ContinuousLinearEquiv.unitBallHomeomorph_apply, map_neg, gaugeRescale_def, gaugeRescale_def,
    gauge_neg, gauge_neg, smul_neg]
  · intro y hy
    simpa using hy
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, by simpa using hy, map_neg _ _⟩

/-- The point of the Euclidean ball behind a point of the cube. -/
def cubeBall (y : Fin n → I) : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ((diskHomeomorphCube.{0} n).symm y : ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down

/-- The radial rescaling takes the ball point of a cube point to the image of the cube point in the
ball of the sup norm. -/
lemma unitBall_cubeBall (y : Fin n → I) :
    (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph (cubeBall y : EuclideanSpace ℝ (Fin n)) =
      (cubeHomeomorphClosedBall (Fin n) y : Fin n → ℝ) := by
  have h := diskHomeomorphCube_apply ((diskHomeomorphCube.{0} n).symm y)
  rw [Homeomorph.apply_symm_apply, Homeomorph.eq_symm_apply] at h
  exact ((congrArg Subtype.val h).trans (coe_diskHomeomorphClosedBall_apply _)).symm

/-- The reversal of all coordinates of the cube is the antipode of the ball. -/
lemma cubeBall_symm (y : Fin n → I) : (cubeBall (fun i ↦ σ (y i)) : EuclideanSpace ℝ (Fin n)) =
    -(cubeBall y : EuclideanSpace ℝ (Fin n)) := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.injective
  rw [unitBallHomeomorph_neg, unitBall_cubeBall, unitBall_cubeBall]
  ext i
  rw [Pi.neg_apply, coe_cubeHomeomorphClosedBall_apply, coe_cubeHomeomorphClosedBall_apply,
    unitInterval.coe_symm_eq]
  ring

/-- The coordinate of the underlying point of `S^{n+m}` at `finSumFinEquiv k` is the `k`-th
coordinate of the point of `S^{m+nσ}`. -/
lemma underlyingHomeomorph_apply {m n : ℕ} (x : RepSphere m n) (k : Fin n ⊕ Fin (m + 1)) :
    (RepSphere.underlyingHomeomorph m n x : EuclideanSpace ℝ (Fin (n + m + 1)))
      (finSumFinEquiv (m := n) (n := m + 1) k) = (RepSphere.toSphere x : RepSpace m n) k := by
  simp [RepSphere.underlyingHomeomorph, Homeomorph.subtype]

/-- The sign coordinates of `repCube b s` are `2√(1 - ‖y‖²) yⱼ`, where `y` is the ball point of the
cube point `s`. -/
lemma repCube_inl (b : ℕ) (s : Fin b → I) (j : Fin b) :
    (RepSphere.toSphere (repCube b s) : RepSpace 0 b) (Sum.inl j) =
      2 * √(1 - ‖(cubeBall s : EuclideanSpace ℝ (Fin b))‖ ^ 2) *
        (cubeBall s : EuclideanSpace ℝ (Fin b)) j := by
  rw [← underlyingHomeomorph_apply]
  change (RepSphere.underlyingHomeomorph 0 b ((RepSphere.underlyingHomeomorph 0 b).symm
    (cubeToSphere b s)) : EuclideanSpace ℝ (Fin (b + 1))) j.castSucc = _
  rw [Homeomorph.apply_symm_apply, cubeToSphere_apply]
  exact closedBallToSphere_apply_castSucc _ j

/-- The trivial coordinate of `repCube b s` is `2‖y‖² - 1`, where `y` is the ball point of the cube
point `s`. -/
lemma repCube_inr (b : ℕ) (s : Fin b → I) (j : Fin 1) :
    (RepSphere.toSphere (repCube b s) : RepSpace 0 b) (Sum.inr j) =
      2 * ‖(cubeBall s : EuclideanSpace ℝ (Fin b))‖ ^ 2 - 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [← underlyingHomeomorph_apply]
  change (RepSphere.underlyingHomeomorph 0 b ((RepSphere.underlyingHomeomorph 0 b).symm
    (cubeToSphere b s)) : EuclideanSpace ℝ (Fin (b + 1))) (Fin.last b) = _
  rw [Homeomorph.apply_symm_apply, cubeToSphere_apply]
  exact closedBallToSphere_apply_last _

/-- **The cube map of `S^{bσ}` is equivariant** for the reversal of all coordinates. -/
theorem repCube_symm (b : ℕ) (s : Fin b → I) :
    repCube b (fun i ↦ σ (s i)) = (-1 : C₂) • repCube b s := by
  ext k
  rcases k with j | j
  · rw [repCube_inl, cubeBall_symm, norm_neg, RepSphere.toSphere_smul]
    refine Eq.trans ?_ (congrArg Neg.neg (repCube_inl b s j)).symm
    simp
  · rw [repCube_inr, cubeBall_symm, norm_neg, RepSphere.toSphere_smul]
    exact (repCube_inr b s j).symm

/-- The cube map identifies only points of the boundary. -/
lemma repCube_eq_iff (b : ℕ) (s t : Fin b → I) : repCube b s = repCube b t ↔
    s = t ∨ s ∈ Cube.boundary (Fin b) ∧ t ∈ Cube.boundary (Fin b) :=
  (RepSphere.underlyingHomeomorph 0 b).symm.injective.eq_iff.trans cubeToSphere_eq_cubeToSphere_iff

/-- The cube map takes a cube point to the base point exactly when the point lies on the boundary. -/
lemma repCube_eq_pt_iff (b : ℕ) (s : Fin b → I) :
    repCube b s = RepSphere.pt 0 b ↔ s ∈ Cube.boundary (Fin b) := by
  rw [← cubeToSphere_eq_sphereNorthPole_iff]
  refine (Homeomorph.symm_apply_eq _).trans ?_
  rw [RepSphere.underlyingHomeomorph_pt]
  rfl

/-- Every point of `S^{bσ}` other than the base point is in the image of the cube map. -/
lemma exists_repCube_eq (b : ℕ) (y : RepSphere 0 b) (hy : y ≠ RepSphere.pt 0 b) :
    ∃ s, repCube b s = y := by
  have h : RepSphere.underlyingHomeomorph 0 b y ≠ sphereNorthPole b := fun h ↦
    hy ((RepSphere.underlyingHomeomorph 0 b).injective
      (h.trans (RepSphere.underlyingHomeomorph_pt (m := 0) (n := b)).symm))
  obtain ⟨s, hs⟩ := exists_cubeToSphere_eq_of_ne h
  exact ⟨s, (Homeomorph.symm_apply_eq _).2 hs⟩

/-! ### Maps out of the sign sphere -/

/-- The cube with a further point for the base point covers `S^{bσ}`, also for `b = 0`. -/
def repCubePlus (b : ℕ) : (Fin b → I) ⊕ PUnit.{1} → RepSphere 0 b :=
  Sum.elim (repCube b) fun _ ↦ RepSphere.pt 0 b

/-- The extended cube map `repCubePlus b` is proper. -/
lemma isProperMap_repCubePlus (b : ℕ) : IsProperMap (repCubePlus b) :=
  ((repCube b).continuous.sumElim continuous_const).isProperMap

/-- The extended cube map `repCubePlus b` is surjective. -/
lemma repCubePlus_surjective (b : ℕ) : Function.Surjective (repCubePlus b) := fun y ↦ by
  by_cases hy : y = RepSphere.pt 0 b
  · exact ⟨Sum.inr PUnit.unit, hy.symm⟩
  · obtain ⟨s, hs⟩ := exists_repCube_eq b y hy
    exact ⟨Sum.inl s, hs⟩

section Descent

variable {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] {b : ℕ} (x₀ : X)
  (f : C((Fin b → I) × Z, X)) (hf : ∀ s ∈ Cube.boundary (Fin b), ∀ z, f (s, z) = x₀)

open Classical in
/-- A map on the cube that is constant on the boundary, as a map on the sphere. -/
def descendFun (y : RepSphere 0 b) (z : Z) : X :=
  if h : y = RepSphere.pt 0 b then x₀ else f ((exists_repCube_eq b y h).choose, z)

include hf in
/-- The descended map agrees with the original map on the image of the cube. -/
lemma descendFun_repCube (s : Fin b → I) (z : Z) : descendFun x₀ f (repCube b s) z = f (s, z) := by
  unfold descendFun
  split_ifs with h
  · exact (hf s ((repCube_eq_pt_iff b s).1 h) z).symm
  · rcases (repCube_eq_iff b _ _).1 (exists_repCube_eq b _ h).choose_spec with h' | ⟨-, h'⟩
    · rw [h']
    · exact absurd ((repCube_eq_pt_iff b s).2 h') h

/-- The descended map takes the base point to `x₀`. -/
lemma descendFun_pt (z : Z) : descendFun x₀ f (RepSphere.pt 0 b) z = x₀ := dite_eq_left rfl

include hf in
/-- The descent is continuous in both variables: the cube map is proper, so its product with the
identity of any space is a quotient map. -/
lemma continuous_descendFun :
    Continuous fun q : RepSphere 0 b × Z ↦ descendFun x₀ f q.1 q.2 := by
  have hq : IsQuotientMap (Prod.map (repCubePlus b) (id : Z → Z)) :=
    ((isProperMap_repCubePlus b).prodMap isProperMap_id).isClosedMap.isQuotientMap
      ((isProperMap_repCubePlus b).continuous.prodMap continuous_id)
      ((repCubePlus_surjective b).prodMap Function.surjective_id)
  rw [hq.continuous_iff]
  rw [← (Homeomorph.sumProdDistrib).symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact (f.continuous).congr fun q ↦ (descendFun_repCube x₀ f hf q.1 q.2).symm
  · exact continuous_const.congr fun q ↦ (descendFun_pt x₀ f q.2).symm

end Descent

end AtlasOfSpheres

end
