module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantStable
public import TauCeti.AlgebraicTopology.Sphere.Suspension
public import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The fixed-point map of the `C₂`-equivariant stable stems

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The fixed-point map `φ : π^{C₂}_{s,w} → π^s_{s-w}`, `f ↦ f^{C₂}` (`c2StableFixedPoints`): on a term
`π^{C₂}_{a,b}(S^{p,q})` of the stabilizing sequence of `C2StablePi s w` (`EquivariantStable.lean`),
the unstable fixed-point map `c2FixedPoints` to `π_{a-b}(S^{p-q})` (`Equivariant.lean`) followed by
the classical stabilization `stabClassical` (`TauCeti.lean`). That these maps form a cocone, so
that they define a map out of the colimit, is the content of this file:

* **The sign suspension does not change the fixed points**
  (`c2FixedPoints_c2SignSuspension`): the fixed points of `S^σ` are `S⁰`, and in the stereographic
  coordinates of the smash map, `x ↦ x ∧ southPole` is the identity on the trivial coordinates
  (`RepSphere.toSphere_smash_southPole`).
* **The fixed points of the trivial suspension are TauCeti's suspension of the fixed points**
  (`c2FixedPoints_c2Suspension`). The two representatives are not the same map: the smash map
  `S^m ∧ S¹ → S^{m+1}` of `RepSphereSmash.lean` is stereographic, TauCeti's suspension map
  `σ : Sⁿ × I → Sⁿ⁺¹` goes through the cube. But coordinate by coordinate they have the same sign
  and they collapse the same points, so they are nowhere antipodal (`fixedPoints_smash_ne_neg`),
  and two maps to a sphere that are nowhere antipodal are homotopic along great arcs, relative to
  where they agree (`sphere_homotopicRel_of_ne_neg`).
* **The classical stabilization does not see the suspension**
  (`stabClassical_sphereSuspensionHom`), for spheres of dimension `≥ 2` and degrees `≥ 2`, where
  `stabClassical` is a colimit inclusion.

So the stabilized fixed points of `f` and of `f ∧ id_{S^ρ}` agree once the fixed points are a sphere
of dimension `≥ 2` (`stabClassical_c2FixedPoints_c2RhoSuspension`). The sequence of `C2StablePi s w`
may start with fixed points `S⁰` or `S¹`; the legs of the cocone therefore go through two further
`ρ`-suspensions (`c2StableFixedShiftedLeg`), and agree with the direct description from the term on
where the fixed points are a sphere of dimension `≥ 2` (`c2StableFixedPoints_ι`).

The identification of the fixed points `(S^{p,q})^{C₂}` with `S^{p-q}` and the order of the
suspension coordinates are conventions; others change the map by an automorphism of the stable
stem, which bijectivity and split surjectivity, all the atlas states of it, do not see.

The statement of the atlas for negative stems (`fixed_points_negative`) is proved with
`EquivariantRange.lean`. Not formalized here: the splitting (`fixed_points_split`), and that it is
the map on homotopy groups of the geometric fixed-point functor of spectra, which needs equivariant
spectra.

## References

* G. E. Bredon, *Equivariant stable stems*, Bull. Amer. Math. Soc. 73 (1967).
* S. Araki, K. Iriye, *Equivariant stable homotopy groups of spheres with involutions. I*,
  Osaka J. Math. 19 (1982).
-/

@[expose] public section

open Metric Topology ContinuousMap MulAction CategoryTheory
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

/-! ## Maps to a sphere that are nowhere antipodal -/

section Line
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [TopologicalSpace T]

/-- A convex combination of two unit vectors that are not antipodal is not zero. -/
theorem lineMap_ne_zero_of_ne_neg {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : v ≠ -w) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : (1 - u) • v + u • w ≠ 0 := by
  intro h0
  have h1 : (1 - u) • v = -(u • w) := eq_neg_of_add_eq_zero_left h0
  have h2 : 1 - u = u := by
    have := congrArg norm h1
    rwa [norm_neg, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
      Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hu0] at this
  have hu : u = 1 / 2 := by linarith
  subst hu
  apply h
  have h3 : (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (-w) := by
    rw [smul_neg]; convert h1 using 2; norm_num
  exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) h3

/-- **Great arcs**: between two maps to a unit sphere that are nowhere antipodal, the normalized
straight line is a homotopy. It is constant where the maps agree, and it commutes with every linear
isometry that takes the values of both maps at `t` to those at `t'`. -/
theorem exists_greatArc (f g : C(T, sphere (0 : E) 1)) (h : ∀ t, (f t : E) ≠ -(g t : E)) :
    ∃ H : C(I × T, sphere (0 : E) 1), (∀ t, H (0, t) = f t) ∧ (∀ t, H (1, t) = g t) ∧
      (∀ u t, f t = g t → H (u, t) = f t) ∧
      ∀ (L : E ≃ₗᵢ[ℝ] E) t t', L (f t) = f t' → L (g t) = g t' → ∀ u, L (H (u, t)) = H (u, t') := by
  have hne : ∀ p : I × T, (1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E) ≠ 0 := fun p ↦
    lineMap_ne_zero_of_ne_neg (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) (h p.2) _
      p.1.2.1 p.1.2.2
  have hc : Continuous fun p : I × T ↦ (1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E) := by
    fun_prop
  refine ⟨TauCeti.normalizeToSphere _ hc hne, fun t ↦ ?_, fun t ↦ ?_, fun u t ht ↦ ?_,
    fun L t t' hf hg u ↦ ?_⟩
  · apply Subtype.ext
    simp [NormedSpace.normalize_eq_self_of_norm_eq_one, norm_eq_of_mem_sphere]
  · apply Subtype.ext
    simp [NormedSpace.normalize_eq_self_of_norm_eq_one, norm_eq_of_mem_sphere]
  · apply Subtype.ext
    simp [← ht, ← add_smul, NormedSpace.normalize_eq_self_of_norm_eq_one, norm_eq_of_mem_sphere]
  · simp [NormedSpace.normalize, ← hf, ← hg, ← map_smul, ← map_add]

/-- **Two maps to a unit sphere that are nowhere antipodal are homotopic relative to the set where
they agree**, along great arcs. -/
theorem sphere_homotopicRel_of_ne_neg (f g : C(T, sphere (0 : E) 1))
    (h : ∀ t, (f t : E) ≠ -(g t : E)) (A : Set T) (hA : ∀ t ∈ A, f t = g t) :
    f.HomotopicRel g A :=
  let ⟨H, h₀, h₁, hr, _⟩ := exists_greatArc f g h
  ⟨{ toContinuousMap := H, map_zero_left := h₀, map_one_left := h₁,
     prop' := fun u t ht ↦ hr u t (hA t ht) }⟩

end Line

/-- Two points of a sphere whose coordinates off the last one have the same signs, and that are at
the base point together, are not antipodal. -/
theorem sphere_ne_neg_of_sign {k : ℕ} {v w : Sphere k}
    (hs : ∀ i : Fin k, 0 ≤ (v : EuclideanSpace ℝ (Fin (k + 1))) i.castSucc *
      (w : EuclideanSpace ℝ (Fin (k + 1))) i.castSucc)
    (hp : v = TauCeti.sphereNorthPole k ↔ w = TauCeti.sphereNorthPole k) :
    (v : EuclideanSpace ℝ (Fin (k + 1))) ≠ -(w : EuclideanSpace ℝ (Fin (k + 1))) := by
  intro hneg
  have hzero (i : Fin k) : (w : EuclideanSpace ℝ (Fin (k + 1))) i.castSucc = 0 := by
    have h1 := hs i
    rw [hneg, PiLp.neg_apply] at h1
    nlinarith [sq_nonneg ((w : EuclideanSpace ℝ (Fin (k + 1))) i.castSucc)]
  have hlast : (w : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (w : EuclideanSpace ℝ (Fin (k + 1)))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_castSucc] at this
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add, one_pow] at this
    exact this.symm
  have hv : (v : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) =
      -(w : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := by rw [hneg]; rfl
  rcases (mul_self_eq_one_iff.1 ((sq _).symm.trans hlast)) with h | h
  · have h' := TauCeti.eq_sphereNorthPole_iff.1 (hp.2 (TauCeti.eq_sphereNorthPole_iff.2 h))
    rw [hv, h] at h'
    norm_num at h'
  · have h' :=
      TauCeti.eq_sphereNorthPole_iff.1
        (hp.1 (TauCeti.eq_sphereNorthPole_iff.2 (by rw [hv, h, neg_neg])))
    rw [h] at h'
    norm_num at h'

/-! ## Coordinates: TauCeti's cube map and the smash with the circle -/

/-- The disk point of a cube point: its coordinates are a common nonnegative multiple of
`2 yᵢ - 1`. -/
theorem diskHomeomorphCube_symm_coord {n : ℕ} (y : I^(Fin n)) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ i : Fin n,
      (((TauCeti.diskHomeomorphCube.{0} n).symm y).down : EuclideanSpace ℝ (Fin n)) i =
        d * (2 * (y i : ℝ) - 1) := by
  set z := (TauCeti.diskHomeomorphCube.{0} n).symm y with hz
  set x : EuclideanSpace ℝ (Fin n) := (z.down : EuclideanSpace ℝ (Fin n)) with hx
  set L := EuclideanSpace.equiv (Fin n) ℝ with hL
  set c : ℝ :=
    gauge (L '' closedBall 0 1) (L x) / gauge (closedBall (0 : Fin n → ℝ) 1) (L x) with hc
  have hc0 : 0 ≤ c := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hy : TauCeti.cubeHomeomorphClosedBall (Fin n) y = TauCeti.diskHomeomorphClosedBall n z := by
    have h := TauCeti.diskHomeomorphCube_apply z
    rw [hz, Homeomorph.apply_symm_apply] at h
    rw [h, Homeomorph.apply_symm_apply]
  have key : ∀ i, 2 * (y i : ℝ) - 1 = c * x i := fun i ↦ by
    rw [← TauCeti.coe_cubeHomeomorphClosedBall_apply, hy,
      TauCeti.coe_diskHomeomorphClosedBall_apply,
      ContinuousLinearEquiv.unitBallHomeomorph_apply, gaugeRescale]
    rfl
  rcases hc0.eq_or_lt with h0 | hpos
  · refine ⟨0, le_rfl, fun i ↦ ?_⟩
    have hx0 : x = 0 := by
      have h1 : L.unitBallHomeomorph x = L.unitBallHomeomorph 0 := by
        rw [ContinuousLinearEquiv.unitBallHomeomorph_apply,
          ContinuousLinearEquiv.unitBallHomeomorph_apply, gaugeRescale, gaugeRescale, ← hc, ← h0]
        simp
      exact L.unitBallHomeomorph.injective h1
    rw [zero_mul]
    change x i = 0
    rw [hx0]; rfl
  · refine ⟨c⁻¹, inv_nonneg.2 hc0, fun i ↦ ?_⟩
    rw [key i]; field_simp

namespace RepSphere
variable {m n : ℕ}

/-- `1 - height` of a point of `S^{m+nσ}`. -/
def dep (x : RepSphere m n) : ℝ := 1 - (toSphere x : RepSpace m n) (Sum.inr (Fin.last m))

/-- The depth of the image of `x` in `PSph` is `dep x`. -/
theorem dep_toPSph (x : RepSphere m n) : PSph.dep (toPSph m n x) = dep x := by
  rw [PSph.dep, toPSph_apply]; rfl

/-- The coordinates of `x` in `S^{m+nσ}` are the coordinates of its image in `PSph`, reindexed. -/
theorem toSphere_eq_toPSph (x : RepSphere m n) (s : Fin n ⊕ Fin (m + 1)) :
    (toSphere x : RepSpace m n) s = (toPSph m n x : EuclideanSpace ℝ _) (repIndex m n s) := by
  rw [toPSph_apply, Equiv.symm_apply_apply]

/-- The height of `x ∧ c` in `S^{m+nσ} ∧ S¹ = S^{(m+1)+nσ}`. -/
theorem toSphere_smash_one_last (x : RepSphere m n) (c : RepSphere 1 0) :
    (toSphere (smash m n 1 0 (x, c)) : RepSpace (m + 1) (n + 0)) (Sum.inr (Fin.last (m + 1))) =
      1 - 2 * dep x * dep c / (2 * dep x + 2 * dep c - dep x * dep c) := by
  rw [toSphere_eq_toPSph, toPSph_smash, PSph.reindex_apply, PSph.smash_apply, PSph.vec, PSph.den,
    dep_toPSph, dep_toPSph]
  simp [repIndex]

/-- The trivial coordinates of `x ∧ c` that come from `x`. -/
theorem toSphere_smash_one_castSucc (x : RepSphere m n) (c : RepSphere 1 0) (i : Fin m) :
    (toSphere (smash m n 1 0 (x, c)) : RepSpace (m + 1) (n + 0))
        (Sum.inr i.castSucc.castSucc) =
      2 * dep c * (toSphere x : RepSpace m n) (Sum.inr i.castSucc) /
        (2 * dep x + 2 * dep c - dep x * dep c) := by
  rw [toSphere_eq_toPSph, toPSph_smash, PSph.reindex_apply, PSph.smash_apply, PSph.vec, PSph.den,
    dep_toPSph, dep_toPSph]
  have h : (repIndex (m + 1) (n + 0) (Sum.inr i.castSucc.castSucc)).map (smashIndex m n 1 0).symm =
      some (Sum.inl (Sum.inr i)) := by
    simp [repIndex, smashIndex]
  rw [h]
  simp [toPSph_apply, repIndex]

/-- The trivial coordinate of `x ∧ c` that comes from `c`: the suspension coordinate. -/
theorem toSphere_smash_one_susp (x : RepSphere m n) (c : RepSphere 1 0) :
    (toSphere (smash m n 1 0 (x, c)) : RepSpace (m + 1) (n + 0))
        (Sum.inr (Fin.last m).castSucc) =
      2 * dep x * (toSphere c : RepSpace 1 0) (Sum.inr 0) /
        (2 * dep x + 2 * dep c - dep x * dep c) := by
  rw [toSphere_eq_toPSph, toPSph_smash, PSph.reindex_apply, PSph.smash_apply, PSph.vec, PSph.den,
    dep_toPSph, dep_toPSph]
  have h : (repIndex (m + 1) (n + 0) (Sum.inr (Fin.last m).castSucc)).map
      (smashIndex m n 1 0).symm = some (Sum.inr (Sum.inr 0)) := by
    simp [repIndex, smashIndex]
  rw [h]
  simp [toPSph_apply, repIndex]


/-- The depth of a point is non-negative. -/
theorem dep_nonneg (x : RepSphere m n) : 0 ≤ dep x := by
  rw [← dep_toPSph]; exact PSph.dep_nonneg _

/-- The depth of a point is at most `2`. -/
theorem dep_le_two (x : RepSphere m n) : dep x ≤ 2 := by
  rw [← dep_toPSph]; exact PSph.dep_le_two _

/-- The denominator `2 dep x + 2 dep c - dep x dep c` of a smash product is non-negative. -/
theorem den_nonneg (x : RepSphere m n) (c : RepSphere 1 0) :
    0 ≤ 2 * dep x + 2 * dep c - dep x * dep c := by
  nlinarith [dep_nonneg x, dep_nonneg c, dep_le_two x, dep_le_two c]

/-- The coordinates of `circleCube`: those of TauCeti's cube map `I → S¹`. -/
theorem toSphere_circleCube (t : I^(Fin 1)) (i : Fin 2) :
    (toSphere (circleCube t) : RepSpace 1 0) (Sum.inr i) =
      (TauCeti.cubeToSphere 1 t : EuclideanSpace ℝ (Fin 2)) i := by
  have h : underlyingHomeomorph 1 0 (circleCube t) = TauCeti.cubeToSphere 1 t :=
    (underlyingHomeomorph 1 0).apply_symm_apply _
  rw [← h]
  simp [underlyingHomeomorph, Homeomorph.subtype, homeomorphSphere_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have e : (finSumFinEquiv (m := 0) (n := 2)).symm i = Sum.inr i := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (Nat.zero_add _).symm
  rw [e]

end RepSphere

/-- The trivial coordinates of the cube map are a common nonnegative multiple of `2 yᵢ - 1`. -/
theorem cubeToSphere_castSucc {n : ℕ} (y : I^(Fin n)) :
    ∃ e : ℝ, 0 ≤ e ∧ ∀ i : Fin n,
      (TauCeti.cubeToSphere n y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc =
        e * (2 * (y i : ℝ) - 1) := by
  obtain ⟨d, hd, h⟩ := diskHomeomorphCube_symm_coord y
  refine ⟨2 * √(1 - ‖((((TauCeti.diskHomeomorphCube.{0} n).symm y).down :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n))‖ ^ 2) * d,
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hd, fun i ↦ ?_⟩
  rw [TauCeti.cubeToSphere_apply, TauCeti.closedBallToSphere_apply_castSucc, h i]
  ring

/-- Trivial coordinates of two cube points with the same cube coordinate have the same sign. -/
theorem cubeToSphere_castSucc_mul_nonneg {n n' : ℕ} (y : I^(Fin n)) (y' : I^(Fin n')) (i : Fin n)
    (i' : Fin n') (h : y i = y' i') :
    0 ≤ (TauCeti.cubeToSphere n y : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc *
      (TauCeti.cubeToSphere n' y' : EuclideanSpace ℝ (Fin (n' + 1))) i'.castSucc := by
  obtain ⟨e, he, h1⟩ := cubeToSphere_castSucc y
  obtain ⟨e', he', h2⟩ := cubeToSphere_castSucc y'
  rw [h1, h2, h]
  nlinarith [mul_nonneg he he', sq_nonneg (2 * (y' i' : ℝ) - 1), mul_nonneg (mul_nonneg he he')
    (sq_nonneg (2 * (y' i' : ℝ) - 1))]

/-- The coordinates of the fixed-point homeomorphism. -/
theorem fixedPointsHomeomorph_apply {m n : ℕ} (x : fixedPoints C₂ (RepSphere m n))
    (k : Fin (m + 1)) :
    (RepSphere.fixedPointsHomeomorph m n x : EuclideanSpace ℝ (Fin (m + 1))) k =
      (RepSphere.toSphere x.1 : RepSpace m n) (Sum.inr k) := rfl

/-- A fixed point is the base point exactly when its image under the fixed-point homeomorphism is. -/
theorem fixedPointsHomeomorph_eq_pt_iff {m n : ℕ} (x : fixedPoints C₂ (RepSphere m n)) :
    RepSphere.fixedPointsHomeomorph m n x = Sphere.pt m ↔ x.1 = RepSphere.pt m n := by
  rw [← RepSphere.fixedPointsHomeomorph_pt (m := m) (n := n),
    (RepSphere.fixedPointsHomeomorph m n).injective.eq_iff, Subtype.ext_iff]

/-- The smash of fixed points is fixed. -/
theorem smash_mem_fixedPoints {m n : ℕ} {x : RepSphere m n}
    (hx : x ∈ fixedPoints C₂ (RepSphere m n)) (c : RepSphere 1 0) :
    RepSphere.smash m n 1 0 (x, c) ∈ fixedPoints C₂ (RepSphere (m + 1) (n + 0)) := fun u ↦ by
  rw [← RepSphere.smash_smul, hx u, RepSphere.smul_eq_self]

/-- **The fixed points of the smash with the circle are nowhere antipodal to TauCeti's
suspension map**: for a fixed point `x` of `S^{m+nσ}` over the cube point `y` and `s ∈ I`,
the fixed point `x ∧ circleCube s` of `S^{(m+1)+nσ}` is not the antipode of the cube point
`(y, s)` of `S^{m+1}`. -/
theorem fixedPoints_smash_ne_neg {m n : ℕ} (x : fixedPoints C₂ (RepSphere m n)) (y : I^(Fin m))
    (hxy : RepSphere.fixedPointsHomeomorph m n x = TauCeti.cubeToSphere m y) (s : I^(Fin 1)) :
    (RepSphere.fixedPointsHomeomorph (m + 1) (n + 0)
        ⟨RepSphere.smash m n 1 0 (x.1, circleCube s), smash_mem_fixedPoints x.2 _⟩ :
        EuclideanSpace ℝ (Fin (m + 1 + 1))) ≠
      -(TauCeti.cubeToSphere (m + 1) (Fin.snoc y (s 0)) : EuclideanSpace ℝ (Fin (m + 1 + 1))) := by
  set v := RepSphere.fixedPointsHomeomorph (m + 1) (n + 0)
    ⟨RepSphere.smash m n 1 0 (x.1, circleCube s), smash_mem_fixedPoints x.2 _⟩ with hv
  set w := TauCeti.cubeToSphere (m + 1) (Fin.snoc y (s 0)) with hw
  have hD := RepSphere.den_nonneg x.1 (circleCube s)
  have hA := RepSphere.dep_nonneg x.1
  have hB := RepSphere.dep_nonneg (circleCube s)
  -- the trivial coordinates have the same signs
  have hsign : ∀ k : Fin (m + 1), 0 ≤ (v : EuclideanSpace ℝ (Fin (m + 1 + 1))) k.castSucc *
      (w : EuclideanSpace ℝ (Fin (m + 1 + 1))) k.castSucc := by
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [hv, fixedPointsHomeomorph_apply, RepSphere.toSphere_smash_one_susp,
        RepSphere.toSphere_circleCube s 0]
      have h1 := cubeToSphere_castSucc_mul_nonneg s (Fin.snoc y (s 0) : I^(Fin (m + 1))) 0
        (Fin.last m) (by simp)
      have h2 :
          0 ≤ 2 * RepSphere.dep x.1 / (2 * RepSphere.dep x.1 + 2 * RepSphere.dep (circleCube s) -
          RepSphere.dep x.1 * RepSphere.dep (circleCube s)) := div_nonneg (by linarith) hD
      have h3 := mul_nonneg h2 h1
      convert h3 using 1
      simp only [Fin.castSucc_zero]
      ring
    · rw [hv, fixedPointsHomeomorph_apply, RepSphere.toSphere_smash_one_castSucc,
        ← fixedPointsHomeomorph_apply x, hxy]
      have h1 := cubeToSphere_castSucc_mul_nonneg y (Fin.snoc y (s 0) : I^(Fin (m + 1))) i
        i.castSucc (by simp)
      have h2 : 0 ≤ 2 * RepSphere.dep (circleCube s) / (2 * RepSphere.dep x.1 +
          2 * RepSphere.dep (circleCube s) - RepSphere.dep x.1 * RepSphere.dep (circleCube s)) :=
        div_nonneg (by linarith) hD
      have h3 := mul_nonneg h2 h1
      convert h3 using 1
      ring
  -- `v` and `w` are at the north pole together
  have hiff : v = Sphere.pt (m + 1) ↔ w = TauCeti.sphereNorthPole (m + 1) := by
    rw [hv, fixedPointsHomeomorph_eq_pt_iff, RepSphere.smash_eq_pt_iff, hw,
      TauCeti.cubeToSphere_eq_sphereNorthPole_iff, Cube.snoc_mem_boundary_iff,
      ← fixedPointsHomeomorph_eq_pt_iff x, hxy]
    refine or_congr TauCeti.cubeToSphere_eq_sphereNorthPole_iff ?_
    rw [← (RepSphere.underlyingHomeomorph 1 0).injective.eq_iff, RepSphere.underlyingHomeomorph_pt]
    have h : RepSphere.underlyingHomeomorph 1 0 (circleCube s) = TauCeti.cubeToSphere 1 s :=
      (RepSphere.underlyingHomeomorph 1 0).apply_symm_apply _
    rw [h]
    refine (TauCeti.cubeToSphere_eq_sphereNorthPole_iff (n := 1)).trans ?_
    simp [Cube.boundary]
  exact sphere_ne_neg_of_sign hsign hiff

/-! ## Index casts of `πᵢ(Sⁿ)` -/

/-- `πᵢ(Sⁿ)` along equalities of dimension and degree, as a function (no group structure needed). -/
def SpherePi.cast {n n' i i' : ℕ} (hn : n = n') (hi : i = i') : SpherePi n i → SpherePi n' i' := by
  subst hn hi
  exact id

/-- `Sⁿ` along an equality of dimensions. -/
def sphereCast {n n' : ℕ} (h : n = n') : C(Sphere n, Sphere n') :=
  (sphereCongrIndex (finCongr (congrArg (· + 1) h))).toContinuousMap

/-- The coordinates of `sphereCast h x` are those of `x`, reindexed along `h`. -/
theorem sphereCast_apply {n n' : ℕ} (h : n = n') (x : Sphere n) (k : Fin (n' + 1)) :
    (sphereCast h x : EuclideanSpace ℝ (Fin (n' + 1))) k =
      (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.cast (by omega) k) := by
  exact sphereCongrIndex_apply _ _ _

/-- `sphereCast` preserves the base point. -/
theorem sphereCast_pt {n n' : ℕ} (h : n = n') : sphereCast h (Sphere.pt n) = Sphere.pt n' := by
  subst h
  refine TauCeti.eq_sphereNorthPole_iff.2 ?_
  rw [sphereCast_apply]
  exact TauCeti.eq_sphereNorthPole_iff.1 rfl

/-- `sphereCast` along `rfl` is the identity. -/
theorem sphereCast_rfl {n : ℕ} (x : Sphere n) : sphereCast rfl x = x :=
  Subtype.ext (by ext k; exact sphereCast_apply rfl x k)

/-- A generalized loop of `Sⁿ` along equalities of dimension and degree. -/
def castLoop {n n' i i' : ℕ} (hn : n = n') (hi : i = i')
    (δ : GenLoop (Fin i) (Sphere n) (Sphere.pt n)) : GenLoop (Fin i') (Sphere n') (Sphere.pt n') :=
  GenLoop.congr _ (finCongr hi) (GenLoop.map (sphereCast hn) (sphereCast_pt hn) δ)

/-- The reindexed loop takes `t` to the cast of the value of the original loop on the reindexed cube
point. -/
theorem castLoop_apply {n n' i i' : ℕ} (hn : n = n') (hi : i = i')
    (δ : GenLoop (Fin i) (Sphere n) (Sphere.pt n)) (t : I^(Fin i')) :
    castLoop hn hi δ t = sphereCast hn (δ fun m ↦ t (finCongr hi m)) :=
  (GenLoop.congr_apply _ _ t).trans (GenLoop.map_apply _ _ _ _)

/-- The cast of a class is the class of the reindexed generalized loop. -/
theorem SpherePi.cast_mk {n n' i i' : ℕ} (hn : n = n') (hi : i = i')
    (δ : GenLoop (Fin i) (Sphere n) (Sphere.pt n)) :
    SpherePi.cast hn hi (⟦δ⟧ : SpherePi n i) = (⟦castLoop hn hi δ⟧ : SpherePi n' i') := by
  subst hn hi
  change (⟦δ⟧ : SpherePi n i) = _
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t ↦ Subtype.ext ?_)
  ext k
  rw [castLoop_apply]
  exact (sphereCast_apply rfl _ k).symm

/-- The classical stabilization is invariant under the index casts of `πᵢ(Sⁿ)`. -/
theorem stabClassical_cast {n n' i i' : ℕ} [NeZero i] [NeZero i'] (hn : n = n') (hi : i = i')
    (k : ℤ) (x : SpherePi n i) :
    stabClassical n' i' k (Additive.ofMul (SpherePi.cast hn hi x)) =
      stabClassical n i k (Additive.ofMul x) := by
  subst hn hi
  rfl

/-! ## The stabilization commutes with the suspension -/

/-- The two ways of writing the colimit inclusion into a non-negative stable stem agree. -/
private theorem stab_aux_pos {c' c j i : ℕ} {k : ℤ} [NeZero i] (hc : c' = c) (h' : i = c' + j + 2)
    (h : i = c + j + 2) (hk' : (c' : ℤ) = k) (hk : (c : ℤ) = k) :
    (StableStem.castHom hk').comp ((stableStemι c' j).comp (SpherePi.castHom h')) =
      (StableStem.castHom hk).comp ((stableStemι c j).comp (SpherePi.castHom h)) := by
  subst hc
  rfl

/-- The two ways of writing the colimit inclusion into a negative stable stem agree. -/
private theorem stab_aux_neg {d' d l' l n i : ℕ} {e k : ℤ} [NeZero i] (hd : d' = d) (hl : l' = l)
    (hn' : n = d' + 3 + l') (hi' : i = l' + 2) (hn : n = d + 3 + l) (hi : i = l + 2)
    (h1 : Int.negSucc d' = e) (h2 : e = k) (hk : Int.negSucc d = k) :
    (StableStem.castHom h2).comp ((StableStem.castHom h1).comp ((negStableStem.ι d' l').hom.comp
        (SpherePi.castHom₂ hn' hi'))) =
      (StableStem.castHom hk).comp ((negStableStem.ι d l).hom.comp (SpherePi.castHom₂ hn hi)) := by
  subst hd hl h1
  rfl

/-- `stabClassical` on `πᵢ(Sʲ⁺²)` for `i = c + j + 2`: the colimit inclusion into `π^s_c`. -/
theorem stabClassical_of_le (j c i : ℕ) [NeZero i] (k : ℤ) (h : i = c + j + 2) (hk : (c : ℤ) = k) :
    stabClassical (j + 2) i k =
      (StableStem.castHom hk).comp ((stableStemι c j).comp (SpherePi.castHom h)) := by
  have hle : j + 2 ≤ i ∧ k = (i : ℤ) - (j + 2 : ℕ) := ⟨by omega, by omega⟩
  rw [stabClassical, dite_eq_left hle]
  exact stab_aux_pos (by omega) _ _ _ _

/-- `stabClassical` on `πₗ₊₂(Sᵈ⁺³⁺ˡ)`: the colimit inclusion into `π^s_{-(d+1)}`. -/
theorem stabClassical_of_lt (d l n i : ℕ) [NeZero i] (k : ℤ) (hn : n = d + 3 + l) (hi : i = l + 2)
    (hk : Int.negSucc d = k) :
    stabClassical n i k =
      (StableStem.castHom hk).comp ((negStableStem.ι d l).hom.comp (SpherePi.castHom₂ hn hi)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨d + 1 + l, by omega⟩
  have hk' : k = (i : ℤ) - (j + 2 : ℕ) := by rw [← hk, Int.negSucc_eq]; omega
  have hnle : ¬ (j + 2 ≤ i ∧ k = (i : ℤ) - (j + 2 : ℕ)) := fun h ↦ by omega
  have hlt : 2 ≤ i ∧ i < j + 2 ∧ k = (i : ℤ) - (j + 2 : ℕ) := ⟨by omega, by omega, hk'⟩
  rw [stabClassical, dite_eq_right hnle, dite_eq_left hlt, negStableStemι]
  exact stab_aux_neg (by omega) (by omega) _ _ _ _ _ _ _

/-- Suspension commutes with the casts along equalities of dimension and degree. -/
theorem castHom₂_sphereSuspensionHom {n n' i i' : ℕ} [NeZero n] [NeZero n'] (hn : n = n')
    (hi : i = i') (y : SpherePi n (i + 1)) :
    SpherePi.castHom₂ (congrArg (· + 1) hn) (congrArg (· + 2) hi)
        (Additive.ofMul (TauCeti.sphereSuspensionHom n i y)) =
      Additive.ofMul (TauCeti.sphereSuspensionHom n' i'
        (SpherePi.castHom₂ hn (congrArg (· + 1) hi) (Additive.ofMul y)).toMul) := by
  subst hn hi
  rfl

/-- The colimit inclusions into a negative stable stem do not distinguish a class from its
suspension. -/
theorem negStableStem_ι_sphereSuspensionHom (d l : ℕ)
    (a : SpherePi (d + 3 + l) (l + 2)) :
    haveI : NeZero (d + 3 + l) := ⟨by omega⟩
    (negStableStem.ι d (l + 1)).hom
      (Additive.ofMul (TauCeti.sphereSuspensionHom (d + 3 + l) (l + 1) a)) =
      (negStableStem.ι d l).hom (Additive.ofMul a) := by
  have h := Limits.colimit.w (negStableStemSequence d) (homOfLE (l.le_add_right 1))
  rw [negStableStemSequence, Functor.ofSequence_map_homOfLE_succ] at h
  exact ConcreteCategory.congr_hom h (Additive.ofMul a)

/-- **The stabilization commutes with the suspension**: for `n ≥ 2` and degree `≥ 2`, a class of
`πₘ₊₂(Sʲ⁺²)` and its suspension in `πₘ₊₃(Sʲ⁺³)` have the same image in the stable stem. -/
theorem stabClassical_sphereSuspensionHom (j m : ℕ) (k : ℤ) (hk : k = (m : ℤ) - j)
    (y : SpherePi (j + 2) (m + 1 + 1)) :
    stabClassical (j + 2 + 1) (m + 1 + 2) k
        (Additive.ofMul (TauCeti.sphereSuspensionHom (j + 2) (m + 1) y)) =
      stabClassical (j + 2) (m + 1 + 1) k (Additive.ofMul y) := by
  rcases le_or_gt j m with hjm | hjm
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hjm
    rw [stabClassical_of_le (j + 1) c (c + j + 1 + 2) k (by omega) (by omega),
      stabClassical_of_le j c (c + j + 1 + 1) k (by omega) (by omega)]
    exact congrArg _ (TauCeti.stableStem.ι_sphereSuspensionHom c j y)
  · obtain ⟨d, rfl⟩ : ∃ d, j = m + 1 + d := ⟨j - m - 1, by omega⟩
    rw [stabClassical_of_lt d (m + 1) (m + 1 + d + 2 + 1) (m + 1 + 2) k (by omega) (by omega)
        (by rw [Int.negSucc_eq]; omega),
      stabClassical_of_lt d m (m + 1 + d + 2) (m + 1 + 1) k (by omega) (by omega)
        (by rw [Int.negSucc_eq]; omega)]
    have : NeZero (d + 3 + m) := ⟨by omega⟩
    have e := castHom₂_sphereSuspensionHom (n := m + 1 + d + 2) (n' := d + 3 + m) (i := m + 1)
      (i' := m + 1) (by omega) rfl y
    have e' := (congrArg (negStableStem.ι d (m + 1)).hom e).trans
      (negStableStem_ι_sphereSuspensionHom d m _)
    exact congrArg (StableStem.castHom _) e'

/-! ## The fixed points of the sign suspension -/

namespace RepSphere
variable {m n : ℕ}

/-- The height of `x ∧ c` in `S^{m+nσ} ∧ S^σ = S^{m+(n+1)σ}`. -/
theorem toSphere_smash_sign_last (x : RepSphere m n) (c : RepSphere 0 1) :
    (toSphere (smash m n 0 1 (x, c)) : RepSpace (m + 0) (n + 1)) (Sum.inr (Fin.last (m + 0))) =
      1 - 2 * dep x * dep c / (2 * dep x + 2 * dep c - dep x * dep c) := by
  rw [toSphere_eq_toPSph, toPSph_smash, PSph.reindex_apply, PSph.smash_apply, PSph.vec, PSph.den,
    dep_toPSph, dep_toPSph]
  simp [repIndex]

/-- The trivial coordinates of `x ∧ c` in `S^{m+nσ} ∧ S^σ`. -/
theorem toSphere_smash_sign_castSucc (x : RepSphere m n) (c : RepSphere 0 1) (i : Fin m) :
    (toSphere (smash m n 0 1 (x, c)) : RepSpace (m + 0) (n + 1))
        (Sum.inr (Fin.castAdd 0 i).castSucc) =
      2 * dep c * (toSphere x : RepSpace m n) (Sum.inr i.castSucc) /
        (2 * dep x + 2 * dep c - dep x * dep c) := by
  rw [toSphere_eq_toPSph, toPSph_smash, PSph.reindex_apply, PSph.smash_apply, PSph.vec, PSph.den,
    dep_toPSph, dep_toPSph]
  have h1 : repIndex (m + 0) (n + 1) (Sum.inr (Fin.castAdd 0 i).castSucc) =
      some (Sum.inr (Fin.castAdd 0 i)) := by
    simp [repIndex]
  have h2 : (smashIndex m n 0 1).symm (Sum.inr (Fin.castAdd 0 i)) = Sum.inl (Sum.inr i) := by
    rw [Equiv.symm_apply_eq]
    exact congrArg Sum.inr (Fin.ext rfl)
  rw [h1, Option.map_some, h2]
  simp [toPSph_apply, repIndex]

/-- The south pole has depth `2`. -/
theorem dep_southPole (m n : ℕ) : dep (southPole m n) = 2 := by
  simp [dep, southPole]
  norm_num

/-- Smashing with the south pole of `S^σ` does not change the trivial coordinates: on fixed points
`- ∧ S^σ` is the identity of `Sᵐ`. -/
theorem toSphere_smash_southPole (x : RepSphere m n) (k : Fin (m + 1)) :
    (toSphere (smash m n 0 1 (x, southPole 0 1)) : RepSpace (m + 0) (n + 1)) (Sum.inr k) =
      (toSphere x : RepSpace m n) (Sum.inr k) := by
  have hD : 2 * dep x + 2 * dep (southPole 0 1) - dep x * dep (southPole 0 1) = 4 := by
    rw [dep_southPole]; ring
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · refine (toSphere_smash_sign_last x _).trans ?_
    rw [hD, dep_southPole, dep]
    ring
  · refine (toSphere_smash_sign_castSucc x _ i).trans ?_
    rw [hD, dep_southPole]
    ring

/-- The smash of a fixed point with the south pole of `S^σ` is fixed. -/
theorem smash_sign_mem_fixedPoints {x : RepSphere m n} (hx : x ∈ fixedPoints C₂ (RepSphere m n)) :
    smash m n 0 1 (x, southPole 0 1) ∈ fixedPoints C₂ (RepSphere (m + 0) (n + 1)) := fun u ↦ by
  rw [← smash_smul, hx u, southPole_mem_fixedPoints u]

/-- The south pole of `S^{(b+1)σ} = S^{bσ} ∧ S^σ` is the smash of the south poles. -/
theorem smash_southPole_southPole (b : ℕ) :
    smash 0 b 0 1 (southPole 0 b, southPole 0 1) = southPole 0 (b + 1) := by
  apply toSphere.injective
  apply Subtype.ext
  ext s
  rcases s with j | k
  · rw [(mem_fixedPoints_iff _).1 (smash_sign_mem_fixedPoints southPole_mem_fixedPoints) j]
    simp [southPole]
  · rw [toSphere_smash_southPole]
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [southPole]

/-- The trivial coordinates of a point reindexed along equal dimensions are those of the point,
reindexed. -/
theorem toSphere_congr {m' n' : ℕ} (h₁ : m = m') (h₂ : n = n') (x : RepSphere m n)
    (k : Fin (m' + 1)) :
    (toSphere (congr h₁ h₂ x) : RepSpace m' n') (Sum.inr k) =
      (toSphere x : RepSpace m n) (Sum.inr (Fin.cast (by omega) k)) := by
  subst h₁ h₂
  rfl

end RepSphere

/-- The fixed points of a generalized loop of based `C₂`-maps: evaluate at the south pole of
`S^{bσ}` and read the value in `S^{p-q}`. -/
def c2FixedLoop (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    GenLoop (Fin (a - b)) (Sphere (p - q)) (Sphere.pt (p - q)) :=
  GenLoop.map ⟨RepSphere.fixedPointsHomeomorph (p - q) q,
      (RepSphere.fixedPointsHomeomorph (p - q) q).continuous⟩
    RepSphere.fixedPointsHomeomorph_pt
    (GenLoop.map (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 b)
      RepSphere.southPole_mem_fixedPoints)
      (BasedEquivariantMaps.evalFixed_const RepSphere.pt_mem_fixedPoints _ _) γ)

/-- The fixed-point loop takes `t` to the fixed-point image of the value of `γ t` at the south pole. -/
theorem c2FixedLoop_apply (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) (t : I^(Fin (a - b))) :
    c2FixedLoop p q a b γ t = RepSphere.fixedPointsHomeomorph (p - q) q
      ⟨(γ t).1 (RepSphere.southPole 0 b), fun g ↦ by
        rw [← (γ t).2.2 g, RepSphere.southPole_mem_fixedPoints g]⟩ :=
  (GenLoop.map_apply _ _ _ t).trans (congrArg (RepSphere.fixedPointsHomeomorph (p - q) q)
    (GenLoop.map_apply _ _ γ t))

/-- The coordinates of the fixed-point loop at `t` are the trivial coordinates of the value of `γ t`
at the south pole. -/
theorem c2FixedLoop_apply_coord (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) (t : I^(Fin (a - b)))
    (k : Fin (p - q + 1)) :
    (c2FixedLoop p q a b γ t : EuclideanSpace ℝ (Fin (p - q + 1))) k =
      (RepSphere.toSphere ((γ t).1 (RepSphere.southPole 0 b)) : RepSpace (p - q) q)
        (Sum.inr k) := by
  rw [c2FixedLoop_apply]
  rfl

/-- The fixed-point map on a class. -/
theorem c2FixedPoints_mk (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    c2FixedPoints p q a b ⟦γ⟧ = ⟦c2FixedLoop p q a b γ⟧ :=
  rfl

/-- The sign smash map is the smash map `S^{p-q+qσ} ∧ S^σ` followed by a reindexing of the
dimensions. -/
theorem signSmash_apply (p q : ℕ) (z : RepSphere (p - q) q × RepSphere 0 1) :
    signSmash p q z = RepSphere.congr (by omega : p - q + 0 = p + 1 - (q + 1)) (rfl : q + 1 = q + 1)
      (RepSphere.smash (p - q) q 0 1 z) :=
  rfl

/-- The sign suspension of a generalized loop: smash it with `id_{S^σ}` and reindex the cube. -/
def c2SignSuspensionLoop (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    EquivLoop C₂ (RepSphere 0 (b + 1)) (RepSphere (p + 1 - (q + 1)) (q + 1))
      (RepSphere.pt 0 (b + 1))
      (RepSphere.pt (p + 1 - (q + 1)) (q + 1))
        (Fin (a + 1 - (b + 1))) RepSphere.pt_mem_fixedPoints :=
  GenLoop.congr _ (finCongr (by omega : a - b = a + 1 - (b + 1)))
    (GenLoop.map (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))
      (smashRight_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1)) γ)

/-- The sign suspension of a loop takes `t` to the smash of `γ` at the reindexed cube point with
`id_{S^σ}`. -/
theorem c2SignSuspensionLoop_apply (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints)
    (t : I^(Fin (a + 1 - (b + 1)))) :
    c2SignSuspensionLoop p q a b γ t =
      smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1)
        (γ fun m ↦ t (finCongr (by omega : a - b = a + 1 - (b + 1)) m)) :=
  (GenLoop.congr_apply _ _ t).trans (GenLoop.map_apply _ _ _ _)

/-- The sign suspension of the class of a loop is the class of its sign suspension. -/
theorem c2SignSuspension_mk (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    c2SignSuspension p q a b ⟦γ⟧ = ⟦c2SignSuspensionLoop p q a b γ⟧ :=
  HomotopyGroup.congrEquiv_mk _ _

/-- **The sign suspension does not change the fixed points**: `(f ∧ id_{S^σ})^{C₂} = f^{C₂}`. -/
theorem c2FixedPoints_c2SignSuspension (p q a b : ℕ) (x : C2Pi p q a b) :
    c2FixedPoints (p + 1) (q + 1) (a + 1) (b + 1) (c2SignSuspension p q a b x) =
      SpherePi.cast (by omega) (by omega) (c2FixedPoints p q a b x) := by
  refine Quotient.inductionOn x fun γ ↦ ?_
  refine (congrArg (c2FixedPoints (p + 1) (q + 1) (a + 1) (b + 1))
    (c2SignSuspension_mk p q a b γ)).trans ?_
  refine (c2FixedPoints_mk _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (SpherePi.cast _ _) (c2FixedPoints_mk p q a b γ)).symm
  refine Eq.trans ?_ (SpherePi.cast_mk _ _ _).symm
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t ↦ Subtype.ext ?_)
  ext k
  rw [c2FixedLoop_apply_coord, castLoop_apply, sphereCast_apply, c2FixedLoop_apply_coord,
    c2SignSuspensionLoop_apply, ← RepSphere.smash_southPole_southPole, smashRight_apply,
    signSmash_apply, RepSphere.toSphere_congr, RepSphere.toSphere_smash_southPole]

/-! ## The fixed points of the trivial suspension -/

/-- TauCeti's suspension of a class of `πₘ₊₁(Sⁿ)` has the representative `(y, s) ↦ σ (δ y, s)`. -/
theorem exists_sphereSuspension_rep {n m : ℕ} [NeZero n]
    (δ : GenLoop (Fin (m + 1)) (Sphere n) (Sphere.pt n)) :
    ∃ Q : GenLoop (Fin (m + 2)) (Sphere (n + 1)) (Sphere.pt (n + 1)),
      (∀ t, Q t = TauCeti.sphereSuspensionMap n (δ (Fin.init t), t (Fin.last (m + 1)))) ∧
        TauCeti.sphereSuspensionHom n m (⟦δ⟧ : SpherePi n (m + 1)) =
          (⟦Q⟧ : SpherePi (n + 1) (m + 2)) := by
  have hc : Continuous fun t : I^(Fin (m + 2)) ↦
      TauCeti.sphereSuspensionMap n (δ (Fin.init t), t (Fin.last (m + 1))) :=
    (map_continuous _).comp (((map_continuous δ).comp (continuous_pi fun i ↦
      continuous_apply i.castSucc)).prodMk (continuous_apply _))
  refine ⟨⟨⟨_, hc⟩, fun t ht ↦ ?_⟩, fun t ↦ rfl, TauCeti.sphereSuspensionHom_mk δ _ fun t ↦ rfl⟩
  obtain ⟨i, hi⟩ := ht
  change TauCeti.sphereSuspensionMap n (δ (Fin.init t), t (Fin.last (m + 1))) = _
  refine Fin.lastCases (fun hi ↦ ?_) (fun j hi ↦ ?_) i hi
  · rcases hi with hi | hi
    · rw [hi]; exact TauCeti.sphereSuspensionMap_zero _
    · rw [hi]; exact TauCeti.sphereSuspensionMap_one _
  · rw [GenLoop.boundary δ (Fin.init t) ⟨j, hi⟩]
    exact TauCeti.sphereSuspensionMap_sphereNorthPole _

/-- The trivial smash map is the smash map `S^{p-q+qσ} ∧ S¹` followed by a reindexing of the
dimensions. -/
theorem trivSmash_apply (p q : ℕ) (hq : q ≤ p) (z : RepSphere (p - q) q × RepSphere 1 0) :
    trivSmash p q hq z = RepSphere.congr (by omega : p - q + 1 = p + 1 - q) (rfl : q + 0 = q)
      (RepSphere.smash (p - q) q 1 0 z) :=
  rfl

/-- The trivial suspension of a generalized loop: `(t, s) ↦ [γ t, s]`, the cube reindexed. -/
def c2SuspensionLoop (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    EquivLoop C₂ (RepSphere 0 b) (RepSphere (p + 1 - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p + 1 - q) q) (Fin (a + 1 - b)) RepSphere.pt_mem_fixedPoints :=
  GenLoop.congr _ (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b)))
    (extLoop (meridian (isSmash_trivSmash p q hq) fun u z => RepSphere.smul_eq_self u z)
      (meridian_basepoint RepSphere.pt_mem_fixedPoints (isSmash_trivSmash p q hq) _)
      (meridian_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_trivSmash p q hq) _)
      circleCube circleCube_boundary γ)

/-- The trivial suspension of a loop takes `(t, y)` to the smash of `γ` at the loop coordinates of
`t` with the circle point of the suspension coordinate. -/
theorem c2SuspensionLoop_apply (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints)
    (t : I^(Fin (a + 1 - b))) (y : RepSphere 0 b) :
    (c2SuspensionLoop p q a b hq hb γ t).1 y =
      trivSmash p q hq
        ((γ fun i ↦ t (finCongr (by omega : a - b + 1 = a + 1 - b) (Fin.castAdd 1 i))).1 y,
          circleCube fun j ↦
            t (finCongr (by omega : a - b + 1 = a + 1 - b) (Fin.natAdd (a - b) j))) :=
  congrArg (fun f : BasedEquivariantMaps C₂ (RepSphere 0 b) (RepSphere.pt 0 b)
    (RepSphere (p + 1 - q) q) (RepSphere.pt (p + 1 - q) q) ↦ f.1 y) (GenLoop.congr_apply _ _ t)
    |>.trans (extLoop_meridian_apply ..)

/-- The trivial suspension of the class of a loop is the class of its trivial suspension. -/
theorem c2Suspension_mk (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    c2Suspension p q a b hq hb ⟦γ⟧ = ⟦c2SuspensionLoop p q a b hq hb γ⟧ :=
  HomotopyGroup.congrEquiv_mk _ _

/-- **The fixed points of the trivial suspension are TauCeti's suspension of the fixed points**:
`(Σf)^{C₂} = Σ(f^{C₂})` in `π_{a-b+1}(S^{p-q+1})`, for `p - q ≥ 1` and `a - b ≥ 1`. The two
representatives are different maps `I^{m+2} → S^{p-q+1}` (the smash coordinates of `S^{p-q} ∧ S¹`
against TauCeti's cube coordinates), but nowhere antipodal (`fixedPoints_smash_ne_neg`), hence
homotopic along great arcs. -/
theorem c2FixedPoints_c2Suspension (p q a b m : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (p - q)]
    (hm : a - b = m + 1) (x : C2Pi p q a b) :
    SpherePi.cast (by omega : p + 1 - q = p - q + 1) (by omega : a + 1 - b = m + 2)
        (c2FixedPoints (p + 1) q (a + 1) b (c2Suspension p q a b hq hb x)) =
      TauCeti.sphereSuspensionHom (p - q) m (SpherePi.cast rfl hm (c2FixedPoints p q a b x)) := by
  refine Quotient.inductionOn x fun γ ↦ ?_
  refine (congrArg (SpherePi.cast _ _) ((congrArg (c2FixedPoints (p + 1) q (a + 1) b)
    (c2Suspension_mk p q a b hq hb γ)).trans (c2FixedPoints_mk _ _ _ _ _))).trans ?_
  refine (SpherePi.cast_mk _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (TauCeti.sphereSuspensionHom (p - q) m)
    ((congrArg (SpherePi.cast rfl hm) (c2FixedPoints_mk p q a b γ)).trans
      (SpherePi.cast_mk _ _ _))).symm
  obtain ⟨Q, hQ, hSusp⟩ := exists_sphereSuspension_rep (castLoop rfl hm (c2FixedLoop p q a b γ))
  refine Eq.trans ?_ hSusp.symm
  refine Quotient.sound ?_
  refine sphere_homotopicRel_of_ne_neg _ _ (fun t ↦ ?_) _ fun t ht ↦
    (GenLoop.boundary _ t ht).trans (GenLoop.boundary Q t ht).symm
  -- the point of the cube, split into the loop coordinates and the suspension coordinate
  set t₁ : I^(Fin (a - b)) := fun i ↦ t (finCongr (by omega : a + 1 - b = m + 2)
    (finCongr (by omega : a - b + 1 = a + 1 - b) (Fin.castAdd 1 i))) with ht₁
  set s : I^(Fin 1) := fun j ↦ t (finCongr (by omega : a + 1 - b = m + 2)
    (finCongr (by omega : a - b + 1 = a + 1 - b) (Fin.natAdd (a - b) j))) with hs
  have h1 : (fun i ↦ Fin.init t (finCongr hm i)) = t₁ := funext fun i ↦ congrArg t (Fin.ext rfl)
  have h2 : t (Fin.last (m + 1)) = s 0 :=
    congrArg t (Fin.ext (by change m + 1 = a - b + 0; omega))
  set x₀ : fixedPoints C₂ (RepSphere (p - q) q) := ⟨(γ t₁).1 (RepSphere.southPole 0 b), fun g ↦ by
    rw [← (γ t₁).2.2 g, RepSphere.southPole_mem_fixedPoints g]⟩ with hx₀
  obtain ⟨y, hy⟩ := TauCeti.cubeToSphere_surjective (n := p - q)
    (RepSphere.fixedPointsHomeomorph (p - q) q x₀)
  have hL : castLoop (by omega : p + 1 - q = p - q + 1) (by omega : a + 1 - b = m + 2)
      (c2FixedLoop (p + 1) q (a + 1) b (c2SuspensionLoop p q a b hq hb γ)) t =
      RepSphere.fixedPointsHomeomorph (p - q + 1) (q + 0)
        ⟨RepSphere.smash (p - q) q 1 0 (x₀.1, circleCube s), smash_mem_fixedPoints x₀.2 _⟩ := by
    apply Subtype.ext
    ext k
    rw [castLoop_apply, sphereCast_apply, c2FixedLoop_apply_coord, c2SuspensionLoop_apply,
      trivSmash_apply, RepSphere.toSphere_congr]
    rfl
  have hQ' : Q t = TauCeti.cubeToSphere (p - q + 1) (Fin.snoc y (s 0)) := by
    rw [hQ t, castLoop_apply, sphereCast_rfl, h1, c2FixedLoop_apply, h2, ← hy,
      TauCeti.sphereSuspensionMap_cubeToSphere]
  have key := fixedPoints_smash_ne_neg x₀ y hy.symm s
  rw [← hL, ← hQ'] at key
  exact key

/-! ## The fixed-point map of the stable stems -/

/-- The stabilization commutes with the suspension for spheres of dimension `n ≥ 2`. -/
theorem stabClassical_sphereSuspensionHom' (n m : ℕ) [NeZero n] (hn : 2 ≤ n) (k : ℤ)
    (hk : k = (m : ℤ) + 2 - n) (y : SpherePi n (m + 1 + 1)) :
    stabClassical (n + 1) (m + 1 + 2) k (Additive.ofMul (TauCeti.sphereSuspensionHom n (m + 1) y)) =
      stabClassical n (m + 1 + 1) k (Additive.ofMul y) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  exact stabClassical_sphereSuspensionHom j m k (by omega) y

/-- The stabilized fixed points are invariant under the index casts of `C2Pi`. -/
theorem stabClassical_c2FixedPoints_castHom {p q a b p' q' a' b' : ℕ} [NeZero (a - b)]
    [NeZero (a' - b')] (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') (k : ℤ)
    (x : C2Pi p q a b) :
    stabClassical (p' - q') (a' - b') k
        (Additive.ofMul (c2FixedPoints p' q' a' b' (C2Pi.castHom hp hq ha hb x))) =
      stabClassical (p - q) (a - b) k (Additive.ofMul (c2FixedPoints p q a b x)) := by
  subst hp hq ha hb
  rfl

/-- **The stabilized fixed points do not see the `ρ`-suspension**: for `p - q ≥ 2` and `a - b ≥ 2`,
`f` and `f ∧ id_{S^ρ}` have fixed points with the same image in the stable stem
`π^s_{(a-b)-(p-q)}`. -/
theorem stabClassical_c2FixedPoints_c2RhoSuspension (p q a b : ℕ) (hq : q + 2 ≤ p) (hb : b + 2 ≤ a)
    [NeZero (a - b)] [NeZero (a + 2 - (b + 1))] (k : ℤ) (hk : k = ((a : ℤ) - b) - ((p : ℤ) - q))
    (x : C2Pi p q a b) :
    stabClassical (p + 2 - (q + 1)) (a + 2 - (b + 1)) k
        (Additive.ofMul (c2FixedPoints (p + 2) (q + 1) (a + 2) (b + 1)
          (c2RhoSuspensionHom p q a b (by omega) (by omega) x))) =
      stabClassical (p - q) (a - b) k (Additive.ofMul (c2FixedPoints p q a b x)) := by
  have : NeZero (a + 1 - b) := ⟨by omega⟩
  have : NeZero (p - q) := ⟨by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, a - b = m + 1 + 1 := ⟨a - b - 2, by omega⟩
  simp only [c2RhoSuspensionHom, MonoidHom.comp_apply, coe_c2SignSuspensionHom,
    coe_c2SuspensionHom]
  change stabClassical (p + 1 + 1 - (q + 1)) (a + 1 + 1 - (b + 1)) k
    (Additive.ofMul (c2FixedPoints (p + 1 + 1) (q + 1) (a + 1 + 1) (b + 1)
      (c2SignSuspension (p + 1) q (a + 1) b (c2Suspension p q a b (by omega) (by omega) x)))) = _
  rw [c2FixedPoints_c2SignSuspension, stabClassical_cast,
    ← stabClassical_cast (by omega : p + 1 - q = p - q + 1) (by omega : a + 1 - b = m + 1 + 2),
    c2FixedPoints_c2Suspension p q a b (m + 1) (by omega) (by omega) hm,
    stabClassical_sphereSuspensionHom' (p - q) m (by omega) k (by omega), stabClassical_cast]

/-- The stabilized fixed points of the `n`-th term of the stabilizing sequence:
`π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n}) → π_{A-B+n}(S^{P-Q+n}) → π^s_k`. -/
def c2StableFixedLeg (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (k : ℤ) (n : ℕ) :
    (c2StableSequence P Q A B hQ h2).obj n ⟶ AddCommGrpCat.of (StableStem k) :=
  haveI : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  haveI : Nontrivial (Fin (A + 2 * n - (B + n))) := Fin.nontrivial_iff_two_le.2 (by omega)
  AddCommGrpCat.ofHom ((stabClassical (P + 2 * n - (Q + n)) (A + 2 * n - (B + n)) k).comp
    (c2FixedPointsHom (P + 2 * n) (Q + n) (A + 2 * n) (B + n)).toAdditive)

/-- From the term on where the fixed points are a sphere of dimension `≥ 2`, the stabilized fixed
points are compatible with the `ρ`-suspension. -/
theorem c2StableFixedLeg_step (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (k : ℤ)
    (hk : k = ((A : ℤ) - B) - ((P : ℤ) - Q)) (n : ℕ) (hn : Q + 2 ≤ P + n) :
    (c2StableSequence P Q A B hQ h2).map (homOfLE (n.le_add_right 1)) ≫
        c2StableFixedLeg P Q A B hQ h2 k (n + 1) =
      c2StableFixedLeg P Q A B hQ h2 k n := by
  have : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * (n + 1) - (B + (n + 1))) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 2 - (B + n + 1)) := ⟨by omega⟩
  rw [c2StableSequence_map_succ]
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
  exact (stabClassical_c2FixedPoints_castHom (by ring) (by ring) (by ring) (by ring) k _).trans
    (stabClassical_c2FixedPoints_c2RhoSuspension (P + 2 * n) (Q + n) (A + 2 * n) (B + n) (by omega)
      (by omega) k (by omega) (Additive.toMul x))

/-- The legs of the fixed-point cocone, through two further `ρ`-suspensions, after which the fixed
points are a sphere of dimension `≥ 2`. -/
def c2StableFixedShiftedLeg (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (k : ℤ) (n : ℕ) :
    (c2StableSequence P Q A B hQ h2).obj n ⟶ AddCommGrpCat.of (StableStem k) :=
  (c2StableSequence P Q A B hQ h2).map (homOfLE (n.le_add_right 2)) ≫
    c2StableFixedLeg P Q A B hQ h2 k (n + 2)

/-- The shifted legs of the fixed-point map are compatible with the maps of the stabilizing
sequence. -/
theorem c2StableFixedShiftedLeg_step (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (k : ℤ)
    (hk : k = ((A : ℤ) - B) - ((P : ℤ) - Q)) (n : ℕ) :
    (c2StableSequence P Q A B hQ h2).map (homOfLE (n.le_add_right 1)) ≫
        c2StableFixedShiftedLeg P Q A B hQ h2 k (n + 1) =
      c2StableFixedShiftedLeg P Q A B hQ h2 k n := by
  have e : homOfLE (n.le_add_right 1) ≫ homOfLE ((n + 1).le_add_right 2) =
      homOfLE (n.le_add_right 2) ≫ homOfLE ((n + 2).le_add_right 1) := Subsingleton.elim _ _
  rw [c2StableFixedShiftedLeg, c2StableFixedShiftedLeg, ← Category.assoc, ← Functor.map_comp, e,
    Functor.map_comp, Category.assoc]
  congr 1
  exact c2StableFixedLeg_step P Q A B hQ h2 k hk (n + 2) (by omega)

/-- Where the fixed points already are a sphere of dimension `≥ 2`, the shift changes nothing. -/
theorem c2StableFixedShiftedLeg_eq (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (k : ℤ)
    (hk : k = ((A : ℤ) - B) - ((P : ℤ) - Q)) (n : ℕ) (hn : Q + 2 ≤ P + n) :
    c2StableFixedShiftedLeg P Q A B hQ h2 k n = c2StableFixedLeg P Q A B hQ h2 k n := by
  have e : homOfLE (n.le_add_right 2) =
      homOfLE (n.le_add_right 1) ≫ homOfLE ((n + 1).le_add_right 1) := Subsingleton.elim _ _
  rw [c2StableFixedShiftedLeg, e, Functor.map_comp, Category.assoc,
    c2StableFixedLeg_step P Q A B hQ h2 k hk (n + 1) (by omega),
    c2StableFixedLeg_step P Q A B hQ h2 k hk n hn]

/-- The starting term `[S^{a,b}, S^{p,q}]` of the stabilizing sequence of `π^{C₂}_{s,w}` lies in the
underlying stem `s - w = (a - b) - (p - q)`. -/
theorem c2StableStart_stem_sub (s w : ℤ) :
    s - w = (((c2StableStart s w).2.2.1 : ℤ) - (c2StableStart s w).2.2.2) -
      (((c2StableStart s w).1 : ℤ) - (c2StableStart s w).2.1) := by
  have h := c2StableStart_stem s w
  omega

/-- **The fixed-point map of the `C₂`-equivariant stable stems**, `π^{C₂}_{s,w} → π^s_{s-w}`,
`f ↦ f^{C₂}`: on the `n`-th term `π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n})` of the stabilizing sequence, the
fixed-point map `c2FixedPoints` to `π_{A-B+n}(S^{P-Q+n})` followed by the stabilization
`stabClassical` (`c2StableFixedPoints_ι`, from the term on where `P - Q + n ≥ 2`). These are
compatible with the `ρ`-suspension, since the fixed points of `f ∧ id_{S^σ}` are those of `f`
(`c2FixedPoints_c2SignSuspension`) and the fixed points of `f ∧ id_{S¹}` are the suspension of
those of `f` (`c2FixedPoints_c2Suspension`). The map of the atlas map `fixed_points_c2_stable`. -/
def c2StableFixedPoints (s w : ℤ) : C2StablePi s w →+ StableStem (s - w) :=
  (Limits.colimit.desc (c2StableSequence (c2StableStart s w).1 (c2StableStart s w).2.1
      (c2StableStart s w).2.2.1 (c2StableStart s w).2.2.2 (c2StableStart_le s w)
      (c2StableStart_two_le s w))
    { pt := AddCommGrpCat.of (StableStem (s - w))
      ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj (AddCommGrpCat.of (StableStem (s - w))))
        (c2StableFixedShiftedLeg _ _ _ _ (c2StableStart_le s w) (c2StableStart_two_le s w) (s - w))
        fun n ↦ by
          rw [c2StableFixedShiftedLeg_step _ _ _ _ _ _ _ (c2StableStart_stem_sub s w),
            Functor.const_obj_map]
          exact (Category.comp_id _).symm }).hom

/-- On the `n`-th term of the stabilizing sequence with fixed points a sphere of dimension `≥ 2`,
the stable fixed-point map is the fixed-point map followed by the classical stabilization. -/
theorem c2StableFixedPoints_ι (s w : ℤ) (n : ℕ)
    (hn : (c2StableStart s w).2.1 + 2 ≤ (c2StableStart s w).1 + n)
    (x : (c2StableSequence (c2StableStart s w).1 (c2StableStart s w).2.1 (c2StableStart s w).2.2.1
      (c2StableStart s w).2.2.2 (c2StableStart_le s w) (c2StableStart_two_le s w)).obj n) :
    c2StableFixedPoints s w ((C2StablePi.ι s w n).hom x) =
      (c2StableFixedLeg (c2StableStart s w).1 (c2StableStart s w).2.1 (c2StableStart s w).2.2.1
        (c2StableStart s w).2.2.2 (c2StableStart_le s w) (c2StableStart_two_le s w) (s - w)
          n).hom x := by
  rw [← c2StableFixedShiftedLeg_eq _ _ _ _ (c2StableStart_le s w) (c2StableStart_two_le s w) _
    (c2StableStart_stem_sub s w) n hn]
  exact ConcreteCategory.congr_hom (Limits.colimit.ι_desc _ n) x

end AtlasOfSpheres
