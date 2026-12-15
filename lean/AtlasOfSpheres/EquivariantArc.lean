import AtlasOfSpheres.StableEval

/-!
# The two collapses of the cube to the sign sphere are equivariantly homotopic

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

TauCeti's cube map `repCube (w + 1) : I^{w+1} ⟶ S^{(w+1)σ}` and the smash product
`S^{wσ} ∧ S^σ = S^{(w+1)σ}` of the cube maps of `I^w` and `I` differ by a based equivariant
self-map of `S^{(w+1)σ}` (`cubeCompare`). Its coordinates have the signs of those of the identity, so
it is nowhere antipodal to it, and the great arcs are a based equivariant homotopy to the identity
(`exists_equivariant_arc`, `exists_cubeCompare_homotopy`).
-/

open TauCeti Metric Topology MulAction
open scoped unitInterval

noncomputable section

namespace AtlasOfSpheres

open RepSphere

namespace RepSphere

variable {m n : ℕ}

/-- Two points of a representation sphere whose coordinates have the same signs, and that are at the
base point together, are not antipodal. -/
lemma toSphere_ne_neg {x y : RepSphere m n}
    (h : ∀ j, 0 ≤ coord x (some j) * coord y (some j)) (hp : x = pt m n ↔ y = pt m n) :
    (toSphere x : RepSpace m n) ≠ -(toSphere y : RepSpace m n) := by
  intro hneg
  let β : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  have hc (x : RepSphere m n) (j) : (repToSphere β x : EuclideanSpace ℝ (Fin (n + m + 1)))
      (β j).castSucc = coord x (some j) := PSph.toSphere_castSucc β _ j
  have hn (o) : coord x o = -coord y o := by
    rw [coord, coord, toPSph_apply, toPSph_apply, hneg]
    rfl
  refine sphere_ne_neg_of_sign (v := repToSphere β x) (w := repToSphere β y) (fun i ↦ ?_) ?_ ?_
  · obtain ⟨j, rfl⟩ := β.surjective i
    rw [hc, hc]
    exact h j
  · exact ((repToSphere β).injective.eq_iff' (repToSphere_pt β)).trans
      (hp.trans ((repToSphere β).injective.eq_iff' (repToSphere_pt β)).symm)
  · ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · exact (PSph.toSphere_last β _).trans ((hn none).trans
        (congrArg Neg.neg (PSph.toSphere_last β _).symm))
    · obtain ⟨j, rfl⟩ := β.surjective i
      exact (hc x j).trans ((hn _).trans (congrArg Neg.neg (hc y j).symm))

/-- **An equivariant based self-map of a representation sphere that is nowhere antipodal to the
identity is homotopic to it through equivariant based maps**: the great arcs. -/
theorem exists_equivariant_arc (θ : C(RepSphere m n, RepSphere m n))
    (hθ : ∀ (g : C₂) x, θ (g • x) = g • θ x) (hp : θ (pt m n) = pt m n)
    (h : ∀ x, (toSphere (θ x) : RepSpace m n) ≠ -(toSphere x : RepSpace m n)) :
    ∃ H : C(I × RepSphere m n, RepSphere m n), (∀ x, H (0, x) = θ x) ∧ (∀ x, H (1, x) = x) ∧
      (∀ u, H (u, pt m n) = pt m n) ∧ ∀ u (g : C₂) x, H (u, g • x) = g • H (u, x) := by
  have hs : Continuous fun x : RepSphere m n ↦ (toSphere x : RepSpace m n) :=
    continuous_subtypeVal.comp homeomorphSphere.continuous
  have hne (p : I × RepSphere m n) : (1 - (p.1 : ℝ)) • (toSphere (θ p.2) : RepSpace m n) +
      (p.1 : ℝ) • (toSphere p.2 : RepSpace m n) ≠ 0 :=
    lineMap_ne_zero_of_ne_neg (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) (h p.2) _
      p.1.2.1 p.1.2.2
  have hc : Continuous fun p : I × RepSphere m n ↦
      (1 - (p.1 : ℝ)) • (toSphere (θ p.2) : RepSpace m n) +
        (p.1 : ℝ) • (toSphere p.2 : RepSpace m n) := by
    have := hs.comp (θ.continuous.comp (continuous_snd (X := I)))
    have := hs.comp (continuous_snd (X := I))
    fun_prop
  have hval (p) : (normalizeToSphere _ hc hne p : RepSpace m n) = NormedSpace.normalize
      ((1 - (p.1 : ℝ)) • (toSphere (θ p.2) : RepSpace m n) +
        (p.1 : ℝ) • (toSphere p.2 : RepSpace m n)) := rfl
  have hone (x : RepSphere m n) : NormedSpace.normalize (toSphere x : RepSpace m n) =
      (toSphere x : RepSpace m n) :=
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)
  refine ⟨⟨fun p ↦ toSphere.symm (normalizeToSphere _ hc hne p),
    homeomorphSphere.symm.continuous.comp (map_continuous _)⟩, fun x ↦ ?_, fun x ↦ ?_, fun u ↦ ?_,
      fun u g x ↦ ?_⟩
  · refine toSphere.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
    rw [hval]
    simp [hone]
  · refine toSphere.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
    rw [hval]
    simp [hone]
  · refine toSphere.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
    rw [hval, hp, ← add_smul, sub_add_cancel, one_smul, hone]
  · refine toSphere.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
    rw [hval, toSphere_smul, hθ, toSphere_smul, toSphere_smul]
    refine Eq.trans ?_ (congrArg (fun v : sphere (0 : RepSpace m n) 1 ↦ signRep m n g v)
      (Equiv.apply_symm_apply toSphere _)).symm
    rw [hval, ← map_smul, ← map_smul, ← map_add, NormedSpace.normalize, NormedSpace.normalize,
      LinearIsometryEquiv.norm_map, map_smul]

end RepSphere

/-- The coordinates of the cube map of `S^{wσ}` have the signs of `2 sⱼ - 1`. -/
lemma coord_repCube (w : ℕ) (s : Fin w → I) : ∃ e : ℝ, 0 ≤ e ∧ ∀ j : Fin w,
    coord (repCube w s) (some (.inl j)) = e * (2 * (s j : ℝ) - 1) := by
  obtain ⟨d, hd, h⟩ := diskHomeomorphCube_symm_coord s
  refine ⟨2 * √(1 - ‖(cubeBall s : EuclideanSpace ℝ (Fin w))‖ ^ 2) * d,
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hd, fun j ↦ ?_⟩
  rw [coord, toPSph_apply]
  refine (repCube_inl w s j).trans ((congrArg (2 * √(1 - ‖(cubeBall s :
    EuclideanSpace ℝ (Fin w))‖ ^ 2) * ·) (h j)).trans ?_)
  ring

/-- The smash product of the cube maps of `I^w` and `I`. -/
def cubeSmash (w : ℕ) : C((Fin (w + 1) → I) × PUnit.{1}, RepSphere 0 (w + 1)) :=
  ⟨fun q ↦ smash 0 w 0 1 (repCube w fun j ↦ q.1 j.castSucc, repCube 1 fun _ ↦ q.1 (Fin.last w)),
    by fun_prop⟩

lemma cubeSmash_eq_pt_iff (w : ℕ) (s : Fin (w + 1) → I) :
    cubeSmash w (s, ⟨⟩) = pt 0 (w + 1) ↔ s ∈ Cube.boundary (Fin (w + 1)) := by
  refine (smash_eq_pt_iff _ _).trans ?_
  rw [repCube_eq_pt_iff, repCube_eq_pt_iff]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last w, hi⟩
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨0, hi⟩
    | cast i => exact Or.inl ⟨i, hi⟩

/-- The comparison of the two collapses of the cube `I^{w+1}` to the sphere. -/
def cubeCompare (w : ℕ) : C(RepSphere 0 (w + 1), RepSphere 0 (w + 1)) :=
  ⟨fun y ↦ descendFun (pt 0 (w + 1)) (cubeSmash w) y PUnit.unit,
    (continuous_descendFun (pt 0 (w + 1)) (cubeSmash w)
      fun s hs _ ↦ (cubeSmash_eq_pt_iff w s).2 hs).comp (Continuous.prodMk_left _)⟩

lemma cubeCompare_repCube (w : ℕ) (s : Fin (w + 1) → I) : cubeCompare w (repCube (w + 1) s) =
    smash 0 w 0 1 (repCube w fun j ↦ s j.castSucc, repCube 1 fun _ ↦ s (Fin.last w)) :=
  descendFun_repCube _ _ (fun s hs _ ↦ (cubeSmash_eq_pt_iff w s).2 hs) s _

lemma cubeCompare_pt (w : ℕ) : cubeCompare w (pt 0 (w + 1)) = pt 0 (w + 1) := descendFun_pt _ _ _

lemma cubeCompare_smul (w : ℕ) (g : C₂) (y : RepSphere 0 (w + 1)) :
    cubeCompare w (g • y) = g • cubeCompare w y := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  by_cases hy : y = pt 0 (w + 1)
  · rw [hy, pt_mem_fixedPoints, cubeCompare_pt, pt_mem_fixedPoints]
  · obtain ⟨s, rfl⟩ := exists_repCube_eq _ y hy
    rw [← repCube_symm, cubeCompare_repCube, cubeCompare_repCube, ← smash_smul, ← repCube_symm,
      ← repCube_symm]

lemma cubeCompare_ne_neg (w : ℕ) (y : RepSphere 0 (w + 1)) :
    (toSphere (cubeCompare w y) : RepSpace 0 (w + 1)) ≠ -(toSphere y : RepSpace 0 (w + 1)) := by
  by_cases hy : y = pt 0 (w + 1)
  · rw [hy, cubeCompare_pt]
    exact toSphere_ne_neg (fun j ↦ mul_self_nonneg _) Iff.rfl
  obtain ⟨s, rfl⟩ := exists_repCube_eq _ y hy
  rw [cubeCompare_repCube]
  refine toSphere_ne_neg (fun j ↦ ?_) ?_
  · obtain ⟨e, he, h⟩ := coord_repCube (w + 1) s
    obtain ⟨e₁, he₁, h₁⟩ := coord_repCube w fun j ↦ s j.castSucc
    obtain ⟨e₂, he₂, h₂⟩ := coord_repCube 1 fun _ ↦ s (Fin.last w)
    have hA := PSph.dep_nonneg (toPSph 0 w (repCube w fun j ↦ s j.castSucc))
    have hB := PSph.dep_nonneg (toPSph 0 1 (repCube 1 fun _ ↦ s (Fin.last w)))
    rw [← dp_eq] at hA hB
    have hD := (mul_nonneg zero_le_two hA).trans (PSph.two_dep_left_le_den
      (toPSph 0 w (repCube w fun j ↦ s j.castSucc))
        (toPSph 0 1 (repCube 1 fun _ ↦ s (Fin.last w))))
    rw [PSph.den, ← dp_eq, ← dp_eq] at hD
    rcases j with j | j
    · rw [h]
      induction j using Fin.lastCases with
      | last =>
        rw [show coord (smash 0 w 0 1 (repCube w fun j ↦ s j.castSucc,
          repCube 1 fun _ ↦ s (Fin.last w))) (some (.inl (Fin.last w))) = _ from
            coord_smash_inr _ _ (.inl 0), h₂]
        have := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hA) hD)
          (mul_nonneg he he₂)) (sq_nonneg (2 * (s (Fin.last w) : ℝ) - 1))
        convert this using 1
        ring
      | cast j =>
        rw [show coord (smash 0 w 0 1 (repCube w fun j ↦ s j.castSucc,
          repCube 1 fun _ ↦ s (Fin.last w))) (some (.inl j.castSucc)) = _ from
            coord_smash_inl _ _ (.inl j), h₁]
        have := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hB) hD)
          (mul_nonneg he he₁)) (sq_nonneg (2 * (s j.castSucc : ℝ) - 1))
        convert this using 1
        ring
    · exact j.elim0
  · exact (cubeSmash_eq_pt_iff w s).trans (repCube_eq_pt_iff (w + 1) s).symm

/-- **The comparison of the collapses is homotopic to the identity through based equivariant
maps.** -/
theorem exists_cubeCompare_homotopy (w : ℕ) :
    ∃ H : C(I × RepSphere 0 (w + 1), RepSphere 0 (w + 1)),
      (∀ x, H (0, x) = cubeCompare w x) ∧ (∀ x, H (1, x) = x) ∧
        (∀ u, H (u, pt 0 (w + 1)) = pt 0 (w + 1)) ∧ ∀ u (g : C₂) x, H (u, g • x) = g • H (u, x) :=
  exists_equivariant_arc _ (cubeCompare_smul w) (cubeCompare_pt w) (cubeCompare_ne_neg w)

end AtlasOfSpheres

end
