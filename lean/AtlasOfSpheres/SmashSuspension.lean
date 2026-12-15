import AtlasOfSpheres.EquivariantFixedPoints
import AtlasOfSpheres.RepCubeSign

/-!
# Smashing with a circle is TauCeti's suspension

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A pointed sphere `PSph J` with an order `β : J ≃ Fin k` of its coordinates is the sphere `S^k`
(`PSph.toSphere`). The smash product with a further circle, its coordinate placed last, is homotopic
to TauCeti's suspension of homotopy classes (`PSph.mk_eq_sphereSuspensionHom`): the two maps on the
cube have coordinates of the same signs and collapse the same points, so they are nowhere
antipodal (`PSph.smash_ne_neg`), as in `EquivariantFixedPoints.lean`.
-/

open TauCeti Metric Topology
open scoped unitInterval

noncomputable section

namespace AtlasOfSpheres

/-- Two points of a sphere whose coordinates off the last one have the same signs, and that are at
the base point together, are not antipodal. -/
theorem sphere_ne_neg_of_sign {k : ℕ} {v w : Sphere k}
    (hs : ∀ i : Fin k, 0 ≤ (v : EuclideanSpace ℝ (Fin (k + 1))) i.castSucc *
      (w : EuclideanSpace ℝ (Fin (k + 1))) i.castSucc)
    (hp : v = sphereNorthPole k ↔ w = sphereNorthPole k) :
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
  · have h' := eq_sphereNorthPole_iff.1 (hp.2 (eq_sphereNorthPole_iff.2 h))
    rw [hv, h] at h'
    norm_num at h'
  · have h' := eq_sphereNorthPole_iff.1 (hp.1 (eq_sphereNorthPole_iff.2 (by rw [hv, h, neg_neg])))
    rw [h] at h'
    norm_num at h'

namespace PSph

variable {J U : Type} [Fintype J] [Fintype U] {k : ℕ}

/-- A pointed sphere with ordered coordinates is `S^k`, the distinguished coordinate last. -/
def toSphere (β : J ≃ Fin k) : PSph J ≃ₜ Sphere k :=
  sphereCongrIndex ((Equiv.optionCongr β).trans finSuccEquivLast.symm)

lemma toSphere_castSucc (β : J ≃ Fin k) (x : PSph J) (j : J) :
    (toSphere β x : EuclideanSpace ℝ (Fin (k + 1))) (β j).castSucc =
      (x : EuclideanSpace ℝ (Option J)) (some j) := by
  rw [toSphere, sphereCongrIndex_apply]
  refine congrArg (x : EuclideanSpace ℝ (Option J)) ?_
  rw [Equiv.symm_apply_eq]
  simp

lemma toSphere_last (β : J ≃ Fin k) (x : PSph J) :
    (toSphere β x : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) =
      (x : EuclideanSpace ℝ (Option J)) none := by
  rw [toSphere, sphereCongrIndex_apply]
  refine congrArg (x : EuclideanSpace ℝ (Option J)) ?_
  rw [Equiv.symm_apply_eq]
  simp

lemma toSphere_eq_iff (β : J ≃ Fin k) (x : PSph J) :
    toSphere β x = sphereNorthPole k ↔ x = pole J := by
  rw [eq_sphereNorthPole_iff, toSphere_last, ← dep_eq_zero_iff, dep, sub_eq_zero, eq_comm]

variable [Unique U]

variable (U) in
/-- The order of the coordinates with a further one at the end. -/
def sucIndex (β : J ≃ Fin k) : J ⊕ U ≃ Fin (k + 1) :=
  (Equiv.sumCongr β (Equiv.ofUnique U (Fin 1))).trans finSumFinEquiv

omit [Fintype J] [Fintype U] in
lemma sucIndex_inl (β : J ≃ Fin k) (j : J) : sucIndex U β (.inl j) = (β j).castSucc := rfl

omit [Fintype J] [Fintype U] in
lemma sucIndex_inr (β : J ≃ Fin k) (u : U) : sucIndex U β (.inr u) = Fin.last k :=
  Fin.ext (by simp [sucIndex])

/-- A point `c` of a circle lies over `s ∈ I` up to a homotopy: its coordinate has the sign of
`2 s - 1`, and it is the base point exactly for `s = 0, 1`. -/
structure Over (c : PSph U) (s : I) : Prop where
  sign (u : U) : 0 ≤ (c : EuclideanSpace ℝ (Option U)) (some u) * (2 * (s : ℝ) - 1)
  pole_iff : c = pole U ↔ s = 0 ∨ s = 1

/-- **The smash product with a circle is nowhere antipodal to TauCeti's suspension map.** -/
theorem smash_ne_neg [NeZero k] (β : J ≃ Fin k) (x : PSph J) {c : PSph U} {s : I} (h : Over c s) :
    (toSphere (sucIndex U β) (smash J U (x, c)) : EuclideanSpace ℝ (Fin (k + 1 + 1))) ≠
      -(sphereSuspensionMap k (toSphere β x, s) : EuclideanSpace ℝ (Fin (k + 1 + 1))) := by
  obtain ⟨y, hy⟩ := cubeToSphere_surjective (n := k) (toSphere β x)
  rw [← hy, sphereSuspensionMap_cubeToSphere]
  have hD : 0 ≤ den x c := (mul_nonneg zero_le_two (dep_nonneg x)).trans (two_dep_left_le_den x c)
  obtain ⟨e, he, hw⟩ := cubeToSphere_castSucc (Fin.snoc y s : Fin (k + 1) → I)
  obtain ⟨e', he', hy'⟩ := cubeToSphere_castSucc y
  refine sphere_ne_neg_of_sign (fun i ↦ ?_) ?_
  · obtain ⟨j, rfl⟩ := (sucIndex U β).surjective i
    rw [toSphere_castSucc, hw]
    rcases j with j | u
    · have h₁ : (x : EuclideanSpace ℝ (Option J)) (some j) = e' * (2 * (y (β j) : ℝ) - 1) := by
        rw [← toSphere_castSucc β, ← hy, hy']
      have h₂ : (smash J U (x, c) : EuclideanSpace ℝ (Option (J ⊕ U))) (some (.inl j)) =
        2 * dep c * (x : EuclideanSpace ℝ (Option J)) (some j) / den x c := rfl
      rw [h₂, h₁, sucIndex_inl, Fin.snoc_castSucc]
      have := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (dep_nonneg c)) hD)
        (mul_nonneg he he')) (sq_nonneg (2 * (y (β j) : ℝ) - 1))
      convert this using 1
      ring
    · have h₂ : (smash J U (x, c) : EuclideanSpace ℝ (Option (J ⊕ U))) (some (.inr u)) =
        2 * dep x * (c : EuclideanSpace ℝ (Option U)) (some u) / den x c := rfl
      rw [h₂, sucIndex_inr, Fin.snoc_last]
      have := mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (dep_nonneg x)) hD) he)
        (h.sign u)
      convert this using 1
      ring
  · rw [toSphere_eq_iff, smash_eq_pole_iff, cubeToSphere_eq_sphereNorthPole_iff,
      Cube.snoc_mem_boundary_iff, h.pole_iff, ← toSphere_eq_iff β, ← hy,
      cubeToSphere_eq_sphereNorthPole_iff]

/-- **Smashing a class with a circle, the new coordinates last, is TauCeti's suspension.** -/
theorem mk_eq_sphereSuspensionHom [NeZero k] {m : ℕ} (β : J ≃ Fin k) (κ : I → PSph U)
    (hκ : ∀ s, Over (κ s) s) (γ : GenLoop (Fin (m + 1)) (Sphere k) (Sphere.pt k))
    (Q : GenLoop (Fin (m + 2)) (Sphere (k + 1)) (Sphere.pt (k + 1)))
    (hQ : ∀ t, Q t = toSphere (sucIndex U β)
      (smash J U ((toSphere β).symm (γ (Fin.init t)), κ (t (Fin.last (m + 1)))))) :
    (⟦Q⟧ : SpherePi (k + 1) (m + 2)) = sphereSuspensionHom k m (⟦γ⟧ : SpherePi k (m + 1)) := by
  obtain ⟨P, hP, hS⟩ := exists_sphereSuspension_rep γ
  rw [hS]
  refine Quotient.sound (sphere_homotopicRel_of_ne_neg _ _ (fun t ↦ ?_) _ fun t ht ↦
    (GenLoop.boundary Q t ht).trans (GenLoop.boundary P t ht).symm)
  have h := smash_ne_neg β ((toSphere β).symm (γ (Fin.init t))) (hκ (t (Fin.last (m + 1))))
  rw [← hQ, Homeomorph.apply_symm_apply, ← hP] at h
  exact h

end PSph

/-! ### The two circles -/

instance : Unique (Fin 0 ⊕ Fin 1) := (Equiv.emptySum (Fin 0) (Fin 1)).unique

instance : Unique (Fin 1 ⊕ Fin 0) := (Equiv.sumEmpty (Fin 1) (Fin 0)).unique

lemma mem_boundary_one_iff (s : I) :
    (fun _ ↦ s : Fin 1 → I) ∈ Cube.boundary (Fin 1) ↔ s = 0 ∨ s = 1 := by
  simp [Cube.boundary]

lemma over_circleCube (s : I) :
    PSph.Over (RepSphere.toPSph 1 0 (circleCube fun _ ↦ s)) s where
  sign u := by
    rcases u with u | u
    · exact u.elim0
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      obtain ⟨e, he, h⟩ := cubeToSphere_castSucc (fun _ ↦ s : Fin 1 → I)
      rw [RepSphere.toPSph_apply]
      refine (mul_nonneg he (sq_nonneg (2 * (s : ℝ) - 1))).trans_eq ?_
      refine Eq.trans ?_ (congrArg (· * (2 * (s : ℝ) - 1))
        ((RepSphere.toSphere_circleCube _ (Fin.castSucc 0)).trans (h 0)).symm)
      ring
  pole_iff := by
    rw [← RepSphere.toPSph_pt, (RepSphere.toPSph 1 0).injective.eq_iff, ← mem_boundary_one_iff,
      ← cubeToSphere_eq_sphereNorthPole_iff]
    refine (Homeomorph.symm_apply_eq _).trans ?_
    rw [RepSphere.underlyingHomeomorph_pt]

lemma over_repCube (s : I) :
    PSph.Over (RepSphere.toPSph 0 1 (repCube 1 fun _ ↦ s)) s where
  sign u := by
    rcases u with u | u
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      obtain ⟨d, hd, h⟩ := diskHomeomorphCube_symm_coord (fun _ ↦ s : Fin 1 → I)
      rw [RepSphere.toPSph_apply]
      refine (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (1 -
        ‖(cubeBall (fun _ ↦ s : Fin 1 → I) : EuclideanSpace ℝ (Fin 1))‖ ^ 2))) hd)
          (sq_nonneg (2 * (s : ℝ) - 1))).trans_eq ?_
      refine Eq.trans ?_ (congrArg (· * (2 * (s : ℝ) - 1)) ((repCube_inl 1 (fun _ ↦ s) 0).trans
        (congrArg (2 * √(1 - ‖(cubeBall (fun _ ↦ s : Fin 1 → I) :
          EuclideanSpace ℝ (Fin 1))‖ ^ 2) * ·) (h 0))).symm)
      ring
    · exact u.elim0
  pole_iff := by
    rw [← RepSphere.toPSph_pt, (RepSphere.toPSph 0 1).injective.eq_iff, ← mem_boundary_one_iff]
    exact repCube_eq_pt_iff 1 _

end AtlasOfSpheres

end
