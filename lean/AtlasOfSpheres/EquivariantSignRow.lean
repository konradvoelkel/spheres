import AtlasOfSpheres.EquivariantSignCircle

open MulAction Topology ContinuousMap Set Metric
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

theorem sphereCongr_apply_coord {n n' : ℕ} (h : n = n') (x : Sphere n) (k : Fin (n' + 1)) :
    (sphereCongr h x : EuclideanSpace ℝ (Fin (n' + 1))) k =
      (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.cast (by omega) k) := by
  subst h
  rfl

theorem underlyingHomeomorph_apply_coord (m n : ℕ) (x : RepSphere m n) (k : Fin (n + (m + 1))) :
    (RepSphere.underlyingHomeomorph m n x : EuclideanSpace ℝ (Fin (n + m + 1))) k =
      (RepSphere.toSphere x : RepSpace m n) (finSumFinEquiv.symm k) := by
  rfl

section Flip

variable (n : ℕ)

/-- The unit vector `e₀`. -/
noncomputable def e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

/-- The reflection that negates the first coordinate. -/
noncomputable def flipFirst : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ℝ ∙ e0 n)ᗮ.reflection

theorem flipFirst_apply (v : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    flipFirst n v k = if k = 0 then -v 0 else v k := by
  have h0 : e0 n ∈ (ℝ ∙ e0 n) := Submodule.mem_span_singleton_self _
  have hv : v - v 0 • e0 n ∈ (ℝ ∙ e0 n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e0, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left]
  have h1 : flipFirst n (e0 n) = -e0 n := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h2 : flipFirst n (v - v 0 • e0 n) = v - v 0 • e0 n := Submodule.reflection_mem_subspace_eq_self hv
  have h3 : v = (v - v 0 • e0 n) + v 0 • e0 n := by abel
  have : flipFirst n v = (v - v 0 • e0 n) - v 0 • e0 n := by
    conv_lhs => rw [h3]
    rw [map_add, h2, map_smul, h1]; simp [sub_eq_add_neg]
  rw [this]
  by_cases hk : k = 0
  · subst hk; simp [e0]
  · simp [e0, hk]

theorem det_flipFirst : LinearMap.det (flipFirst n).toLinearEquiv.toLinearMap = -1 := by
  have h := Submodule.det_reflection (ℝ ∙ e0 n)ᗮ
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e0 n)ᗮ
  have h2 : Module.finrank ℝ (ℝ ∙ e0 n)ᗮ = n :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨by simp⟩
    Submodule.finrank_orthogonal_span_singleton (n := n) (by simp [e0])
  have h3 : Module.finrank ℝ (ℝ ∙ e0 n)ᗮᗮ = 1 := by
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  rw [h3, pow_one] at h
  exact h

end Flip

theorem c2Underlying_smul (p : ℕ) (hp : 1 ≤ p) (x : RepSphere (p - 1) 1) :
    c2UnderlyingHomeomorph p 1 hp ((-1 : C₂) • x) =
      (flipFirst p).toLinearIsometry.unitSphereMap (c2UnderlyingHomeomorph p 1 hp x) := by
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  change (sphereCongr (Nat.add_sub_of_le hp) (RepSphere.underlyingHomeomorph (p - 1) 1 ((-1 : C₂) • x))
    : EuclideanSpace ℝ (Fin (p + 1))) k = (flipFirst p) (sphereCongr (Nat.add_sub_of_le hp)
    (RepSphere.underlyingHomeomorph (p - 1) 1 x) : EuclideanSpace ℝ (Fin (p + 1))) k
  rw [flipFirst_apply]
  simp only [sphereCongr_apply_coord]
  have hs : (RepSphere.toSphere ((-1 : C₂) • x) : RepSpace (p - 1) 1) =
      signRep (p - 1) 1 (-1) (RepSphere.toSphere x) := RepSphere.toSphere_smul _ _
  simp only [underlyingHomeomorph_apply_coord]
  rw [hs]
  have hneg : signRep (p - 1) 1 (-1) = signInvolution (p - 1) 1 := by simp [signRep]
  rw [hneg]
  by_cases hk : k = 0
  · subst hk
    have : (finSumFinEquiv.symm (Fin.cast (by omega) (0 : Fin (p + 1))) : Fin 1 ⊕ Fin (p - 1 + 1)) =
        Sum.inl 0 := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [if_pos rfl, this, signInvolution_inl]
  · rw [if_neg hk]
    have : ∃ i, (finSumFinEquiv.symm (Fin.cast (by omega) k) : Fin 1 ⊕ Fin (p - 1 + 1)) = Sum.inr i := by
      rcases h : (finSumFinEquiv.symm (Fin.cast (by omega) k) : Fin 1 ⊕ Fin (p - 1 + 1)) with j | i
      · exfalso
        apply hk
        have hj : j = 0 := Fin.ext (by omega)
        subst hj
        have := congrArg finSumFinEquiv h
        rw [Equiv.apply_symm_apply] at this
        refine Fin.ext ?_
        have := congrArg Fin.val this
        simpa using this.symm.symm
      · exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := this
    rw [hi, signInvolution_inr]

end AtlasOfSpheres