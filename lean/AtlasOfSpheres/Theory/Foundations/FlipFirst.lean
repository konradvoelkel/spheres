module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.Determinant

/-!
# The reflection of `ℝⁿ⁺¹` in its first coordinate

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

* `flipFirst n`: the reflection of `EuclideanSpace ℝ (Fin (n + 1))` that negates the coordinate `0`,
  the reflection in the orthogonal complement of `e0 n`;
* `flipFirst_apply`: its coordinates;
* `det_flipFirst`: its determinant is `-1`.

Used by the first stem (`Theory/Classical/FirstStem.lean`) and the underlying sphere of `S^{p,1}`
(`Theory/Equivariant/EquivariantSignRow.lean`). A candidate for mathlib (`research/lean-upstream.md`),
there in a library namespace.

## Generality

Any dimension `n + 1`.
-/

@[expose] public section

namespace AtlasOfSpheres

section Flip

variable (n : ℕ)

/-- The unit vector `e₀`. -/
noncomputable def e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

/-- The reflection that negates the first coordinate. -/
noncomputable def flipFirst :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ℝ ∙ e0 n)ᗮ.reflection

/-- The coordinates of the reflection: `flipFirst` negates the coordinate $`0` and leaves the others
as they are. -/
theorem flipFirst_apply (v : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    flipFirst n v k = if k = 0 then -v 0 else v k := by
  have h0 : e0 n ∈ (ℝ ∙ e0 n) := Submodule.mem_span_singleton_self _
  have hv : v - v 0 • e0 n ∈ (ℝ ∙ e0 n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e0, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left]
  have h1 : flipFirst n (e0 n) = -e0 n :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h2 : flipFirst n (v - v 0 • e0 n) = v - v 0 • e0 n :=
    Submodule.reflection_mem_subspace_eq_self hv
  have h3 : v = (v - v 0 • e0 n) + v 0 • e0 n := by abel
  have : flipFirst n v = (v - v 0 • e0 n) - v 0 • e0 n := by
    conv_lhs => rw [h3]
    rw [map_add, h2, map_smul, h1]; simp [sub_eq_add_neg]
  rw [this]
  by_cases hk : k = 0
  · subst hk; simp [e0]
  · simp [e0, hk]

/-- The reflection `flipFirst` has determinant $`-1`. -/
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

end AtlasOfSpheres
