import AtlasOfSpheres.TauCeti
import TauCeti.AlgebraicTopology.Sphere.Antipodal
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# A reflection acts by `-1` on `π_n(Sⁿ)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

TauCeti shows that a linear isometry acts on `Hₙ(Sⁿ; ℤ)` by the sign of its determinant
(`TauCeti.singularHomologyFunctor_map_unitSphereMap`), and that the Hurewicz map is natural and
injective on `πₙ(Sⁿ)`, `n ≥ 2`. Together: a linear isometry of determinant `-1` that fixes a point
`y` of the sphere acts on `πₙ(Sⁿ, y)` by inversion (`homotopyGroupMap_unitSphereMap_eq_inv`). This
is the step that the equivariant degree of the atlas (`c2_equivariant_degree`,
`c2_sign_suspended_self_maps`) needs and that TauCeti does not state for homotopy groups; the proof
follows `ContinuousMap.homotopyGroupMap_eq_one_of_homotopic_neg`.
-/

open CategoryTheory Metric Module TauCeti
open scoped Topology.Homotopy

namespace AtlasOfSpheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- **A linear isometry of determinant `-1` acts on the top homotopy group of the sphere by
inversion.** Let `S` be the unit sphere of a real inner product space of dimension `n + 3` and
`f` a linear isometry of `E` with `det f = -1` that fixes the point `y` of `S`; then
`f_* a = a⁻¹` on `π_{n+2}(S, y)`. -/
theorem homotopyGroupMap_unitSphereMap_eq_inv (hE : finrank ℝ E = n + 3) (f : E →ₗᵢ[ℝ] E)
    (hdet : LinearMap.det f.toLinearMap = -1) {y : sphere (0 : E) 1}
    (hy : f.unitSphereMap y = y) (a : HomotopyGroup (Fin (n + 2)) (sphere (0 : E) 1) y) :
    HomotopyGroup.map (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)) hy a = a⁻¹ := by
  have hS (k : ℕ) (hk : k < n + 2) :
      Subsingleton (HomotopyGroup (Fin k) (sphere (0 : E) 1) y) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by omega) (by simpa using hk) y
  have h := HomotopyGroup.singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality ℤ
    (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)) hy (Additive.ofMul a)
  rw [← HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_apply hS (Additive.ofMul a),
    ← HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_apply hS] at h
  simp only [toMul_ofMul] at h
  have hsgn : ∀ z, ContinuousMap.singularHomologyMap ℤ (n + 2)
      (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
        C(sphere (0 : E) 1, sphere (0 : E) 1)) z = -z := by
    intro z
    have := singularHomologyFunctor_map_unitSphereMap (ModuleCat.of ℤ ℤ) (n := n + 1)
      (by simpa using hE) f
    rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map, this, hdet]
    simp
    rfl
  have h1 : HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hS
      (Additive.ofMul (HomotopyGroup.map (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
        C(sphere (0 : E) 1, sphere (0 : E) 1)) hy a)) =
      HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv hS (Additive.ofMul a⁻¹) := by
    rw [← h]
    exact (hsgn _).trans (map_neg _ _).symm
  exact Additive.ofMul.injective ((AddEquiv.injective _) h1)

/-- The same for the spheres of the atlas: a linear isometry of `ℝⁿ⁺³` of determinant `-1` that fixes
the base point acts on `π_{n+2}(S^{n+2})` by inversion. -/
theorem spherePi_map_unitSphereMap_eq_inv (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 3)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 3)))
    (hdet : LinearMap.det f.toLinearMap = -1) (hy : f.unitSphereMap (Sphere.pt (n + 2)) = Sphere.pt (n + 2))
    (a : SpherePi (n + 2) (n + 2)) :
    HomotopyGroup.map (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
      C(Sphere (n + 2), Sphere (n + 2))) hy a = a⁻¹ :=
  homotopyGroupMap_unitSphereMap_eq_inv (by simp) f hdet hy a

end AtlasOfSpheres
