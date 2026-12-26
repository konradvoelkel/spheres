module

public import AtlasOfSpheres.TauCeti
public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Sphere.ReflectionMap

/-!
# A reflection acts by `-1` on `π_n(Sⁿ)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A linear isometry of determinant `-1` that fixes a point `y` of the sphere acts on `πₙ(Sⁿ, y)` by
inversion (`homotopyGroupMap_unitSphereMap_eq_inv`), `n ≥ 2`. This is the step that the
equivariant degree of the atlas (`c2_equivariant_degree`, `c2_sign_suspended_self_maps`) needs.

## Generality

The general statement is `TauCeti.homotopyGroupMap_unitSphereMap`
(`ForTauCeti/AlgebraicTopology/Sphere/ReflectionMap.lean`): a linear isometry acts by the sign of
its determinant. This file keeps the case of determinant `-1` under the name its users have, and
its form for the spheres of the atlas.
-/

@[expose] public section

open CategoryTheory Metric Module TauCeti
open scoped Topology.Homotopy

namespace AtlasOfSpheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- *A linear isometry of determinant $`-1` acts on the top homotopy group of the sphere by
inversion.* Let $`S` be the unit sphere of a real inner product space of dimension $`n + 3` and
$`f` a linear isometry of $`E` with $`\det f = -1` that fixes the point $`y` of $`S`; then
$`f_* a = a^{-1}` on $`\pi_{n+2}(S, y)`.

Proof: the case $`\det f = -1` of `TauCeti.homotopyGroupMap_unitSphereMap`, by which $`f` acts by
the sign of its determinant. -/
theorem homotopyGroupMap_unitSphereMap_eq_inv (hE : finrank ℝ E = n + 3) (f : E →ₗᵢ[ℝ] E)
    (hdet : LinearMap.det f.toLinearMap = -1) {y : sphere (0 : E) 1}
    (hy : f.unitSphereMap y = y) (a : HomotopyGroup (Fin (n + 2)) (sphere (0 : E) 1) y) :
    HomotopyGroup.map (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)) hy a = a⁻¹ :=
  (homotopyGroupMap_unitSphereMap hE f hy a).trans (by simp [hdet])

/-- The same for the spheres of the atlas: a linear isometry of $`\mathbb{R}^{n+3}` of determinant
$`-1` that fixes the base point acts on $`\pi_{n+2}(S^{n+2})` by inversion. -/
theorem spherePi_map_unitSphereMap_eq_inv (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 3)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 3)))
    (hdet : LinearMap.det f.toLinearMap = -1)
    (hy : f.unitSphereMap (Sphere.pt (n + 2)) = Sphere.pt (n + 2))
    (a : SpherePi (n + 2) (n + 2)) :
    HomotopyGroup.map (⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ :
      C(Sphere (n + 2), Sphere (n + 2))) hy a = a⁻¹ :=
  homotopyGroupMap_unitSphereMap_eq_inv (by simp) f hdet hy a

end AtlasOfSpheres
