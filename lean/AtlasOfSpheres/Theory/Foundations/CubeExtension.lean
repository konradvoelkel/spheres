module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent
public import TauCeti.Topology.MappingSpace.Sphere.PathComponent

/-!
# Extending maps from the boundary of a cube

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A map `∂Iᵏ → X` extends to `Iᵏ` if `π_j(X, x) = 0` for all `j < k` and all `x`
(`exists_extension_cubeBoundary`): for `k = j + 1` it is a map `Sʲ → X`, null-homotopic because
its class in `π_j` is trivial (`nullhomotopic_of_subsingleton_pi`), and a null-homotopic map on the
boundary of the disk extends to the disk. `exists_extension_cube_prod` is the same for a product of
two cubes.
-/

@[expose] public section

open Metric Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

variable {X : Type*} [TopologicalSpace X]

/-- If `π_j(X, x) = 0` at every point `x`, every map `Sʲ → X` is null-homotopic (`j ≥ 1`). -/
theorem nullhomotopic_of_subsingleton_pi {j : ℕ} [NeZero j]
    (h : ∀ x : X, Subsingleton (π_ j X x))
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1, X)) : g.Nullhomotopic := by
  let s₀ : sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 := TauCeti.sphereNorthPole j
  let f : TauCeti.BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) X s₀ (g s₀) := ⟨g, rfl⟩
  let c : TauCeti.BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) X s₀ (g s₀) :=
    ⟨ContinuousMap.const _ (g s₀), rfl⟩
  have hj : Joined f c := (TauCeti.joined_iff_homotopic_basedMapSphereHomeomorph j (g s₀) s₀).2
    (Quotient.exact ((h (g s₀)).elim _ _))
  refine ⟨g s₀, ?_⟩
  obtain ⟨γ⟩ := hj
  let γ' : C(I, C(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1, X)) :=
    ⟨fun t ↦ (γ t).val, continuous_subtypeVal.comp γ.continuous⟩
  refine ⟨⟨γ'.uncurry, fun s ↦ ?_, fun s ↦ ?_⟩⟩
  · simp [γ', f]
  · simp [γ', c]

/-- **Maps out of the boundary of a cube extend**: if `π_j(X, x) = 0` for all `j < k` and all `x`,
and `X` is not empty, every map `∂Iᵏ → X` extends to `Iᵏ`. -/
theorem exists_extension_cubeBoundary {k : ℕ} [Nonempty X]
    (h : ∀ j, j < k → ∀ x : X, Subsingleton (π_ j X x)) (g : C(Cube.boundary (Fin k), X)) :
    ∃ G : C(I^(Fin k), X), ∀ y : Cube.boundary (Fin k), G y = g y := by
  match k, h, g with
  | 0, _, _ => exact ⟨ContinuousMap.const _ (Classical.arbitrary X), fun ⟨_, i, _⟩ ↦ i.elim0⟩
  | 1, h, g =>
    have : PathConnectedSpace X :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Classical.arbitrary X)).2
        (h 0 one_pos _)
    let e (t : I) (ht : t = 0 ∨ t = 1) : Cube.boundary (Fin 1) := ⟨fun _ ↦ t, 0, ht⟩
    let γ := (PathConnectedSpace.joined (g (e 0 (.inl rfl))) (g (e 1 (.inr rfl)))).somePath
    refine ⟨γ.toContinuousMap.comp ⟨fun y ↦ y 0, continuous_apply 0⟩, ?_⟩
    rintro ⟨y, i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hy (t : I) (ht : y 0 = t) : y = fun _ ↦ t :=
      funext fun i ↦ by rw [Subsingleton.elim i 0, ht]
    rcases hi with hi | hi
    · exact (congrArg γ hi).trans (γ.source.trans (congrArg g (Subtype.ext (hy 0 hi).symm)))
    · exact (congrArg γ hi).trans (γ.target.trans (congrArg g (Subtype.ext (hy 1 hi).symm)))
  | j + 2, h, g =>
    let e := TauCeti.diskHomeomorphCube.{0} (j + 2)
    have he (s : sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1) :
        e ⟨⟨s.val, sphere_subset_closedBall s.property⟩⟩ ∈ Cube.boundary (Fin (j + 2)) :=
      (TauCeti.diskHomeomorphCube_mem_boundary_iff _).2 ⟨⟨s⟩, rfl⟩
    let g' : C(sphere (0 : EuclideanSpace ℝ (Fin (j + 2))) 1, X) :=
      ⟨fun s ↦ g ⟨_, he s⟩, g.continuous.comp (Continuous.subtype_mk
        (e.continuous.comp (continuous_uliftUp.comp (by fun_prop))) _)⟩
    obtain ⟨G, hG⟩ := g'.nullhomotopic_iff_exists_extension_closedBall.1
      (nullhomotopic_of_subsingleton_pi (h (j + 1) (by omega)) g')
    refine ⟨⟨fun y ↦ G (e.symm y).down,
      G.continuous.comp (continuous_uliftDown.comp e.symm.continuous)⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨⟨s⟩, hs⟩ := (TauCeti.diskHomeomorphCube_mem_boundary_iff (e.symm y)).1
      (by rw [Homeomorph.apply_symm_apply]; exact hy)
    have hs' : (e.symm y).down = ⟨s.val, sphere_subset_closedBall s.property⟩ := by rw [← hs]; rfl
    change G (e.symm y).down = _
    rw [hs']
    refine (hG s).trans (congrArg g (Subtype.ext ?_))
    change e ⟨⟨s.val, sphere_subset_closedBall s.property⟩⟩ = y
    rw [← hs']
    exact e.apply_symm_apply y

/-- The same for a product of two cubes: a map prescribed on `∂Iⁿ × Iᵐ ∪ Iⁿ × ∂Iᵐ` extends to
`Iⁿ × Iᵐ` if `π_j(X, x) = 0` for all `j < n + m` and all `x`. -/
theorem exists_extension_cube_prod {n m : ℕ} [Nonempty X]
    (h : ∀ j, j < n + m → ∀ x : X, Subsingleton (π_ j X x)) {Φ : (I^(Fin n)) × (I^(Fin m)) → X}
    (hΦ : ContinuousOn Φ {z | z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin m)}) :
    ∃ G : C((I^(Fin n)) × (I^(Fin m)), X),
      ∀ z, z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin m) → G z = Φ z := by
  let φ := Fin.appendHomeomorph (X := I) n m
  have hφ (z) : φ z ∈ Cube.boundary (Fin (n + m)) ↔
      z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin m) :=
    Cube.append_mem_boundary_iff (x := z.1) (y := z.2)
  obtain ⟨G, hG⟩ := exists_extension_cubeBoundary h
    ⟨fun y : Cube.boundary (Fin (n + m)) ↦ Φ (φ.symm y),
      hΦ.comp_continuous (φ.symm.continuous.comp continuous_subtypeVal) fun y ↦
        (hφ _).1 (by rw [φ.apply_symm_apply]; exact y.property)⟩
  exact ⟨G.comp φ.toContinuousMap, fun z hz ↦
    (hG ⟨φ z, (hφ z).2 hz⟩).trans (congrArg Φ (φ.symm_apply_apply z))⟩

end AtlasOfSpheres
