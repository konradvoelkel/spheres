module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSignCircle

/-!
# The boundary map of the maps out of `S^σ` over the fixed points

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a `C₂`-space `Y` with a fixed base point, a based `C₂`-map `S^σ → Y` is a path from the base
point to a fixed point, so `Map_*(S^σ, Y)^{C₂}` is the homotopy fibre of the inclusion `Y^{C₂} → Y`,
and the fibration of `EquivariantFibration.lean` for `b = 0`,

  `Ω Y → Map_*(S^σ, Y)^{C₂} → Map_*(S⁰, Y)^{C₂} = Y^{C₂}`,

is the path fibration. Its boundary map is the inclusion of the fixed points, up to the sign of the
reversal of a loop (`signBoundary_zero_mk`): a cube `α` in `Y^{C₂}` is lifted by the paths
`s ↦ α (s u, t)`, whose end at `u = 1` is `α` read as a cube of loops.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

open RepSphere

universe u

namespace RepSphere

/-- The cube coordinate of a point of `S^σ` is its trivial coordinate, rescaled. -/
theorem toCube_zero_apply (x : RepSphere 0 (0 + 1)) :
    ((toCube x : I^(Fin (0 + 1))) 0 : ℝ) = (trivCoord x + 1) / 2 := by
  have h := diskHomeomorphCube_one_apply (⟨⟨_, diskCoord_mem x⟩⟩ : TopCat.disk.{0} 1)
  change ((TauCeti.diskHomeomorphCube.{0} 1 _ : I^(Fin 1)) 0 : ℝ) = _
  rw [h]
  change (diskCoord x 0 + 1) / 2 = _
  have : (0 : Fin 1) = Fin.last 0 := rfl
  rw [this, diskCoord, Fin.snoc_last]
  rfl

/-- The base point of `S^σ` has cube coordinate `1`. -/
theorem toCube_pt : (toCube (pt 0 (0 + 1)) : I^(Fin (0 + 1))) 0 = 1 :=
  Subtype.ext ((toCube_zero_apply _).trans (by rw [trivCoord_pt]; norm_num))

/-- The south pole of `S^σ` has cube coordinate `0`. -/
theorem toCube_southPole : (toCube (southPole 0 (0 + 1)) : I^(Fin (0 + 1))) 0 = 0 :=
  Subtype.ext ((toCube_zero_apply _).trans (by simp [trivCoord, southPole]))

end RepSphere

section Boundary

variable {Y : Type u} [TopologicalSpace Y] [MulAction C₂ Y] [ContinuousConstSMul C₂ Y] {y₀ : Y}
  (hy₀ : y₀ ∈ fixedPoints C₂ Y) {N : Type*}

/-- The point `(s, t)` of `I × I^N` as a point of `I^(Option N)`. -/
noncomputable abbrev optPt (s : I) (t : I^N) : I^(Option N) :=
  (TauCeti.piOptionEquivProdHomeomorph fun _ : Option N => I).symm (s, t)

/-- **The boundary map of the path fibration over the fixed points.** The boundary of the class of
a cube `α` in `Map_*(S⁰, Y)^{C₂} = Y^{C₂}` is the class of the cube of loops
`t ↦ (c ↦ α (1 - c, t))`. -/
theorem signBoundary_zero_mk [Finite N]
    (α : Ω^ (Option N) (SignMaps Y y₀ 0) (BasedEquivariantMaps.const hy₀)) :
    ∃ δ : Ω^ N (Ω^ (Fin (0 + 1)) Y y₀) GenLoop.const,
      (∀ t c, δ t c = (α (optPt (σ (c 0)) t)).1 (southPole 0 0)) ∧
      signBoundary hy₀ 0 (⟦α⟧ : EquivariantHomotopyGroup C₂ (RepSphere 0 0) (pt 0 0) Y y₀
        (Option N) hy₀) = ⟦δ⟧ := by
  let G₀ : C((I × I^N) × RepSphere 0 (0 + 1), Y) :=
    ⟨fun z ↦ (α (optPt (z.1.1 * σ (toCube z.2 0)) z.1.2)).1 (southPole 0 0), by
      refine continuous_signMaps_eval (α.1.continuous.comp ?_) continuous_const
      have h1 : Continuous fun z : (I × I^N) × RepSphere 0 (0 + 1) ↦ (toCube z.2 : I^(Fin (0 + 1))) 0 :=
        (continuous_apply 0).comp (toCube.continuous.comp continuous_snd)
      fun_prop⟩
  let α' : I × (I^N) → SignMaps Y y₀ 0 := fun z ↦ α (optPt z.1 z.2)
  have hα0 (t : I^N) : α (optPt 0 t) = BasedEquivariantMaps.const hy₀ :=
    GenLoop.apply_symm_of_mem_prodBoundary α (TauCeti.Cube.mk_zero_mem_prodBoundary t)
  have hG : ∀ z x (hx : height x = 0), G₀ (z, x) = (α' z).1 (dropHeight ⟨x, hx⟩) := fun z x hx ↦ by
    have hxe : equator (dropHeight ⟨x, hx⟩) = x := equator_dropHeight ⟨x, hx⟩
    rcases eq_pt_or_eq_southPole (dropHeight ⟨x, hx⟩) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, (α' z).2.1]
      have hx' : x = pt 0 (0 + 1) := by rw [← hxe, h, equator_pt]
      change (α (optPt (z.1 * σ (toCube x 0)) z.2)).1 (southPole 0 0) = y₀
      rw [hx', toCube_pt, unitInterval.symm_one, mul_zero, hα0]
      rfl
    · rw [h]
      have hx' : x = southPole 0 (0 + 1) := by rw [← hxe, h, equator_southPole]
      change (α (optPt (z.1 * σ (toCube x 0)) z.2)).1 (southPole 0 0) = _
      rw [hx', toCube_southPole, unitInterval.symm_zero, mul_one]
  obtain ⟨F, hF, hFα⟩ := exists_signMaps_of_hemisphere G₀ α' hG
  have hlift : TauCeti.TopCat.IsBoundaryLift (restrictEquatorHom (X := Y) (x₀ := y₀) 0)
      (SignFiber.pt hy₀ 0) α F :=
    { proj_apply := fun z ↦ hFα z
      apply_zero := fun t ↦ signMaps_ext fun x hx ↦ by
        refine (hF _ x hx).trans ?_
        change (α (optPt (0 * σ (toCube x 0)) t)).1 (southPole 0 0) = y₀
        rw [zero_mul, hα0]
        rfl
      apply_of_mem_boundary := fun s t ht ↦ signMaps_ext fun x hx ↦ by
        refine (hF _ x hx).trans ?_
        change (α (optPt (s * σ (toCube x 0)) t)).1 (southPole 0 0) = y₀
        rw [GenLoop.apply_symm_of_mem_prodBoundary α (TauCeti.Cube.mk_mem_prodBoundary (.inr ht))]
        rfl }
  have hb := TauCeti.TopCat.fibrationBoundary_mk
    (restrictEquator_mem_serreFibrations (X := Y) (x₀ := y₀) 0) hlift
  refine ⟨GenLoop.map (signFiberHomeomorph hy₀ 0).toContinuousMap (signFiberHomeomorph_pt hy₀ 0)
    hlift.endLoop, fun t c ↦ ?_, ?_⟩
  · have hc : 0 ≤ height (hemisphere c) := by rw [height_hemisphere]; exact Real.sqrt_nonneg _
    erw [GenLoop.map_apply]
    change (hlift.endLoop t).val.1 (hemisphere c) = _
    rw [TauCeti.TopCat.IsBoundaryLift.endLoop_apply_coe]
    rw [hF _ _ hc]
    change (α (optPt (1 * σ (toCube (hemisphere c) 0)) t)).1 (southPole 0 0) = _
    rw [toCube_hemisphere, one_mul]
  · exact congrArg (HomotopyGroup.map (signFiberHomeomorph hy₀ 0).toContinuousMap
      (signFiberHomeomorph_pt hy₀ 0)) hb

end Boundary

end AtlasOfSpheres
