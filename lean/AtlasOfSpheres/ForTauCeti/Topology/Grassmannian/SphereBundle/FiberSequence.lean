/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.Grassmannian.SphereBundle.Exact

/-!
# The fibre sequence `SO(n) → SO(1 + n) → Sⁿ`

For `n ≥ 1`, the block embedding `B ↦ diag(1, B)` and the evaluation `A ↦ A e₀` form a fibre
sequence `SO(n) → SO(1 + n) → Sⁿ` over `e₀` (`TauCeti.isFiberSequence_specialOrthogonalSphereMap`),
so the long exact sequence of homotopy groups and its consequences
(`TauCeti.IsFiberSequence`) apply to it in every degree, with groups indexed by natural numbers.
The boundary map of the fibre sequence is TauCeti's `specialOrthogonalSphereBoundary`, after
reindexing the cube (`TauCeti.boundaryOf_specialOrthogonalSphereMap`).

## Main results

* `TauCeti.isFiberSequence_specialOrthogonalSphereMap`: the fibre sequence.
* `TauCeti.boundaryOf_specialOrthogonalSphereMap`: its boundary map is TauCeti's.
* `TauCeti.surjective_map_specialOrthogonalSphereMap`: if `π_k(SO(n))` is trivial, every class of
  `π_{k+1}(Sⁿ)` comes from `SO(1 + n)`; an example of use, and TauCeti's
  `surjective_homotopyGroupMap_specialOrthogonalSphereMap` in degrees indexed by `ℕ`.

## Generality

The real case only: TauCeti states the sphere bundle of the special orthogonal groups. The same
three lines give the fibre sequence of any locally trivial map with an identified fibre
(`TauCeti.IsFiberSequence.of_homeomorph`).
-/

@[expose] public section

noncomputable section

open Matrix Metric Set
open scoped Topology Topology.Homotopy

namespace TauCeti

variable (n : ℕ) [NeZero n]

/-- The block embedding `SO(n) → SO(1 + n)`, `B ↦ diag(1, B)`, as a continuous map. -/
abbrev specialOrthogonalBlockMap :
    C(specialOrthogonalGroup (Fin n) ℝ, specialOrthogonalGroup (Fin (1 + n)) ℝ) :=
  ⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n, finiteOrthonormalFrame.continuous_fromBlocksOne n⟩

/-- The evaluation `SO(1 + n) → Sⁿ`, `A ↦ A e₀`, as a continuous map. -/
abbrev specialOrthogonalSphereContinuousMap :
    C(specialOrthogonalGroup (Fin (1 + n)) ℝ, sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1) :=
  ⟨specialOrthogonalSphereMap n, continuous_specialOrthogonalSphereMap n⟩

/-- **The sphere bundle of the special orthogonal groups is a fibre sequence.** For `n ≥ 1`, the
block embedding and the evaluation at the first coordinate vector form a fibre sequence
`SO(n) → SO(1 + n) → Sⁿ` over `e₀`. -/
theorem isFiberSequence_specialOrthogonalSphereMap :
    IsFiberSequence (specialOrthogonalBlockMap n) (specialOrthogonalSphereContinuousMap n)
      (specialOrthogonalSphereMap n 1) :=
  .of_homeomorph specialOrthogonalSphereMap_mem_serreFibrations
    (specialOrthogonalSphereFiberHomeomorph n).symm
    fun B ↦ (coe_specialOrthogonalSphereFiberHomeomorph_apply B).symm

variable {n}

/-- The boundary map of the fibre sequence `SO(n) → SO(1 + n) → Sⁿ` is TauCeti's boundary map of
the sphere bundle, after reindexing the cube `I^M` by `Option N`. -/
theorem boundaryOf_specialOrthogonalSphereMap {M N : Type*} [Finite N] (c : M ≃ Option N)
    (a : HomotopyGroup M (sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1)
      (specialOrthogonalSphereMap n 1)) :
    (isFiberSequence_specialOrthogonalSphereMap n).boundaryOf c 1 a =
      specialOrthogonalSphereBoundary n N (HomotopyGroup.congrEquiv c a) := by
  have he' : (specialOrthogonalSphereFiberHomeomorph n).symm ⟨1, rfl⟩ = 1 :=
    (specialOrthogonalSphereFiberHomeomorph n).symm_apply_eq.2
      specialOrthogonalSphereFiberHomeomorph_one.symm
  exact ((isFiberSequence_specialOrthogonalSphereMap n).boundaryOf_eq_fibrationBoundaryOfHomeomorph
    c (specialOrthogonalSphereFiberHomeomorph n).symm
    (fun B ↦ (coe_specialOrthogonalSphereFiberHomeomorph_apply B).symm) he' a).trans
    ((TopCat.fibrationBoundaryOfHomeomorph_apply _ _ he' _).trans
      (specialOrthogonalSphereBoundary_apply _).symm)

/-- If `π_k(SO(n))` is trivial, then every class of `π_{k+1}(Sⁿ, e₀)` comes from
`π_{k+1}(SO(1 + n), 1)`. -/
theorem surjective_map_specialOrthogonalSphereMap {k : ℕ}
    (h : Subsingleton (π_ k (specialOrthogonalGroup (Fin n) ℝ) 1)) :
    Function.Surjective (HomotopyGroup.map (N := Fin (k + 1)) (x := 1)
      (specialOrthogonalSphereContinuousMap n) rfl) :=
  (isFiberSequence_specialOrthogonalSphereMap n).surjective_map_proj
    (map_one (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n)) h

end TauCeti
