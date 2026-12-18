/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.Grassmannian.SphereBundle.Exact
public import TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# The fibre sequences `SO(n) → SO(1 + n) → Sⁿ` and `SU(n) → SU(1 + n) → S²ⁿ⁺¹`

For `n ≥ 1`, the block embedding `B ↦ diag(1, B)` and the evaluation `A ↦ A e₀` form a fibre
sequence `SO(n) → SO(1 + n) → Sⁿ` over `e₀` (`TauCeti.isFiberSequence_specialOrthogonalSphereMap`),
and likewise `SU(n) → SU(1 + n) → S` with `S` the unit sphere of `𝕜^(1 + n)`
(`TauCeti.isFiberSequence_specialUnitarySphereMap`), so the long exact sequence of homotopy groups
and its consequences (`TauCeti.IsFiberSequence`) apply to them in every degree, with groups
indexed by natural numbers. The boundary map of the first is TauCeti's
`specialOrthogonalSphereBoundary`, after reindexing the cube
(`TauCeti.boundaryOf_specialOrthogonalSphereMap`).

## Main results

* `TauCeti.isFiberSequence_specialOrthogonalSphereMap`: the fibre sequence of `SO`.
* `TauCeti.boundaryOf_specialOrthogonalSphereMap`: its boundary map is TauCeti's.
* `TauCeti.surjective_map_specialOrthogonalSphereMap`: if `π_k(SO(n))` is trivial, every class of
  `π_{k+1}(Sⁿ)` comes from `SO(1 + n)`; an example of use, and TauCeti's
  `surjective_homotopyGroupMap_specialOrthogonalSphereMap` in degrees indexed by `ℕ`.
* `TauCeti.isFiberSequence_specialUnitarySphereMap`: the fibre sequence of `SU`.
* `TauCeti.boundaryOf_specialUnitarySphereMap`: its boundary map is TauCeti's boundary map read in
  `SU(n)` (`TauCeti.TopCat.fibrationBoundaryOfHomeomorph`), after reindexing the cube.
* `TauCeti.isNConnected_specialUnitaryBlockMap`: the block embedding `SU(n) → SU(1 + n)` is
  `m`-connected if the sphere has dimension at least `m + 1`.

## Generality

The special orthogonal groups over `ℝ` and the special unitary groups over any `RCLike` field, as
TauCeti states the two sphere bundles. The same three lines give the fibre sequence of any locally
trivial map with an identified fibre (`TauCeti.IsFiberSequence.of_homeomorph`).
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

/-! ### The special unitary groups -/

section SpecialUnitary

variable (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) [NeZero n]

/-- The block embedding `SU(n) → SU(1 + n)`, `B ↦ diag(1, B)`, as a continuous map. -/
abbrev specialUnitaryBlockMap :
    C(specialUnitaryGroup (Fin n) 𝕜, specialUnitaryGroup (Fin (1 + n)) 𝕜) :=
  ⟨specialUnitaryGroup.fromBlocksOne 𝕜 1 n, specialUnitaryGroup.continuous_fromBlocksOne n⟩

/-- The evaluation `SU(1 + n) → S`, `A ↦ A e₀`, to the unit sphere of `𝕜^(1 + n)`, as a continuous
map. -/
abbrev specialUnitarySphereContinuousMap :
    C(specialUnitaryGroup (Fin (1 + n)) 𝕜, sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1) :=
  ⟨specialUnitarySphereMap n, continuous_specialUnitarySphereMap 𝕜 n⟩

/-- **The sphere bundle of the special unitary groups is a fibre sequence.** For `n ≥ 1`, the
block embedding and the evaluation at the first coordinate vector form a fibre sequence
`SU(n) → SU(1 + n) → S` over `e₀`; over `ℂ` the sphere is `S²ⁿ⁺¹`. -/
theorem isFiberSequence_specialUnitarySphereMap :
    IsFiberSequence (specialUnitaryBlockMap 𝕜 n) (specialUnitarySphereContinuousMap 𝕜 n)
      (specialUnitarySphereMap n 1) :=
  .of_homeomorph specialUnitarySphereMap_mem_serreFibrations
    (specialUnitarySphereFiberHomeomorph 𝕜 n).symm
    fun B ↦ (coe_specialUnitarySphereFiberHomeomorph_apply B).symm

variable {𝕜 n}

/-- The boundary map of the fibre sequence `SU(n) → SU(1 + n) → S` is TauCeti's boundary map of
the Serre fibration `A ↦ A e₀`, read in `SU(n)` through the block embedding, after reindexing the
cube `I^M` by `Option N`. -/
theorem boundaryOf_specialUnitarySphereMap {M N : Type*} [Finite N] (c : M ≃ Option N)
    (a : HomotopyGroup M (sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1)
      (specialUnitarySphereMap n 1)) :
    (isFiberSequence_specialUnitarySphereMap 𝕜 n).boundaryOf c 1 a =
      TopCat.fibrationBoundaryOfHomeomorph N specialUnitarySphereMap_mem_serreFibrations
        (specialUnitarySphereFiberHomeomorph 𝕜 n).symm
        ((specialUnitarySphereFiberHomeomorph 𝕜 n).symm_apply_eq.2
          specialUnitarySphereFiberHomeomorph_one.symm)
        (HomotopyGroup.congrEquiv c a) :=
  (isFiberSequence_specialUnitarySphereMap 𝕜 n).boundaryOf_eq_fibrationBoundaryOfHomeomorph c
    (specialUnitarySphereFiberHomeomorph 𝕜 n).symm
    (fun B ↦ (coe_specialUnitarySphereFiberHomeomorph_apply B).symm) _ a

/-- **The block embedding `SU(n) → SU(1 + n)` is `m`-connected** if the sphere `SU(1 + n) / SU(n)`
has dimension at least `m + 1`: over `ℂ` it is `2n`-connected. An example of use of
`TauCeti.IsFiberSequence.isNConnected_incl`. -/
theorem isNConnected_specialUnitaryBlockMap {m : ℕ}
    (hm : m + 2 ≤ Module.finrank ℝ (EuclideanSpace 𝕜 (Fin (1 + n)))) :
    (specialUnitaryBlockMap 𝕜 n).IsNConnected m :=
  (isFiberSequence_specialUnitarySphereMap 𝕜 n).isNConnected_incl fun k hk ↦
    subsingleton_homotopyGroup_sphere_of_lt
      (n := Module.finrank ℝ (EuclideanSpace 𝕜 (Fin (1 + n))) - 1) (by omega)
      (by rw [Nat.card_fin]; omega) _

end SpecialUnitary

end TauCeti
