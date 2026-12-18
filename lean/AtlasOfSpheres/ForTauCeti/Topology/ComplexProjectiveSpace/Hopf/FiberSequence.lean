/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy

/-!
# The Hopf fibre sequence `S¹ → S²ⁿ⁺¹ → CPⁿ`

For a unit vector `v` of `ℂⁿ⁺¹`, the orbit map `u ↦ u • v` of the unit circle and the projection
`w ↦ [w]` form a fibre sequence `S¹ → S²ⁿ⁺¹ → CPⁿ` over `[v]`
(`TauCeti.ComplexProjectiveSpace.isFiberSequence_hopf`), so the long exact sequence of homotopy
groups and its consequences (`TauCeti.IsFiberSequence`) apply to it in every degree, with groups
indexed by natural numbers. Its boundary map is TauCeti's `hopfBoundary`, after reindexing the
cube (`TauCeti.ComplexProjectiveSpace.boundaryOf_hopf`).

## Main results

* `TauCeti.ComplexProjectiveSpace.isFiberSequence_hopf`: the fibre sequence.
* `TauCeti.ComplexProjectiveSpace.boundaryOf_hopf`: its boundary map is TauCeti's.
* `TauCeti.ComplexProjectiveSpace.bijective_map_mk`: `π_k(S²ⁿ⁺¹) → π_k(CPⁿ)` is bijective for
  `k ≥ 3`; an example of use, and TauCeti's `bijective_homotopyGroupMap_mk` in degrees indexed by
  `ℕ`.

## Generality

Any `n` and any unit vector `v`, which is the base point of the sphere and whose line is the base
point of `CPⁿ`. The fibre sequence is TauCeti's Hopf fibration with its identification of the
fibre with the circle, passed through `TauCeti.IsFiberSequence.of_homeomorph`; nothing is proved
again. `bijective_map_mk` uses of the circle only that `π_k(S¹)` is trivial for `k ≥ 2`. The
same construction over the quaternions is
`TauCeti.QuaternionicProjectiveSpace.isFiberSequence_hopf`; the atlas uses neither yet.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped Topology Topology.Homotopy

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

/-- The orbit map `S¹ → S²ⁿ⁺¹`, `u ↦ u • v`, as a continuous map. -/
abbrev hopfOrbitMap : C(sphere (0 : ℂ) 1, sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  ⟨fun u ↦ u • v, continuous_id.smul continuous_const⟩

/-- The Hopf map `S²ⁿ⁺¹ → CPⁿ`, `w ↦ [w]`, as a continuous map. -/
abbrev hopfContinuousMap (n : ℕ) :
    C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, ComplexProjectiveSpace n) :=
  ⟨mk n, continuous_mk n⟩

/-- **The Hopf fibration is a fibre sequence.** The orbit map `u ↦ u • v` of the unit circle and
the projection to `CPⁿ` form a fibre sequence `S¹ → S²ⁿ⁺¹ → CPⁿ` over `[v]`. -/
theorem isFiberSequence_hopf :
    IsFiberSequence (hopfOrbitMap v) (hopfContinuousMap n) (mk n v) :=
  .of_homeomorph (mk_mem_serreFibrations n) (hopfFiberHomeomorph v).symm
    fun u ↦ (coe_hopfFiberHomeomorph_apply v u).symm

/-- The boundary map of the Hopf fibre sequence is TauCeti's boundary map of the Hopf fibration,
after reindexing the cube `I^M` by `Option N`. -/
lemma boundaryOf_hopf {M N : Type*} [Finite N] (c : M ≃ Option N)
    (a : HomotopyGroup M (ComplexProjectiveSpace n) (mk n v)) :
    (isFiberSequence_hopf v).boundaryOf c 1 a =
      hopfBoundary v N (HomotopyGroup.congrEquiv c a) := by
  have he' : (hopfFiberHomeomorph v).symm ⟨v, rfl⟩ = 1 :=
    (hopfFiberHomeomorph v).symm_apply_eq.2 (hopfFiberHomeomorph_one v).symm
  exact ((isFiberSequence_hopf v).boundaryOf_eq_fibrationBoundaryOfHomeomorph c
    (hopfFiberHomeomorph v).symm (fun u ↦ (coe_hopfFiberHomeomorph_apply v u).symm) he' a).trans
    ((TopCat.fibrationBoundaryOfHomeomorph_apply _ _ he' _).trans (hopfBoundary_apply v _).symm)

/-- **`π_k(S²ⁿ⁺¹) ≅ π_k(CPⁿ)` for `k ≥ 3`.** The circle has no homotopy groups above degree one,
so the Hopf map is bijective on `π_{k+3}`. -/
theorem bijective_map_mk (k : ℕ) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin (k + 2 + 1)) (x := v) (hopfContinuousMap n) rfl) :=
  (isFiberSequence_hopf v).bijective_map_proj (f := 1) (one_smul _ v) inferInstance inferInstance

end TauCeti.ComplexProjectiveSpace
