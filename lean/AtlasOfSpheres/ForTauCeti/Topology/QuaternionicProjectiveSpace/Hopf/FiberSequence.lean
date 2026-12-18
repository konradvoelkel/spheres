/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Exact

/-!
# The quaternionic Hopf fibre sequence `S³ → S⁴ⁿ⁺³ → HPⁿ`

For a unit vector `v` of `ℍⁿ⁺¹`, the orbit map `q ↦ v q` of the unit quaternions and the projection
`w ↦ [w]` form a fibre sequence `S³ → S⁴ⁿ⁺³ → HPⁿ` over `[v]`
(`TauCeti.QuaternionicProjectiveSpace.isFiberSequence_hopf`), so the long exact sequence of
homotopy groups and its consequences (`TauCeti.IsFiberSequence`) apply to it in every degree, with
groups indexed by natural numbers. Its boundary map is TauCeti's `hopfBoundary`, after reindexing
the cube (`TauCeti.QuaternionicProjectiveSpace.boundaryOf_hopf`).

## Main results

* `TauCeti.QuaternionicProjectiveSpace.isFiberSequence_hopf`: the fibre sequence.
* `TauCeti.QuaternionicProjectiveSpace.boundaryOf_hopf`: its boundary map is TauCeti's.

## Generality

Every `n` and every unit vector `v`, as TauCeti states the fibration.
-/

@[expose] public section

noncomputable section

open Metric Set MulOpposite
open scoped Topology Topology.Homotopy Quaternion

namespace TauCeti.QuaternionicProjectiveSpace

variable {n : ℕ} (v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1)

/-- The orbit map `S³ → S⁴ⁿ⁺³`, `q ↦ v q`, of the unit quaternions, as a continuous map. -/
abbrev hopfOrbitMap : C(sphere (0 : ℍ) 1, sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :=
  ⟨fun q ↦ op q • v, continuous_op.smul continuous_const⟩

/-- The Hopf map `S⁴ⁿ⁺³ → HPⁿ`, `w ↦ [w]`, as a continuous map. -/
abbrev hopfContinuousMap (n : ℕ) :
    C(sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1, QuaternionicProjectiveSpace n) :=
  ⟨mk n, continuous_mk n⟩

/-- **The quaternionic Hopf fibration is a fibre sequence.** The orbit map `q ↦ v q` of the unit
quaternions and the projection to `HPⁿ` form a fibre sequence `S³ → S⁴ⁿ⁺³ → HPⁿ` over `[v]`. -/
theorem isFiberSequence_hopf :
    IsFiberSequence (hopfOrbitMap v) (hopfContinuousMap n) (mk n v) :=
  .of_homeomorph (mk_mem_serreFibrations n) (hopfFiberHomeomorph v).symm
    fun q ↦ (coe_hopfFiberHomeomorph_apply v q).symm

/-- The boundary map of the quaternionic Hopf fibre sequence is TauCeti's boundary map of the Hopf
fibration, after reindexing the cube `I^M` by `Option N`. -/
theorem boundaryOf_hopf {M N : Type*} [Finite N] (c : M ≃ Option N)
    (a : HomotopyGroup M (QuaternionicProjectiveSpace n) (mk n v)) :
    (isFiberSequence_hopf v).boundaryOf c 1 a =
      hopfBoundary v N (HomotopyGroup.congrEquiv c a) := by
  have he' : (hopfFiberHomeomorph v).symm ⟨v, rfl⟩ = 1 :=
    (hopfFiberHomeomorph v).symm_apply_eq.2 (hopfFiberHomeomorph_one v).symm
  exact ((isFiberSequence_hopf v).boundaryOf_eq_fibrationBoundaryOfHomeomorph c
    (hopfFiberHomeomorph v).symm (fun q ↦ (coe_hopfFiberHomeomorph_apply v q).symm) he' a).trans
    ((TopCat.fibrationBoundaryOfHomeomorph_apply _ _ he' _).trans (hopfBoundary_apply v _).symm)

end TauCeti.QuaternionicProjectiveSpace
