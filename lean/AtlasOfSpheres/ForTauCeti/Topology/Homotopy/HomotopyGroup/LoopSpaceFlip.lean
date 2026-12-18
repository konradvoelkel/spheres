/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Flipping coordinates of the loops acts by a sign on the homotopy groups of a loop space

For a set `S` of coordinates of the cube `I^N`, precomposition with the flip `t ↦ 1 - t` of the
coordinates in `S` is a based self-map of the loop space `Ω^N X` (`GenLoop.flipOn`). On the
homotopy groups of the loop space it is the power `(-1)^{|S|}`: the inverse if `S` has an odd
number of elements, the identity otherwise (`HomotopyGroup.map_flipOn`).

## Main definitions and results

* `GenLoop.flipCube`: the flip of the coordinates in `S`, a self-map of the cube.
* `GenLoop.flipOn`: precomposition with it, a based self-map of `Ω^N X`.
* `HomotopyGroup.map_flipOn_singleton`: the flip of one coordinate induces the inverse.
* `HomotopyGroup.map_flipOn`: **the flip of the coordinates in `S` induces `a ↦ a ^ (-1)^{|S|}`.**

## Generality

Any space and base point, any index type `N` for the loops, any index type `M` with an element for
the homotopy group; `S` is a finite set of coordinates. The proof needs the loop-space shift
`π_M(Ω^N X) ≅ π_{M ⊕ N}(X)` of TauCeti and that the inverse of a homotopy class may be taken in
any coordinate (mathlib). For `M` empty and `N` nonempty, `π₀(Ω^N X)` is a group too, but it has
no group instance here, so that case is not stated.

TauCeti has the first case: `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`
(`TauCeti/Topology/Homotopy/HomotopyGroup/LoopSpace/Reversal.lean`) says that reversing each loop
of a double loop inverts its class in `π₂(X)`. That is `HomotopyGroup.map_flipOn_singleton` for
`π₁(ΩX)`, written for paths instead of cubes. The statement here is for every pair of index types
and every set of coordinates; it is not derived from that lemma.

## References

No source was read for this file; the statements are elementary and the proofs are ours.
-/

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy

variable {M N X : Type*} [TopologicalSpace X] {x : X} [DecidableEq N]

namespace GenLoop

/-- The self-map of the cube `I^N` that flips the coordinates in `S`: `t_i ↦ 1 - t_i` for `i ∈ S`,
and `t_i ↦ t_i` for the other `i`. -/
def flipCube (S : Finset N) : C(I^N, I^N) :=
  ⟨fun t i ↦ if i ∈ S then unitInterval.symm (t i) else t i,
    continuous_pi fun i ↦ by split_ifs <;> fun_prop⟩

/-- The value of the flip of the coordinates in `S`. -/
lemma flipCube_apply (S : Finset N) (t : I^N) (i : N) :
    flipCube S t i = if i ∈ S then unitInterval.symm (t i) else t i := rfl

/-- The flip maps the boundary of the cube into the boundary. -/
lemma flipCube_mem_boundary (S : Finset N) {t : I^N} (ht : t ∈ Cube.boundary N) :
    flipCube S t ∈ Cube.boundary N := by
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, ?_⟩
  rw [flipCube_apply]
  split_ifs
  · rcases hi with hi | hi <;> rw [hi] <;> simp
  · exact hi

/-- Flipping no coordinate is the identity of the cube. -/
@[simp]
lemma flipCube_empty : flipCube (∅ : Finset N) = ContinuousMap.id _ :=
  ContinuousMap.ext fun t ↦ funext fun i ↦ by simp [flipCube_apply]

/-- Flipping one more coordinate `i ∉ S` is flipping `i` and then the coordinates in `S`. -/
lemma flipCube_insert {i : N} {S : Finset N} (hi : i ∉ S) :
    flipCube (insert i S) = (flipCube S).comp (flipCube {i}) :=
  ContinuousMap.ext fun t ↦ funext fun j ↦ by
    rw [ContinuousMap.comp_apply, flipCube_apply, flipCube_apply, flipCube_apply]
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · simp [hj]

/-- **Precomposition with the flip of the coordinates in `S`**, a self-map of the loop space
`Ω^N X`. -/
def flipOn (S : Finset N) : C(Ω^ N X x, Ω^ N X x) :=
  ⟨fun γ ↦ ⟨γ.1.comp (flipCube S), fun _ ht ↦ γ.2 _ (flipCube_mem_boundary S ht)⟩,
    ((ContinuousMap.continuous_precomp (flipCube S)).comp continuous_subtypeVal).subtype_mk _⟩

/-- The value of the loop with the coordinates in `S` flipped. -/
lemma flipOn_apply (S : Finset N) (γ : Ω^ N X x) (t : I^N) :
    flipOn S γ t = γ (flipCube S t) := rfl

/-- The flip fixes the constant loop. -/
@[simp]
lemma flipOn_const (S : Finset N) : flipOn S (GenLoop.const : Ω^ N X x) = GenLoop.const := rfl

/-- Flipping no coordinate is the identity of the loop space. -/
@[simp]
lemma flipOn_empty : flipOn (∅ : Finset N) = ContinuousMap.id (Ω^ N X x) :=
  ContinuousMap.ext fun γ ↦ GenLoop.ext _ _ fun t ↦ by
    rw [flipOn_apply, flipCube_empty]
    rfl

/-- Flipping one more coordinate `i ∉ S` is flipping the coordinates in `S` and then `i`. -/
lemma flipOn_insert {i : N} {S : Finset N} (hi : i ∉ S) :
    flipOn (X := X) (x := x) (insert i S) = (flipOn {i}).comp (flipOn S) :=
  ContinuousMap.ext fun γ ↦ GenLoop.ext _ _ fun t ↦ by
    rw [flipOn_apply, flipCube_insert hi]
    rfl

/-- Flipping the coordinate `i` is mathlib's inverse of a generalized loop in that coordinate. -/
lemma flipOn_singleton (i : N) (γ : Ω^ N X x) : flipOn {i} γ = symmAt i γ :=
  GenLoop.ext _ _ fun t ↦ by
    rw [flipOn_apply]
    simp only [symmAt, coe_copy]
    refine congrArg γ (funext fun j ↦ ?_)
    simp only [flipCube_apply, Finset.mem_singleton]
    split_ifs with hj
    · rw [hj]
    · rfl

end GenLoop

namespace HomotopyGroup

variable [DecidableEq M] [Nonempty M]

/-- **Flipping one coordinate of the loops induces the inverse** on the homotopy groups of the loop
space `Ω^N X`: under the shift `π_M(Ω^N X) ≅ π_{M ⊕ N}(X)` it is the inverse taken in that
coordinate. -/
theorem map_flipOn_singleton (i : N) (a : HomotopyGroup M (Ω^ N X x) GenLoop.const) :
    map (GenLoop.flipOn {i}) (GenLoop.flipOn_const {i}) a = a⁻¹ := by
  apply loopSpaceMulEquiv.injective
  rw [_root_.map_inv]
  induction a using Quotient.inductionOn with | h ζ
  rw [map_mk, loopSpaceMulEquiv_mk, loopSpaceMulEquiv_mk, inv_spec (i := Sum.inr i)]
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  simp only [GenLoop.symmAt, GenLoop.coe_copy, GenLoop.genLoopGenLoopEquiv_apply, GenLoop.map_apply]
  change ζ (fun m ↦ w (Sum.inl m)) (GenLoop.flipCube {i} fun n ↦ w (Sum.inr n)) = _
  refine congrArg _ (funext fun n ↦ ?_)
  simp only [GenLoop.flipCube_apply, Finset.mem_singleton, Sum.inr.injEq]
  split_ifs with hn
  · rw [hn]
  · rfl

/-- **Flipping the coordinates in `S` induces the power `(-1)^{|S|}`** on the homotopy groups of the
loop space `Ω^N X`: the inverse for an odd number of coordinates, the identity for an even
number. Proof: by induction on `S`, one coordinate at a time (`map_flipOn_singleton`). -/
theorem map_flipOn (S : Finset N) (a : HomotopyGroup M (Ω^ N X x) GenLoop.const) :
    map (GenLoop.flipOn S) (GenLoop.flipOn_const S) a = a ^ ((-1 : ℤ) ^ S.card) := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.card_empty, pow_zero, zpow_one]
    exact (map_congr GenLoop.flipOn_empty _ rfl a).trans (map_id_apply a)
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one, zpow_neg, ← ih,
      ← map_flipOn_singleton i]
    exact (map_congr (GenLoop.flipOn_insert hi) _ rfl a).trans
      (map_comp_apply _ (GenLoop.flipOn_const {i}) _ (GenLoop.flipOn_const S) a).symm

end HomotopyGroup
