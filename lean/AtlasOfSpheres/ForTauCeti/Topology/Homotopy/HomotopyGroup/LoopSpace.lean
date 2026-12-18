/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Reindexing the cube directions: identity, composition, inverse

TauCeti identifies the homotopy groups indexed by `M` and by `N` along an equivalence `M ≃ N`
(`HomotopyGroup.congrEquiv`). This file adds that the identification is functorial in the
equivalence, and that it does not change which classes lie in the image of an induced map.

## Main results

* `HomotopyGroup.congrEquiv_refl`, `HomotopyGroup.congrEquiv_congrEquiv`,
  `HomotopyGroup.congrEquiv_trans`, `HomotopyGroup.congrEquiv_symm`: the identity, the composite
  and the inverse of equivalences of index types.
* `HomotopyGroup.congrEquiv_mem_range_map_iff`: a class is in the image of the map induced by a
  based map exactly when its reindexing is.

## Generality

Any index types, any pointed space; no finiteness is used.
-/

public section

open Set

namespace HomotopyGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {L M N : Type*}

/-- Reindexing the cube along the identity of the index type is the identity. -/
@[simp]
lemma congrEquiv_refl : congrEquiv (Equiv.refl N) = Equiv.refl (HomotopyGroup N X x) := by
  ext a
  induction a using Quotient.inductionOn with | h p => ?_
  rw [congrEquiv_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ rfl)

/-- Reindexing the cube twice is reindexing along the composite equivalence. -/
lemma congrEquiv_congrEquiv (e : L ≃ M) (e' : M ≃ N) (a : HomotopyGroup L X x) :
    congrEquiv e' (congrEquiv e a) = congrEquiv (e.trans e') a := by
  induction a using Quotient.inductionOn with | h p => ?_
  rw [congrEquiv_mk, congrEquiv_mk, congrEquiv_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ rfl)

/-- Reindexing the cube along a composite equivalence is the composite of the reindexings. -/
lemma congrEquiv_trans (e : L ≃ M) (e' : M ≃ N) :
    congrEquiv (X := X) (x := x) (e.trans e') = (congrEquiv e).trans (congrEquiv e') :=
  Equiv.ext fun a ↦ (congrEquiv_congrEquiv e e' a).symm

/-- The inverse of reindexing the cube along `e` is reindexing along the inverse of `e`. -/
lemma congrEquiv_symm (e : M ≃ N) :
    (congrEquiv e).symm = congrEquiv (X := X) (x := x) e.symm := by
  ext a
  induction a using Quotient.inductionOn with | h p => ?_
  rw [congrEquiv_symm_mk, congrEquiv_mk]

/-- Reindexing the cube does not change which classes are in the image of an induced map. -/
lemma congrEquiv_mem_range_map_iff (g : C(X, Y)) (hg : g x = y) (c : M ≃ N)
    {a : HomotopyGroup M Y y} :
    congrEquiv c a ∈ range (map (N := N) g hg) ↔ a ∈ range (map (N := M) g hg) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨(congrEquiv c).symm d, (congrEquiv c).injective ?_⟩
    rw [← map_congrEquiv, Equiv.apply_symm_apply, hd]
  · rintro ⟨d, rfl⟩
    exact ⟨congrEquiv c d, map_congrEquiv g hg c d⟩

end HomotopyGroup
