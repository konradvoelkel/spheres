/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup

/-!
# The unit of the homotopy groups of a Kan complex

`SSet.KanComplex.π n X x` has a distinguished element `1`, the class of the constant simplex, for
every simplicial set `X`, and `π (n + 1) X x` is a group for a Kan complex `X`. The definition of
the group structure is not exposed, so that the two elements `1` do not agree by definition outside
of its file. `SSet.KanComplex.π.one_eq_group_one` says that they are equal.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.KanComplex.π

variable {X : SSet.{u}} [KanComplex X] {x : X _⦋0⦌} {n : ℕ}

/-- The class of the constant simplex is the unit of the group `π (n + 1) X x`. -/
lemma one_eq_group_one : (@OfNat.ofNat (π (n + 1) X x) 1 (@One.toOfNat1 _ instOne)) =
    @OfNat.ofNat (π (n + 1) X x) 1 (@One.toOfNat1 _ group.toMonoid.toMulOneClass.toOne) := by
  have h : (mk .const : π (n + 1) X x) * mk .const = mk .const :=
    mul_mk_eq_iff.2 ⟨PtSimplex.MulStruct.oneMul _ _⟩
  rw [one_def]
  exact mul_eq_left.1 h

end SSet.KanComplex.π
