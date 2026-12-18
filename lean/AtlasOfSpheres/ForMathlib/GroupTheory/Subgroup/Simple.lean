/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Homomorphisms out of a simple group

## Main results

* `MonoidHom.injective_of_isSimpleGroup`: a homomorphism from a simple group that is not trivial
  is injective.
* `MonoidHom.bijective_of_surjective_of_isSimpleGroup`: a homomorphism from a simple group onto a
  nontrivial group is bijective.

## Generality

Any group as target. The additive forms are `AddMonoidHom.injective_of_isSimpleAddGroup` and
`AddMonoidHom.bijective_of_surjective_of_isSimpleAddGroup`; they apply to `ZMod p` for a prime `p`
(`ZMod.instIsSimpleAddGroup`).
-/

public section

open Function

namespace MonoidHom

variable {G H : Type*} [Group G] [IsSimpleGroup G] [Group H]

/-- **A homomorphism from a simple group that takes a value other than `1` is injective**: its
kernel is a normal subgroup other than the whole group. -/
@[to_additive /-- **A homomorphism from a simple additive group that takes a value other than `0`
is injective**: its kernel is a normal subgroup other than the whole group. -/]
lemma injective_of_isSimpleGroup (f : G →* H) {g : G} (hg : f g ≠ 1) : Injective f := by
  rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with h | h
  · exact (ker_eq_bot_iff f).1 h
  · exact absurd (mem_ker.1 (h ▸ Subgroup.mem_top g)) hg

/-- **A homomorphism from a simple group onto a nontrivial group is bijective.** -/
@[to_additive /-- **A homomorphism from a simple additive group onto a nontrivial group is
bijective.** -/]
lemma bijective_of_surjective_of_isSimpleGroup [Nontrivial H] (f : G →* H) (hf : Surjective f) :
    Bijective f := by
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨f.injective_of_isSimpleGroup hh, hf⟩

end MonoidHom
