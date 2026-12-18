/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# An exact sequence that begins with a trivial group

## Main results

* `Function.MulExact.injective_of_subsingleton`: if `M → N → P` is exact and `M` is trivial, then
  `N → P` is injective.

## Generality

The middle term is a group, since injectivity is read off the kernel; the two outer terms only
need a multiplication with a neutral element. The additive form is
`Function.Exact.injective_of_subsingleton`.
-/

public section

namespace Function.MulExact

variable {M N P : Type*} [MulOneClass M] [Group N] [MulOneClass P] {f : M →* N} {g : N →* P}

/-- **An exact sequence with trivial first term has injective second map.** -/
@[to_additive /-- **An exact sequence with trivial first term has injective second map.** -/]
lemma injective_of_subsingleton [Subsingleton M] (h : MulExact f g) : Injective g :=
  (injective_iff_map_eq_one g).2 fun a ha ↦ by
    obtain ⟨d, rfl⟩ := (h a).1 ha
    rw [Subsingleton.elim d 1, map_one]

end Function.MulExact
