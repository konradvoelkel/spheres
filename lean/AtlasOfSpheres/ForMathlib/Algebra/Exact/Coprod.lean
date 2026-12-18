/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# An exact sequence of groups which splits is a product

Let `C --j--> G --d--> H` be an exact sequence of groups with `j` injective, and let `s : A →* G`
be a homomorphism such that `d ∘ s` is bijective. If `G` is commutative, then
`s.coprod j : A × C →* G` is bijective.

## Main results

* `MonoidHom.bijective_coprod_of_mulExact`: the statement above.

## Generality

A statement about abelian groups: `G` is commutative, since `MonoidHom.coprod` is a homomorphism
only into a commutative monoid, and then so are `A` and `C`, which embed in `G`, and `H`, which
`d ∘ s` identifies with `A`. Commutativity is asked of `G` alone, so that the lemma applies to
groups whose commutativity is not an instance. For `G` not commutative the map
`(a, c) ↦ s a * j c` is still a bijection of sets (the same proof), and a homomorphism from the
semidirect product; that form is not stated here. The map `d` need not be surjective by
assumption: it is, since `d ∘ s` is. The additive form is
`AddMonoidHom.bijective_coprod_of_exact`.
-/

public section

namespace MonoidHom

variable {A C G H : Type*} [Group A] [Group C] [CommGroup G] [Group H]

/-- **A split exact sequence of groups is a product.** If `C --j--> G --d--> H` is exact with `j`
injective, `G` is commutative and `s : A →* G` is a homomorphism such that `d ∘ s` is bijective,
then `s.coprod j : A × C →* G` is bijective.

Proof: if `s a * j c = 1`, then `d (s a) = 1` by exactness, so `a = 1` as `d ∘ s` is injective,
and then `c = 1` as `j` is. For `g` in `G` choose `a` with `d (s a) = d g`; then `(s a)⁻¹ * g`
is in the kernel of `d`, hence `j c` for some `c`, and `g = s a * j c`. -/
@[to_additive /-- **A split exact sequence of additive groups is a product.** If
`C --j--> G --d--> H` is exact with `j` injective, `G` is commutative and `s : A →+ G` is a
homomorphism such that `d ∘ s` is bijective, then `s.coprod j : A × C →+ G` is bijective. -/]
theorem bijective_coprod_of_mulExact (s : A →* G) (j : C →* G) (d : G →* H)
    (hj : Function.Injective j) (hex : Function.MulExact j d)
    (hds : Function.Bijective (d ∘ s)) : Function.Bijective (s.coprod j) := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun ⟨a, c⟩ hac ↦ ?_
    have hac' : s a * j c = 1 := hac
    have h1 : d (s a) = 1 := by
      have h := congrArg d hac'
      rwa [map_mul, (hex (j c)).2 ⟨c, rfl⟩, mul_one, map_one] at h
    obtain rfl : a = 1 := hds.injective (h1.trans (map_one (d.comp s)).symm)
    rw [map_one, one_mul] at hac'
    exact Prod.ext rfl (hj (hac'.trans (map_one j).symm))
  · intro g
    obtain ⟨a, ha⟩ := hds.surjective (d g)
    obtain ⟨c, hc⟩ := (hex ((s a)⁻¹ * g)).1 (by
      rw [map_mul, map_inv]
      exact inv_mul_eq_one.2 ha)
    exact ⟨(a, c),
      (coprod_apply s j (a, c)).trans ((congrArg _ hc).trans (mul_inv_cancel_left _ _))⟩

end MonoidHom
