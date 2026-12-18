/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Homotopy groups along an equality of degrees

The groups `π_m(X, x)` and `π_n(X, x)` are different types when `m` and `n` are equal but not
syntactically so, as `π_(2 * k - 1)` and `π_(k + (k - 1))`, or `π_m` and `π_(n + 1)` under a
hypothesis `m = n + 1`. This file gives the one identification to use,

`HomotopyGroup.castEquiv (h : m = n) : π_ m X x ≃ π_ n X x`,

and `HomotopyGroup.castMulEquiv` for groups. It is reindexing of the cube along
`finCongr h : Fin m ≃ Fin n` (`HomotopyGroup.congrEquiv`), so it is computed on representatives
(`HomotopyGroup.castEquiv_mk`), and it is the transport of types along `h`
(`HomotopyGroup.castEquiv_eq_cast`), so it agrees with every definition by `subst` or `▸`.

## Main definitions

* `HomotopyGroup.castEquiv`: `π_m(X, x) ≃ π_n(X, x)` for `m = n`.
* `HomotopyGroup.castMulEquiv`: the same as an isomorphism of groups, for `m, n ≥ 1`.

## Main results

* `HomotopyGroup.castEquiv_rfl`, `HomotopyGroup.castEquiv_symm`,
  `HomotopyGroup.castEquiv_castEquiv`: the casts compose as the equalities do.
* `HomotopyGroup.map_castEquiv`: a based map commutes with the casts.
* `HomotopyGroup.castEquiv_eq_cast`: the cast is the transport along the equality of types.
* `HomotopyGroup.subsingleton_congr`: `π_m(X, x)` is trivial exactly when `π_n(X, x)` is.

## Generality

Any space, any base point, any two equal natural numbers; nothing is used about them. The
statements for an arbitrary equivalence of index types are TauCeti's
(`HomotopyGroup.congrEquiv`); this file is their case `finCongr h`, where the equivalence carries
no information and the lemmas can say so.
-/

public section

open scoped Topology Topology.Homotopy

namespace HomotopyGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {l m n : ℕ}

/-- The identification `π_m(X, x) ≃ π_n(X, x)` for `m = n`: reindexing the cube along
`finCongr h : Fin m ≃ Fin n`. -/
def castEquiv (h : m = n) : π_ m X x ≃ π_ n X x :=
  congrEquiv (finCongr h)

/-- The cast of the class of a generalized loop is the class of the reindexed loop. -/
theorem castEquiv_mk (h : m = n) (p : Ω^ (Fin m) X x) :
    castEquiv h (⟦p⟧ : π_ m X x) = ⟦GenLoop.congr x (finCongr h) p⟧ :=
  congrEquiv_mk _ p

/-- Along `rfl` the cast is the identity. -/
@[simp]
theorem castEquiv_rfl : castEquiv (rfl : n = n) = Equiv.refl (π_ n X x) := by
  ext a
  induction a using Quotient.inductionOn with | h p => ?_
  rw [castEquiv_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ rfl)

/-- The cast is the transport of the type `π_m(X, x)` along `m = n`. -/
theorem castEquiv_eq_cast (h : m = n) (a : π_ m X x) :
    castEquiv h a = cast (congrArg (fun k ↦ π_ k X x) h) a := by
  subst h
  rw [castEquiv_rfl]
  rfl

/-- The inverse of the cast along `h` is the cast along `h.symm`. -/
@[simp]
theorem castEquiv_symm (h : m = n) :
    (castEquiv h).symm = castEquiv (X := X) (x := x) h.symm := by
  subst h
  simp only [castEquiv_rfl, Equiv.refl_symm]

/-- Two casts compose to the cast along the composite equality. -/
@[simp]
theorem castEquiv_castEquiv (h : l = m) (h' : m = n) (a : π_ l X x) :
    castEquiv h' (castEquiv h a) = castEquiv (h.trans h') a := by
  subst h h'
  simp only [castEquiv_rfl, Equiv.refl_apply]

/-- Casting along `h` and back along an equality in the other direction is the identity. -/
theorem castEquiv_castEquiv_cancel (h : m = n) (h' : n = m) (a : π_ m X x) :
    castEquiv h' (castEquiv h a) = a := by
  rw [castEquiv_castEquiv, castEquiv_rfl, Equiv.refl_apply]

/-- The cast sends the class of the constant loop to the class of the constant loop. -/
@[simp]
theorem castEquiv_const (h : m = n) :
    castEquiv h (⟦GenLoop.const⟧ : π_ m X x) = ⟦GenLoop.const⟧ :=
  congrEquiv_const _

/-- **A based map commutes with the casts.** -/
theorem map_castEquiv (f : C(X, Y)) (hf : f x = y) (h : m = n) (a : π_ m X x) :
    map f hf (castEquiv h a) = castEquiv h (map f hf a) :=
  map_congrEquiv f hf _ a

/-- The map induced on `π_m` is the map induced on `π_n` between the casts. -/
theorem map_eq_castEquiv_symm_comp (f : C(X, Y)) (hf : f x = y) (h : m = n) :
    map (N := Fin m) f hf = (castEquiv h).symm ∘ map f hf ∘ castEquiv h :=
  map_eq_congrEquiv_symm_comp f hf _

/-- `π_m(X, x)` is trivial exactly when `π_n(X, x)` is, for `m = n`. -/
theorem subsingleton_congr (h : m = n) :
    Subsingleton (π_ m X x) ↔ Subsingleton (π_ n X x) :=
  (castEquiv h).subsingleton_congr

/-- The identification `π_m(X, x) ≃* π_n(X, x)` of groups for `m = n ≥ 1`. -/
def castMulEquiv [NeZero m] [NeZero n] (h : m = n) : π_ m X x ≃* π_ n X x :=
  congrMulEquiv (finCongr h)

/-- The isomorphism of groups is the cast on elements. -/
@[simp]
theorem castMulEquiv_apply [NeZero m] [NeZero n] (h : m = n) (a : π_ m X x) :
    castMulEquiv h a = castEquiv h a :=
  congrMulEquiv_apply _ a

/-- The inverse of the isomorphism of groups is the cast back on elements. -/
@[simp]
theorem castMulEquiv_symm_apply [NeZero m] [NeZero n] (h : m = n) (b : π_ n X x) :
    (castMulEquiv h).symm b = castEquiv h.symm b :=
  (congrMulEquiv_symm_apply _ b).trans (congrFun (congrArg _ (castEquiv_symm h)) b)

/-- The underlying equivalence of the isomorphism of groups is the cast. -/
@[simp]
theorem coe_castMulEquiv [NeZero m] [NeZero n] (h : m = n) :
    ⇑(castMulEquiv (X := X) (x := x) h) = castEquiv h :=
  funext (castMulEquiv_apply h)

/-- The cast is multiplicative. -/
theorem castEquiv_mul [NeZero m] [NeZero n] (h : m = n) (a b : π_ m X x) :
    castEquiv h (a * b) = castEquiv h a * castEquiv h b := by
  simpa only [castMulEquiv_apply] using _root_.map_mul (castMulEquiv h) a b

/-- The cast sends the neutral element to the neutral element. -/
@[simp]
theorem castEquiv_one [NeZero m] [NeZero n] (h : m = n) : castEquiv h (1 : π_ m X x) = 1 := by
  simpa only [castMulEquiv_apply] using _root_.map_one (castMulEquiv (X := X) (x := x) h)

end HomotopyGroup
