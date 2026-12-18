/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.HomotopyGroup.Reverse
public import TauCeti.AlgebraicTopology.Homotopy.SingularSet

/-!
# The simplicial and the cubical homotopy groups of a space, as a group isomorphism

TauCeti's bijection `TopCat.toSSetPiEquivHomotopyGroup` between the simplicial homotopy group
`π_{n+1}(Sing X, x)` and Mathlib's homotopy group `π_{n+1}(X, x)` of generalized loops reverses
products. TauCeti makes it a group isomorphism in two ways: onto the opposite group, in every
positive degree, and onto the group itself in degrees at least two, where the group is commutative.

Here it is followed by the reversal of the cube, `t ↦ (1 - tₙ, …, 1 - t₀)`
(`HomotopyGroup.reverseMulEquiv`). The result is a group isomorphism in every positive degree, with
no appeal to commutativity (`TopCat.toSSetPiMulEquivHomotopyGroupReverse`), and it is natural in
based maps (`TopCat.toSSetPiMulEquivHomotopyGroupReverse_map`).

## Why the reversal

Any anti-automorphism of `π_{n+1}(X, x)` after TauCeti's bijection gives a group isomorphism;
inversion is one (`MulEquiv.inv'`). The reversal of the cube is chosen for the suspension. By
TauCeti's bijection alone the simplicial loop isomorphism `π_{n+1}(Ω K) ≅ π_{n+2}(K)` is, on
cubes, the adjunction in the first coordinate with the loop reversed; after the reversal it is the
adjunction in the last coordinate, the convention of TauCeti's suspension homomorphism of the
spheres. Both statements are proved in `AtlasOfSpheres/Theory/Realization`
(`PtSSet.loopPi_loopAdj` in `SingularLoops.lean`, `reverse_firstProd` in
`RealizationPairing.lean`), not in this file.

In degrees at least two this isomorphism and TauCeti's `toSSetPiMulEquivHomotopyGroup` differ by
the map the reversal induces, which should be the sign `(-1)^{(n+1)(n+2)/2}`, the degree of the
reversal on the sphere `Iⁿ⁺¹/∂Iⁿ⁺¹`; this is not proved and nothing uses it.

## Generality

Any topological space and any base point, every positive degree.

## References

No source was read for this file. The bijection and its two group structures are TauCeti's
(`TauCeti/AlgebraicTopology/Homotopy/SingularSet.lean`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory SSet TauCeti.TopCat

namespace TopCat

variable (X : TopCat.{u}) (x : X) (n : ℕ)

/-- **The simplicial homotopy groups of the singular simplicial set of `X` are the homotopy groups
of `X`, as groups and in every positive degree**: a pointed simplex `Δⁿ⁺¹ → X` goes to the class of
the generalized loop `t ↦ σ (q (1 - tₙ, …, 1 - t₀))`, with `q : Iⁿ⁺¹ → Δⁿ⁺¹` TauCeti's quotient
map. -/
def toSSetPiMulEquivHomotopyGroupReverse :
    KanComplex.π (n + 1) (toSSet.obj X) (toSSetObj₀Equiv.symm x) ≃*
      HomotopyGroup (Fin (n + 1)) X x :=
  (toSSetPiMulEquivHomotopyGroupMulOpposite X x n).trans (HomotopyGroup.reverseMulEquiv X x n)

variable {X x n}

/-- The isomorphism is TauCeti's bijection followed by the reversal of the cube. -/
lemma toSSetPiMulEquivHomotopyGroupReverse_apply
    (a : KanComplex.π (n + 1) (toSSet.obj X) (toSSetObj₀Equiv.symm x)) :
    toSSetPiMulEquivHomotopyGroupReverse X x n a =
      HomotopyGroup.reverse (toSSetPiEquivHomotopyGroup X x n a) :=
  congrArg (fun b ↦ HomotopyGroup.reverse (MulOpposite.unop b))
    (toSSetPiMulEquivHomotopyGroupMulOpposite_apply a)

/-- The isomorphism is natural in based maps. -/
lemma toSSetPiMulEquivHomotopyGroupReverse_map {Y : TopCat.{u}} (f : X ⟶ Y)
    (a : KanComplex.π (n + 1) (toSSet.obj X) (toSSetObj₀Equiv.symm x)) :
    toSSetPiMulEquivHomotopyGroupReverse Y (f x) n
        (KanComplex.π.map (toSSet.map f) (toSSet_map_app_toSSetObj₀Equiv_symm f x) a) =
      HomotopyGroup.map f.hom rfl (toSSetPiMulEquivHomotopyGroupReverse X x n a) := by
  rw [toSSetPiMulEquivHomotopyGroupReverse_apply, toSSetPiMulEquivHomotopyGroupReverse_apply,
    toSSetPiEquivHomotopyGroup_map, HomotopyGroup.reverse_map]

end TopCat

end
