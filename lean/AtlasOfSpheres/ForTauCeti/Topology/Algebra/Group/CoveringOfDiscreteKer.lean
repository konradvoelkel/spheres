/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# A surjective open homomorphism with discrete kernel is a covering map

Let $`f \colon G \to H` be a continuous surjective homomorphism of groups, $`G` a topological group.
If $`f` is open and its kernel is discrete, then $`f` is a covering map. If $`G` is compact, $`H` is
Hausdorff and the kernel is finite, $`f` is a covering map: it is closed, and a finite subset of a
$`T_1` space is discrete.

Both are Mathlib's `Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`
with the quotient map read off the hypotheses. No topology on $`H` beyond being a topological space
is needed for the first, and $`H` need not be a topological group in either.

## Main results

* `MonoidHom.isCoveringMap_of_isOpenMap`: a continuous surjective open homomorphism with discrete
  kernel is a covering map.
* `MonoidHom.isCoveringMap_of_isClosedMap`: the same for a closed homomorphism.
* `MonoidHom.isCoveringMap_of_finite_ker`: a continuous surjective homomorphism from a compact
  $`T_1` group to a Hausdorff space with a group structure, with finite kernel, is a covering map.

## Generality

$`G` is a topological group; $`H` is a group with a topology, with no compatibility assumed. The
additive versions are generated. TauCeti's
`MonoidHom.isCoveringMap_of_isLocalHomeomorph_of_surjective` asks for a local homeomorphism
instead; the statements here ask for what one checks for a homomorphism of compact groups given by
a formula: surjectivity and the kernel.

## References

No source was read for this file; the proof is Mathlib's.
-/

public section

open Function Topology Set

namespace MonoidHom

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H]

/-- *A continuous surjective open homomorphism with discrete kernel is a covering map.* -/
@[to_additive /-- *A continuous surjective open additive homomorphism with discrete kernel is a
covering map.* -/]
theorem isCoveringMap_of_isOpenMap (f : G →* H) (hc : Continuous f) (ho : IsOpenMap f)
    (hs : Surjective f) (hd : IsDiscrete (f.ker : Set G)) : IsCoveringMap f :=
  ((ho.isQuotientMap hc hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isCoveringMap

/-- *A continuous surjective closed homomorphism with discrete kernel is a covering map.* -/
@[to_additive /-- *A continuous surjective closed additive homomorphism with discrete kernel is
a covering map.* -/]
theorem isCoveringMap_of_isClosedMap (f : G →* H) (hc : Continuous f) (hcl : IsClosedMap f)
    (hs : Surjective f) (hd : IsDiscrete (f.ker : Set G)) : IsCoveringMap f :=
  ((hcl.isQuotientMap hc hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isCoveringMap

/-- *A continuous surjective homomorphism of a compact group with finite kernel is a covering
map*, if the source is $`T_1` and the target is Hausdorff: the map is closed
(`isCoveringMap_of_isClosedMap`), and a finite subset of a $`T_1` space is discrete. -/
@[to_additive /-- *A continuous surjective additive homomorphism of a compact group with finite
kernel is a covering map*, if the source is $`T_1` and the target is Hausdorff. -/]
theorem isCoveringMap_of_finite_ker [CompactSpace G] [T1Space G] [T2Space H] (f : G →* H)
    (hc : Continuous f) (hs : Surjective f) (hfin : (f.ker : Set G).Finite) : IsCoveringMap f :=
  f.isCoveringMap_of_isClosedMap hc hc.isClosedMap hs hfin.isDiscrete

end MonoidHom
