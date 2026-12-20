/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The orbit category of a group

The orbit category of a group `G` has the orbits `G ⧸ H`, one for each subgroup `H`, as objects,
and the maps of `G`-sets between them as morphisms. It is a small category, a full subcategory of
the `G`-sets (`Action (Type u) G`). Presheaves on it are the coefficient systems of Bredon; by
Elmendorf's theorem, presheaves of spaces on it model `G`-spaces, the value at `G ⧸ H` being the
`H`-fixed points.

## Main definitions

* `CategoryTheory.Action.OrbitCategory G`: the orbit category, with objects the subgroups of `G`.
* `Action.OrbitCategory.orbit H`: the `G`-set `G ⧸ H`.
* `Action.OrbitCategory.toAction G`: the inclusion into the `G`-sets, fully faithful.

## Tags

orbit category, Bredon coefficient system, equivariant homotopy theory
-/

@[expose] public section

universe u

namespace CategoryTheory

namespace Action

variable (G : Type u) [Group G]

/-- The `G`-set `G ⧸ H` of the cosets of a subgroup. -/
abbrev OrbitCategory.orbit (H : Subgroup G) : Action (Type u) G := Action.ofMulAction G (G ⧸ H)

/-- **The orbit category of a group `G`**: an object is a subgroup `H`, standing for the `G`-set
`G ⧸ H`, and the morphisms are the maps of `G`-sets. -/
def OrbitCategory : Type u := InducedCategory (Action (Type u) G) (OrbitCategory.orbit G)

/-- The orbit category is a category. -/
instance : Category.{u} (OrbitCategory G) :=
  inferInstanceAs (Category (InducedCategory (Action (Type u) G) (OrbitCategory.orbit G)))

namespace OrbitCategory

/-- The object `G ⧸ H` of the orbit category. -/
def mk {G : Type u} [Group G] (H : Subgroup G) : OrbitCategory G := H

/-- The inclusion of the orbit category into the `G`-sets. -/
def toAction : OrbitCategory G ⥤ Action (Type u) G :=
  inducedFunctor (OrbitCategory.orbit G)

/-- The inclusion of the orbit category into the `G`-sets is fully faithful. -/
def fullyFaithfulToAction : (toAction G).FullyFaithful :=
  fullyFaithfulInducedFunctor _

/-- The functor from the orbit category to `G`-sets is full. -/
instance : (toAction G).Full := (fullyFaithfulToAction G).full

/-- The functor from the orbit category to `G`-sets is faithful. -/
instance : (toAction G).Faithful := (fullyFaithfulToAction G).faithful

end OrbitCategory

end Action

end CategoryTheory
