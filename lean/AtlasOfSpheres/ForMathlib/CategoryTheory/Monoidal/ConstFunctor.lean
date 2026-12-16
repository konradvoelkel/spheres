/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# The constant functor is monoidal

For a monoidal category `D` and any category `J`, the functor `Functor.const J : D ⥤ J ⥤ D` is
monoidal, for the pointwise tensor product on `J ⥤ D`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MonoidalCategory

/-- The constant functor is monoidal, with identities as structure isomorphisms. -/
@[simps!]
instance constMonoidal (J : Type u₁) [Category.{v₁} J] (D : Type u₂) [Category.{v₂} D]
    [MonoidalCategory D] : (Functor.const J : D ⥤ J ⥤ D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents fun _ ↦ Iso.refl _
      μIso := fun X Y ↦ NatIso.ofComponents fun _ ↦ Iso.refl (X ⊗ Y) }

end CategoryTheory.Functor
