/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separated schemes over a separated base

A scheme with a separated morphism to a separated scheme is separated, and over a separated base a
scheme is separated if and only if its structure morphism is.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- A scheme with a separated morphism to a separated scheme is separated. -/
theorem IsSeparated.of_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

/-- Over a separated base, a scheme is separated if and only if its structure morphism is. -/
theorem isSeparated_iff_of_hom {X S : Scheme.{u}} (f : X ⟶ S)
    [S.IsSeparated] : X.IsSeparated ↔ IsSeparated f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ .of_hom f⟩

end AlgebraicGeometry.Scheme
