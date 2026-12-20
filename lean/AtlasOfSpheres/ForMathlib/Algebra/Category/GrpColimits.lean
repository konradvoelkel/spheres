/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.MonCat.Colimits
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# The category of groups has all colimits

Groups are a coreflective subcategory of monoids, with the group of units as coreflector, and the
category of monoids has all colimits.
-/

@[expose] public section

universe u

open CategoryTheory Limits

/-- The forgetful functor from groups to monoids is coreflective, with right adjoint the group of
units. -/
instance : Coreflective (forget₂ GrpCat.{u} MonCat.{u}) where
  R := MonCat.units
  adj := GrpCat.forget₂MonAdj

/-- The category of groups has all colimits. -/
instance GrpCat.hasColimits : HasColimits GrpCat.{u} :=
  hasColimits_of_coreflective (forget₂ GrpCat.{u} MonCat.{u})

/-- The category of additive groups has all colimits. -/
instance AddGrpCat.hasColimits : HasColimits AddGrpCat.{u} :=
  Adjunction.has_colimits_of_equivalence groupAddGroupEquivalence.{u}.inverse
