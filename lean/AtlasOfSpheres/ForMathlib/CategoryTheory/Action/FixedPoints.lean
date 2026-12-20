/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForMathlib.CategoryTheory.Action.OrbitCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The system of fixed points of a `G`-object

A `G`-set `Y` gives a presheaf on the orbit category of `G`: its value at the orbit `G ⧸ H` is the
set of `G`-maps `G ⧸ H ⟶ Y`, that is, the `H`-fixed points of `Y`. This is the restriction of the
Yoneda embedding of the `G`-sets to the orbits. Levelwise, a simplicial `G`-set gives a presheaf of
simplicial sets on the orbit category; by Elmendorf's theorem this is how `G`-spaces are modelled
by presheaves of spaces on the orbit category.

## Main definitions

* `Action.OrbitCategory.fixedPoints G : Action (Type u) G ⥤ (OrbitCategory G)ᵒᵖ ⥤ Type u`.
* `Action.OrbitCategory.levels G : Action SSet.{u} G ⥤ SimplexCategoryᵒᵖ ⥤ Action (Type u) G`: a
  simplicial `G`-set as a simplicial object in `G`-sets.
* `Action.OrbitCategory.fixedPointsSSet G : Action SSet.{u} G ⥤ (OrbitCategory G)ᵒᵖ ⥤ SSet.{u}`:
  the system of fixed points of a simplicial `G`-set.

## Main results

* `Action.OrbitCategory.freeEquiv`, `fixedPointsSSetFree`: the value at the free orbit `G ⧸ ⊥` is
  the underlying set, and the underlying simplicial set.
* `Action.OrbitCategory.topEquiv`: the value at the trivial orbit `G ⧸ ⊤` is the set of points
  fixed by all of `G`.
* `fixedPointsSSet G` preserves limits (objectwise and levelwise it is a `Hom` out of an orbit).

## Generality

Any group `G` in universe `u`.

## References

* A. D. Elmendorf, *Systems of fixed point sets*, Trans. Amer. Math. Soc. 277 (1983) (not checked
  against a locator here, and not formalized).
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace CategoryTheory.Action.OrbitCategory

variable (G : Type u) [Group G]

/-- **The fixed points of a `G`-set**: its value at the orbit `G ⧸ H` is the set of `G`-maps
`G ⧸ H ⟶ Y`, the `H`-fixed points. -/
def fixedPoints : Action (Type u) G ⥤ (OrbitCategory G)ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (toAction G).op

/-- A simplicial `G`-set as a simplicial object in `G`-sets: the `G`-set of its `n`-simplices. -/
def levels : Action SSet.{u} G ⥤ SimplexCategoryᵒᵖ ⥤ Action (Type u) G :=
  (Action.functorCategoryEquivalence _ G).functor ⋙ flipFunctor _ _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj (Action.functorCategoryEquivalence _ G).inverse

/-- **The system of fixed points of a simplicial `G`-set**: its value at `G ⧸ H` is the simplicial
set of `H`-fixed simplices. -/
def fixedPointsSSet : Action SSet.{u} G ⥤ (OrbitCategory G)ᵒᵖ ⥤ SSet.{u} :=
  levels G ⋙ (Functor.whiskeringRight _ _ _).obj (fixedPoints G) ⋙ flipFunctor _ _ _

variable {G}

/-- The `n`-simplices of the system of fixed points at an orbit are the `G`-maps from the orbit to
the `G`-set of `n`-simplices. -/
lemma fixedPointsSSet_obj_obj (X : Action SSet.{u} G) (o : OrbitCategory G)
    (n : SimplexCategoryᵒᵖ) :
    (((fixedPointsSSet G).obj X).obj (op o)).obj n =
      ((toAction G).obj o ⟶ ((levels G).obj X).obj n) :=
  rfl

/-- **The system of fixed points preserves limits**: at an orbit `o` and in degree `n` it is
`X ↦ (o ⟶ Xₙ)`, a corepresentable functor of the `G`-set of `n`-simplices, and limits of
`G`-sets are computed on the underlying sets. -/
instance preservesLimits_fixedPointsSSet : PreservesLimits (fixedPointsSSet G) := by
  refine preservesLimits_of_evaluation _ fun o ↦ preservesLimits_of_evaluation _ fun n ↦ ?_
  have : PreservesLimits ((levels G ⋙ (evaluation _ _).obj n) ⋙ Action.forget _ G) :=
    preservesLimits_of_natIso (F := Action.forget SSet G ⋙ (evaluation _ _).obj n)
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
  have : PreservesLimits (levels G ⋙ (evaluation _ _).obj n) :=
    preservesLimits_of_reflects_of_preserves _ (Action.forget _ G)
  exact preservesLimits_of_natIso
    (F := (levels G ⋙ (evaluation _ _).obj n) ⋙ coyoneda.obj (op ((toAction G).obj o.unop)))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-! ### The free orbit and the trivial orbit -/

/-- The free orbit `G ⧸ ⊥`. -/
abbrev free (G : Type u) [Group G] : OrbitCategory G := mk ⊥

/-- The trivial orbit `G ⧸ ⊤`. -/
abbrev triv (G : Type u) [Group G] : OrbitCategory G := mk ⊤

/-- **The `G`-maps from the free orbit are the points**: a map is determined by the image of the
coset of `1`. -/
def freeEquiv (Y : Action (Type u) G) : ((toAction G).obj (free G) ⟶ Y) ≃ Y.V where
  toFun f := f.hom (QuotientGroup.mk 1)
  invFun y :=
    { hom := TypeCat.ofHom fun q : G ⧸ (⊥ : Subgroup G) ↦
        Quotient.liftOn' q (fun g ↦ Y.ρ g y) fun g h hgh ↦ by
          have h' := (QuotientGroup.leftRel_apply).1 hgh
          rw [Subgroup.mem_bot, inv_mul_eq_one] at h'
          rw [h']
      comm := fun g ↦ by
        ext q
        induction q using Quotient.inductionOn with
        | h a => exact ConcreteCategory.congr_hom (congrArg End.asHom (Y.ρ.map_mul g a)) y }
  left_inv f := by
    ext q
    induction q using Quotient.inductionOn with
    | h a =>
      have h := ConcreteCategory.congr_hom (f.comm a) (QuotientGroup.mk (1 : G))
      refine h.symm.trans (congrArg f.hom ?_)
      exact congrArg QuotientGroup.mk (mul_one a)
  right_inv y := ConcreteCategory.congr_hom (congrArg End.asHom Y.ρ.map_one) y

/-- The bijection between `G`-maps out of the free orbit and the underlying set is natural in the
`G`-set. -/
lemma freeEquiv_natural {Y Y' : Action (Type u) G} (φ : Y ⟶ Y')
    (f : (toAction G).obj (free G) ⟶ Y) : freeEquiv Y' (f ≫ φ) = φ.hom (freeEquiv Y f) := by
  rfl

/-- **The `G`-maps from the trivial orbit are the fixed points.** -/
def topEquiv (Y : Action (Type u) G) :
    ((toAction G).obj (triv G) ⟶ Y) ≃ {y : Y.V // ∀ g : G, Y.ρ g y = y} where
  toFun f := ⟨f.hom (QuotientGroup.mk 1), fun g ↦ by
    have h := ConcreteCategory.congr_hom (f.comm g) (QuotientGroup.mk (1 : G))
    refine h.symm.trans (congrArg f.hom ?_)
    exact Quotient.sound' ((QuotientGroup.leftRel_apply).2 (Subgroup.mem_top _))⟩
  invFun y :=
    { hom := TypeCat.ofHom fun _ ↦ y.val
      comm := fun g ↦ by
        ext
        exact (y.property g).symm }
  left_inv f := by
    ext q
    induction q using Quotient.inductionOn with
    | h a =>
      refine congrArg f.hom ?_
      exact Quotient.sound' ((QuotientGroup.leftRel_apply).2 (Subgroup.mem_top _))
  right_inv y := rfl

/-- **The value at the free orbit of the system of fixed points is the underlying simplicial
set.** -/
def fixedPointsSSetFree (X : Action SSet.{u} G) :
    ((fixedPointsSSet G).obj X).obj (op (free G)) ≅ X.V :=
  NatIso.ofComponents (fun n ↦ (freeEquiv (((levels G).obj X).obj n)).toIso) fun _ ↦ rfl

end CategoryTheory.Action.OrbitCategory
