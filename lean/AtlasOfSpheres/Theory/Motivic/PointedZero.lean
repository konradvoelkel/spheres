import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Pointed simplicial sets: zero maps and vertices

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Two small things about TauCeti's pointed simplicial sets (`PointedSSet = Under Δ[0]`) that the
motivic suspension maps (`MotivicLoops.lean`, `MotivicSuspension.lean`) use:

* the constant maps to the base point are zero morphisms (`HasZeroMorphisms PointedSSet`), and the
  smash product of a map with a zero map is zero (`PtSSet.tensorHom_zero`);
* a vertex `x` of `X` is a based map `S⁰ ⟶ X` from the unit of the smash product
  (`PtSSet.ofVertex`), natural in `X` (`PtSSet.ofVertex_comp`), zero for the base point
  (`PtSSet.ofVertex_point`); based maps from `S⁰` are determined by the image of the vertex that is
  not the base point (`PtSSet.unit_hom_ext`).
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

/-- The base point of a pointed simplicial set, as a constant map. -/
lemma _root_.TauCeti.PointedSSet.hom_eq_const (X : PointedSSet.{u}) :
    X.hom = SSet.const (X.point (op ⦋0⦌)) := by
  ext n x
  exact (PointedSSet.hom_app X n x).trans (PointedSSet.map_point X _).symm

namespace PtSSet

open TauCeti.PointedSSet

/-- The constant maps to the base point are the zero morphisms of pointed simplicial sets. -/
instance : HasZeroMorphisms PointedSSet.{u} where
  zero X Y := ⟨Under.homMk (SSet.const (Y.point (op ⦋0⦌)))
    ((SSet.comp_const _ _).trans (PointedSSet.hom_eq_const Y).symm)⟩
  comp_zero f Z := by ext : 1; exact SSet.comp_const _ _
  zero_comp X {Y Z} f := by
    ext : 1
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (PointedSSet.app_point f _))

lemma zero_right (X Y : PointedSSet.{u}) :
    (0 : X ⟶ Y).right = SSet.const (Y.point (op ⦋0⦌)) := rfl

lemma zero_app_apply {X Y : PointedSSet.{u}} (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    (0 : X ⟶ Y).right.app n x = Y.point n :=
  PointedSSet.map_point Y _

/-- The smash product of a map with a zero map is zero. -/
lemma tensorHom_zero {X X' Y Y' : PointedSSet.{u}} (a : X ⟶ X') :
    a ⊗ₘ (0 : Y ⟶ Y') = 0 := by
  refine tensor_ext fun n x y ↦ ?_
  rw [tensorHom_app_smashMk, zero_app_apply, zero_app_apply, smashMk_point_right]

/-- A vertex of a pointed simplicial set, as a based map from the `0`-sphere, the unit of the
smash product: the vertex that is not the base point goes to `x`. -/
def ofVertex {X : PointedSSet.{u}} (x : X.right _⦋0⦌) : 𝟙_ PointedSSet.{u} ⟶ X :=
  Under.homMk
    { app n := ↾fun s ↦ Option.elim (s : Option PUnit.{u + 1}) (X.point n)
        (fun _ ↦ X.right.map (n.unop.const _ 0).op x)
      naturality n m f := by
        ext s
        rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
        · exact (PointedSSet.map_point X f).symm
        · exact ConcreteCategory.congr_hom
            ((SSet.const (X := X.right) x).naturality f) (X.point n) }
    (by
      rw [PointedSSet.hom_eq_const, PointedSSet.hom_eq_const, SSet.const_comp]
      rfl)

/-- `ofVertex x` sends the vertex that is not the base point to `x`. -/
lemma ofVertex_app_zero {X : PointedSSet.{u}} (x : X.right _⦋0⦌) :
    (ofVertex x).right.app (op ⦋0⦌) (tensorUnitSimplex _) = x :=
  (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.right.map g.op x)
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
    (ConcreteCategory.congr_hom (X.right.map_id _) x)

/-- Based maps from the `0`-sphere are equal when they agree on the vertex that is not the base
point. -/
lemma unit_hom_ext {X : PointedSSet.{u}} {f g : 𝟙_ PointedSSet.{u} ⟶ X}
    (h : f.right.app (op ⦋0⦌) (tensorUnitSimplex _) = g.right.app (op ⦋0⦌) (tensorUnitSimplex _)) :
    f = g := by
  ext n s
  rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
  · exact (PointedSSet.app_point f n).trans (PointedSSet.app_point g n).symm
  · have hf := ConcreteCategory.congr_hom (f.right.naturality (n.unop.const ⦋0⦌ 0).op)
      (tensorUnitSimplex _)
    have hg := ConcreteCategory.congr_hom (g.right.naturality (n.unop.const ⦋0⦌ 0).op)
      (tensorUnitSimplex _)
    exact hf.trans ((congrArg _ h).trans hg.symm)

/-- `ofVertex` is natural. -/
lemma ofVertex_comp {X Y : PointedSSet.{u}} (x : X.right _⦋0⦌) (f : X ⟶ Y) :
    ofVertex x ≫ f = ofVertex (f.right.app _ x) :=
  unit_hom_ext ((congrArg (f.right.app (op ⦋0⦌)) (ofVertex_app_zero x)).trans
    (ofVertex_app_zero _).symm)

/-- The base point, as a map from the `0`-sphere, is the zero map. -/
lemma ofVertex_point (X : PointedSSet.{u}) : ofVertex (X.point (op ⦋0⦌)) = 0 :=
  unit_hom_ext ((ofVertex_app_zero _).trans (PointedSSet.map_point X _).symm)

end PtSSet
end AtlasOfSpheres
