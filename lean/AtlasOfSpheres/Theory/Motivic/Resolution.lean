import AtlasOfSpheres.Theory.Motivic.Exhaustion
import AtlasOfSpheres.Theory.Motivic.MotivicFibrantCriterion

/-!
# Resolutions of simplicial presheaves by cells

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `exists_resolution`. Every simplicial presheaf `G` receives an objectwise trivial
fibration from a cell complex of countable length, whose cells are the maps
`y U ⊗ ∂Δ[n] ⟶ y U ⊗ Δ[n]` with `U` in a small set of representatives of the site. This is the small
object argument.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

/-- `K ↦ y U ⊗ K`. -/
def cellFunctor (U : SmFtSite S) : SSet.{u} ⥤ SPsh S := const S ⋙ tensorLeft ((rep S).obj U)

/-- Maps `y U ⊗ K ⟶ Y` are maps `K ⟶ Y(U)`. -/
def cellAdjunction (U : SmFtSite S) :
    cellFunctor U ⊣ (evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj (op U) :=
  Adjunction.mkOfHomEquiv
    { homEquiv K Y := repEquiv Y U K
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

variable (S) in
/-- The index of the cells: a representative and a dimension. -/
abbrev CellIndex := SmFtSite.Sk S × ℕ

/-- The cell `y U ⊗ ∂Δ[n] ⟶ y U ⊗ Δ[n]`. -/
abbrev cellMap (c : CellIndex S) :
    (cellFunctor ((SmFtSite.sk S).obj c.1)).obj (∂Δ[c.2] : SSet.{u}) ⟶
      (cellFunctor ((SmFtSite.sk S).obj c.1)).obj Δ[c.2] :=
  (cellFunctor _).map (SSet.boundary.{u} c.2).ι

variable (S) in
/-- The cells. -/
def cells : MorphismProperty (SPsh S) := .ofHoms (cellMap (S := S))

lemma trivialFibration_of_cells {X Y : SPsh S} {p : X ⟶ Y} (hp : (cells S).rlp p) :
    objectwiseTrivialFibrations S p := by
  have h (U : SmFtSite.Sk S) :
      (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app (op ((SmFtSite.sk S).obj U))) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact ((cellAdjunction _).hasLiftingProperty_iff _ p).1 (hp _ ⟨(U, n)⟩)
  intro V
  have : (SmFtSite.sk S).EssSurj :=
    inferInstanceAs ((equivSmallModel.{u} (SmFtSite S)).inverse.EssSurj)
  let e := (SmFtSite.sk S).objObjPreimageIso V.unop
  refine ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (X.mapIso e.op) (Y.mapIso e.op) (p.naturality _))).2 (h _)

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance (c : CellIndex S) : IsFinitelyPresentable.{u}
    ((cellFunctor ((SmFtSite.sk S).obj c.1)).obj (∂Δ[c.2] : SSet.{u})) :=
  (cellAdjunction _).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} _

instance : MorphismProperty.IsSmall.{u} (cells S) := MorphismProperty.isSmall_ofHoms ..

instance : (cells S).IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      obtain ⟨c⟩ := hi
      infer_instance
    infer_instance

/-- *Resolution by cells*: a cell complex of countable length with an objectwise trivial fibration
to a given simplicial presheaf. -/
theorem exists_resolution (G : SPsh S) : ∃ (Z : SPsh S) (z : Z ⟶ G),
    objectwiseTrivialFibrations S z ∧ Nonempty
      ((MorphismProperty.coproducts.{u} (cells S)).pushouts.TransfiniteCompositionOfShape ℕ
        (initial.to Z)) := by
  let κ := Cardinal.aleph0.{u}
  refine ⟨SmallObject.obj (cells S) κ (initial.to G), SmallObject.πObj (cells S) κ (initial.to G),
    trivialFibration_of_cells (SmallObject.rlp_πObj _ _ _), ?_⟩
  let e : ℕ ≃o κ.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [κ, ← Ordinal.type_eq])))
  have h := SmallObject.transfiniteCompositionsOfShape_ιObj (cells S) κ (initial.to G)
  rw [← MorphismProperty.transfiniteCompositionsOfShape_eq_of_orderIso _ e] at h
  rw [show initial.to _ = SmallObject.ιObj (cells S) κ (initial.to G) from initial.hom_ext _ _]
  exact h

end AtlasOfSpheres.SPsh

end
