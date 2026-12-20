import AtlasOfSpheres.Theory.Simplicial.PointedPaths

/-!
# The exchange of internal homs, and of the simplicial loops

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

In a braided monoidal closed category the internal homs from two objects exchange:
`ClosedSwap.ihomSwap K L X : [K, [L, X]] ⟶ [L, [K, X]]` is the double adjoint of the evaluation
through the braiding. It is natural in `X` (`ihomSwap_naturality`), in `K` along the restrictions
(`pre_app_ihomSwap`), and is the unit isomorphism inside for `K = 𝟙` (`unitNatIso_hom_app_ihomSwap`).
Everything is proved on the double adjoints `K ⊗ (L ⊗ T) ⟶ X` (`hom_ext₂`); no isomorphism is
needed. mathlib's `MonoidalClosed.ihomCurry` (`InternalCurrying.lean`) is the currying map, without
its naturality.

For pointed simplicial sets: `PtSSet.toEnds_app_ihomSwap`, the exchange with `∂Δ[1]` keeps
`z ↦ (0 ↦ z, 1 ↦ *)`. The exchange of loops with a homotopy fibre of pointed spaces, objectwise, is
in `Theory/Presheaf/SPshLoopsExchange.lean`.

## Generality

`ClosedSwap`: any braided monoidal closed category; `toEnds_app_ihomSwap`: pointed simplicial sets.
-/

universe u v

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres
namespace ClosedSwap

variable {𝒱 : Type u} [Category.{v} 𝒱] [MonoidalCategory 𝒱] [BraidedCategory 𝒱]
  [MonoidalClosed 𝒱]

/-- The evaluation `K ⊗ (L ⊗ [K, [L, X]]) ⟶ X` through the braiding of `K` and `L`. -/
def swapEv (K L X : 𝒱) : K ⊗ (L ⊗ (ihom K).obj ((ihom L).obj X)) ⟶ X :=
  (α_ K L _).inv ≫ (β_ K L).hom ▷ _ ≫ (α_ L K _).hom ≫ L ◁ (ihom.ev K).app _ ≫
    (ihom.ev L).app X

/-- The exchange `[K, [L, X]] ⟶ [L, [K, X]]` of two internal homs, through the braiding. -/
def ihomSwap (K L X : 𝒱) : (ihom K).obj ((ihom L).obj X) ⟶ (ihom L).obj ((ihom K).obj X) :=
  curry (curry (swapEv K L X))

omit [BraidedCategory 𝒱] in
/-- Maps to `[L, [K, X]]` agree when their double adjoints `K ⊗ (L ⊗ T) ⟶ X` do. -/
lemma hom_ext₂ {K L X T : 𝒱} {f g : T ⟶ (ihom L).obj ((ihom K).obj X)}
    (h : uncurry (uncurry f) = uncurry (uncurry g)) : f = g :=
  uncurry_injective (uncurry_injective h)

lemma uncurry₂_comp_ihomSwap {K L X T : 𝒱} (h : T ⟶ (ihom K).obj ((ihom L).obj X)) :
    uncurry (uncurry (h ≫ ihomSwap K L X)) = K ◁ L ◁ h ≫ swapEv K L X := by
  rw [ihomSwap, uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]

omit [BraidedCategory 𝒱] in
lemma uncurry₂_comp_map {K L X Y T : 𝒱} (f : T ⟶ (ihom L).obj ((ihom K).obj X)) (φ : X ⟶ Y) :
    uncurry (uncurry (f ≫ (ihom L).map ((ihom K).map φ))) = uncurry (uncurry f) ≫ φ := by
  rw [uncurry_natural_right, uncurry_natural_right]

/-- The exchange is natural in `X`. -/
lemma ihomSwap_naturality (K L : 𝒱) {X Y : 𝒱} (φ : X ⟶ Y) :
    ihomSwap K L X ≫ (ihom L).map ((ihom K).map φ) =
      (ihom K).map ((ihom L).map φ) ≫ ihomSwap K L Y := by
  apply hom_ext₂
  rw [uncurry₂_comp_map, uncurry₂_comp_ihomSwap, ← Category.id_comp (ihomSwap K L X),
    uncurry₂_comp_ihomSwap]
  simp only [swapEv, whiskerLeft_id, Category.id_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ihom.ev_naturality,
    whiskerLeft_comp_assoc, ihom.ev_naturality]

/-- The exchange is natural in `K`, along the restrictions. -/
lemma pre_app_ihomSwap {K K' : 𝒱} (i : K' ⟶ K) (L X : 𝒱) :
    (pre i).app ((ihom L).obj X) ≫ ihomSwap K' L X =
      ihomSwap K L X ≫ (ihom L).map ((pre i).app X) := by
  apply hom_ext₂
  rw [uncurry₂_comp_ihomSwap, uncurry_natural_right, uncurry_pre_app, ihomSwap, uncurry_curry,
    uncurry_curry]
  simp only [swapEv]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev,
    whiskerLeft_comp_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc]

omit [BraidedCategory 𝒱] in
lemma unitNatIso_hom_app (X : 𝒱) :
    (unitNatIso.hom.app X : X ⟶ (ihom (𝟙_ 𝒱)).obj X) = curry (λ_ X).hom := by
  simp [unitNatIso, curry_eq]

/-- The exchange with the unit is the unit isomorphism inside. -/
lemma unitNatIso_hom_app_ihomSwap (L X : 𝒱) :
    unitNatIso.hom.app ((ihom L).obj X) ≫ ihomSwap (𝟙_ 𝒱) L X =
      (ihom L).map (unitNatIso.hom.app X) := by
  apply hom_ext₂
  rw [uncurry₂_comp_ihomSwap, uncurry_ihom_map, uncurry_natural_left, unitNatIso_hom_app,
    unitNatIso_hom_app, uncurry_curry]
  simp only [swapEv]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_curry_ihom_ev_app]
  change _ = 𝟙_ 𝒱 ◁ (ihom.ev L).app X ≫ (λ_ X).hom
  rw [leftUnitor_naturality, braiding_tensorUnit_left]
  monoidal

end ClosedSwap

namespace PtSSet
open ClosedSwap

/-- The exchange with the boundary of the interval keeps `z ↦ (0 ↦ z, 1 ↦ *)`. -/
lemma toEnds_app_ihomSwap (L X : PointedSSet.{u}) :
    toEnds.app ((PointedSSet.ihom L).obj X) ≫ ihomSwap boundaryInterval L X =
      (PointedSSet.ihom L).map (toEnds.app X) := by
  show (unitNatIso.hom.app ((ihom L).obj X) ≫
      (pre boundaryIntervalToUnit).app ((ihom L).obj X)) ≫ ihomSwap boundaryInterval L X =
    (ihom L).map (unitNatIso.hom.app X ≫ (pre boundaryIntervalToUnit).app X)
  rw [Category.assoc, pre_app_ihomSwap, ← Category.assoc, unitNatIso_hom_app_ihomSwap,
    Functor.map_comp]

end PtSSet

end AtlasOfSpheres
