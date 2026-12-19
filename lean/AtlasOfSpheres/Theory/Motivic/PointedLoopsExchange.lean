import AtlasOfSpheres.Theory.Presheaf.SPshMaps
import AtlasOfSpheres.Theory.Motivic.PointedPaths

/-!
# The exchange of the simplicial loops with a homotopy fibre

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

In a braided monoidal closed category the internal homs from two objects exchange:
`ClosedSwap.ihomSwap K L X : [K, [L, X]] ⟶ [L, [K, X]]` is the double adjoint of the evaluation
through the braiding. It is natural in `X` (`ihomSwap_naturality`), in `K` along the restrictions
(`pre_app_ihomSwap`), and is the unit isomorphism inside for `K = 𝟙` (`unitNatIso_hom_app_ihomSwap`).
Everything is proved on the double adjoints `K ⊗ (L ⊗ T) ⟶ X` (`hom_ext₂`); no isomorphism is
needed. mathlib's `MonoidalClosed.ihomCurry` (`InternalCurrying.lean`) is the currying map, without
its naturality.

For pointed simplicial sets and pointed spaces in the frame of `SPshFrame.lean`:

* `PtSSet.toEnds_app_ihomSwap`: the exchange with `∂Δ[1]` keeps `z ↦ (0 ↦ z, 1 ↦ *)`.
* `SPshFrame.mapsFromSwap K L W : Map_*(K, Map_*(L, W)) ⟶ Map_*(L, Map_*(K, W))`, objectwise.
* `SPshFrame.loopsExchange K f : hofib (Map_*(K, f)) ⟶ Map_*(K, hofib f)` for a map `f : Z ⟶ W`
  of pointed spaces (the homotopy fibre of `SPshMaps.lean`), over the identity of `Map_*(K, Z)`
  (`loopsExchange_π`). `Map_*(K, -)` preserves the pullback that defines the homotopy fibre, as a
  right adjoint (objectwise TauCeti's adjunction, whiskered).

The frame's files are only read; nothing in them changes.

## Generality

`ClosedSwap`: any braided monoidal closed category. The rest: pointed spaces on any category.
-/

universe w u v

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

namespace SPshFrame
open ClosedSwap

variable {C : Type w} [Category.{u} C]

instance (K : PointedSSet.{u}) : (mapsFrom C K).IsRightAdjoint :=
  ((ihom.adjunction K).whiskerRight Cᵒᵖ).isRightAdjoint

/-- The exchange `Map_*(K, Map_*(L, W)) ⟶ Map_*(L, Map_*(K, W))`, objectwise. -/
def mapsFromSwap (K L : PointedSSet.{u}) (W : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (mapsFrom C K).obj ((mapsFrom C L).obj W) ⟶ (mapsFrom C L).obj ((mapsFrom C K).obj W) where
  app V := ihomSwap K L (W.obj V)
  naturality _ _ g := (ihomSwap_naturality K L (W.map g)).symm

lemma mapsFromSwap_mapsFromPre {K K' : PointedSSet.{u}} (i : K' ⟶ K) (L : PointedSSet.{u})
    (W : Cᵒᵖ ⥤ PointedSSet.{u}) :
    mapsFromSwap K L W ≫ (mapsFrom C L).map ((mapsFromPre i).app W) =
      (mapsFromPre i).app ((mapsFrom C L).obj W) ≫ mapsFromSwap K' L W :=
  NatTrans.ext (funext fun V ↦ (pre_app_ihomSwap i L (W.obj V)).symm)

lemma toMapsFromBoundary_mapsFromSwap (L : PointedSSet.{u}) (W : Cᵒᵖ ⥤ PointedSSet.{u}) :
    toMapsFromBoundary ((mapsFrom C L).obj W) ≫ mapsFromSwap PtSSet.boundaryInterval L W =
      (mapsFrom C L).map (toMapsFromBoundary W) :=
  NatTrans.ext (funext fun V ↦ PtSSet.toEnds_app_ihomSwap L (W.obj V))

/-- The path of a point of the homotopy fibre of `f : Z ⟶ W`: the map to the based paths of `W`. -/
def homotopyFiberPath {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    homotopyFiber f ⟶ (mapsFrom C PtSSet.interval).obj W :=
  pullback.fst _ _

@[reassoc]
lemma homotopyFiberPath_condition {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    homotopyFiberPath f ≫ (mapsFromPre PtSSet.boundaryIntervalι).app W =
      homotopyFiberπ f ≫ f ≫ toMapsFromBoundary W :=
  pullback.condition

/-- **The exchange of the loops with a homotopy fibre**:
`hofib (Map_*(K, Z) ⟶ Map_*(K, W)) ⟶ Map_*(K, hofib (Z ⟶ W))`, for a map `f : Z ⟶ W` of pointed
spaces. A point of the source is a point of `Map_*(K, Z)` with a path in `Map_*(K, W)` to the base
point; the exchange of the two mapping spaces makes the path a based map from `K` to the paths.
`Map_*(K, -)` preserves the pullback that defines the homotopy fibre, as a right adjoint. -/
def loopsExchange (K : PointedSSet.{u}) {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    homotopyFiber ((mapsFrom C K).map f) ⟶ (mapsFrom C K).obj (homotopyFiber f) :=
  pullback.lift (homotopyFiberPath _ ≫ mapsFromSwap PtSSet.interval K W)
      (homotopyFiberπ ((mapsFrom C K).map f)) (by
      rw [Category.assoc, mapsFromSwap_mapsFromPre, homotopyFiberPath_condition_assoc,
        Functor.map_comp, toMapsFromBoundary_mapsFromSwap]) ≫
    (PreservesPullback.iso (mapsFrom C K) _ _).inv

/-- The exchange lies over the identity of `Map_*(K, Z)`. -/
@[reassoc]
lemma loopsExchange_π (K : PointedSSet.{u}) {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    loopsExchange K f ≫ (mapsFrom C K).map (homotopyFiberπ f) =
      homotopyFiberπ ((mapsFrom C K).map f) := by
  unfold loopsExchange
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (PreservesPullback.iso_inv_snd (mapsFrom C K) _ _)).trans ?_
  exact pullback.lift_snd _ _ _

end SPshFrame
end AtlasOfSpheres
