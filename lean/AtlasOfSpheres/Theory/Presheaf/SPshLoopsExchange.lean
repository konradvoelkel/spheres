import AtlasOfSpheres.Theory.Presheaf.SPshMaps
import AtlasOfSpheres.Theory.Simplicial.PointedLoopsExchange

/-!
# The exchange of the simplicial loops with a homotopy fibre, for pointed spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For pointed spaces in the frame of `SPshFrame.lean`, with the exchange of internal homs
`ClosedSwap.ihomSwap` of `Theory/Simplicial/PointedLoopsExchange.lean`:

* `SPshFrame.mapsFromSwap K L W : Map_*(K, Map_*(L, W)) ⟶ Map_*(L, Map_*(K, W))`, objectwise.
* `SPshFrame.loopsExchange K f : hofib (Map_*(K, f)) ⟶ Map_*(K, hofib f)` for a map `f : Z ⟶ W`
  of pointed spaces (the homotopy fibre of `SPshMaps.lean`), over the identity of `Map_*(K, Z)`
  (`loopsExchange_π`). `Map_*(K, -)` preserves the pullback that defines the homotopy fibre, as a
  right adjoint (objectwise TauCeti's adjunction, whiskered).

The frame's files are only read; nothing in them changes.

## Generality

Pointed spaces on any category.
-/

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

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

attribute [reassoc] homotopyFiberPath_condition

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
