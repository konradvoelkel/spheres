import AtlasOfSpheres.Theory.Motivic.MotivicCotensor
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopy
import AtlasOfSpheres.Theory.Simplicial.PointedPaths
import AtlasOfSpheres.Theory.Presheaf.SPshMaps
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed

/-!
# Loop objects of motivically fibrant pointed spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The loop object `Ω^{2,1} Z` of a pointed space `Z`, motivically fibrant when `Z` is
(`MotSpaceFtOn.isMotivicFibrant_loopsP1`): the target of the map `R E ⟶ Ω^{2,1} R E'` that the
suspension maps of the stable homotopy sheaves need. Everything is objectwise TauCeti's pointed
mapping simplicial set `Map_*(K, -)` (`PointedSSet.ihom`), so that its fibration sequences apply
to the values.

* `MotSpaceFtOn.mapsFrom K`: `Z ↦ Map_*(K, Z(-))`, for a pointed simplicial set `K`. Its
  underlying presheaf is the fibre of the restriction `Z ^ K ⟶ Z ^ Δ[0]` to the base point of `K`
  over the base point of `Z` (TauCeti's `basedMaps_isPullback`, objectwise), so it is motivically
  fibrant when `Z` is (`SPsh.isMotivicFibrant_mapsFrom`), by the cotensor theorem
  (`MotivicCotensor.lean`) and base change.
* For a based monomorphism `i : K ⟶ L`, the restriction `Map_*(L, Z) ⟶ Map_*(K, Z)` has the
  right lifting property against `J` (`SPsh.rlp_mapsFromPre`): it is the base change of
  `Z ^ L ⟶ Z ^ K` along the inclusion of the based maps (`PointedSSet.basedMaps_isPullback_pre`).
* `MotSpaceFtOn.gmHomotopyFiber Z`: the homotopy fibre of the restriction `Z(𝔾ₘ × -) ⟶ Z` along
  the unit section, the pullback of the based paths `Map_*(Δ[1], Z) ⟶ Map_*(∂Δ[1], Z)` (`Δ[1]` and
  `∂Δ[1]` pointed at the vertex `1`) along `Z(𝔾ₘ × -) ⟶ Z ⟶ Map_*(∂Δ[1], Z)`, the second map
  `z ↦ (0 ↦ z, 1 ↦ *)` (`MotSpaceFtOn.toMapsFromBoundary`; an isomorphism, which is not
  formalized). Over `V`: a point `w` of `Z(𝔾ₘ × V)` with a path in `Z(V)` from its restriction
  to the base point. The restriction itself is not a fibration (the unit section
  `y V ⟶ y (𝔾ₘ × V)` is not a projective cofibration), so its strict fibre is not the right
  object. Fibrant when `Z` is: `Z(𝔾ₘ × -)` is (`SPsh.IsMotivicFibrant.gmShift`), and the map to
  it is a base change of the path fibration. A map to `Z(𝔾ₘ × -)` that restricts to the base
  point gives a map to the homotopy fibre, with the constant path
  (`MotSpaceFtOn.gmHomotopyFiberLift`).
* `MotSpaceFtOn.loopsP1 Z = Map_*(S¹, gmHomotopyFiber Z)`, with the circle `Δ[1]/∂Δ[1]`
  (`PtSSet.circle`, `PointedPaths.lean`).

The constructions are the frame's (`Theory/Presheaf/SPshMaps.lean`, decision 37), with the motivic
frame; the names here are kept.

The map `E ⟶ Ω^{2,1} Z` of a map `S¹ ∧ E ∧ 𝔾ₘ ⟶ Z` and its extension to the fibrant replacement
of `E` are in `MotivicSuspension.lean`, the homotopy groups of the values (`π_s` of `Map_*(S¹, K)`
maps to `π_{s+1}` of `K`; `π_s` of the homotopy fibre maps to the kernel of
`π_s Z(𝔾ₘ × V) ⟶ π_s Z(V)`) in `MotivicLoopsPi.lean`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti


noncomputable section

namespace AtlasOfSpheres
variable {S : Scheme.{u}}

/-- `Z ↦ Map_*(K, Z)`: the pointed mapping space from a pointed simplicial set, objectwise. -/
def MotSpaceFtOn.mapsFrom (K : PointedSSet.{u}) : MotSpaceFtOn S ⥤ MotSpaceFtOn S :=
  SPshFrame.mapsFrom _ K

namespace SPsh

/-- The constant presheaf at a point is terminal. -/
def isTerminalConstPoint : IsTerminal ((const S).obj (Δ[0] : SSet.{u})) :=
  SPshFrame.isTerminalConstPoint _

/-- The inclusion of the based maps into all maps. -/
def basedMapsι (K : PointedSSet.{u}) (Z : MotSpaceFtOn S) :
    (MotSpaceFtOn.forget S).obj ((MotSpaceFtOn.mapsFrom K).obj Z) ⟶
      ((cotensor S).obj (op K.right)).obj ((MotSpaceFtOn.forget S).obj Z) :=
  SPshFrame.basedMapsι K Z

/-- The constant map at the base point, as a map from the point. -/
def pointRestriction (Z : MotSpaceFtOn S) :
    (const S).obj (Δ[0] : SSet.{u}) ⟶
      ((cotensor S).obj (op Δ[0])).obj ((MotSpaceFtOn.forget S).obj Z) :=
  SPshFrame.pointRestriction Z

/-- The based maps are the fibre of the restriction to the base point of `K`, over the base
point of `Z`. -/
lemma isPullback_basedMapsι (K : PointedSSet.{u}) (Z : MotSpaceFtOn S) :
    IsPullback (basedMapsι K Z) (isTerminalConstPoint.from _)
      (((cotensor S).map K.hom.op).app ((MotSpaceFtOn.forget S).obj Z)) (pointRestriction Z) :=
  SPshFrame.isPullback_basedMapsι K Z

/-- The pointed mapping space into a motivically fibrant space is motivically fibrant. -/
theorem isMotivicFibrant_mapsFrom (K : PointedSSet.{u}) (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((MotSpaceFtOn.forget S).obj Z)) :
    IsMotivicFibrant ((MotSpaceFtOn.forget S).obj ((MotSpaceFtOn.mapsFrom K).obj Z)) :=
  SPshFrame.isFibrant_mapsFrom (motivicCotensorData S) K Z hZ

/-- Restriction of based maps along a based map `i : K ⟶ L`, objectwise. -/
def _root_.AtlasOfSpheres.MotSpaceFtOn.mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) :
    MotSpaceFtOn.mapsFrom (S := S) L ⟶ MotSpaceFtOn.mapsFrom K :=
  SPshFrame.mapsFromPre i

/-- Based maps from `L` are the maps from `L` whose restriction to `K` is based, objectwise. -/
lemma isPullback_basedMapsι_pre {K L : PointedSSet.{u}} (i : K ⟶ L) (Z : MotSpaceFtOn S) :
    IsPullback (basedMapsι L Z) ((MotSpaceFtOn.forget S).map ((MotSpaceFtOn.mapsFromPre i).app Z))
      (((cotensor S).map i.right.op).app ((MotSpaceFtOn.forget S).obj Z)) (basedMapsι K Z) :=
  SPshFrame.isPullback_basedMapsι_pre i Z

/-- Restriction of based maps into a motivically fibrant space along a based monomorphism has
the right lifting property against `J`. -/
theorem rlp_mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) [Mono i.right] (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((MotSpaceFtOn.forget S).obj Z)) :
    (motivicJ S).rlp ((MotSpaceFtOn.forget S).map ((MotSpaceFtOn.mapsFromPre i).app Z)) :=
  SPshFrame.rlp_mapsFromPre (motivicCotensorData S) i Z hZ

instance : PreservesLimitsOfShape WalkingCospan (MotSpaceFtOn.forget S) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan (SPshFrame.forget _))

/-- A presheaf with a map with the right lifting property against `J` to a motivically fibrant
presheaf is motivically fibrant. -/
lemma IsMotivicFibrant.of_rlp {X Y : SPsh S} (f : X ⟶ Y) (hf : (motivicJ S).rlp f)
    (hY : IsMotivicFibrant Y) : IsMotivicFibrant X :=
  SPshFrame.IsFibrant.of_rlp _ f hf hY

end SPsh

namespace MotSpaceFtOn

open SPsh PtSSet

/-- `Z ↦ Z(𝔾ₘ × -)`, for pointed spaces. -/
def gmShift (S : Scheme.{u}) : MotSpaceFtOn S ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringLeft _ _ _).obj (SmFtSite.gmProd S).op

/-- The restriction `Z(𝔾ₘ × -) ⟶ Z` along the unit section. -/
def gmRestrict (Z : MotSpaceFtOn S) : (gmShift S).obj Z ⟶ Z :=
  Functor.whiskerRight (NatTrans.op (SmFtSite.gmUnit S)) Z

/-- `z ↦ (0 ↦ z, 1 ↦ *)`: a point of `Z` as a based map from the boundary of the interval. -/
def toMapsFromBoundary (Z : MotSpaceFtOn S) : Z ⟶ (mapsFrom boundaryInterval).obj Z :=
  SPshFrame.toMapsFromBoundary Z

/-- The homotopy fibre of the restriction `Z(𝔾ₘ × -) ⟶ Z` along the unit section: over `V`, a
point `w` of `Z(𝔾ₘ × V)` with a path in `Z(V)` from its restriction to the base point (the
frame's `SPshFrame.homotopyFiber`). -/
def gmHomotopyFiber (Z : MotSpaceFtOn S) : MotSpaceFtOn S :=
  SPshFrame.homotopyFiber (gmRestrict Z)

/-- The map from the homotopy fibre to `Z(𝔾ₘ × -)`. -/
def gmHomotopyFiberπ (Z : MotSpaceFtOn S) : gmHomotopyFiber Z ⟶ (gmShift S).obj Z :=
  SPshFrame.homotopyFiberπ (gmRestrict Z)

/-- The map from the homotopy fibre to `Z(𝔾ₘ × -)` has the right lifting property against `J`,
for a motivically fibrant `Z`. -/
theorem rlp_gmHomotopyFiberπ (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((forget S).obj Z)) :
    (motivicJ S).rlp ((forget S).map (gmHomotopyFiberπ Z)) :=
  SPshFrame.rlp_homotopyFiberπ (motivicCotensorData S) (gmRestrict Z) hZ

/-- The homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` is motivically fibrant when `Z` is. -/
theorem isMotivicFibrant_gmHomotopyFiber (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((forget S).obj Z)) :
    IsMotivicFibrant ((forget S).obj (gmHomotopyFiber Z)) :=
  SPshFrame.isFibrant_homotopyFiber (motivicCotensorData S) (gmRestrict Z)
    (IsMotivicFibrant.gmShift hZ) hZ

/-- A map to `Z(𝔾ₘ × -)` that restricts to the base point along the unit section, as a map to the
homotopy fibre: with the constant path at the base point. -/
def gmHomotopyFiberLift {A Z : MotSpaceFtOn S} (g : A ⟶ (gmShift S).obj Z)
    (hg : g ≫ gmRestrict Z = 0) : A ⟶ gmHomotopyFiber Z :=
  SPshFrame.homotopyFiberLift (gmRestrict Z) g hg

@[reassoc]
lemma gmHomotopyFiberLift_π {A Z : MotSpaceFtOn S} (g : A ⟶ (gmShift S).obj Z)
    (hg : g ≫ gmRestrict Z = 0) : gmHomotopyFiberLift g hg ≫ gmHomotopyFiberπ Z = g :=
  SPshFrame.homotopyFiberLift_π _ g hg

/-- Simplicial loops `Map_*(S¹, -)`, objectwise; `S¹ = Δ[1]/∂Δ[1]` (`PtSSet.circle`). -/
def loops (S : Scheme.{u}) : MotSpaceFtOn S ⥤ MotSpaceFtOn S :=
  mapsFrom PtSSet.circle

/-- `Ω^{2,1} Z`: the simplicial loops of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z`. -/
def loopsP1 (Z : MotSpaceFtOn S) : MotSpaceFtOn S := (loops S).obj (gmHomotopyFiber Z)

/-- `Ω^{2,1} Z` is motivically fibrant when `Z` is. -/
theorem isMotivicFibrant_loopsP1 (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((forget S).obj Z)) :
    IsMotivicFibrant ((forget S).obj (loopsP1 Z)) :=
  isMotivicFibrant_mapsFrom _ _ (isMotivicFibrant_gmHomotopyFiber Z hZ)

end MotSpaceFtOn
end AtlasOfSpheres
