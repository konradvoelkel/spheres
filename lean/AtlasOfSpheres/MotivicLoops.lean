import AtlasOfSpheres.MotivicCotensor
import AtlasOfSpheres.MotivicHomotopy
import AtlasOfSpheres.PointedZero
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Circle
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed

/-!
# Loop objects of motivically fibrant pointed spaces

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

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
* `MotSpaceFtOn.loopsP1 Z = Map_*(S¹, gmHomotopyFiber Z)`, with TauCeti's circle `Δ[1]/∂Δ[1]`.

The map `E ⟶ Ω^{2,1} Z` of a map `S¹ ∧ E ∧ 𝔾ₘ ⟶ Z` and its extension to the fibrant replacement
of `E` are in `MotivicSuspension.lean`. Not there yet: the homotopy groups of the values (`π_s` of
`Map_*(S¹, K)` is `π_{s+1}` of `K`; `π_s` of the homotopy fibre maps to the kernel of
`π_s Z(𝔾ₘ × V) ⟶ π_s Z(V)`).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres
variable {S : Scheme.{u}}

/-- `Z ↦ Map_*(K, Z)`: the pointed mapping space from a pointed simplicial set, objectwise. -/
def MotSpaceFtOn.mapsFrom (K : PointedSSet.{u}) : MotSpaceFtOn S ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringRight _ _ _).obj (PointedSSet.ihom K)

namespace SPsh

/-- The constant presheaf at a point is terminal. -/
def isTerminalConstPoint : IsTerminal ((const S).obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ { app _ := SSet.stdSimplex.isTerminalObj₀.from _
               naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ })
    (fun X m ↦ by ext U : 2; exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The inclusion of the based maps into all maps. -/
def basedMapsι (K : PointedSSet.{u}) (Z : MotSpaceFtOn S) :
    (MotSpaceFtOn.forget S).obj ((MotSpaceFtOn.mapsFrom K).obj Z) ⟶
      ((cotensor S).obj (op K.right)).obj ((MotSpaceFtOn.forget S).obj Z) where
  app U := (PointedSSet.basedMaps K (Z.obj U)).ι
  naturality _ _ f := PointedSSet.ihom_map_right_comp_ι K (Z.map f)

/-- The constant map at the base point, as a map from the point. -/
def pointRestriction (Z : MotSpaceFtOn S) :
    (const S).obj (Δ[0] : SSet.{u}) ⟶
      ((cotensor S).obj (op Δ[0])).obj ((MotSpaceFtOn.forget S).obj Z) where
  app U := PointedSSet.pointRestriction (Z.obj U) Δ[0]
  naturality _ _ f := (Category.id_comp _).trans
    (PointedSSet.pointRestriction_comp_ihom_map (Z.map f) Δ[0]).symm

/-- The based maps are the fibre of the restriction to the base point of `K`, over the base
point of `Z`. -/
lemma isPullback_basedMapsι (K : PointedSSet.{u}) (Z : MotSpaceFtOn S) :
    IsPullback (basedMapsι K Z) (isTerminalConstPoint.from _)
      (((cotensor S).map K.hom.op).app ((MotSpaceFtOn.forget S).obj Z)) (pointRestriction Z) :=
  IsPullback.of_forall_isPullback_app fun U ↦ PointedSSet.basedMaps_isPullback K (Z.obj U)

/-- The base point of a pointed simplicial set is a monomorphism. -/
instance (K : PointedSSet.{u}) : Mono K.hom :=
  SSet.stdSimplex.isTerminalObj₀.mono_from _

/-- The pointed mapping space into a motivically fibrant space is motivically fibrant. -/
theorem isMotivicFibrant_mapsFrom (K : PointedSSet.{u}) (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((MotSpaceFtOn.forget S).obj Z)) :
    IsMotivicFibrant ((MotSpaceFtOn.forget S).obj ((MotSpaceFtOn.mapsFrom K).obj Z)) :=
  (isMotivicFibrant_iff_of_isTerminal _ isTerminalConstPoint).2
    (MorphismProperty.of_isPullback (isPullback_basedMapsι K Z) (hZ.rlp_cotensor_map K.hom))

/-- Restriction of based maps along a based map `i : K ⟶ L`, objectwise. -/
def _root_.AtlasOfSpheres.MotSpaceFtOn.mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) :
    MotSpaceFtOn.mapsFrom (S := S) L ⟶ MotSpaceFtOn.mapsFrom K :=
  (Functor.whiskeringRight _ _ _).map (MonoidalClosed.pre i)

/-- Based maps from `L` are the maps from `L` whose restriction to `K` is based. -/
lemma _root_.TauCeti.PointedSSet.basedMaps_isPullback_pre {K L : PointedSSet.{u}} (i : K ⟶ L)
    (E : PointedSSet.{u}) :
    IsPullback (PointedSSet.basedMaps L E).ι ((MonoidalClosed.pre i).app E).right
      ((MonoidalClosed.pre i.right).app E.right) (PointedSSet.basedMaps K E).ι := by
  have hw := (PointedSSet.pre_right_comp_ι i E).symm
  have hL : L.hom = K.hom ≫ i.right := (Under.w i).symm
  let lift (s : PullbackCone ((MonoidalClosed.pre i.right).app E.right)
      (PointedSSet.basedMaps K E).ι) : s.pt ⟶ (PointedSSet.basedMaps L E).toSSet :=
    SSet.Subcomplex.lift s.fst ((PointedSSet.range_le_basedMaps_iff L E _).2 (by
      rw [hL, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, s.condition,
        Category.assoc, PointedSSet.basedMaps_ι_comp_pre, PointedSSet.comp_pointRestriction]))
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw lift
    (fun _ ↦ SSet.Subcomplex.lift_ι _ _)
    (fun s ↦ (cancel_mono (PointedSSet.basedMaps K E).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (lift s ≫ ·) (PointedSSet.pre_right_comp_ι i E)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).trans s.condition)))))
    (fun s m hm _ ↦ (cancel_mono (PointedSSet.basedMaps L E).ι).1
      (hm.trans (SSet.Subcomplex.lift_ι _ _).symm)))

/-- Based maps from `L` are the maps from `L` whose restriction to `K` is based, objectwise. -/
lemma isPullback_basedMapsι_pre {K L : PointedSSet.{u}} (i : K ⟶ L) (Z : MotSpaceFtOn S) :
    IsPullback (basedMapsι L Z) ((MotSpaceFtOn.forget S).map ((MotSpaceFtOn.mapsFromPre i).app Z))
      (((cotensor S).map i.right.op).app ((MotSpaceFtOn.forget S).obj Z)) (basedMapsι K Z) :=
  IsPullback.of_forall_isPullback_app fun U ↦
    PointedSSet.basedMaps_isPullback_pre i (Z.obj U)

/-- Restriction of based maps into a motivically fibrant space along a based monomorphism has
the right lifting property against `J`. -/
theorem rlp_mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) [Mono i.right] (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((MotSpaceFtOn.forget S).obj Z)) :
    (motivicJ S).rlp ((MotSpaceFtOn.forget S).map ((MotSpaceFtOn.mapsFromPre i).app Z)) :=
  MorphismProperty.of_isPullback (isPullback_basedMapsι_pre i Z) (hZ.rlp_cotensor_map i.right)

instance : PreservesLimitsOfShape WalkingCospan (MotSpaceFtOn.forget S) := by
  unfold MotSpaceFtOn.forget; infer_instance

/-- A presheaf with a map with the right lifting property against `J` to a motivically fibrant
presheaf is motivically fibrant. -/
lemma IsMotivicFibrant.of_rlp {X Y : SPsh S} (f : X ⟶ Y) (hf : (motivicJ S).rlp f)
    (hY : IsMotivicFibrant Y) : IsMotivicFibrant X := by
  have h : (motivicJ S).rlp (f ≫ terminal.from Y) := MorphismProperty.comp_mem _ _ _ hf hY
  rwa [terminalIsTerminal.hom_ext (f ≫ terminal.from Y) (terminal.from X)] at h

end SPsh

namespace MotSpaceFtOn

open SPsh

/-- `Z ↦ Z(𝔾ₘ × -)`, for pointed spaces. -/
def gmShift (S : Scheme.{u}) : MotSpaceFtOn S ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringLeft _ _ _).obj (SmFtSite.gmProd S).op

/-- The restriction `Z(𝔾ₘ × -) ⟶ Z` along the unit section. -/
def gmRestrict (Z : MotSpaceFtOn S) : (gmShift S).obj Z ⟶ Z :=
  Functor.whiskerRight (NatTrans.op (SmFtSite.gmUnit S)) Z

/-- The interval `Δ[1]`, pointed at the vertex `1`. -/
def interval : PointedSSet.{u} := Under.mk (SSet.stdSimplex.δ 0 : Δ[0] ⟶ Δ[1])

/-- The boundary `∂Δ[1]` of the interval, pointed at the vertex `1`: a `0`-sphere. -/
def boundaryInterval : PointedSSet.{u} := Under.mk (SSet.boundary.ι (n := 0) 0)

/-- The inclusion of the boundary of the interval. -/
def boundaryIntervalι : boundaryInterval.{u} ⟶ interval.{u} :=
  Under.homMk (SSet.boundary 1).ι (SSet.boundary.ι_ι 0)

instance : Mono (boundaryIntervalι.{u}).right :=
  inferInstanceAs (Mono (SSet.boundary 1).ι)

/-- The boundary of the interval is a `0`-sphere: the vertex `0` goes to the vertex of the unit
`S⁰` that is not the base point. -/
def boundaryIntervalToUnit : boundaryInterval.{u} ⟶ 𝟙_ PointedSSet.{u} :=
  Under.homMk (SSet.boundary.descOne (PointedSSet.tensorUnitSimplex _)
    ((𝟙_ PointedSSet.{u}).point _))
    ((SSet.boundary.ι_descOne _ _ 0).trans (PointedSSet.hom_eq_const _).symm)

/-- `z ↦ (0 ↦ z, 1 ↦ *)`: a point of `Z` as a based map from the boundary of the interval. -/
def toMapsFromBoundary (Z : MotSpaceFtOn S) : Z ⟶ (mapsFrom boundaryInterval).obj Z :=
  Functor.whiskerLeft Z (MonoidalClosed.unitNatIso.hom ≫ MonoidalClosed.pre boundaryIntervalToUnit)

/-- The homotopy fibre of the restriction `Z(𝔾ₘ × -) ⟶ Z` along the unit section: over `V`, a
point `w` of `Z(𝔾ₘ × V)` with a path in `Z(V)` from its restriction to the base point. -/
def gmHomotopyFiber (Z : MotSpaceFtOn S) : MotSpaceFtOn S :=
  pullback ((mapsFromPre boundaryIntervalι).app Z) (gmRestrict Z ≫ toMapsFromBoundary Z)

/-- The map from the homotopy fibre to `Z(𝔾ₘ × -)`. -/
def gmHomotopyFiberπ (Z : MotSpaceFtOn S) : gmHomotopyFiber Z ⟶ (gmShift S).obj Z :=
  pullback.snd _ _

/-- The map from the homotopy fibre to `Z(𝔾ₘ × -)` has the right lifting property against `J`,
for a motivically fibrant `Z`. -/
theorem rlp_gmHomotopyFiberπ (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((forget S).obj Z)) :
    (motivicJ S).rlp ((forget S).map (gmHomotopyFiberπ Z)) :=
  MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback ((mapsFromPre boundaryIntervalι).app Z)
      (gmRestrict Z ≫ toMapsFromBoundary Z)).map (forget S))
    (rlp_mapsFromPre boundaryIntervalι Z hZ)

/-- The homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` is motivically fibrant when `Z` is. -/
theorem isMotivicFibrant_gmHomotopyFiber (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((forget S).obj Z)) :
    IsMotivicFibrant ((forget S).obj (gmHomotopyFiber Z)) :=
  IsMotivicFibrant.of_rlp _ (rlp_gmHomotopyFiberπ Z hZ) (IsMotivicFibrant.gmShift hZ)

/-- A map to `Z(𝔾ₘ × -)` that restricts to the base point along the unit section, as a map to the
homotopy fibre: with the constant path at the base point. -/
def gmHomotopyFiberLift {A Z : MotSpaceFtOn S} (g : A ⟶ (gmShift S).obj Z)
    (hg : g ≫ gmRestrict Z = 0) : A ⟶ gmHomotopyFiber Z :=
  pullback.lift 0 g (zero_comp.trans
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toMapsFromBoundary Z) hg).trans
      zero_comp)).symm))

@[reassoc]
lemma gmHomotopyFiberLift_π {A Z : MotSpaceFtOn S} (g : A ⟶ (gmShift S).obj Z)
    (hg : g ≫ gmRestrict Z = 0) : gmHomotopyFiberLift g hg ≫ gmHomotopyFiberπ Z = g :=
  pullback.lift_snd _ _ _

/-- Simplicial loops `Map_*(S¹, -)`, objectwise; `S¹ = Δ[1]/∂Δ[1]` is TauCeti's circle. -/
def loops (S : Scheme.{u}) : MotSpaceFtOn S ⥤ MotSpaceFtOn S :=
  mapsFrom (pointedSSetULift PointedSSet.circle)

/-- `Ω^{2,1} Z`: the simplicial loops of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z`. -/
def loopsP1 (Z : MotSpaceFtOn S) : MotSpaceFtOn S := (loops S).obj (gmHomotopyFiber Z)

/-- `Ω^{2,1} Z` is motivically fibrant when `Z` is. -/
theorem isMotivicFibrant_loopsP1 (Z : MotSpaceFtOn S)
    (hZ : IsMotivicFibrant ((forget S).obj Z)) :
    IsMotivicFibrant ((forget S).obj (loopsP1 Z)) :=
  isMotivicFibrant_mapsFrom _ _ (isMotivicFibrant_gmHomotopyFiber Z hZ)

end MotSpaceFtOn
end AtlasOfSpheres
