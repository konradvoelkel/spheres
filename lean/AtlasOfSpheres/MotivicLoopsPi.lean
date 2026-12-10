import AtlasOfSpheres.MotivicSuspension

/-!
# The homotopy groups of `Ω^{2,1} Z`

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

For a fibrant pointed space `Z` (`MotSpaceFtOn.IsFibrant`: the underlying presheaf is motivically
fibrant, so the values are Kan complexes), a map of presheaves of groups

`π_{n+1}(Ω^{2,1} Z) ⟶ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)`

(`MotSpaceFtOn.loopsP1PiMap`), the second half of the suspension map of the stable homotopy
sheaves; the first half is `π_{n+1}` of `R E ⟶ Ω^{2,1} R E'` (`MotivicSuspension.lean`).

* `MotSpaceFtOn.piGrp Z n`: the presheaf `V ↦ π_{n+1}(Z(V))`, and `MotSpaceFtOn.piGrpMap` for a
  map of fibrant pointed spaces.
* `MotSpaceFtOn.loopsPiMap W n : π_{n+1}(Map_*(S¹, W)) ⟶ π_{n+2}(W)`: objectwise
  `PtSSet.loopPi` (`PointedPaths.lean`: the inverse of the connecting isomorphism of the path
  fibration), natural in the scheme.
* `MotSpaceFtOn.gmFiberPiMap Z m`: `π_{m+1}` of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` maps into
  the kernel of `π_{m+1} Z(𝔾ₘ × V) ⟶ π_{m+1} Z(V)` (`gmLoops`), because the composite to
  `Map_*(∂Δ[1], Z(V))` factors through the based paths, which have trivial homotopy groups.

Not formalized: that these maps are isomorphisms (for the first, that `Map_*(S¹, K)` is the fibre
of the path fibration; for the second, the long exact sequence of the homotopy fibre and the
splitting by the projection `𝔾ₘ × V ⟶ V`). The suspension map needs only the maps.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn
open SPsh PtSSet

/-- A pointed space is fibrant when its underlying presheaf is motivically fibrant. -/
class IsFibrant (Z : MotSpaceFtOn S) : Prop where
  out : IsMotivicFibrant ((forget S).obj Z)

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (((forget S).obj Z).obj V) :=
  (IsFibrant.out (Z := Z)).kanComplex V.unop

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (Z.obj V).right :=
  (IsFibrant.out (Z := Z)).kanComplex V.unop

instance (X : MotSpaceFtOn S) : X.fibrantReplacement.IsFibrant :=
  ⟨isMotivicFibrant_fibrantReplacement X⟩

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : (gmHomotopyFiber Z).IsFibrant :=
  ⟨isMotivicFibrant_gmHomotopyFiber Z IsFibrant.out⟩

instance (K : PointedSSet.{u}) (Z : MotSpaceFtOn S) [Z.IsFibrant] :
    ((mapsFrom K).obj Z).IsFibrant :=
  ⟨isMotivicFibrant_mapsFrom K Z IsFibrant.out⟩

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : ((gmShift S).obj Z).IsFibrant :=
  ⟨IsMotivicFibrant.gmShift IsFibrant.out⟩

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : ((loops S).obj Z).IsFibrant :=
  inferInstanceAs ((mapsFrom PtSSet.circle).obj Z).IsFibrant

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : (loopsP1 Z).IsFibrant :=
  inferInstanceAs ((loops S).obj (gmHomotopyFiber Z)).IsFibrant

/-- The presheaf of groups `V ↦ π_{n+1}(Z(V))` of a fibrant pointed space. -/
def piGrp (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  SPsh.piGrp ((forget S).obj Z) Z.basePoint n

/-- The map of the homotopy groups of a map of fibrant pointed spaces. -/
def piGrpMap {Z W : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant] (φ : Z ⟶ W) (n : ℕ) :
    piGrp Z n ⟶ piGrp W n where
  app V := GrpCat.ofHom (π.mapHom (φ.app V).right (PointedSSet.app_point (φ.app V) _))
  naturality V V' g := by
    ext a
    exact KanAux.π_map_map_eq _ _ _ _ (congrArg (fun m ↦ m.right) (φ.naturality g)) _ _ _ _ a

/-- `π_{n+1}(Map_*(S¹, W(V))) ⟶ π_{n+2}(W(V))`, natural in `V`. -/
def loopsPiMap (W : MotSpaceFtOn S) [W.IsFibrant] (n : ℕ) :
    piGrp ((loops S).obj W) n ⟶ piGrp W (n + 1) where
  app V := GrpCat.ofHom (loopPi (W.obj V) circleQuotient boundaryIntervalι_circleQuotient n)
  naturality V V' g := by
    ext a
    exact loopPi_natural (W.map g) circleQuotient boundaryIntervalι_circleQuotient n a

/-- The first projection of the homotopy fibre: the path. -/
def gmHomotopyFiberPath (Z : MotSpaceFtOn S) :
    gmHomotopyFiber Z ⟶ (mapsFrom interval).obj Z :=
  pullback.fst _ _

lemma gmHomotopyFiber_condition (Z : MotSpaceFtOn S) (V : (SmFtSite S)ᵒᵖ) :
    (((gmHomotopyFiberπ Z).app V).right ≫ (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right) ≫
        (toEnds.app (Z.obj V)).right =
      ((gmHomotopyFiberPath Z).app V).right ≫ (pathMap (Z.obj V)).right :=
  ((Category.assoc _ _ _).trans (congrArg (fun t ↦ (t.app V).right)
    (pullback.condition (f := (mapsFromPre boundaryIntervalι).app Z)
      (g := gmRestrict Z ≫ toMapsFromBoundary Z)))).symm

/-- A class of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` restricts to the trivial class of `Z`. -/
lemma map_gmUnit_map_gmHomotopyFiberπ (Z : MotSpaceFtOn S) [Z.IsFibrant] (m : ℕ)
    (V : (SmFtSite S)ᵒᵖ)
    (a : π (m + 1) ((gmHomotopyFiber Z).obj V).right (((gmHomotopyFiber Z).obj V).point _)) :
    π.map (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right
        (PointedSSet.app_point (Z.map ((SmFtSite.gmUnit S).app V.unop).op) _)
        (π.map ((gmHomotopyFiberπ Z).app V).right
          (PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) _) a) = 1 := by
  have h0 := π.map_map ((gmHomotopyFiberπ Z).app V).right
    (PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) _)
    (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right
    (PointedSSet.app_point (Z.map ((SmFtSite.gmUnit S).app V.unop).op) _) a
  have h1 := (congrArg (π.map (toEnds.app (Z.obj V)).right
      (PointedSSet.app_point (toEnds.app (Z.obj V)) _)) h0).trans
    ((KanAux.π_map_map_eq _ _ ((gmHomotopyFiberPath Z).app V).right
      (pathMap (Z.obj V)).right (gmHomotopyFiber_condition Z V) _ _
      (PointedSSet.app_point ((gmHomotopyFiberPath Z).app V) _)
      (pathMap_app_point (Z.obj V)) a).trans
      ((congrArg (π.map (pathMap (Z.obj V)).right (pathMap_app_point (Z.obj V)))
        (Subsingleton.elim _ 1)).trans (π.map_one _ _)))
  exact (KanAux.π_map_retract (toEnds.app (Z.obj V)).right (evZeroAt (Z.obj V)).right
    (congrArg (fun t ↦ (t.app (Z.obj V)).right) toEnds_evZero)
    (PointedSSet.app_point (toEnds.app (Z.obj V)) _)
    (PointedSSet.app_point (evZeroAt (Z.obj V)) _) _).symm.trans
    ((congrArg (π.map (evZeroAt (Z.obj V)).right
      (PointedSSet.app_point (evZeroAt (Z.obj V)) _)) h1).trans (π.map_one _ _))

/-- `π_{m+1}` of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` maps to the `𝔾ₘ`-loops of `π_{m+1}(Z)`,
the kernel of the restriction along the unit section. -/
def gmFiberPiMap (Z : MotSpaceFtOn S) [Z.IsFibrant] (m : ℕ) :
    piGrp (gmHomotopyFiber Z) m ⟶ gmLoops (piGrp Z m) where
  app V := GrpCat.ofHom
    ((π.mapHom ((gmHomotopyFiberπ Z).app V).right
      (PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) _)).codRestrict _
      fun a ↦ MonoidHom.mem_ker.2 (map_gmUnit_map_gmHomotopyFiberπ Z m V a))
  naturality V V' g := by
    ext a
    exact Subtype.ext (KanAux.π_map_map_eq _ _ _ _
      (congrArg (fun t ↦ t.right) ((gmHomotopyFiberπ Z).naturality g)) _ _ _ _ a)

/-- `π_{n+1}(Ω^{2,1} Z) ⟶ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)`, natural in the scheme. -/
def loopsP1PiMap (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) :
    piGrp (loopsP1 Z) n ⟶ gmLoops (piGrp Z (n + 1)) :=
  loopsPiMap (gmHomotopyFiber Z) n ≫ gmFiberPiMap Z (n + 1)

end MotSpaceFtOn
end AtlasOfSpheres
