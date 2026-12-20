import AtlasOfSpheres.Theory.Stable.C2.C2Fibrant
import AtlasOfSpheres.Theory.Presheaf.SPshMaps
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The `σ`-loops of a `C₂`-space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The second step towards the homotopy data of `SH(C₂)` (`C2Spectrum.lean`): the loops `Ω^σ Z` along
the sign sphere `S^σ`. The cofibre sequence `C₂₊ ⟶ S⁰ ⟶ S^σ` gives the fibre sequence
`Map_*(S^σ, Z) ⟶ Z ⟶ Map(C₂, Z)`; in presheaves on the orbit category `Map(C₂, Z)` is
`Z^{y(C₂/e)}`, and the map is restriction along `y(C₂/e) ⟶ *`. So `Ω^σ Z` is the homotopy fibre
of `Z ⟶ Z^{y(C₂/e)}` (the frame's `SPshFrame.homotopyFiber`, `SPshMaps.lean`), over the constant
map at the base point.

## Main definitions and results

* `C2SPsh.toFreeShift : 𝟭 ⟶ (-)^{y(C₂/e)}`: restriction along `y(C₂/e) ⟶ *`, natural.
* `C2Space.freeShift Z`: `Z^{y(C₂/e)}`, pointed by the constant map at the base point;
  `C2Space.toFreeShift Z : Z ⟶ freeShift Z` and `C2Space.freeShiftMap` on maps, with the
  naturality square.
* `C2Space.sigmaLoops Z`: `Ω^σ Z`, the homotopy fibre of `Z ⟶ Z^{y(C₂/e)}`: over `C₂/H`, a point
  `z` of `Z(C₂/H)` with a path in `Z^{y(C₂/e)}(C₂/H)` from the restriction of `z` to the base
  point. Fibrant when `Z` is (`C2Space.isFibrant_sigmaLoops`): `Z^{y(C₂/e)}` is fibrant
  (`C2SPsh.IsFibrant.freeShift`) and the map to `Z` is a base change of its path fibration, which
  has the right lifting property against `J` by the frame's cotensor theorem for the `C₂` frame
  (`C2SPsh.cotensorData`).
* `C2Space.sigmaLoopsπ`, `C2Space.sigmaLoopsLift` (a map to `Z` that restricts to the base point,
  with the constant path), `C2Space.sigmaLoopsMap` (on maps, over `π`).

That this `Ω^σ` computes `Map_*(S^σ, -)` up to weak equivalence (the cofibre sequence and the
comparison of the strict and the homotopy fibre) is not formalized; it is the definition the
homotopy groups `π_{m+1+w, w}` at `C₂/C₂` will use.

## Generality

The orbit category of `C₂`, as in `C2Fibrant.lean`.

## References

* L. G. Lewis, J. P. May and M. Steinberger, *Equivariant Stable Homotopy Theory*, LNM 1213,
  Springer, 1986 (the sign representation sphere and its cofibre sequence).
-/

open CategoryTheory Limits MonoidalCategory TauCeti Opposite Simplicial

noncomputable section

namespace AtlasOfSpheres

namespace C2SPsh

/-- The projection `y(C₂/e) × Y ⟶ Y`, natural in `Y`. -/
def freeOrbitSnd : tensorLeft freeOrbit ⟶ 𝟭 C2SPsh where
  app Y := CartesianMonoidalCategory.snd freeOrbit Y
  naturality _ _ f := CartesianMonoidalCategory.whiskerLeft_snd freeOrbit f

/-- **Restriction along `y(C₂/e) ⟶ *`**: `Y ⟶ Y^{y(C₂/e)}`, the adjoint of the projection
`y(C₂/e) × Y ⟶ Y`. -/
def toFreeShift : 𝟭 C2SPsh ⟶ freeShift :=
  ihom.coev freeOrbit ≫ Functor.whiskerRight freeOrbitSnd (ihom freeOrbit)

end C2SPsh

namespace C2Space

/-- `Z^{y(C₂/e)}` of a pointed `C₂`-space, pointed by the constant map at the base point. -/
def freeShift (Z : C2Space) : C2Space :=
  ((SPshFrame.basePoint Z).map (C2SPsh.toFreeShift.app (forget.obj Z))).toPointed

/-- Restriction along `y(C₂/e) ⟶ *`, a map of pointed `C₂`-spaces. -/
def toFreeShift (Z : C2Space) : Z ⟶ freeShift Z :=
  SPshFrame.toPointedMap Z _

/-- `Z ↦ Z^{y(C₂/e)}` on maps of pointed `C₂`-spaces. -/
def freeShiftMap {Z Z' : C2Space} (φ : Z ⟶ Z') : freeShift Z ⟶ freeShift Z' :=
  SPshFrame.BasePoint.toPointedMap' (C2SPsh.freeShift.map (forget.map φ)) fun V ↦
    ((congrFun (congrArg (fun g : (forget.obj Z).obj V ⟶ (C2SPsh.freeShift.obj
        (forget.obj Z')).obj V ↦ (g.app (op ⦋0⦌) : _ → _))
      (congrArg (fun t ↦ t.app V) (C2SPsh.toFreeShift.naturality (forget.map φ))))
      ((SPshFrame.basePoint Z).pt V)).symm.trans
      (congrArg (((C2SPsh.toFreeShift.app (forget.obj Z')).app V).app (op ⦋0⦌))
        (PointedSSet.app_point (φ.app V) _)))

/-- The restriction along `y(C₂/e) ⟶ *` is natural. -/
lemma toFreeShift_naturality {Z Z' : C2Space} (φ : Z ⟶ Z') :
    toFreeShift Z ≫ freeShiftMap φ = φ ≫ toFreeShift Z' := by
  ext V : 3
  exact congrArg (fun t ↦ t.app V) (C2SPsh.toFreeShift.naturality (forget.map φ)).symm

/-- **`Ω^σ Z`**, the `σ`-loops of a pointed `C₂`-space: the homotopy fibre of the restriction
`Z ⟶ Z^{y(C₂/e)}` along `y(C₂/e) ⟶ *`. -/
def sigmaLoops (Z : C2Space) : C2Space := SPshFrame.homotopyFiber (toFreeShift Z)

/-- The map `Ω^σ Z ⟶ Z`. -/
def sigmaLoopsπ (Z : C2Space) : sigmaLoops Z ⟶ Z := SPshFrame.homotopyFiberπ (toFreeShift Z)

/-- `Z^{y(C₂/e)}` is fibrant when `Z` is. -/
theorem isFibrant_freeShift {Z : C2Space} (hZ : C2SPsh.IsFibrant (forget.obj Z)) :
    C2SPsh.IsFibrant (forget.obj (freeShift Z)) :=
  C2SPsh.IsFibrant.freeShift hZ

/-- The map `Ω^σ Z ⟶ Z` has the right lifting property against `J`, for a fibrant `Z`. -/
theorem rlp_sigmaLoopsπ {Z : C2Space} (hZ : C2SPsh.IsFibrant (forget.obj Z)) :
    C2SPsh.J.rlp (forget.map (sigmaLoopsπ Z)) :=
  SPshFrame.rlp_homotopyFiberπ C2SPsh.cotensorData (toFreeShift Z) (isFibrant_freeShift hZ)

/-- **`Ω^σ Z` is fibrant when `Z` is.** -/
theorem isFibrant_sigmaLoops {Z : C2Space} (hZ : C2SPsh.IsFibrant (forget.obj Z)) :
    C2SPsh.IsFibrant (forget.obj (sigmaLoops Z)) :=
  SPshFrame.isFibrant_homotopyFiber C2SPsh.cotensorData (toFreeShift Z) hZ
    (isFibrant_freeShift hZ)

/-- `Ω^σ Z` is fibrant when `Z` is. -/
instance (Z : C2Space) [Z.IsFibrant] : (sigmaLoops Z).IsFibrant :=
  ⟨isFibrant_sigmaLoops (SPshFrame.PointedFibrant.out (F := C2SPsh.frame))⟩

/-- A map to `Z` that restricts to the base point along `y(C₂/e) ⟶ *`, as a map to `Ω^σ Z`: with
the constant path at the base point. -/
def sigmaLoopsLift {A Z : C2Space} (g : A ⟶ Z) (hg : g ≫ toFreeShift Z = 0) : A ⟶ sigmaLoops Z :=
  SPshFrame.homotopyFiberLift (toFreeShift Z) g hg

/-- The lift to `Ω^σ Z`, followed by the projection, is the given map. -/
@[reassoc]
lemma sigmaLoopsLift_π {A Z : C2Space} (g : A ⟶ Z) (hg : g ≫ toFreeShift Z = 0) :
    sigmaLoopsLift g hg ≫ sigmaLoopsπ Z = g :=
  SPshFrame.homotopyFiberLift_π _ g hg

/-- `Ω^σ` on maps of pointed `C₂`-spaces. -/
def sigmaLoopsMap {Z Z' : C2Space} (φ : Z ⟶ Z') : sigmaLoops Z ⟶ sigmaLoops Z' :=
  SPshFrame.homotopyFiberMap φ (freeShiftMap φ) (toFreeShift_naturality φ)

/-- `Ω^σ` on maps commutes with the projections to the spaces. -/
@[reassoc]
lemma sigmaLoopsMap_π {Z Z' : C2Space} (φ : Z ⟶ Z') :
    sigmaLoopsMap φ ≫ sigmaLoopsπ Z' = sigmaLoopsπ Z ≫ φ :=
  SPshFrame.homotopyFiberMap_π _ _ _

/-- The simplicial loops `Ω = Map_*(S¹, -)` of a pointed `C₂`-space, objectwise. -/
abbrev loops : C2Space ⥤ C2Space := SPshFrame.loops C2Orbit

/-- `Ω Z` is fibrant when `Z` is. -/
theorem isFibrant_loops {Z : C2Space} (hZ : C2SPsh.IsFibrant (forget.obj Z)) :
    C2SPsh.IsFibrant (forget.obj (loops.obj Z)) :=
  SPshFrame.isFibrant_loops C2SPsh.cotensorData Z hZ

/-- `Ω Z` is fibrant when `Z` is. -/
instance (Z : C2Space) [Z.IsFibrant] : (loops.obj Z).IsFibrant :=
  ⟨isFibrant_loops (SPshFrame.PointedFibrant.out (F := C2SPsh.frame))⟩

end C2Space

end AtlasOfSpheres
