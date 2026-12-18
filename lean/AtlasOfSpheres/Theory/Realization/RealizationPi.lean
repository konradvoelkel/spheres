import AtlasOfSpheres.Theory.Realization.RealizationLoops
import AtlasOfSpheres.Theory.Motivic.MotivicNaturality
import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Homotopy.SingularSetReverse

/-!
# The motivic homotopy presheaves under a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions

* `Realization.piMap`: the map `π_{n+1+w,w}(X) ⟶ π_{n+1} Map(T(-), Ω^w K)` of the motivic homotopy
  presheaves that a map of pointed spaces `X ⟶ Map(T(-), K)` induces; `𝔾ₘ`-loops go to loops
  (`Realization.loopStep`, `Realization.loopIter`).
* `Realization.piGrpToFix`: the simplicial homotopy groups of `Map(T(U), K)` to the homotopy groups
  of the fixed points of `K`, by evaluation at a fixed point of `T(U)`.

## The orientation

`piGrpToFix` is where a simplicial homotopy class becomes a class of maps of the cube, and it is the
only such place on the way of a realization map. It uses
`TopCat.toSSetPiMulEquivHomotopyGroupReverse`: TauCeti's comparison followed by the reversal
`t ↦ (1 - tₙ, …, 1 - t₀)` of the cube. This is a homomorphism in every degree, and with it the
simplicial suspension is the suspension in the last coordinate of the cube
(`Realization.piGrpToFix_pairPi`, `RealizationSuspension.lean`). Until 2026-12-18 `piGrpToFix` had
values in the opposite group, and the unstable and the stable maps left it in two different ways;
`RealizationMaps.lean` has the list.

## Generality

Any realization functor `R` on smooth schemes of finite type over a base, any pointed space `K` with
a self-map (`EqSpace`), every degree.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti


noncomputable section

namespace AtlasOfSpheres

namespace Realization

open MotSpaceFtOn

variable {S : Scheme.{u}} {R : Realization S Unit} {ε : Bool} (l : R.GmLoop ε)

/-- `𝔾ₘ`-loops of the homotopy groups of `Map(T(-), K)` go to the homotopy groups of
`Map(T(-), Ω K)`. -/
def loopStep (K : EqSpace.{u}) (n : ℕ) :
    gmLoops (piGrp (R.space K) n) ⟶ piGrp (R.space (K.loops ε)) n :=
  inv (gmFiberPiMap (R.space K) n) ≫ piGrpMap (fibreToLoops l K) n

/-- The iterated comparison: `w`-fold `𝔾ₘ`-loops go to `w`-fold loops. -/
def loopIter (n : ℕ) : (w : ℕ) → (K : EqSpace.{u}) →
    (gmLoops^[w] (piGrp (R.space K) n) ⟶ piGrp (R.space ((EqSpace.loops ε)^[w] K)) n)
  | 0, _ => 𝟙 _
  | w + 1, K => gmLoopsIterMap w (loopStep l K n) ≫ loopIter n w (K.loops ε)

/-- **The map of the motivic homotopy presheaves** `π_{n+1+w,w}(X) ⟶ π_{n+1} Map(T(-), Ω^w K)`
that a map of pointed spaces `X ⟶ Map(T(-), K)` induces. -/
def piMap {X : MotSpaceFtOn S} {K : EqSpace.{u}} (f : X ⟶ R.space K) (n w : ℕ) :
    motivicPiPresheaf X n w ⟶ piGrp (R.space ((EqSpace.loops ε)^[w] K)) n :=
  gmLoopsIterMap w (piGrpMap (fibrantReplacementLift X (R.space K) IsFibrant.out f) n) ≫
    loopIter l n w K

/-! ### Evaluation at an equivariant point -/

/-- The fixed points of a pointed space with a self-map. -/
abbrev _root_.AtlasOfSpheres.EqSpace.Fix (K : EqSpace.{u}) : TopCat.{u} :=
  TopCat.of {x : K.X // K.act x = x}

/-- The base point of the fixed points. -/
def _root_.AtlasOfSpheres.EqSpace.fixPt (K : EqSpace.{u}) : K.Fix := ⟨K.pt, K.act_pt⟩

variable (R) in
/-- The value of an equivariant map at a fixed point. -/
def evalFix (K : EqSpace.{u}) {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x) :
    R.maps K U ⟶ K.Fix :=
  TopCat.ofHom ⟨fun f ↦ ⟨f.1 (PUnit.unit, x), by
      refine (f.2 () (PUnit.unit, x)).symm.trans (congrArg f.1 (Prod.ext rfl hx))⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_eval_const _).comp continuous_subtypeVal⟩

variable (R) in
/-- **The homotopy groups of `Map(T(U), K)` go to those of the fixed points of `K`**, by evaluation
at a fixed point of `T(U)`: a homomorphism in every degree. The simplicial homotopy groups are read
on the cube by `TopCat.toSSetPiMulEquivHomotopyGroupReverse`, TauCeti's comparison followed by the
reversal of the cube; every realization map of the atlas, unstable or stable, goes through this one
identification. -/
def piGrpToFix (K : EqSpace.{u}) {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)
    (n : ℕ) :
    (piGrp (R.space K) n).obj (op U) →* HomotopyGroup (Fin (n + 1)) K.Fix K.fixPt :=
  (TopCat.toSSetPiMulEquivHomotopyGroupReverse K.Fix K.fixPt n).toMonoidHom.comp
    (SSet.KanComplex.π.mapHom (TopCat.toSSet.map (R.evalFix K x hx)) rfl)

end Realization

end AtlasOfSpheres

end
