import AtlasOfSpheres.RealizationLoops
import AtlasOfSpheres.MotivicNaturality
import TauCeti.AlgebraicTopology.Homotopy.SingularSet

/-!
# The motivic homotopy presheaves under a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti

set_option backward.isDefEq.respectTransparency.types false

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
  eqToHom (motivicPiPresheaf_eq X n w) ≫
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
at a fixed point of `T(U)`. The order of the products is reversed, as in TauCeti's comparison of the
simplicial with the topological homotopy groups. -/
def piGrpToFix (K : EqSpace.{u}) {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)
    (n : ℕ) :
    (piGrp (R.space K) n).obj (op U) →*
      (HomotopyGroup (Fin (n + 1)) K.Fix K.fixPt)ᵐᵒᵖ :=
  (TopCat.toSSetPiMulEquivHomotopyGroupMulOpposite K.Fix K.fixPt n).toMonoidHom.comp
    (SSet.KanComplex.π.mapHom (TopCat.toSSet.map (R.evalFix K x hx)) rfl)

end Realization

end AtlasOfSpheres

end
