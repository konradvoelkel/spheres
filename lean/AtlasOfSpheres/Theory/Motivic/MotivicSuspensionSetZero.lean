import AtlasOfSpheres.Theory.Motivic.MotivicSuspensionSet
import AtlasOfSpheres.Theory.Simplicial.PointedLoopsZero
import AtlasOfSpheres.Theory.Presheaf.SPshLoopsExchange

/-!
# The simplicial suspension on the motivic homotopy sheaves of sets in degree zero

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`MotSpaceFtOn.circleSuspension` (`MotivicStabilization.lean`) is the simplicial suspension
`π_{n+1+w,w}(E) ⟶ π_{n+2+w,w}(E')` of a map `σ : S¹ ∧ E ⟶ E'` on the presheaves of groups, through
the kernel formula `π_{m+1}(Ω_{𝔾ₘ}^w Z) ≅ gmLoopsIter w (π_{m+1} Z)`. In degree `0` there is no kernel
formula; this file builds the map on the sets `π_0` from three pieces:

* the extension `R E ⟶ Ω R E'` of the adjoint of `σ` (`MotSpaceFtOn.circleSuspensionLift`), on the
  `w`-fold derived `𝔾ₘ`-loops;
* the exchange `Ω_{𝔾ₘ}^w Ω Z ⟶ Ω Ω_{𝔾ₘ}^w Z` of the simplicial loops with the derived `𝔾ₘ`-loops
  (`MotSpaceFtOn.gmLoopSpaceLoopsExchange`), `w` times the exchange of the loops with a homotopy
  fibre (`SPshFrame.loopsExchange`, `PointedLoopsExchange.lean`);
* the bijection `π_0(Map_*(S¹, K)) ≃ π_1(K)` (`PtSSet.loopPiZero`, `PointedLoopsZero.lean`),
  objectwise and natural in the section.

## Main definitions

* `MotSpaceFtOn.gmLoopsExchange`, `gmLoopSpaceLoopsExchange`: the exchanges, maps of pointed spaces.
* `MotSpaceFtOn.loopsPiSetZeroMap W : π_0(Ω W) ⟶ π_1(W)`, on the presheaves of sets, for a fibrant
  `W`; objectwise bijective (`loopsPiSetZeroMap_bijective`).
* `MotSpaceFtOn.circleSuspensionSetZero σ w : π_{0+w,w}(E) ⟶ π_{1+w,w}(E')` on the presheaves of
  sets, and `circleSuspensionSetZeroSheaf` on the Nisnevich sheaves of sets.

## Not formalized

That in positive degree the same recipe gives `circleSuspension` on the underlying sets. The
stabilization out of the sheaves of sets that uses these maps is `motivicStabilizationSet`
(`MotivicStabilizationSet.lean`).

## Generality

Any base scheme `S`, any pointed spaces on the smooth `S`-schemes of finite type.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn
open PtSSet

/-- The exchange `hofib ((Ω Z)(𝔾ₘ × -) ⟶ Ω Z) ⟶ Ω hofib (Z(𝔾ₘ × -) ⟶ Z)` of the simplicial loops
with the homotopy fibre of the restriction along the unit section. -/
def gmLoopsExchange (Z : MotSpaceFtOn S) :
    gmHomotopyFiber ((loops S).obj Z) ⟶ (loops S).obj (gmHomotopyFiber Z) :=
  SPshFrame.loopsExchange PtSSet.circle (gmRestrict Z)

/-- The exchange `Ω_{𝔾ₘ}^w Ω Z ⟶ Ω Ω_{𝔾ₘ}^w Z` of the simplicial loops with the `w`-fold derived
`𝔾ₘ`-loops. -/
def gmLoopSpaceLoopsExchange :
    ∀ (w : ℕ) (Z : MotSpaceFtOn S), gmLoopSpace w ((loops S).obj Z) ⟶ (loops S).obj (gmLoopSpace w Z)
  | 0, _ => 𝟙 _
  | w + 1, Z => gmLoopSpaceMap w (gmLoopsExchange Z) ≫ gmLoopSpaceLoopsExchange w (gmHomotopyFiber Z)

/-- `π_0(Map_*(S¹, W(V))) ⟶ π_1(W(V))`, natural in `V`, for a fibrant `W`. -/
def loopsPiSetZeroMap (W : MotSpaceFtOn S) [W.IsFibrant] : piSet ((loops S).obj W) 0 ⟶ piSet W 1 where
  app V := TypeCat.ofHom (loopPiZero (W.obj V) circleQuotient boundaryIntervalι_circleQuotient)
  naturality V V' g := by
    ext a
    exact loopPiZero_natural (W.map g) circleQuotient boundaryIntervalι_circleQuotient a

/-- `π_0(Map_*(S¹, W(V))) ⟶ π_1(W(V))` is bijective. -/
theorem loopsPiSetZeroMap_bijective (W : MotSpaceFtOn S) [W.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    Function.Bijective ((loopsPiSetZeroMap W).app V) :=
  loopPiZero_circle_bijective (W.obj V)

/-- **The simplicial suspension map `π_{0+w,w}(E) ⟶ π_{1+w,w}(E')`** of a map `σ : S¹ ∧ E ⟶ E'`, on
the presheaves of sets: the extension `R E ⟶ Ω R E'` of the adjoint of `σ` on the `w`-fold derived
`𝔾ₘ`-loops, the exchange `Ω_{𝔾ₘ}^w Ω ⟶ Ω Ω_{𝔾ₘ}^w`, and `π_0(Ω K) ≃ π_1(K)`. -/
def circleSuspensionSetZero {E E' : MotSpaceFtOn S} (σ : circle S ⊗ E ⟶ E') (w : ℕ) :
    motivicPiSetPresheaf E 0 w ⟶ motivicPiSetPresheaf E' 1 w :=
  piSetMap (gmLoopSpaceMap w (circleSuspensionLift σ) ≫
      gmLoopSpaceLoopsExchange w E'.fibrantReplacement) 0 ≫
    loopsPiSetZeroMap (gmLoopSpace w E'.fibrantReplacement)

end MotSpaceFtOn

open MotSpaceFtOn

/-- **The simplicial suspension `π_{0+w,w}(E) ⟶ π_{1+w,w}(E')` on the homotopy sheaves of sets**, of
a map `σ : S¹ ∧ E ⟶ E'`. -/
def circleSuspensionSetZeroSheaf {E E' : MotSpaceFtOn S} (σ : circle S ⊗ E ⟶ E') (w : ℕ) :
    motivicPiSet E 0 w ⟶ motivicPiSet E' 1 w :=
  (nisSheafify S (Type u)).map (circleSuspensionSetZero σ w)

variable (S) in
/-- The simplicial suspension of the spheres on the homotopy sheaves of sets in degree `0`:
`π_{0+w,w}(S^{d+q,q}) ⟶ π_{1+w,w}(S^{d+1+q,q})`. -/
def sphereCircleSuspensionSetZero (d q w : ℕ) :
    motivicPiSet (motSphereFt S d q) 0 w ⟶ motivicPiSet (motSphereFt S (d + 1) q) 1 w :=
  circleSuspensionSetZeroSheaf (sphereCircleMap S d q) w

end AtlasOfSpheres
