import AtlasOfSpheres.MotivicLoopsPi

/-!
# The suspension map `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` of a map `S¹ ∧ E ∧ 𝔾ₘ ⟶ E'`

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

For a map `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'` of pointed spaces, the map of presheaves of groups

`motivicPiPresheaf E n w ⟶ motivicPiPresheaf E' (n + 1) (w + 1)`

(`MotSpaceFtOn.motivicSuspension`), that is `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` for `a = n + 1 + w`,
`b = w`, before sheafification: the maps the colimit defining the stable homotopy sheaves runs
along.

* `gmLoopsMap`, `gmLoopsIterMap`: the (iterated) `𝔾ₘ`-loops of a map of presheaves of groups.
* `MotSpaceFtOn.motivicPiPresheaf_eq`: the presheaf of `MotivicHomotopy.lean` is the iterated
  `𝔾ₘ`-loops of the homotopy groups of the pointed fibrant replacement (the two base points are
  equal, not definitionally).
* `MotSpaceFtOn.suspensionPiMap σ n`: `π_{n+1}` of `R E ⟶ Ω^{2,1} R E'`
  (`MotivicSuspension.lean`) followed by
  `π_{n+1}(Ω^{2,1} R E') ⟶ ker (π_{n+2} R E'(𝔾ₘ × -) ⟶ π_{n+2} R E')` (`MotivicLoopsPi.lean`).
  The suspension map is its `w`-fold `𝔾ₘ`-loops.

The map does not depend on the chosen extension `R E ⟶ Ω^{2,1} R E'`
(`MotSpaceFtOn.motivicSuspension_eq_of_lift`, `MotivicLiftUnique.lean`). Not formalized: that it
is the suspension map of the literature (it is, if the two halves in `MotivicLoopsPi.lean` are the
isomorphisms they should be).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- The `𝔾ₘ`-loops of a map of presheaves of groups. -/
def gmLoopsMap {P Q : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (φ : P ⟶ Q) : gmLoops P ⟶ gmLoops Q where
  app V := GrpCat.ofHom
    (((φ.app (op ((SmFtSite.gmProd S).obj V.unop))).hom.comp (Subgroup.subtype _)).codRestrict _
      fun x ↦ MonoidHom.mem_ker.2
        ((congrArg (fun g ↦ g.hom x.1)
          (φ.naturality ((SmFtSite.gmUnit S).app V.unop).op)).symm.trans
          ((congrArg (φ.app V).hom (MonoidHom.mem_ker.1 x.2)).trans (map_one _))))
  naturality V W f := by
    ext x
    exact Subtype.ext (congrArg (fun g ↦ g.hom x.1)
      (φ.naturality ((SmFtSite.gmProd S).map f.unop).op))

/-- The iterated `𝔾ₘ`-loops of a map of presheaves of groups. -/
def gmLoopsIterMap : ∀ (w : ℕ) {P Q : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (_ : P ⟶ Q),
    gmLoops^[w] P ⟶ gmLoops^[w] Q
  | 0, _, _, φ => φ
  | w + 1, _, _, φ => gmLoopsIterMap w (gmLoopsMap φ)

@[ext]
lemma SPsh.BasePoint.ext {Y : SPsh S} {y y' : Y.BasePoint} (h : ∀ V, y.pt V = y'.pt V) :
    y = y' := by
  cases y; cases y'
  congr
  exact funext h

/-- The base point of the pointed space of a base point. -/
lemma SPsh.BasePoint.basePoint_toPointed {Y : SPsh S} (y : Y.BasePoint) :
    y.toPointed.basePoint = y :=
  SPsh.BasePoint.ext fun _ ↦ PtSSet.const_app_zero _ _

namespace MotSpaceFtOn

/-- The presheaf behind `π_{n+1+w, w}(X)` is the iterated `𝔾ₘ`-loops of the homotopy groups of
the pointed fibrant replacement. -/
lemma motivicPiPresheaf_eq (X : MotSpaceFtOn S) (n w : ℕ) :
    motivicPiPresheaf X n w = gmLoops^[w] (piGrp X.fibrantReplacement n) :=
  congrArg (fun y ↦ gmLoops^[w] (SPsh.piGrp _ y n)) (SPsh.BasePoint.basePoint_toPointed _).symm

/-- The first step of the suspension map: `π_{n+1}(R E) ⟶ ker (π_{n+2} R E'(𝔾ₘ × -) ⟶ π_{n+2} R E')`
of a map `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'`. -/
def suspensionPiMap {E E' : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ E') (n : ℕ) :
    piGrp E.fibrantReplacement n ⟶ gmLoops (piGrp E'.fibrantReplacement (n + 1)) :=
  piGrpMap (suspensionLift σ) n ≫ loopsP1PiMap E'.fibrantReplacement n

/-- The suspension map `π_{n+1+w, w}(E) ⟶ π_{n+2+(w+1), w+1}(E')` of a map
`σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'`, on the presheaves of groups. -/
def motivicSuspension {E E' : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ E') (n w : ℕ) :
    motivicPiPresheaf E n w ⟶ motivicPiPresheaf E' (n + 1) (w + 1) :=
  eqToHom (motivicPiPresheaf_eq E n w) ≫ gmLoopsIterMap w (suspensionPiMap σ n) ≫
    eqToHom (motivicPiPresheaf_eq E' (n + 1) (w + 1)).symm

end MotSpaceFtOn
end AtlasOfSpheres
