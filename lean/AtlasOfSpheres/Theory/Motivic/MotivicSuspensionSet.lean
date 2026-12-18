import AtlasOfSpheres.Theory.Motivic.MotivicStabilization
import AtlasOfSpheres.Theory.Motivic.MotivicDiscreteLoops

/-!
# The motivic homotopy sheaves of sets on maps, and their `𝔾ₘ`-suspension

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The sheaf of sets `π_{n+w,w}(X)` (`motivicPiSet`, `MotivicHomotopySet.lean`) is the sheaf of
`V ↦ π_n((Ω_{𝔾ₘ}^w R X)(V))`, for every `n ≥ 0`. This file makes it a functor of `X` and defines
the half of the stabilization that needs nothing new in degree `0`: the suspension by `𝔾ₘ`.

## The route

A map `φ : Z ⟶ W` of pointed spaces induces a map of the derived `𝔾ₘ`-loops
(`MotSpaceFtOn.gmLoopSpaceMap`, the map of the homotopy fibres `w` times) and a map of the
presheaves of sets `π_n` (`MotSpaceFtOn.piSetMap`); both are in `MotivicDiscreteLoops.lean`. For a
map `σ : E ∧ 𝔾ₘ ⟶ E'` the extension `R E ⟶ hofib (R E'(𝔾ₘ × -) ⟶ R E')` of its adjoint
(`MotSpaceFtOn.gmSuspensionLift`) is such a map, and `Ω_{𝔾ₘ}^w` of the homotopy fibre is
`Ω_{𝔾ₘ}^{w+1} R E'` by definition.

## Main definitions

* `MotSpaceFtOn.motivicPiSetPresheafMap`, `motivicPiSetMap`: `π_{n+w,w}` on maps of pointed spaces,
  on the presheaves and on the sheaves of sets, with identities and composition
  (`motivicPiSetMap_id`, `motivicPiSetMap_comp`).
* `MotSpaceFtOn.gmSuspensionSet σ n w : π_{n+w,w}(E) ⟶ π_{n+w+1,w+1}(E')`, for every `n ≥ 0`, and
  `sphereGmSuspensionSet` for the spheres, on the sheaves of sets.

## Main results

* `MotSpaceFtOn.piSetMap_id`, `piSetMap_comp`, `gmLoopSpaceMap_id`, `gmLoopSpaceMap_comp`: the two
  functorialities respect identities and composition.
* `MotSpaceFtOn.gmLoopSpacePiIso_natural`: the isomorphism
  `π_{m+1}(Ω_{𝔾ₘ}^w Z) ≅ gmLoops^[w] (π_{m+1} Z)` is natural in the fibrant space `Z`.
* `MotSpaceFtOn.gmSuspensionSet_succ`: **in positive degree the suspension of this file is the
  suspension of the presheaves of groups** (`MotSpaceFtOn.gmSuspension`,
  `MotivicStabilization.lean`) on the underlying sets, along
  `MotSpaceFtOn.motivicPiPresheafForgetIso`.

## Not formalized

The simplicial suspension `π_{n+w,w}(E) ⟶ π_{n+1+w,w}(S¹ ∧ E)` in degree `n = 0`, and with it the
stabilization and the realizations out of a sheaf of sets. It needs two things that are not in the
library:

* `π_0(Map_*(S¹, K)) ≃ π_1(K)` for a pointed Kan complex `K`, naturally in `K`. `PtSSet.loopPi`
  (`PointedPaths.lean`) is this map in the degrees `n + 1`, where the connecting map of the path
  fibration is an isomorphism of groups; TauCeti's connecting map `SSet.KanComplex.δ` exists in
  degree `0` as a map of sets, and its bijectivity for a fibration with contractible total space
  is not proved there.
* a map `hofib ((Ω W)(𝔾ₘ × -) ⟶ Ω W) ⟶ Ω hofib (W(𝔾ₘ × -) ⟶ W)` of pointed spaces, which exchanges
  the simplicial loops with the paths of the homotopy fibre. In positive degree the kernel formula
  `gmLoopSpacePiIso` stands in for it; `π_0` has no kernel formula.

## Generality

Any base scheme `S`, any pointed spaces on the smooth `S`-schemes of finite type. The maps on the
sets need no fibrancy; the comparison with the groups is for fibrant spaces, as `gmLoopSpacePiIso`
is.

## References

No source was read for this file: the constructions are those of `MotivicStabilization.lean` and
`MotivicHomotopySet.lean`, on sets.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn

/-! ### The presheaves of sets `π_n` on maps -/

/-- The map of `π_n` of the identity is the identity. -/
lemma piSetMap_id (Z : MotSpaceFtOn S) (n : ℕ) : piSetMap (𝟙 Z) n = 𝟙 _ := by
  ext V a
  exact π.map_id a

/-- The map of `π_n` of a composite is the composite of the maps. -/
lemma piSetMap_comp {Z W U : MotSpaceFtOn S} (φ : Z ⟶ W) (ψ : W ⟶ U) (n : ℕ) :
    piSetMap (φ ≫ ψ) n = piSetMap φ n ≫ piSetMap ψ n := by
  ext V a
  exact (π.map_map (φ.app V).right (PointedSSet.app_point (φ.app V) _) (ψ.app V).right
    (PointedSSet.app_point (ψ.app V) _) a).symm

/-! ### The derived `𝔾ₘ`-loops on maps -/

/-- The map of the derived `𝔾ₘ`-loops of the identity is the identity. -/
lemma gmLoopSpaceMap_id : ∀ (w : ℕ) (Z : MotSpaceFtOn S), gmLoopSpaceMap w (𝟙 Z) = 𝟙 _
  | 0, _ => rfl
  | w + 1, Z => (congrArg (gmLoopSpaceMap w) (gmHomotopyFiberMap_id Z)).trans
      (gmLoopSpaceMap_id w _)

/-- The map of the derived `𝔾ₘ`-loops of a composite is the composite of the maps. -/
lemma gmLoopSpaceMap_comp : ∀ (w : ℕ) {Z W U : MotSpaceFtOn S} (φ : Z ⟶ W) (ψ : W ⟶ U),
    gmLoopSpaceMap w (φ ≫ ψ) = gmLoopSpaceMap w φ ≫ gmLoopSpaceMap w ψ
  | 0, _, _, _, _, _ => rfl
  | w + 1, _, _, _, φ, ψ => (congrArg (gmLoopSpaceMap w) (gmHomotopyFiberMap_comp φ ψ)).trans
      (gmLoopSpaceMap_comp w _ _)

/-- The isomorphism `π_{m+1}(Ω_{𝔾ₘ}^w Z) ≅ gmLoops^[w] (π_{m+1} Z)` is natural in the fibrant
pointed space `Z`. -/
lemma gmLoopSpacePiIso_natural : ∀ (w : ℕ) {Z W : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant]
    (φ : Z ⟶ W) (m : ℕ),
    piGrpMap (gmLoopSpaceMap w φ) m ≫ (gmLoopSpacePiIso w W m).hom =
      (gmLoopSpacePiIso w Z m).hom ≫ gmLoopsIterMap w (piGrpMap φ m)
  | 0, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | w + 1, Z, W, _, _, φ, m => by
    have h := gmLoopSpacePiIso_natural w (gmHomotopyFiberMap φ) m
    change piGrpMap (gmLoopSpaceMap w (gmHomotopyFiberMap φ)) m ≫
        (gmLoopSpacePiIso w (gmHomotopyFiber W) m).hom ≫ gmLoopsIterMap w (gmFiberPiMap W m) =
      ((gmLoopSpacePiIso w (gmHomotopyFiber Z) m).hom ≫ gmLoopsIterMap w (gmFiberPiMap Z m)) ≫
        gmLoopsIterMap w (gmLoopsMap (piGrpMap φ m))
    rw [reassoc_of% h, Category.assoc, ← gmLoopsIterMap_comp, ← gmLoopsIterMap_comp,
      gmFiberPiMap_natural]

/-! ### `π_{n+w,w}` on maps of pointed spaces -/

/-- The presheaf of sets behind `π_{n+w,w}` on maps of pointed spaces. -/
def motivicPiSetPresheafMap {X Y : MotSpaceFtOn S} (f : X ⟶ Y) (n w : ℕ) :
    motivicPiSetPresheaf X n w ⟶ motivicPiSetPresheaf Y n w :=
  piSetMap (gmLoopSpaceMap w (fibrantReplacementMap f)) n

/-- `π_{n+w,w}` of the identity is the identity, on the presheaves of sets. -/
lemma motivicPiSetPresheafMap_id (X : MotSpaceFtOn S) (n w : ℕ) :
    motivicPiSetPresheafMap (𝟙 X) n w = 𝟙 _ :=
  (congrArg (fun l ↦ piSetMap (gmLoopSpaceMap w l) n) (fibrantReplacementMap_id X)).trans
    ((congrArg (fun l ↦ piSetMap l n) (gmLoopSpaceMap_id w _)).trans (piSetMap_id _ n))

/-- `π_{n+w,w}` of a composite is the composite, on the presheaves of sets. -/
lemma motivicPiSetPresheafMap_comp {X Y Z : MotSpaceFtOn S} (f : X ⟶ Y) (g : Y ⟶ Z) (n w : ℕ) :
    motivicPiSetPresheafMap (f ≫ g) n w =
      motivicPiSetPresheafMap f n w ≫ motivicPiSetPresheafMap g n w :=
  (congrArg (fun l ↦ piSetMap (gmLoopSpaceMap w l) n) (fibrantReplacementMap_comp f g)).trans
    ((congrArg (fun l ↦ piSetMap l n) (gmLoopSpaceMap_comp w _ _)).trans (piSetMap_comp _ _ n))

/-! ### The suspension by `𝔾ₘ` -/

/-- **The `𝔾ₘ`-suspension map `π_{n+w,w}(E) ⟶ π_{n+w+1,w+1}(E')`** of a map `σ : E ∧ 𝔾ₘ ⟶ E'`, on
the presheaves of sets, for every `n ≥ 0`: the map that the extension
`R E ⟶ hofib (R E'(𝔾ₘ × -) ⟶ R E')` of the adjoint of `σ` induces on `π_n` of the `w`-fold derived
`𝔾ₘ`-loops. -/
def gmSuspensionSet {E E' : MotSpaceFtOn S} (σ : E ⊗ gm S ⟶ E') (n w : ℕ) :
    motivicPiSetPresheaf E n w ⟶ motivicPiSetPresheaf E' n (w + 1) :=
  piSetMap (gmLoopSpaceMap w (gmSuspensionLift σ)) n

/-- The underlying sets of the map of `π_{n+1}` are the map of the sets `π_{n+1}`. -/
lemma piGrpForgetIso_hom_piSetMap {Z W : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant] (φ : Z ⟶ W)
    (n : ℕ) :
    Functor.whiskerRight (piGrpMap φ n) (CategoryTheory.forget GrpCat.{u}) ≫
        (SPsh.piGrpForgetIso ((forget S).obj W) W.basePoint n).hom =
      (SPsh.piGrpForgetIso ((forget S).obj Z) Z.basePoint n).hom ≫ piSetMap φ (n + 1) := by
  ext V a
  rfl

/-- The `𝔾ₘ`-suspension of the presheaves of groups, read on the homotopy groups of the derived
`𝔾ₘ`-loops: it is the map of the extension `R E ⟶ hofib (R E'(𝔾ₘ × -) ⟶ R E')`. -/
lemma gmLoopSpacePiIso_hom_gmSuspension {E E' : MotSpaceFtOn S} (σ : E ⊗ gm S ⟶ E') (n w : ℕ) :
    (gmLoopSpacePiIso w E.fibrantReplacement n).hom ≫ gmSuspension σ n w =
      piGrpMap (gmLoopSpaceMap w (gmSuspensionLift σ)) n ≫
        (gmLoopSpacePiIso (w + 1) E'.fibrantReplacement n).hom := by
  change _ ≫ gmLoopsIterMap w (piGrpMap (gmSuspensionLift σ) n ≫ gmFiberPiMap _ n) =
    _ ≫ (gmLoopSpacePiIso w (gmHomotopyFiber E'.fibrantReplacement) n).hom ≫
      gmLoopsIterMap w (gmFiberPiMap E'.fibrantReplacement n)
  rw [gmLoopsIterMap_comp, reassoc_of% gmLoopSpacePiIso_natural w (gmSuspensionLift σ) n]

/-- **In positive degree the `𝔾ₘ`-suspension on the sets is the one on the groups**: along the
identification of the underlying presheaf of sets of `π_{n+1+w,w}` (`motivicPiPresheafForgetIso`),
`gmSuspension σ n w` is `gmSuspensionSet σ (n + 1) w`.

Proof: the identification is the inverse of `gmLoopSpacePiIso`, and read through it the suspension
of the groups is the map of `π_{n+1}` of the extension `R E ⟶ hofib (R E'(𝔾ₘ × -) ⟶ R E')`
(`gmLoopSpacePiIso_hom_gmSuspension`, from the naturality of `gmLoopSpacePiIso`); the statement is
that equality on the sections, with the two inverses cancelled. -/
theorem gmSuspensionSet_succ {E E' : MotSpaceFtOn S} (σ : E ⊗ gm S ⟶ E') (n w : ℕ) :
    Functor.whiskerRight (gmSuspension σ n w) (CategoryTheory.forget GrpCat.{u}) ≫
        (motivicPiPresheafForgetIso E' n (w + 1)).hom =
      (motivicPiPresheafForgetIso E n w).hom ≫ gmSuspensionSet σ (n + 1) w := by
  ext V a
  have ha : ((gmLoopSpacePiIso w E.fibrantReplacement n).hom.app V).hom
      (((gmLoopSpacePiIso w E.fibrantReplacement n).inv.app V).hom a) = a :=
    congrArg (fun t ↦ (t.app V).hom a) (gmLoopSpacePiIso w E.fibrantReplacement n).inv_hom_id
  have hG := congrArg (fun t ↦ (t.app V).hom
    (((gmLoopSpacePiIso w E.fibrantReplacement n).inv.app V).hom a))
    (gmLoopSpacePiIso_hom_gmSuspension σ n w)
  have hb (c) : ((gmLoopSpacePiIso (w + 1) E'.fibrantReplacement n).inv.app V).hom
      (((gmLoopSpacePiIso (w + 1) E'.fibrantReplacement n).hom.app V).hom c) = c :=
    congrArg (fun t ↦ (t.app V).hom c) (gmLoopSpacePiIso (w + 1) E'.fibrantReplacement n).hom_inv_id
  exact (congrArg (fun c ↦ ((gmLoopSpacePiIso (w + 1) E'.fibrantReplacement n).inv.app V).hom c)
    ((congrArg (fun c ↦ ((gmSuspension σ n w).app V).hom c) ha).symm.trans hG)).trans (hb _)

end MotSpaceFtOn

open MotSpaceFtOn

/-- The motivic homotopy sheaf of sets `π_{n+w,w}` on maps of pointed spaces. -/
def motivicPiSetMap {X Y : MotSpaceFtOn S} (f : X ⟶ Y) (n w : ℕ) :
    motivicPiSet X n w ⟶ motivicPiSet Y n w :=
  (nisSheafify S (Type u)).map (motivicPiSetPresheafMap f n w)

/-- `π_{n+w,w}` of the identity is the identity, on the sheaves of sets. -/
lemma motivicPiSetMap_id (X : MotSpaceFtOn S) (n w : ℕ) : motivicPiSetMap (𝟙 X) n w = 𝟙 _ :=
  (congrArg (nisSheafify S (Type u)).map (motivicPiSetPresheafMap_id X n w)).trans
    ((nisSheafify S (Type u)).map_id _)

/-- `π_{n+w,w}` of a composite is the composite, on the sheaves of sets. -/
lemma motivicPiSetMap_comp {X Y Z : MotSpaceFtOn S} (f : X ⟶ Y) (g : Y ⟶ Z) (n w : ℕ) :
    motivicPiSetMap (f ≫ g) n w = motivicPiSetMap f n w ≫ motivicPiSetMap g n w :=
  (congrArg (nisSheafify S (Type u)).map (motivicPiSetPresheafMap_comp f g n w)).trans
    ((nisSheafify S (Type u)).map_comp _ _)

variable (S) in
/-- **The `𝔾ₘ`-suspension of the spheres on the homotopy sheaves of sets**:
`π_{n+w,w}(S^{d+q,q}) ⟶ π_{n+w+1,w+1}(S^{d+q+1,q+1})`, for every `n ≥ 0`. -/
def sphereGmSuspensionSet (d q n w : ℕ) :
    motivicPiSet (motSphereFt S d q) n w ⟶ motivicPiSet (motSphereFt S d (q + 1)) n (w + 1) :=
  (nisSheafify S (Type u)).map (gmSuspensionSet (sphereGmMap S d q) n w)

end AtlasOfSpheres
