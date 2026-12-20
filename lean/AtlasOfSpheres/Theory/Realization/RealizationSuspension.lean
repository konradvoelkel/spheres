import AtlasOfSpheres.Theory.Realization.RealizationPairing
import AtlasOfSpheres.Theory.Motivic.MotivicStabilization

/-!
# The two motivic suspensions under a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The simplicial suspension and the `𝔾ₘ`-suspension of the motivic homotopy presheaves, carried to
the mapping presheaves of a realization functor (`circleSuspension_piMap`, `gmSuspension_piMap`),
and their values at a fixed point of the realization of the base: a map of the targets acts on
classes of the cube (`piGrpToFix_spaceMap`), the suspension along a loop of a pairing is the product
with that loop in the last coordinate of the cube (`piGrpToFix_pairPi`), with no sign.

## Main results

* `circleSuspension_piMap`: the simplicial suspension of the motivic homotopy presheaves goes to
  the suspension map of the pairing `S¹ × K ⟶ K'`.
* `gmSuspension_piMap`: the `𝔾ₘ`-suspension goes to a map to the loops of the target.
* `piGrpToFix_spaceMap`, `piGrpToFix_pairPi`: the values at a fixed point, on classes of cubes.

## Generality

Any realization functor over any base scheme, any pairing and any family of based maps of pointed
spaces with a based self-map, any fixed point. The spheres enter in `SphereSuspension.lean` only.

## References

None read for this file: the computations on cubes are ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry TauCeti unitInterval
open scoped Topology.Homotopy


noncomputable section

namespace AtlasOfSpheres

namespace Realization

open MotSpaceFtOn PtSSet EqSpace CatAux

variable {S : Scheme.{u}} {R : Realization S Unit}

/-! ### Maps of the targets -/

section SpaceMap

variable {A : TopCat.{u}} {K K' : EqSpace.{u}} (Φ : Family A K K') (a : A)

variable (R) in
/-- The map of mapping presheaves of a member of a family of based maps. -/
def spaceMap : R.space K ⟶ R.space K' where
  app V := singMap (TopCat.ofHom ((R.mapsPair₁ Φ V.unop).comp ⟨fun f ↦ (a, f), by fun_prop⟩))
    (R.mapsPair₁_right Φ V.unop a)
  naturality V V' f := by
    ext : 1
    rfl

variable {ε : Bool} (l : R.GmLoop ε)

/-- The map of homotopy fibres of `φ` commutes with the paths of the homotopy fibres. -/
lemma gmHomotopyFiberMap_path {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) :
    gmHomotopyFiberMap φ ≫ gmHomotopyFiberPath W =
      gmHomotopyFiberPath Z ≫ (mapsFrom interval).map φ :=
  pullback.lift_fst _ _ _

/-- The map of a member of a family on the spaces of equivariant maps. -/
def mapsHom (U : SmFtSite S) : R.maps K U ⟶ R.maps K' U :=
  TopCat.ofHom ((R.mapsPair₁ Φ U).comp ⟨fun f ↦ (a, f), by fun_prop⟩)

/-- The paths of the points of the simplicial homotopy fibre are natural in the family `Φ` at `a`.
-/
lemma fibrePath_spaceMap (V : (SmFtSite S)ᵒᵖ) :
    ((gmHomotopyFiberMap (R.spaceMap Φ a)).app V).right ≫ fibrePath K' V =
      fibrePath K V ≫ TopCat.toSSet.map (PtSSet.pathSpaceMap (mapsHom Φ a V.unop)) := by
  refine Eq.trans ?_ ((congrArg (((gmHomotopyFiberPath (R.space K)).app V).right ≫ ·)
    (pathTop_natural (mapsHom Φ a V.unop) (R.mapsPair₁_right Φ V.unop a))).trans
      (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ pathTop (R.maps K' V.unop) (R.mapsPt K' V.unop)) ?_
  exact congrArg (fun t ↦ (t.app V).right) (gmHomotopyFiberMap_path (R.spaceMap Φ a))

/-- The maps on `𝔾ₘ × V` of the points of the simplicial homotopy fibre are natural in the family
`Φ` at `a`. -/
lemma fibreMap_spaceMap (V : (SmFtSite S)ᵒᵖ) :
    ((gmHomotopyFiberMap (R.spaceMap Φ a)).app V).right ≫ fibreMap K' V =
      fibreMap K V ≫ TopCat.toSSet.map (mapsHom Φ a _) :=
  congrArg (fun t ↦ (t.app V).right) (gmHomotopyFiberMap_π (R.spaceMap Φ a))

/-- The loop of a path and a map on `𝔾ₘ × U` is natural in the family `Φ` at `a`. -/
lemma loopVal_spaceMap (U : SmFtSite S) (p : C(I, R.maps K U))
    (m : R.maps K ((SmFtSite.gmProd S).obj U)) (x : PUnit.{u + 1} × R.T.obj U) (t : I) :
    loopVal l K' U (PtSSet.pathSpaceMap (mapsHom Φ a U) p) (mapsHom Φ a _ m) x t =
      Φ.ν (a, loopVal l K U p m x t) := by
  unfold loopVal
  split_ifs <;> rfl

/-- The loop map of the homotopy fibre is natural in the family `Φ` at `a`. -/
lemma fibreToLoops_spaceMap :
    gmHomotopyFiberMap (R.spaceMap Φ a) ≫ fibreToLoops l K' =
      fibreToLoops l K ≫ R.spaceMap (Φ.loops ε) a := by
  ext V : 3
  apply loops_hom_ext
  intro n z w x t
  have h₁ := congrArg (fun g ↦ g.app n z) (fibrePath_spaceMap (R := R) Φ a V)
  have h₂ := congrArg (fun g ↦ g.app n z) (fibreMap_spaceMap (R := R) Φ a V)
  refine (fibreToLoopsApp_apply l K' V n _ w x t).trans ?_
  refine (congrArg₂ (fun p m ↦ loopVal l K' V.unop ((SSet.pathSpace _).toSSetObjEquiv n p w)
    (TopCat.toSSetObjEquiv (R.maps K' _) n m w) x t) h₁ h₂).trans ?_
  refine (loopVal_spaceMap Φ a l V.unop _ _ x t).trans ?_
  exact congrArg (fun k ↦ Φ.ν (a, k)) (fibreToLoopsApp_apply l K V n z w x t).symm

/-- `loopStep` is natural in the target. -/
lemma gmLoopsMap_spaceMap_loopStep (n : ℕ) :
    gmLoopsMap (piGrpMap (R.spaceMap Φ a) n) ≫ loopStep l K' n =
      loopStep l K n ≫ piGrpMap (R.spaceMap (Φ.loops ε) a) n := by
  have hq : Epi (gmFiberPiMap (R.space K) n) := inferInstance
  refine hq.left_cancellation _ _ ?_
  have e₁ (K : EqSpace.{u}) : gmFiberPiMap (R.space K) n ≫ loopStep l K n =
      piGrpMap (fibreToLoops l K) n := IsIso.hom_inv_id_assoc _ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ loopStep l K' n) (gmFiberPiMap_natural (R.spaceMap Φ a) n).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e₁ K')).trans ?_)
  refine (piGrpMap_comp _ _ n).symm.trans ?_
  refine (congrArg (fun φ ↦ piGrpMap φ n) (fibreToLoops_spaceMap Φ a l)).trans ?_
  refine (piGrpMap_comp _ _ n).trans ?_
  exact (congrArg (· ≫ piGrpMap (R.spaceMap (Φ.loops ε) a) n) (e₁ K)).symm.trans
    (Category.assoc _ _ _)

/-- `loopIter` is natural in the target. -/
lemma gmLoopsIterMap_spaceMap_loopIter (n : ℕ) : ∀ (w : ℕ) {K K' : EqSpace.{u}}
    (Φ : Family A K K'),
    gmLoopsIterMap w (piGrpMap (R.spaceMap Φ a) n) ≫ loopIter l n w K' =
      loopIter l n w K ≫ piGrpMap (R.spaceMap (Φ.loopsIter ε w) a) n
  | 0, _, _, Φ => (Category.comp_id _).trans (Category.id_comp _).symm
  | w + 1, K, K', Φ => by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ loopIter l n w (K'.loops ε))
      ((gmLoopsIterMap_comp w _ _).symm.trans ((congrArg (gmLoopsIterMap w)
        (gmLoopsMap_spaceMap_loopStep Φ a l n)).trans (gmLoopsIterMap_comp w _ _)))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (gmLoopsIterMap w (loopStep l K n) ≫ ·)
      (gmLoopsIterMap_spaceMap_loopIter n w (Φ.loops ε))).trans ?_
    exact (Category.assoc _ _ _).symm

end SpaceMap

/-! ### The two suspensions -/

section Suspensions

variable {ε : Bool} (l : R.GmLoop ε) {X X' : MotSpaceFtOn S} {K K' : EqSpace.{u}}
  (f : X ⟶ R.space K) (f' : X' ⟶ R.space K')

/-- The extension of a map to a mapping presheaf to the fibrant replacement. -/
abbrev extend (f : X ⟶ R.space K) : X.fibrantReplacement ⟶ R.space K :=
  fibrantReplacementLift X (R.space K) IsFibrant.out f

/-- The extension to the fibrant replacement restricts to `f`. -/
lemma toFibrantReplacement_extend : X.toFibrantReplacement ≫ extend f = f :=
  toFibrantReplacement_lift _ _ _ _

/-- **The simplicial suspension under a realization functor** is the suspension map of the pairing
with the circle. -/
theorem circleSuspension_piMap {C : TopCat.{u}} {c₀ : C} (P : Pairing C c₀ K K') (κ : C(I, C))
    (h₀ : κ 0 = c₀) (h₁ : κ 1 = c₀) (ς : circle S ⊗ X ⟶ X')
    (h : ς ≫ f' = circle S ◁ f ≫ (Functor.const _).map (circleTop κ h₀ h₁) ▷ _ ≫ R.spacePair₁ P)
    (n w : ℕ) :
    circleSuspension ς n w ≫ piMap l f' (n + 1) w =
      piMap l f n w ≫ R.pairPi (P.loopsIter ε w) κ h₀ h₁ n := by
  have e : (piGrpMap (circleSuspensionLift ς) n ≫ loopsPiMap X'.fibrantReplacement n) ≫
      piGrpMap (extend f') (n + 1) = piGrpMap (extend f) n ≫ R.pairPi P κ h₀ h₁ n := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (loopsPiMap_natural (extend f') n).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ loopsPiMap (R.space K') n) ?_
    refine (piGrpMap_comp _ _ n).symm.trans (Eq.trans ?_ (piGrpMap_comp _ _ n))
    refine piGrpMap_eq_of_toFibrantReplacement_comp_eq _ _ ?_ n
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (loops S).map (extend f'))
      (toFibrantReplacement_circleSuspensionLift ς)).trans ?_
    refine (curryConst_comp _ _ _).symm.trans ?_
    refine (congrArg (curryConst _) ((Category.assoc _ _ _).trans
      ((congrArg (ς ≫ ·) (toFibrantReplacement_extend f')).trans h))).trans ?_
    refine (whiskerLeft_comp_curryConst _ f _).trans ?_
    exact (congrArg (· ≫ R.spaceAdj P κ h₀ h₁) (toFibrantReplacement_extend f)).symm.trans
      (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ loopIter l (n + 1) w K') ((gmLoopsIterMap_comp w _ _).symm.trans
    ((congrArg (gmLoopsIterMap w) e).trans (gmLoopsIterMap_comp w _ _)))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (gmLoopsIterMap_pairPi_loopIter l κ h₀ h₁ n w P)

/-- **The `𝔾ₘ`-suspension under a realization functor**: a map to the loops of the target. -/
theorem gmSuspension_piMap {A : TopCat.{u}} (Φ : Family A K (K'.loops ε)) (a : A)
    (ς : X ⊗ gm S ⟶ X')
    (h : gmHomotopyFiberLift (gmAdjoint (ς ≫ f')) (gmAdjoint_gmRestrict _) ≫ fibreToLoops l K' =
      f ≫ R.spaceMap Φ a) (n w : ℕ) :
    gmSuspension ς n w ≫ piMap l f' n (w + 1) =
      piMap l f n w ≫ piGrpMap (R.spaceMap (Φ.loopsIter ε w) a) n := by
  have e : (piGrpMap (gmSuspensionLift ς) n ≫ gmFiberPiMap X'.fibrantReplacement n) ≫
      gmLoopsMap (piGrpMap (extend f') n) ≫ loopStep l K' n =
        piGrpMap (extend f) n ≫ piGrpMap (R.spaceMap Φ a) n := by
    refine (comp_square _ _ _ _ _ _ (gmFiberPiMap_natural (extend f') n).symm).trans ?_
    refine (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans ?_
    refine (congrArg (· ≫ piGrpMap (fibreToLoops l K') n) (piGrpMap_comp _ _ n).symm).trans ?_
    refine (piGrpMap_comp _ _ n).symm.trans (Eq.trans ?_ (piGrpMap_comp _ _ n))
    refine piGrpMap_eq_of_toFibrantReplacement_comp_eq _ _ ?_ n
    refine Eq.trans ?_ (h.trans ((congrArg (· ≫ R.spaceMap Φ a)
      (toFibrantReplacement_extend f)).symm.trans (Category.assoc _ _ _)))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fibreToLoops l K') ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ gmHomotopyFiberMap (extend f'))
      (toFibrantReplacement_gmSuspensionLift ς)).trans ?_
    refine (gmHomotopyFiberLift_map _ _ _).trans ?_
    refine gmHomotopyFiberLift_congr ((gmAdjoint_comp _ _).symm.trans (congrArg gmAdjoint ?_)) _
    exact (Category.assoc _ _ _).trans (congrArg (ς ≫ ·) (toFibrantReplacement_extend f'))
  refine (congrArg (gmLoopsIterMap w _ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ loopIter l n w (K'.loops ε)) ((congrArg (gmLoopsIterMap w _ ≫ ·)
    (gmLoopsIterMap_comp w (gmLoopsMap (piGrpMap (extend f') n)) (loopStep l K' n)).symm).trans
    ((gmLoopsIterMap_comp w _ _).symm.trans
      ((congrArg (gmLoopsIterMap w) e).trans (gmLoopsIterMap_comp w _ _))))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (gmLoopsIterMap_spaceMap_loopIter a l n w Φ)

end Suspensions

/-! ### Evaluation at a fixed point -/

section Eval

variable {K K' : EqSpace.{u}} {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- The evaluation at a fixed point on cubes: the class of a map `Δⁿ⁺¹ → Map(T(U), K)`, as a
generalized loop of TauCeti's comparison, evaluated and read on the reversed cube. -/
lemma piGrpToFix_eq (K : EqSpace.{u}) (n : ℕ) (b : (piGrp (R.space K) n).obj (op U)) :
    R.piGrpToFix K x hx n b = HomotopyGroup.reverse (HomotopyGroup.map (R.evalFix K x hx).hom
      (rfl : _ = K.fixPt) (R.topPi K U n b)) :=
  (TopCat.toSSetPiMulEquivHomotopyGroupReverse_apply _).trans
    (congrArg HomotopyGroup.reverse (toSSetPiEquiv_map (R.evalFix K x hx) rfl b))

/-- The maps of the fixed points of a family preserve the base point. -/
lemma _root_.AtlasOfSpheres.EqSpace.Family.fix_pt {A : TopCat.{u}} (Φ : Family A K K') (a : A) :
    Φ.fix (a, K.fixPt) = K'.fixPt := Subtype.ext (Φ.right a)

/-- The evaluation at a fixed point is natural in the target: a member of a family of based maps
`K → K'` acts on the homotopy groups of the fixed points by the map it induces. -/
lemma piGrpToFix_spaceMap {A : TopCat.{u}} (Φ : Family A K K') (a : A) (n : ℕ)
    (b : (piGrp (R.space K) n).obj (op U)) :
    R.piGrpToFix K' x hx n (((piGrpMap (R.spaceMap Φ a) n).app (op U)).hom b) =
      HomotopyGroup.map (Φ.fix.comp ⟨fun k ↦ (a, k), by fun_prop⟩) (Φ.fix_pt a)
        (R.piGrpToFix K x hx n b) := by
  rw [piGrpToFix_eq, piGrpToFix_eq]
  refine Eq.trans (congrArg HomotopyGroup.reverse ?_) (HomotopyGroup.reverse_map _ _ _)
  refine (congrArg _ (toSSetPiEquiv_map (mapsHom Φ a U) (R.mapsPair₁_right Φ U a) b)).trans ?_
  refine (HomotopyGroup.map_comp_apply (R.evalFix K' x hx).hom rfl (mapsHom Φ a U).hom
    (R.mapsPair₁_right Φ U a) _).trans ?_
  exact (HomotopyGroup.map_comp_apply (Φ.fix.comp ⟨fun k ↦ (a, k), by fun_prop⟩)
    (Φ.fix_pt a) (R.evalFix K x hx).hom rfl _).symm

/-- **The suspension map of a pairing, evaluated at a fixed point, is the product with the loop in
the last coordinate of the cube**: for a pairing `P : C × K → K'` and a loop `κ` in `C`, a class
`[γ]` of `π_{n+1}` goes to the class of `(t, s) ↦ P (κ s, γ t)` in `π_{n+2}`. No sign and no
reversed loop appear, because `piGrpToFix` reads the simplicial classes on the reversed cube. -/
theorem piGrpToFix_pairPi {C : TopCat.{u}} {c₀ : C} (P : Pairing C c₀ K K') (κ : C(I, C))
    (h₀ : κ 0 = c₀) (h₁ : κ 1 = c₀) (κ' : C(Fin 1 → I, C))
    (hκ' : ∀ s ∈ Cube.boundary (Fin 1), κ' s = c₀) (h : ∀ s, κ' s = κ (s 0)) (n : ℕ)
    (b : (piGrp (R.space K) n).obj (op U)) :
    R.piGrpToFix K' x hx (n + 1) (((R.pairPi P κ h₀ h₁ n).app (op U)).hom b) =
      HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom (m₀ := K.fixPt) (m₀' := K'.fixPt)
        P.fix (fun k ↦ Subtype.ext (P.left k.val)) P.fix_pt κ' hκ' (R.piGrpToFix K x hx n b)) := by
  rw [piGrpToFix_eq, piGrpToFix_eq]
  refine Eq.trans (congrArg HomotopyGroup.reverse ?_)
    (reverse_firstProd _ _ _ κ h₀ h₁ κ' hκ' h n _)
  refine (congrArg _ (R.topPi_pairPi P κ h₀ h₁ U n b)).trans ?_
  exact firstProd_natural _ _ _ _ _ _ _ _ n _ _ _ _ (fun _ _ ↦ rfl) _

end Eval

end Realization

end AtlasOfSpheres

end
