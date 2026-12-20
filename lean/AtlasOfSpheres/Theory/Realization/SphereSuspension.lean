import AtlasOfSpheres.Theory.Realization.RealizationSuspension
import AtlasOfSpheres.Theory.Equivariant.RepSphereAssoc
import AtlasOfSpheres.Theory.Realization.SphereRealization

/-!
# The suspensions of the motivic spheres under a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions

* `Realization.spherePi`: the homotopy presheaf `π_{n+1+w,w}(S^{d+q,q})`, at a fixed point of
  `T(U)`, to `π_{n+1}` of the fixed points of the `w`-fold loops of `S^{d+qσ}`. Every realization
  map of the atlas is this homomorphism followed by a map of spaces.

## Main results

* `Realization.sphereCircleMap_sphereMap`, `Realization.sphereGmMap_sphereMap`: the maps
  `Realization.sphereMap : S^{d+q,q} ⟶ Map(T(-), S^{d+qσ})` commute with the structure maps of the
  motivic sphere spectrum.
* `Realization.spherePi_circleSuspension`: the simplicial suspension goes to the suspension in the
  last simplicial coordinate of the cube.
* `Realization.spherePi_gmSuspension`: the `𝔾ₘ`-suspension goes to the suspension by `S^σ` in the
  new loop coordinate.

## The orientation

A simplicial class is read on the cube by `TopCat.toSSetPiMulEquivHomotopyGroupReverse`: TauCeti's
comparison, precomposition with its quotient map `Iⁿ⁺¹ → Δⁿ⁺¹`, followed by the reversal
`t ↦ (1 - tₙ, …, 1 - t₀)` of the cube (`RealizationPi.lean`). With the reversal the simplicial
suspension is the product with the circle in the last coordinate of the cube, the convention of
TauCeti's suspension homomorphism, so both theorems hold without a sign and without a reversed
loop. The reversal is part of the one comparison (`Realization.piGrpToFix`) that the unstable and
the stable maps share; `RealizationMaps.lean` has the list of all identifications.

## Generality

Any realization functor with a loop in the points of `𝔾ₘ` and a map of these points to the circle
`S^σ` (`GmSphere`); the atlas uses the complex points over `ℂ` and over `ℝ`. `param`, `midParam`
and `family_map_eq` are statements about the interval and about families of based maps.

## References

None read for this file: the computations are ours.
-/

open CategoryTheory Limits Opposite MonoidalCategory TauCeti AlgebraicGeometry unitInterval
open scoped Topology.Homotopy


noncomputable section

namespace AtlasOfSpheres

/-- The loop of TauCeti's cube map `I ⟶ S¹`. -/
def circleLoop : C(I, TopCat.of (RepSphere 1 0)) := circleCube.comp ⟨fun t _ ↦ t, by fun_prop⟩

/-- The loop of the circle starts at the base point. -/
lemma circleLoop_zero : circleLoop 0 = RepSphere.pt 1 0 := circleCube_boundary _ ⟨0, Or.inl rfl⟩

/-- The loop of the circle ends at the base point. -/
lemma circleLoop_one : circleLoop 1 = RepSphere.pt 1 0 := circleCube_boundary _ ⟨0, Or.inr rfl⟩

namespace EqSpace

/-- The pairing `S¹ × S^{d+qσ} ⟶ S^{(d+1)+qσ}`, the circle last. -/
def circlePairing (c : Bool) (d q : ℕ) :
    Pairing (TopCat.of (RepSphere 1 0)) (RepSphere.pt 1 0) (rep c d q) (rep c (d + 1) q) where
  ν := (RepSphere.smash d q 1 0).comp ContinuousMap.prodSwap
  left k := (RepSphere.isSmash d q 1 0).apply_right k
  right z := (RepSphere.isSmash d q 1 0).apply_left z
  act z k := (congrArg (fun z' ↦ RepSphere.smash d q 1 0 ((rep c d q).act k, z'))
    (rep_act_zero c 1 z).symm).trans (rep_act_smash c (RepSphere.isSmash d q 1 0) k z)

end EqSpace

namespace Realization

open PtSSet EqSpace MotSpaceFtOn

variable {S : Scheme.{0}} {R : Realization S Unit} {ε : Bool} {l : R.GmLoop ε} {c : Bool}
  (G : GmSphere l c)

/-- **The maps of the motivic spheres commute with the simplicial structure maps.** -/
lemma sphereCircleMap_sphereMap (d q : ℕ) :
    sphereCircleMap S d q ≫ sphereMap G (d + 1) q =
      MotSpaceFtOn.circle S ◁ sphereMap G d q ≫
        (Functor.const _).map (circleTop circleLoop circleLoop_zero circleLoop_one) ▷ _ ≫
          R.spacePair₁ (circlePairing c d q) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  apply PointedSSet.tensor_ext
  intro n t y
  obtain ⟨⟨s, g⟩, rfl⟩ := PointedSSet.smashMk_surjective y
  apply ((R.maps (rep c (d + 1) q) V.unop).toSSetObjEquiv n).injective
  ext w x
  exact RepSphere.sphereSmash_smash_circle _ _ _

/-! ### The `𝔾ₘ`-suspension -/

/-- The point of `𝔾ₘ` of the tautological section. -/
lemma gmPoint_taut (V : SmFtSite S) (y : R.T.obj V.gmProdObj) :
    R.gmPoint (gmTautVertex V : (SmFtSite.toSm S).obj V.gmProdObj ⟶ gmSm S) y =
      (R.gmEquiv V y).1 := by
  have h : gmGraph (gmTautVertex V : (SmFtSite.toSm S).obj V.gmProdObj ⟶ gmSm S) ≫
      (SmFtSite.gmProd S).map ((SmFtSite.gmProj S).app V) = 𝟙 _ := by
    have w := MorphismProperty.Over.w ((SmFtSite.gmProj S).app V).hom
    refine SmFtSite.hom_ext (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gmMap_fst _ _ _ w)).trans ?_)
      exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gmMap_snd _ _ _ w)).trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      exact (Category.id_comp _).trans (Category.id_comp _).symm
  have h₁ := R.gmEquiv_natural ((SmFtSite.gmProj S).app V)
    (R.T.map (gmGraph (gmTautVertex V : (SmFtSite.toSm S).obj V.gmProdObj ⟶ gmSm S)) y)
  have h₂ := (ConcreteCategory.congr_hom (R.T.map_comp _ _) y).symm.trans
    ((congrArg (fun g ↦ R.T.map g y) h).trans (ConcreteCategory.congr_hom (R.T.map_id _) y))
  exact (congrArg Prod.fst ((congrArg (R.gmEquiv V) h₂).symm.trans h₁)).symm

/-- The parameter between `midParam` and the identity. -/
def param : C(I × I, I) where
  toFun p := ⟨(1 - (p.1 : ℝ)) * midParam p.2 + p.1 * p.2, by
    have h₁ := p.1.property.1
    have h₂ := p.1.property.2
    have h₃ := (midParam p.2).property.1
    have h₄ := (midParam p.2).property.2
    have h₅ := p.2.property.1
    have h₆ := p.2.property.2
    constructor <;> nlinarith [mul_nonneg h₁ h₅, mul_nonneg (sub_nonneg.2 h₂) h₃,
      mul_nonneg h₁ (sub_nonneg.2 h₆), mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₄)]⟩

/-- `midParam` sends `0` to `0`. -/
lemma midParam_zero : midParam 0 = 0 := by
  apply Subtype.ext
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((0 : I) : ℝ) - 1) : I) : ℝ) = 0
  rw [Set.coe_projIcc]
  norm_num

/-- `midParam` sends `1` to `1`. -/
lemma midParam_one : midParam 1 = 1 := by
  apply Subtype.ext
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((1 : I) : ℝ) - 1) : I) : ℝ) = 1
  rw [Set.coe_projIcc]
  norm_num

/-- Away from the middle third, `midParam` is constant at an end point of the interval. -/
lemma midParam_of_lt {t : I} (ht : 1 / 6 < midDist t) : midParam t = 0 ∨ midParam t = 1 := by
  rcases lt_abs.1 ht with h | h
  · exact Or.inr (Set.projIcc_of_right_le zero_le_one (by linarith))
  · exact Or.inl (Set.projIcc_of_le_left zero_le_one (by linarith))

/-- `param (r, t)` is the convex combination `(1 - r) · midParam t + r · t`. -/
lemma param_apply (r t : I) :
    (param (r, t) : ℝ) = (1 - (r : ℝ)) * midParam t + r * t := rfl

/-- Every stage of the homotopy `param` fixes `0`. -/
lemma param_zero (r : I) : param (r, 0) = 0 :=
  Subtype.ext (by rw [param_apply, midParam_zero]; simp)

/-- Every stage of the homotopy `param` fixes `1`. -/
lemma param_one (r : I) : param (r, 1) = 1 :=
  Subtype.ext (by rw [param_apply, midParam_one]; simp)

/-- At `r = 0` the homotopy `param` is `midParam`. -/
lemma param_left (t : I) : param (0, t) = midParam t :=
  Subtype.ext (by rw [param_apply]; simp)

/-- At `r = 1` the homotopy `param` is the identity. -/
lemma param_right (t : I) : param (1, t) = t :=
  Subtype.ext (by rw [param_apply]; simp)

/-- Every stage of the homotopy `param` commutes with the reflection `flip ε`. -/
lemma param_flip (r t : I) : param (r, flip ε t) = flip ε (param (r, t)) := by
  apply Subtype.ext
  rw [param_apply, midParam_flip]
  cases ε
  · rfl
  · change (1 - (r : ℝ)) * (1 - (midParam t : ℝ)) + r * (1 - t) = 1 - (param (r, t) : ℝ)
    rw [param_apply]
    ring

include G in
/-- The loop of the sphere is compatible with the self-maps. -/
lemma repCube_flip (t : I) : repCube 1 (fun _ ↦ flip ε t) =
    (rep c 0 1).act (repCube 1 fun _ ↦ t) := by
  rw [← G.g_loop, ← l.act_e, G.g_act, G.g_loop]

-- The option stays: `RepSphere` is a `def` (`Theory/Equivariant/Equivariant.lean` says why), so its
-- topology is found only by unfolding it, and without the option `fun_prop` cannot see that
-- `RepSphere.smash` is continuous on `rep c d q`.
set_option backward.isDefEq.respectTransparency.types false in
/-- The family of maps `S^{d+qσ} ⟶ Ω S^{d+(q+1)σ}`, `x ↦ (t ↦ x ∧ t)`, with the parameter of the
loop from `midParam` to the identity. -/
def gmFamily (d q : ℕ) : Family (TopCat.of I) (rep c d q) ((rep c d (q + 1)).loops ε) where
  ν := ⟨fun p ↦ ⟨⟨fun t ↦ RepSphere.smash d q 0 1 (p.2, repCube 1 fun _ ↦ param (p.1, t)),
      by fun_prop⟩, by
      rw [ContinuousMap.coe_mk, param_zero, repCube_boundary 1 _ ⟨0, Or.inl rfl⟩]
      exact (RepSphere.isSmash d q 0 1).apply_right p.2, by
      rw [ContinuousMap.coe_mk, param_one, repCube_boundary 1 _ ⟨0, Or.inr rfl⟩]
      exact (RepSphere.isSmash d q 0 1).apply_right p.2⟩, by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (RepSphere.smash d q 0 1).continuous.comp (by fun_prop)⟩
  right r := Subtype.ext (ContinuousMap.ext fun t ↦ (RepSphere.isSmash d q 0 1).apply_left _)
  act r k := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change RepSphere.smash d q 0 1 ((rep c d q).act k, repCube 1 fun _ ↦ param (r, t)) =
      (rep c d (q + 1)).act (RepSphere.smash d q 0 1 (k, repCube 1 fun _ ↦ param (r, flip ε t)))
    rw [param_flip, repCube_flip G]
    refine Eq.trans ?_ (rep_act_smash c (RepSphere.isSmash d q 0 1) _ _)
    rw [← repCube_flip G, ← repCube_flip G, flip_flip])

/-- The path of a point of the homotopy fibre that comes from a map on `𝔾ₘ × V` is constant. -/
lemma fibrePath_lift {A : MotSpaceFtOn S} {K : EqSpace.{0}} (g : A ⟶ (gmShift S).obj (R.space K))
    (hg : g ≫ gmRestrict (R.space K) = 0) (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (y : (A.obj V).right.obj n) (w) (t : I) :
    pathVal (((gmHomotopyFiberLift g hg).app V).right ≫ fibrePath K V) n y w t =
      R.mapsPt K V.unop := by
  have h : gmHomotopyFiberLift g hg ≫ gmHomotopyFiberPath (R.space K) = 0 :=
    pullback.lift_fst _ _ _
  have h' : ((gmHomotopyFiberPath (R.space K)).app V).right.app n
      (((gmHomotopyFiberLift g hg).app V).right.app n y) =
        (paths (sing (R.maps K V.unop) (R.mapsPt K V.unop))).point n :=
    (congrArg (fun g : A ⟶ (mapsFrom interval).obj (R.space K) ↦ (g.app V).right.app n y) h).trans
      (zero_app_apply n y)
  exact (congrArg (fun p ↦ pathVal (pathTop (R.maps K V.unop) (R.mapsPt K V.unop)) n p w t)
    h').trans
    (pathTop_point (R.maps K V.unop) (R.mapsPt K V.unop) _ w t)

/-- The map of the simplicial homotopy fibre into the values on `𝔾ₘ × V`, composed with the lift of
a map `g` that vanishes on the restriction to `V`, is `g`. -/
lemma fibreMap_lift {A : MotSpaceFtOn S} {K : EqSpace.{0}} (g : A ⟶ (gmShift S).obj (R.space K))
    (hg : g ≫ gmRestrict (R.space K) = 0) (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (y : (A.obj V).right.obj n) :
    (fibreMap (R := R) K V).app n (((gmHomotopyFiberLift g hg).app V).right.app n y) =
      (g.app V).right.app n y :=
  congrArg (fun g : A ⟶ (gmShift S).obj (R.space K) ↦ (g.app V).right.app n y)
    (gmHomotopyFiberLift_π g hg)

/-- The adjoint of the structure map, at a point of `𝔾ₘ × V`. -/
lemma gmAdjoint_sphereMap_apply (d q : ℕ) (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (s : (sphere d).right.obj n)
    (g : ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V)).right.obj n) (w)
    (u : PUnit.{1}) (z : R.T.obj V.unop.gmProdObj) :
    ((R.maps (rep c d (q + 1)) V.unop.gmProdObj).toSSetObjEquiv n
      (((gmAdjoint (sphereGmMap S d q ≫ sphereMap G d (q + 1))).app V).right.app n
        (PointedSSet.smashMk s g)) w).val (u, z) =
      RepSphere.smash d q 0 1 (((R.maps (rep c d q) V.unop).toSSetObjEquiv n
        (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).val
          (u, (R.gmEquiv V.unop z).2), G.g (R.gmEquiv V.unop z).1) := by
  have h := congrArg (fun m : (motSphereFt S d q).obj V ⟶ (R.space (rep c d q)).obj
      (op V.unop.gmProdObj) ↦ ((R.maps (rep c d q) V.unop.gmProdObj).toSSetObjEquiv n
        (m.right.app n (PointedSSet.smashMk s g)) w).val (u, z))
    ((sphereMap G d q).naturality ((SmFtSite.gmProj S).app V.unop).op)
  have h' : _ = ((R.maps (rep c d q) V.unop).toSSetObjEquiv n
        (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).val
          (u, (R.gmEquiv V.unop z).2) :=
    h.trans (congrArg (fun y ↦ ((R.maps (rep c d q) V.unop).toSSetObjEquiv n
        (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).val (u, y))
          (R.gmEquiv_proj V.unop z))
  rw [← h', ← gmPoint_taut]
  exact RepSphere.sphereSmash_smash_sign _ _ _

-- The option stays for the same reason as at `gmFamily`: without it `rw` cannot match
-- `RepSphere.smash` through the `def` `RepSphere`.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The maps of the motivic spheres commute with the `𝔾ₘ`-structure maps**: the loop of the
adjoint is the family of suspensions at the parameter `midParam`. -/
lemma sphereGmMap_sphereMap (d q : ℕ) :
    gmHomotopyFiberLift (gmAdjoint (sphereGmMap S d q ≫ sphereMap G d (q + 1)))
        (gmAdjoint_gmRestrict _) ≫ fibreToLoops l (rep c d (q + 1)) =
      sphereMap G d q ≫ R.spaceMap (gmFamily G d q) (0 : I) := by
  ext V : 3
  apply loops_hom_ext
  intro n y w x t
  refine (fibreToLoopsApp_apply l _ V n _ w x t).trans ?_
  obtain ⟨⟨s, g⟩, rfl⟩ := PointedSSet.smashMk_surjective y
  refine Eq.trans (b := RepSphere.smash d q 0 1 (((R.maps (rep c d q) V.unop).toSSetObjEquiv n
    (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).val x,
      repCube 1 fun _ ↦ midParam t)) ?_ ?_
  · unfold loopVal
    split_ifs with ht
    · refine (congrArg
        (fun m ↦ ((R.maps (rep c d (q + 1)) V.unop.gmProdObj).toSSetObjEquiv n m w).val
        (x.1, (R.gmEquiv V.unop).symm (l.e (midParam t), x.2)))
          (fibreMap_lift _ _ V n _)).trans ?_
      refine (gmAdjoint_sphereMap_apply G d q V n s g w _ _).trans ?_
      rw [Homeomorph.apply_symm_apply]
      exact congrArg (fun r ↦ RepSphere.smash d q 0 1 (_, r)) (G.g_loop _)
    · have hm := midParam_of_lt (not_le.1 ht)
      have hp : repCube 1 (fun _ ↦ midParam t) = RepSphere.pt 0 1 :=
        repCube_boundary 1 _ ⟨0, hm⟩
      rw [hp, (RepSphere.isSmash d q 0 1).apply_right]
      exact congrArg (fun m : R.maps (rep c d (q + 1)) V.unop ↦ m.val x)
        (fibrePath_lift _ _ V n _ w _)
  · exact congrArg (fun r ↦ RepSphere.smash d q 0 1 (_, repCube 1 fun _ ↦ r)) (param_left t).symm

/-! ### The suspensions on the fixed points of the iterated loops -/

section Fix

variable {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- **The homotopy presheaves of a motivic sphere, at a fixed point, go to the homotopy groups of
the fixed points of the iterated loops of the representation sphere**: the map of the motivic
sphere to `Map(T(-), S^{d+qσ})` on homotopy presheaves (`piMap`), evaluated at the fixed point
(`piGrpToFix`). A homomorphism in every degree; the unstable and the stable realization maps of the
atlas are both built on it. -/
def spherePi (d q n w : ℕ) : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U) →*
    HomotopyGroup (Fin (n + 1)) ((loops ε)^[w] (rep c d q)).Fix ((loops ε)^[w] (rep c d q)).fixPt :=
  (R.piGrpToFix _ x hx n).comp ((piMap l (sphereMap G d q) n w).app (op U)).hom

/-- **The simplicial suspension of the motivic spheres** goes to the suspension in the last
simplicial coordinate: the class of `γ` goes to the class of `(t, s) ↦ γ t ∧ κ s`, with `κ`
TauCeti's cube map `I ⟶ S¹`. -/
theorem spherePi_circleSuspension (d q n w : ℕ)
    (a : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U)) :
    spherePi G x hx (d + 1) q (n + 1) w
        (((circleSuspension (sphereCircleMap S d q) n w).app (op U)).hom a) =
      HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom
        (m₀ := ((loops ε)^[w] (rep c d q)).fixPt) (m₀' := ((loops ε)^[w] (rep c (d + 1) q)).fixPt)
        ((circlePairing c d q).loopsIter ε w).fix
        (fun k ↦ Subtype.ext (((circlePairing c d q).loopsIter ε w).left k.val))
        ((circlePairing c d q).loopsIter ε w).fix_pt circleCube circleCube_boundary
        (spherePi G x hx d q n w a)) := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (circleSuspension_piMap l (sphereMap G d q)
    (sphereMap G (d + 1) q) (circlePairing c d q) circleLoop circleLoop_zero circleLoop_one _
      (sphereCircleMap_sphereMap G d q) n w)
  refine (congrArg (R.piGrpToFix _ x hx (n + 1)) h).trans ?_
  refine piGrpToFix_pairPi x hx _ circleLoop circleLoop_zero circleLoop_one circleCube
    circleCube_boundary (fun s ↦ congrArg circleCube (funext fun i ↦ ?_)) n _
  rw [Subsingleton.elim i 0]
  rfl

/-- Homotopic members of a family induce the same map of homotopy groups. -/
lemma family_map_eq {K K' : EqSpace.{0}} (Φ : Family (TopCat.of I) K K') (n : ℕ)
    (b : HomotopyGroup (Fin (n + 1)) K.Fix K.fixPt) :
    HomotopyGroup.map (Φ.fix.comp ⟨fun k ↦ ((0 : I), k), by fun_prop⟩) (Φ.fix_pt _) b =
      HomotopyGroup.map (Φ.fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩) (Φ.fix_pt _) b := by
  induction b using Quotient.inductionOn with | h γ
  refine Quotient.sound ⟨{ toFun := fun p ↦ Φ.fix (p.1, γ p.2)
                           continuous_toFun := by fun_prop
                           map_zero_left := fun t ↦ rfl
                           map_one_left := fun t ↦ rfl
                           prop' := fun r t ht ↦ ?_ }⟩
  have h := GenLoop.boundary γ t ht
  refine (congrArg (fun k ↦ Φ.fix (r, k)) h).trans ((Φ.fix_pt r).trans ?_)
  exact ((congrArg (fun k ↦ Φ.fix ((0 : I), k)) h).trans (Φ.fix_pt _)).symm

/-- **The `𝔾ₘ`-suspension of the motivic spheres** goes to the suspension by `S^σ` in the new loop
coordinate: a point `x` of the `w`-fold loops goes to the loop `t ↦ x ∧ κ t`, with `κ` TauCeti's
cube map `I ⟶ S^σ`. -/
theorem spherePi_gmSuspension (d q n w : ℕ)
    (a : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U)) :
    spherePi G x hx d (q + 1) n (w + 1)
        (((gmSuspension (sphereGmMap S d q) n w).app (op U)).hom a) =
      HomotopyGroup.map (x := ((loops ε)^[w] (rep c d q)).fixPt)
        (y := ((loops ε)^[w + 1] (rep c d (q + 1))).fixPt)
        (((gmFamily G d q).loopsIter ε w).fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
        (((gmFamily G d q).loopsIter ε w).fix_pt _) (spherePi G x hx d q n w a) := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (gmSuspension_piMap l (sphereMap G d q)
    (sphereMap G d (q + 1)) (gmFamily G d q) (0 : I) _ (sphereGmMap_sphereMap G d q) n w)
  refine (congrArg (R.piGrpToFix _ x hx n) h).trans ?_
  refine (piGrpToFix_spaceMap x hx _ _ n _).trans ?_
  exact family_map_eq _ n _

end Fix

end Realization

end AtlasOfSpheres

end
