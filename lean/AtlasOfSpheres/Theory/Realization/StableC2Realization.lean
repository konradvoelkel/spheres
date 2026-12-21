import AtlasOfSpheres.Theory.Realization.StableRealization
import AtlasOfSpheres.Theory.Equivariant.EquivariantArc

/-!
# Stable `C₂`-equivariant realization

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The map `π_{s,w}(𝟙)(ℝ) ⟶ π^{C₂}_{s,w}` (`c2StableRealization`), the atlas map
`c2_stable_realization`. Both sides are colimits over the same multiples of the regular
representation `ρ = S^{2,1}` (`stablePiStart`, `c2StableStart`). On a term the map is the map on
complex points with complex conjugation (`spherePi`), followed by the exponential law: the fixed
points of the iterated loops of `S^{d+qσ}` are the based equivariant maps `S^{bσ} → S^{d+qσ}`
(`c2Val`). The maps on the terms commute with the suspensions:

* the suspension by `S¹` goes to the trivial suspension, on the nose (`c2Val_circle`);
* the suspension by `𝔾ₘ` goes to the sign suspension (`c2Val_sign`), up to the homotopy of
  `EquivariantArc.lean` between two collapses of the cube to `S^{(b+1)σ}`.

The orientation is the one of all realization maps of the atlas (the list is in
`RealizationMaps.lean`): a term is `spherePi` followed by the exponential law, as the unstable
`c2PiHom` is, from which real realization is defined. Here the exponential law is `toBasedIdx`
(`toBased` followed by the identification of the spheres along an equality of their indices) on
the cube reindexed along an equality (`c2Val`); no statement compares a term with `c2PiHom`.

Not formalized: that it is the map of a realization functor on the stable homotopy category, and
that it commutes with the stabilizations from the unstable groups.

## Main definitions

* `c2Val`: the homotopy groups of the fixed points of the iterated loops of `S^{d+qσ}` as
  equivariant homotopy groups.
* `c2StableRealization`: the map `π_{s,w}(𝟙)(ℝ) ⟶ π^{C₂}_{s,w}`.

## Main results

* `c2Val_circle`, `c2Val_sign`, `c2Val_suspension`: the maps on the terms commute with the
  suspensions by `S¹`, by `𝔾ₘ` and by `ℙ¹`.

## Generality

The base is `Spec ℝ` and the realization the complex points with complex conjugation; the
statements on terms hold for any fixed point of the realization of a smooth real scheme.

## References

None read for this file: the construction is ours.
-/

open CategoryTheory Limits Opposite TauCeti TauCeti.SchemePointTopology AlgebraicGeometry MulAction
open scoped unitInterval


noncomputable section

namespace AtlasOfSpheres

open Realization EqSpace MotSpaceFtOn RepSphere

namespace EqSpace

/-- The value of a family on `w`-fold loops at a point of the sphere `S^{wσ}`. -/
lemma Family.sphereEval_loopsIter (ε : Bool) {C : TopCat.{0}} (w : ℕ) {K K' : EqSpace.{0}}
    (Φ : Family C K K') (y : RepSphere 0 w) (c : C) (p : ((EqSpace.loopsIter ε w) K).X) :
    sphereEval ε w K' (y, (Φ.loopsIter ε w).ν (c, p)) = Φ.ν (c, sphereEval ε w K (y, p)) := by
  by_cases hy : y = RepSphere.pt 0 w
  · rw [hy, sphereEval_pt_left, sphereEval_pt_left, Φ.right]
  · obtain ⟨s, rfl⟩ := exists_repCube_eq w y hy
    rw [sphereEval_repCube, sphereEval_repCube, Φ.cubeEval_loopsIter]

end EqSpace

section Val

variable {p q a b d n : ℕ}

/-- Fixed points of the iterated loops of `S^{d+qσ}` as based equivariant maps to `S^{p,q}`,
`d = p - q`. -/
def toBasedIdx (b : ℕ) (hp : d = p - q) : C(((EqSpace.loopsIter true b) (rep true d q)).Fix,
    BasedEquivariantMaps C₂ (RepSphere 0 b) (RepSphere.pt 0 b) (RepSphere (p - q) q)
      (RepSphere.pt (p - q) q)) where
  toFun x := ⟨(RepSphere.congr hp (rfl : q = q)).toContinuousMap.comp (toBased b d q x).val,
    (congrArg (RepSphere.congr hp (rfl : q = q)) (toBased b d q x).property.1).trans
      (RepSphere.congr_pt _ _),
    fun g y ↦ (congrArg (RepSphere.congr hp (rfl : q = q)) ((toBased b d q x).property.2 g y)).trans
      (RepSphere.congr_smul _ _ _ _)⟩
  continuous_toFun := Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp
    (continuous_subtypeVal.comp (toBased b d q).continuous)) _

/-- The based equivariant map of a fixed point of the iterated loops evaluates the loops at a point
of the sphere `S^{bσ}`. -/
lemma toBasedIdx_apply (hp : d = p - q) (x : ((EqSpace.loopsIter true b) (rep true d q)).Fix)
    (y : RepSphere 0 b) : (toBasedIdx b hp x).val y =
      RepSphere.congr hp (rfl : q = q) (sphereEval true b (rep true d q) (y, x.val)) := rfl

/-- The base point of the iterated loops goes to the constant map at the base point. -/
lemma toBasedIdx_pt (hp : d = p - q) : toBasedIdx b hp ((EqSpace.loopsIter true b) (rep true d q)).fixPt =
    BasedEquivariantMaps.const RepSphere.pt_mem_fixedPoints :=
  Subtype.ext (ContinuousMap.ext fun y ↦ (congrArg (RepSphere.congr hp (rfl : q = q))
    (sphereEval_pt_right true b (rep true d q) y)).trans (RepSphere.congr_pt _ _))

/-- A generalized loop of fixed points as a generalized loop of based equivariant maps. -/
def c2ValLoop (hp : d = p - q) (hn : n + 1 = a - b)
    (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) :
    EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints :=
  GenLoop.congr _ (finCongr hn) (GenLoop.map (toBasedIdx b hp) (toBasedIdx_pt hp) γ)

/-- The generalized loop of based equivariant maps evaluates the loop of fixed points at the
reindexed cube coordinates. -/
lemma c2ValLoop_apply (hp : d = p - q) (hn : n + 1 = a - b)
    (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) (t : Fin (a - b) → I) :
    c2ValLoop hp hn γ t = toBasedIdx b hp (γ fun i ↦ t (finCongr hn i)) :=
  (GenLoop.congr_apply _ _ t).trans (GenLoop.map_apply _ _ _ _)

/-- The homotopy groups of the fixed points of the iterated loops are the groups
`π^{C₂}_{a,b}(S^{p,q})`. -/
def c2Val (hp : d = p - q) (hn : n + 1 = a - b) [NeZero (a - b)] :
    HomotopyGroup (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt →* C2Pi p q a b :=
  (HomotopyGroup.congrMulEquiv (finCongr hn)).toMonoidHom.comp
    (HomotopyGroup.mapHom (toBasedIdx b hp) (toBasedIdx_pt hp))

/-- `c2Val` sends the class of a generalized loop to the class of its loop of based equivariant
maps. -/
lemma c2Val_mk (hp : d = p - q) (hn : n + 1 = a - b) [NeZero (a - b)]
    (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) : c2Val hp hn ⟦γ⟧ = ⟦c2ValLoop hp hn γ⟧ :=
  HomotopyGroup.congrEquiv_mk _ _

/-- **The suspension by `S¹` in the last simplicial coordinate is the trivial suspension.** -/
theorem c2Val_circle (hp : d = p - q) (hn : n + 1 = a - b) (hq : q ≤ p) (hb : b ≤ a)
    [NeZero (a - b)] [NeZero (a + 1 - b)] (hp' : d + 1 = p + 1 - q) (hn' : n + 2 = a + 1 - b)
    (x : HomotopyGroup (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) :
    c2Val (d := d + 1) (n := n + 1) (p := p + 1) (a := a + 1) hp' hn'
      (HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom
        (m₀ := ((EqSpace.loopsIter true b) (rep true d q)).fixPt)
        (m₀' := ((EqSpace.loopsIter true b) (rep true (d + 1) q)).fixPt)
        ((circlePairing true d q).loopsIter true b).fix
        (fun k ↦ Subtype.ext (((circlePairing true d q).loopsIter true b).left k.val))
        ((circlePairing true d q).loopsIter true b).fix_pt circleCube circleCube_boundary x)) =
      c2SuspensionHom p q a b hq hb (c2Val hp hn x) := by
  induction x using Quotient.inductionOn with | h γ
  refine ((congrArg (c2Val hp' hn') (HomotopyGroup.congrEquiv_mk _ _)).trans
    (c2Val_mk hp' hn' _)).trans ?_
  refine Eq.trans ?_ ((congrArg (c2Suspension p q a b hq hb) (c2Val_mk hp hn γ)).trans
    (c2Suspension_mk p q a b hq hb _)).symm
  refine congrArg (Quotient.mk _)
    (GenLoop.ext _ _ fun t ↦ Subtype.ext (ContinuousMap.ext fun y ↦ ?_))
  rw [c2SuspensionLoop_apply, c2ValLoop_apply, c2ValLoop_apply, toBasedIdx_apply, toBasedIdx_apply,
    trivSmash_apply]
  have h := Family.sphereEval_loopsIter true b (circlePairing true d q).toFamily y
    (circleCube fun j ↦ t (finCongr hn' (Fin.natAdd (n + 1) j)))
      (γ fun j ↦ t (finCongr hn' (Fin.castAdd 1 j))).val
  rw [← Pairing.loopsIter_toFamily] at h
  refine (congrArg (RepSphere.congr hp' (rfl : q = q)) h).trans ?_
  have e (j : Fin 1) : finCongr hn' (Fin.natAdd (n + 1) j) =
      finCongr (by omega : a - b + 1 = a + 1 - b) (Fin.natAdd (a - b) j) :=
    Fin.ext (congrArg (· + j.val) hn)
  simp only [e]
  subst hp
  rfl

/-- Precomposition with a based equivariant map that is equivariantly homotopic to the identity does
not change the class of a generalized loop of based equivariant maps. -/
lemma equivLoop_homotopic_of_comp {N X : Type*} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}
    {hx₀ : x₀ ∈ fixedPoints C₂ X} {w : ℕ} (θ : RepSphere 0 w → RepSphere 0 w)
    (H : C(I × RepSphere 0 w, RepSphere 0 w)) (h₀ : ∀ y, H (0, y) = θ y) (h₁ : ∀ y, H (1, y) = y)
    (hpt : ∀ u, H (u, RepSphere.pt 0 w) = RepSphere.pt 0 w)
    (hg : ∀ u (g : C₂) y, H (u, g • y) = g • H (u, y))
    (L L' : EquivLoop C₂ (RepSphere 0 w) X (RepSphere.pt 0 w) x₀ N hx₀)
    (key : ∀ t y, (L t).val y = (L' t).val (θ y)) : GenLoop.Homotopic L L' := by
  refine ⟨{ toFun := fun v ↦ ⟨⟨fun y ↦ (L' v.2).val (H (v.1, y)), by fun_prop⟩,
              (congrArg _ (hpt _)).trans (L' v.2).property.1,
              fun g y ↦ (congrArg _ (hg _ g y)).trans ((L' v.2).property.2 g _)⟩
            continuous_toFun := ?_
            map_zero_left := fun t ↦ ?_
            map_one_left := fun t ↦ ?_
            prop' := fun r t ht ↦ ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun v : (I × (N → I)) × RepSphere 0 w ↦ (L' v.1.2).val :=
      continuous_subtypeVal.comp ((map_continuous _).comp (continuous_snd.comp continuous_fst))
    exact h.eval (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  · refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    exact (congrArg _ (h₀ y)).trans (key t y).symm
  · exact Subtype.ext (ContinuousMap.ext fun y ↦ congrArg _ (h₁ y))
  · have e₁ := GenLoop.boundary L' t ht
    have e₂ := GenLoop.boundary L t ht
    refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    exact (congrArg (fun f : BasedEquivariantMaps C₂ (RepSphere 0 w) (RepSphere.pt 0 w) X x₀ ↦
      f.val (H (r, y))) e₁).trans (congrArg (fun f : BasedEquivariantMaps C₂ (RepSphere 0 w)
        (RepSphere.pt 0 w) X x₀ ↦ f.val y) e₂).symm

section Sign

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop true} (G : GmSphere l true)

/-- The suspension of a generalized loop by `S^σ` in the last loop coordinate. -/
def gmFamilyLoop (b : ℕ) (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) :
    GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true (b + 1)) (rep true d (q + 1))).Fix
      ((EqSpace.loopsIter true (b + 1)) (rep true d (q + 1))).fixPt :=
  GenLoop.map (x := ((EqSpace.loopsIter true b) (rep true d q)).fixPt)
    (y := ((EqSpace.loopsIter true (b + 1)) (rep true d (q + 1))).fixPt)
    (((gmFamily G d q).loopsIter true b).fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
    (((gmFamily G d q).loopsIter true b).fix_pt _) γ

/-- Evaluating the `S^σ`-suspension of a generalized loop on the cube smashes the value of the loop
with the cube map `I ⟶ S^σ` in the last coordinate. -/
lemma cubeEval_gmFamilyLoop (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) (t : Fin (n + 1) → I) (s : Fin (b + 1) → I) :
    cubeEval true (b + 1) (rep true d (q + 1)) (s, (gmFamilyLoop G b γ t).val) =
      RepSphere.smash d q 0 1 (cubeEval true b (rep true d q) (fun j ↦ s j.castSucc, (γ t).val),
        repCube 1 fun _ ↦ s (Fin.last b)) := by
  have h :=
    Family.cubeEval_loopsIter true b (gmFamily G d q) (fun j ↦ s j.castSucc) (1 : I) (γ t).val
  exact (congrArg (fun p ↦ loops.path p (s (Fin.last b))) h).trans
    (congrArg (fun r ↦ RepSphere.smash d q 0 1 (_, repCube 1 fun _ ↦ r)) (param_right _))

/-- The based equivariant map of the `S^σ`-suspension of a generalized loop is the smash product of
the map of the loop with the identity of `S^σ`. -/
lemma c2ValLoop_gmFamilyLoop (hp : d = p - q) (hn : n + 1 = a - b) (hp' : d = p + 1 - (q + 1))
    (hn' : n + 1 = a + 1 - (b + 1))
    (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) (t : Fin (a + 1 - (b + 1)) → I)
    (y : RepSphere 0 (b + 1)) :
    (c2ValLoop (p := p + 1) (a := a + 1) hp' hn' (gmFamilyLoop G b γ) t).val y =
      (c2SignSuspensionLoop p q a b (c2ValLoop hp hn γ) t).val (cubeCompare b y) := by
  by_cases hy : y = RepSphere.pt 0 (b + 1)
  · rw [hy, cubeCompare_pt]
    exact (c2ValLoop hp' hn' _ t).property.1.trans
      (c2SignSuspensionLoop p q a b _ t).property.1.symm
  · obtain ⟨s, rfl⟩ := exists_repCube_eq _ y hy
    rw [cubeCompare_repCube, c2SignSuspensionLoop_apply, smashRight_apply, signSmash_apply,
      c2ValLoop_apply, c2ValLoop_apply, toBasedIdx_apply, toBasedIdx_apply, sphereEval_repCube,
      sphereEval_repCube, cubeEval_gmFamilyLoop]
    subst hp
    rfl

/-- **The suspension by `S^σ` in the last loop coordinate is the sign suspension.** -/
theorem c2Val_sign (hp : d = p - q) (hn : n + 1 = a - b)
    [NeZero (a - b)] [NeZero (a + 1 - (b + 1))] (hp' : d = p + 1 - (q + 1))
    (hn' : n + 1 = a + 1 - (b + 1))
    (x : HomotopyGroup (Fin (n + 1)) ((EqSpace.loopsIter true b) (rep true d q)).Fix
      ((EqSpace.loopsIter true b) (rep true d q)).fixPt) :
    c2Val (q := q + 1) (b := b + 1) (p := p + 1) (a := a + 1) hp' hn'
      (HomotopyGroup.map (x := ((EqSpace.loopsIter true b) (rep true d q)).fixPt)
        (y := ((EqSpace.loopsIter true (b + 1)) (rep true d (q + 1))).fixPt)
        (((gmFamily G d q).loopsIter true b).fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
        (((gmFamily G d q).loopsIter true b).fix_pt _) x) =
      c2SignSuspensionHom p q a b (c2Val hp hn x) := by
  induction x using Quotient.inductionOn with | h γ
  refine (c2Val_mk hp' hn' (gmFamilyLoop G b γ)).trans ?_
  refine Eq.trans ?_ ((congrArg (c2SignSuspension p q a b) (c2Val_mk hp hn γ)).trans
    (c2SignSuspension_mk p q a b _)).symm
  obtain ⟨H, h₀, h₁, hpt, hg⟩ := exists_cubeCompare_homotopy b
  exact Quotient.sound (equivLoop_homotopic_of_comp _ H h₀ h₁ hpt hg _ _
    (c2ValLoop_gmFamilyLoop G hp hn hp' hn' γ))

end Sign

end Val

/-! ### The map of the sequences -/

section Terms

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop true} (G : GmSphere l true)
  {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- **The `ℙ¹`-suspension goes to the `ρ`-suspension.** -/
theorem c2Val_suspension {p q a b d n : ℕ} (hp : d = p - q) (hn : n + 1 = a - b) (hq : q ≤ p)
    (hb : b ≤ a) [NeZero (a - b)] [NeZero (a + 2 - (b + 1))] (hp' : d + 1 = p + 2 - (q + 1))
    (hn' : n + 2 = a + 2 - (b + 1))
    (y : (motivicPiPresheaf (motSphereFt S d q) n b).obj (op U)) :
    c2Val (d := d + 1) (n := n + 1) (p := p + 2) (q := q + 1) (a := a + 2) (b := b + 1) hp' hn'
        (spherePi G x hx (d + 1) (q + 1) (n + 1) (b + 1)
          (((motivicSuspension (sphereStructureMap S d q) n b).app (op U)).hom y)) =
      c2RhoSuspensionHom p q a b hq hb (c2Val hp hn (spherePi G x hx d q n b y)) := by
  have : NeZero (a + 1 - b) := ⟨by omega⟩
  have : NeZero (a + 1 + 1 - (b + 1)) := ⟨by omega⟩
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom y) (motivicSuspension_sphereStructureMap
    (S := S) d q n b)
  refine (congrArg (fun z ↦ c2Val (d := d + 1) (n := n + 1) (p := p + 2) (q := q + 1) (a := a + 2)
    (b := b + 1) hp' hn' (spherePi G x hx (d + 1) (q + 1) (n + 1) (b + 1) z)) h).trans ?_
  refine (congrArg _ (spherePi_gmSuspension G x hx (d + 1) q (n + 1) b _)).trans ?_
  refine (c2Val_sign G (p := p + 1) (a := a + 1) (by omega) (by omega) hp' hn' _).trans ?_
  refine congrArg (c2SignSuspensionHom (p + 1) q (a + 1) b) ?_
  refine (congrArg _ (spherePi_circleSuspension G x hx d q n b y)).trans ?_
  exact c2Val_circle hp hn hq hb _ _ _

/-- A step of the `ρ`-suspension sequence of the equivariant homotopy groups is the `ρ`-suspension
homomorphism. -/
lemma c2StableStep_apply (P Q A B : ℕ) (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (n : ℕ)
    [NeZero (A + 2 * n - (B + n))] [NeZero (A + 2 * n + 2 - (B + n + 1))]
    (z : C2Pi (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    (c2StableStep P Q A B hQ h2 n).hom (Additive.ofMul z) =
      (Additive.ofMul (c2RhoSuspensionHom (P + 2 * n) (Q + n) (A + 2 * n) (B + n) (by omega)
        (by omega) z) : Additive (C2Pi (P + 2 * n + 2) (Q + n + 1) (A + 2 * n + 2) (B + n + 1))) :=
  rfl

variable (N m w A : ℕ) (hA : m + 1 + w = A) (h2 : w + 2 ≤ A)

include hA in
/-- The index arithmetic of the `n`-th term of the sequences. -/
lemma c2Term_index (n : ℕ) : m + n + 1 = A + 2 * n - (w + n) := by omega

/-- The map on the terms of the sequences. -/
def c2Term (n : ℕ) : haveI : NeZero (A + 2 * n - (w + n)) := ⟨by omega⟩
    ((stablePiSequence S N m w).obj n).obj (op U) →*
      C2Pi (2 * N + 2 * n) (N + n) (A + 2 * n) (w + n) :=
  haveI : NeZero (A + 2 * n - (w + n)) := ⟨by omega⟩
  (c2Val (p := 2 * N + 2 * n) (a := A + 2 * n) (by omega) (c2Term_index m w A hA n)).comp
    (spherePi G x hx (N + n) (N + n) (m + n) (w + n))

/-- The maps on the terms commute with the maps of the two sequences. -/
lemma c2Term_step (n : ℕ) (y : ((stablePiSequence S N m w).obj n).obj (op U)) :
    Additive.ofMul (c2Term G x hx N m w A hA h2 (n + 1)
      ((((stablePiSequence S N m w).map (homOfLE (n.le_add_right 1))).app (op U)).hom y)) =
        ((c2StableSequence (2 * N) N A w (by omega) h2).map
          (homOfLE (n.le_add_right 1))).hom (Additive.ofMul (c2Term G x hx N m w A hA h2 n y)) := by
  rw [stablePiSequence_map_succ, c2StableSequence_map_succ]
  have : NeZero (A + 2 * n - (w + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 2 - (w + n + 1)) := ⟨by omega⟩
  have h := c2Val_suspension G x hx (p := 2 * N + 2 * n) (q := N + n) (a := A + 2 * n)
    (b := w + n) (d := N + n) (n := m + n) (by omega) (c2Term_index m w A hA n) (by omega)
      (by omega) (by omega) (by omega) y
  refine Eq.trans ?_ (c2StableStep_apply (2 * N) N A w (by omega) h2 n _).symm
  exact congrArg Additive.ofMul h

/-- The map on a term, followed by a homomorphism to an abelian group. -/
def c2TermTo (n : ℕ) {T : AddCommGrpCat.{0}}
    (f : (c2StableSequence (2 * N) N A w (by omega) h2).obj n ⟶ T) :
    ((stablePiSequence S N m w).obj n).obj (op U) →* Multiplicative T :=
  haveI : NeZero (A + 2 * n - (w + n)) := ⟨by omega⟩
  MonoidHom.mk' (fun y ↦ Multiplicative.ofAdd (f.hom (Additive.ofMul
    (c2Term G x hx N m w A hA h2 n y)))) fun y z ↦
      congrArg Multiplicative.ofAdd ((congrArg (fun z ↦ f.hom (Additive.ofMul z))
        (map_mul (c2Term G x hx N m w A hA h2 n) y z)).trans (map_add f.hom _ _))

/-- The maps on the terms followed by a cocone commute with the maps of the sequences. -/
lemma c2TermTo_step (T : Cocone (c2StableSequence (2 * N) N A w (by omega) h2)) (n : ℕ)
    (y : ((stablePiSequence S N m w).obj n).obj (op U)) :
    c2TermTo G x hx N m w A hA h2 (n + 1) (T.ι.app (n + 1))
      ((((stablePiSequence S N m w).map (homOfLE (n.le_add_right 1))).app (op U)).hom y) =
        c2TermTo G x hx N m w A hA h2 n (T.ι.app n) y := by
  refine (congrArg (fun z ↦ Multiplicative.ofAdd ((T.ι.app (n + 1)).hom z))
    (c2Term_step G x hx N m w A hA h2 n y)).trans ?_
  exact congrArg Multiplicative.ofAdd
    (ConcreteCategory.congr_hom (T.w (homOfLE (n.le_add_right 1))) _)

end Terms

/-- The degree arithmetic of the start of the stable sequence. -/
lemma c2StableStart_eq (s w : ℤ) :
    stablePiDegree s w + 1 + stablePiWeight s w = (s + 2 * stablePiStart s w).toNat := by
  have := stablePiDegree_eq s w
  omega

/-- The terms to the colimit. -/
def c2StableLeg (s w : ℤ) (n : ℕ) :
    ((stablePiSequence (Spec (.of ℝ)) (stablePiStart s w) (stablePiDegree s w)
      (stablePiWeight s w)).obj n).obj (op (ftBase (.of ℝ))) →* Multiplicative (C2StablePi s w) :=
  c2TermTo c2GmSphere (basePt .complex) (basePt_fixed _) (stablePiStart s w) (stablePiDegree s w)
    (stablePiWeight s w) _ (c2StableStart_eq s w) (c2StableStart_two_le s w) n
      ((colimit.cocone _).ι.app n)

/-- The legs to the colimit commute with the maps of the stable sequence of motivic homotopy groups.
-/
lemma c2StableLeg_step (s w : ℤ) (n : ℕ) (y) : c2StableLeg s w (n + 1)
    ((((stablePiSequence (Spec (.of ℝ)) (stablePiStart s w) (stablePiDegree s w)
      (stablePiWeight s w)).map (homOfLE (n.le_add_right 1))).app (op (ftBase (.of ℝ)))).hom y) =
        c2StableLeg s w n y :=
  c2TermTo_step c2GmSphere (basePt .complex) (basePt_fixed _) (stablePiStart s w)
    (stablePiDegree s w) (stablePiWeight s w) _ (c2StableStart_eq s w) (c2StableStart_two_le s w)
      (colimit.cocone _) n y

/-- **Stable `C₂`-equivariant realization** `π_{s,w}(𝟙)(ℝ) ⟶ π^{C₂}_{s,w}`, the atlas map
`c2_stable_realization`. -/
def c2StableRealization (s w : ℤ) :
    (baseSections (.of ℝ) AddCommGrpCat.{0}).obj (motivicStablePi (Spec (.of ℝ)) s w) →+
      C2StablePi s w :=
  colimSectionsHom (.of ℝ) _ (c2StableLeg s w) (c2StableLeg_step s w)

/-- On a term of the sequence, stable `C₂`-equivariant realization is the map on complex points with
complex conjugation. -/
theorem c2StableRealization_ι (s w : ℤ) (n : ℕ) (x) :
    c2StableRealization s w (((baseSections (.of ℝ) AddCommGrpCat.{0}).map
      (motivicStablePi.ι (Spec (.of ℝ)) s w n)).hom x) =
        (abSectionsLift (A := C2StablePi s w) (.of ℝ) _ (c2StableLeg s w n)).hom x :=
  colimSectionsHom_ι (A := C2StablePi s w) (.of ℝ) _ _ (c2StableLeg_step s w) n x

end AtlasOfSpheres

end
