import AtlasOfSpheres.Theory.Realization.RealizationSuspension
import AtlasOfSpheres.Theory.Equivariant.RepSphereAssoc
import AtlasOfSpheres.Theory.Realization.SphereRealization

/-!
# The suspensions of the motivic spheres under a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The maps `Realization.sphereMap : S^{d+q,q} ⟶ Map(T(-), S^{d+qσ})` commute with the structure maps
of the motivic sphere spectrum (`sphereCircleMap_sphereMap`, `sphereGmMap_sphereMap`). So the maps
`Realization.spherePi` of the homotopy presheaves turn the simplicial suspension into the suspension
in the last simplicial coordinate (`spherePi_circleSuspension`) and the `𝔾ₘ`-suspension into the
suspension by `S^σ` in the new loop coordinate (`spherePi_gmSuspension`).

No sign appears: `spherePi` reverses and flips the simplicial coordinates (`revOp`), an
antiautomorphism of the homotopy group that undoes the order of TauCeti's comparison of the
simplicial with the topological homotopy groups. It differs from `piGrpToFix` by the sign
`(-1)^{(n+1)(n+2)/2}` where the group is commutative.
-/

open CategoryTheory Limits Opposite MonoidalCategory TauCeti AlgebraicGeometry unitInterval
open scoped Topology.Homotopy


noncomputable section

namespace AtlasOfSpheres

/-- The loop of TauCeti's cube map `I ⟶ S¹`. -/
def circleLoop : C(I, TopCat.of (RepSphere 1 0)) := circleCube.comp ⟨fun t _ ↦ t, by fun_prop⟩

lemma circleLoop_zero : circleLoop 0 = RepSphere.pt 1 0 := circleCube_boundary _ ⟨0, Or.inl rfl⟩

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
    have h₁ := p.1.2.1
    have h₂ := p.1.2.2
    have h₃ := (midParam p.2).2.1
    have h₄ := (midParam p.2).2.2
    have h₅ := p.2.2.1
    have h₆ := p.2.2.2
    constructor <;> nlinarith [mul_nonneg h₁ h₅, mul_nonneg (sub_nonneg.2 h₂) h₃,
      mul_nonneg h₁ (sub_nonneg.2 h₆), mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₄)]⟩

lemma midParam_zero : midParam 0 = 0 := by
  apply Subtype.ext
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((0 : I) : ℝ) - 1) : I) : ℝ) = 0
  rw [Set.coe_projIcc]
  norm_num

lemma midParam_one : midParam 1 = 1 := by
  apply Subtype.ext
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * ((1 : I) : ℝ) - 1) : I) : ℝ) = 1
  rw [Set.coe_projIcc]
  norm_num

lemma midParam_of_lt {t : I} (ht : 1 / 6 < midDist t) : midParam t = 0 ∨ midParam t = 1 := by
  rcases lt_abs.1 ht with h | h
  · exact Or.inr (Set.projIcc_of_right_le zero_le_one (by linarith))
  · exact Or.inl (Set.projIcc_of_le_left zero_le_one (by linarith))

lemma param_apply (r t : I) :
    (param (r, t) : ℝ) = (1 - (r : ℝ)) * midParam t + r * t := rfl

lemma param_zero (r : I) : param (r, 0) = 0 :=
  Subtype.ext (by rw [param_apply, midParam_zero]; simp)

lemma param_one (r : I) : param (r, 1) = 1 :=
  Subtype.ext (by rw [param_apply, midParam_one]; simp)

lemma param_left (t : I) : param (0, t) = midParam t :=
  Subtype.ext (by rw [param_apply]; simp)

lemma param_right (t : I) : param (1, t) = t :=
  Subtype.ext (by rw [param_apply]; simp)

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
        (PointedSSet.smashMk s g)) w).1 (u, z) =
      RepSphere.smash d q 0 1 (((R.maps (rep c d q) V.unop).toSSetObjEquiv n
        (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).1
          (u, (R.gmEquiv V.unop z).2), G.g (R.gmEquiv V.unop z).1) := by
  have h := congrArg (fun m : (motSphereFt S d q).obj V ⟶ (R.space (rep c d q)).obj
      (op V.unop.gmProdObj) ↦ ((R.maps (rep c d q) V.unop.gmProdObj).toSSetObjEquiv n
        (m.right.app n (PointedSSet.smashMk s g)) w).1 (u, z))
    ((sphereMap G d q).naturality ((SmFtSite.gmProj S).app V.unop).op)
  have h' : _ = ((R.maps (rep c d q) V.unop).toSSetObjEquiv n
        (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).1
          (u, (R.gmEquiv V.unop z).2) :=
    h.trans (congrArg (fun y ↦ ((R.maps (rep c d q) V.unop).toSSetObjEquiv n
        (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).1 (u, y))
          (R.gmEquiv_proj V.unop z))
  rw [← h', ← gmPoint_taut]
  exact RepSphere.sphereSmash_smash_sign _ _ _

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
    (((sphereMap G d q).app V).right.app n (PointedSSet.smashMk s g)) w).1 x,
      repCube 1 fun _ ↦ midParam t)) ?_ ?_
  · unfold loopVal
    split_ifs with ht
    · refine (congrArg (fun m ↦ ((R.maps (rep c d (q + 1)) V.unop.gmProdObj).toSSetObjEquiv n m w).1
        (x.1, (R.gmEquiv V.unop).symm (l.e (midParam t), x.2)))
          (fibreMap_lift _ _ V n _)).trans ?_
      refine (gmAdjoint_sphereMap_apply G d q V n s g w _ _).trans ?_
      rw [Homeomorph.apply_symm_apply]
      exact congrArg (fun r ↦ RepSphere.smash d q 0 1 (_, r)) (G.g_loop _)
    · have hm := midParam_of_lt (not_le.1 ht)
      have hp : repCube 1 (fun _ ↦ midParam t) = RepSphere.pt 0 1 :=
        repCube_boundary 1 _ ⟨0, hm⟩
      rw [hp, (RepSphere.isSmash d q 0 1).apply_right]
      exact congrArg (fun m : R.maps (rep c d (q + 1)) V.unop ↦ m.1 x)
        (fibrePath_lift _ _ V n _ w _)
  · exact congrArg (fun r ↦ RepSphere.smash d q 0 1 (_, repCube 1 fun _ ↦ r)) (param_left t).symm

/-! ### The reversal of the simplicial coordinates -/

section Rev

variable {M : Type*} [TopologicalSpace M] {m₀ : M}

/-- The generalized loop with all coordinates flipped and in the opposite order. -/
def revLoop {n : ℕ} (γ : GenLoop (Fin n) M m₀) : GenLoop (Fin n) M m₀ :=
  ⟨γ.1.comp ⟨fun t i ↦ unitInterval.symm (t i.rev), by fun_prop⟩, by
    rintro t ⟨i, hi⟩
    refine γ.2 _ ⟨i.rev, ?_⟩
    change unitInterval.symm (t i.rev.rev) = 0 ∨ unitInterval.symm (t i.rev.rev) = 1
    rw [Fin.rev_rev]
    rcases hi with hi | hi <;> rw [hi] <;> simp⟩

lemma revLoop_apply {n : ℕ} (γ : GenLoop (Fin n) M m₀) (t : Fin n → I) :
    revLoop γ t = γ fun i ↦ unitInterval.symm (t i.rev) := rfl

lemma revLoop_homotopic {n : ℕ} {γ γ' : GenLoop (Fin n) M m₀} (h : GenLoop.Homotopic γ γ') :
    GenLoop.Homotopic (revLoop γ) (revLoop γ') := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun p ↦ H (p.1, fun i ↦ unitInterval.symm (p.2 i.rev))
            continuous_toFun := by fun_prop
            map_zero_left := fun t ↦ H.map_zero_left _
            map_one_left := fun t ↦ H.map_one_left _
            prop' := ?_ }⟩
  rintro u t ⟨i, hi⟩
  refine H.prop' u _ ⟨i.rev, ?_⟩
  change unitInterval.symm (t i.rev.rev) = 0 ∨ unitInterval.symm (t i.rev.rev) = 1
  rw [Fin.rev_rev]
  rcases hi with hi | hi <;> rw [hi] <;> simp

lemma revLoop_transAt {n : ℕ} (i : Fin n) (p q : GenLoop (Fin n) M m₀) :
    revLoop (GenLoop.transAt i.rev p q) = GenLoop.transAt i (revLoop q) (revLoop p) := by
  have hu (t : Fin n → I) (a b : I) (hab : b = unitInterval.symm a) :
      Function.update (fun j ↦ unitInterval.symm (t j.rev)) i.rev b =
        fun j ↦ unitInterval.symm (Function.update t i a j.rev) := by
    ext j
    by_cases hj : j = i.rev
    · subst hj
      simp [hab]
    · have hj' : j.rev ≠ i := fun h ↦ hj (by rw [← h, Fin.rev_rev])
      simp [Function.update_of_ne hj, Function.update_of_ne hj']
  have hb (r : GenLoop (Fin n) M m₀) (t : Fin n → I) (a : I) (ha : a = 0 ∨ a = 1) :
      r (Function.update t i.rev a) = m₀ := r.2 _ ⟨i.rev, by simpa using ha⟩
  refine GenLoop.ext _ _ fun t ↦ ?_
  rw [revLoop_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy, Fin.rev_rev, revLoop_apply,
    unitInterval.coe_symm_eq]
  rcases lt_trichotomy (t i : ℝ) (1 / 2) with h | h | h
  · rw [ite_eq_right (by linarith), ite_eq_left h.le]
    refine congrArg q (hu t _ _ (Subtype.ext ?_))
    rw [unitInterval.coe_symm_eq, Set.coe_projIcc, Set.coe_projIcc]
    have := (t i).2.1
    rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [ite_eq_left (by linarith), ite_eq_left h.le, hb p, ← hu t _ _ rfl, hb q]
    · left
      apply Subtype.ext
      rw [unitInterval.coe_symm_eq, Set.coe_projIcc, h]
      norm_num
    · right
      rw [h]
      exact Set.projIcc_of_right_le zero_le_one (by norm_num)
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
    refine congrArg p (hu t _ _ (Subtype.ext ?_))
    rw [unitInterval.coe_symm_eq, Set.coe_projIcc, Set.coe_projIcc]
    have := (t i).2.2
    rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

/-- **The reversal of all simplicial coordinates** `π_{n+1}(M)ᵒᵖ ⟶ π_{n+1}(M)`: flipping the
coordinate of the multiplication reverses products, as TauCeti's comparison of the simplicial with
the topological homotopy groups does. -/
def revOp (n : ℕ) : (HomotopyGroup (Fin (n + 1)) M m₀)ᵐᵒᵖ →* HomotopyGroup (Fin (n + 1)) M m₀ :=
  MonoidHom.mk' (fun a ↦ Quotient.map revLoop (fun _ _ ↦ revLoop_homotopic) a.unop) fun a b ↦ by
    induction a using MulOpposite.rec' with | h a
    induction b using MulOpposite.rec' with | h b
    induction a using Quotient.inductionOn with | h p
    induction b using Quotient.inductionOn with | h q
    have h₁ := HomotopyGroup.mul_spec (N := Fin (n + 1)) (i := (0 : Fin (n + 1)).rev) (p := q)
      (q := p)
    have h₂ := HomotopyGroup.mul_spec (N := Fin (n + 1)) (i := (0 : Fin (n + 1))) (p := revLoop p)
      (q := revLoop q)
    refine (congrArg (Quotient.map revLoop fun _ _ ↦ revLoop_homotopic) h₁).trans
      (Eq.trans ?_ h₂.symm)
    exact congrArg (Quotient.mk _) (revLoop_transAt 0 p q)

lemma revOp_op_mk (n : ℕ) (γ : GenLoop (Fin (n + 1)) M m₀) :
    revOp n (MulOpposite.op (⟦γ⟧ : HomotopyGroup (Fin (n + 1)) M m₀)) = ⟦revLoop γ⟧ := rfl

lemma revOp_map {M' : Type*} [TopologicalSpace M'] {m₀' : M'} (f : C(M, M')) (hf : f m₀ = m₀')
    (n : ℕ) (a : (HomotopyGroup (Fin (n + 1)) M m₀)ᵐᵒᵖ) :
    revOp n (MulOpposite.op (HomotopyGroup.map f hf a.unop)) =
      HomotopyGroup.map f hf (revOp n a) := by
  induction a using MulOpposite.rec' with | h a
  induction a using Quotient.inductionOn with | h γ
  rfl

/-- **The reversal turns a suspension with reversed loop in the first coordinate into the suspension
in the last coordinate.** -/
lemma revOp_firstProd {C : TopCat.{0}} {M' : Type*} [TopologicalSpace M'] {c₀ : C} {m₀' : M'}
    (ν : C(C × M, M')) (hl : ∀ m, ν (c₀, m) = m₀') (hr : ∀ c, ν (c, m₀) = m₀') (κ : C(Fin 1 → I, C))
    (hκ : ∀ s ∈ Cube.boundary (Fin 1), κ s = c₀) (κ' : C(I, C)) (h₀ : κ' 0 = c₀) (h₁ : κ' 1 = c₀)
    (h : ∀ s, κ s = κ' (s 0)) (n : ℕ) (a : (HomotopyGroup (Fin (n + 1)) M m₀)ᵐᵒᵖ) :
    revOp (n + 1) (MulOpposite.op (firstProd ν hl hr (PtSSet.revCube κ')
      (PtSSet.revCube_boundary κ' h₀ h₁) n a.unop)) =
      HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom ν hl hr κ hκ (revOp n a)) := by
  induction a using MulOpposite.rec' with | h a
  induction a using Quotient.inductionOn with | h γ
  refine (congrArg (fun x ↦ revOp (n + 1) (MulOpposite.op x))
    (HomotopyGroup.congrEquiv_mk _ _)).trans ?_
  refine Eq.trans ?_ (HomotopyGroup.congrEquiv_mk _ _).symm
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t ↦ congrArg ν (Prod.ext ?_ ?_))
  · refine Eq.trans ?_ (h _).symm
    exact congrArg κ' (unitInterval.symm_symm _)
  · exact congrArg γ (funext fun i ↦ congrArg (fun j ↦ unitInterval.symm (t j)) (Fin.rev_succ i))

end Rev

/-! ### The suspensions on the fixed points of the iterated loops -/

section Fix

variable {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- The homotopy presheaves of a motivic sphere, at a fixed point, to the homotopy groups of the
fixed points of the iterated loops of the representation sphere, with the simplicial coordinates
reversed. -/
def spherePi (d q n w : ℕ) : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U) →*
    HomotopyGroup (Fin (n + 1)) ((loops ε)^[w] (rep c d q)).Fix ((loops ε)^[w] (rep c d q)).fixPt :=
  (revOp n).comp ((R.piGrpToFix _ x hx n).comp ((piMap l (sphereMap G d q) n w).app (op U)).hom)

/-- **The simplicial suspension of the motivic spheres** goes to the suspension in the last
simplicial coordinate. -/
theorem spherePi_circleSuspension (d q n w : ℕ)
    (a : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U)) :
    spherePi G x hx (d + 1) q (n + 1) w
        (((circleSuspension (sphereCircleMap S d q) n w).app (op U)).hom a) =
      HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom
        (m₀ := ((loops ε)^[w] (rep c d q)).fixPt) (m₀' := ((loops ε)^[w] (rep c (d + 1) q)).fixPt)
        ((circlePairing c d q).loopsIter ε w).fix
        (fun k ↦ Subtype.ext (((circlePairing c d q).loopsIter ε w).left k.1))
        ((circlePairing c d q).loopsIter ε w).fix_pt circleCube circleCube_boundary
        (spherePi G x hx d q n w a)) := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (circleSuspension_piMap l (sphereMap G d q)
    (sphereMap G (d + 1) q) (circlePairing c d q) circleLoop circleLoop_zero circleLoop_one _
      (sphereCircleMap_sphereMap G d q) n w)
  refine (congrArg (fun b ↦ revOp (n + 1) (R.piGrpToFix _ x hx (n + 1) b)) h).trans ?_
  refine (congrArg (revOp (n + 1)) (piGrpToFix_pairPi x hx _ _ _ _ n _)).trans ?_
  refine revOp_firstProd _ _ _ _ _ circleLoop circleLoop_zero circleLoop_one
    (fun s ↦ congrArg circleCube (funext fun i ↦ ?_)) n _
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

/-- **The `𝔾ₘ`-suspension of the motivic spheres** goes to the suspension by `S^σ` in the loop
coordinate. -/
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
  refine (congrArg (fun b ↦ revOp n (R.piGrpToFix _ x hx n b)) h).trans ?_
  refine (congrArg (revOp n) (piGrpToFix_spaceMap x hx _ _ n _)).trans ?_
  refine (revOp_map _ _ n _).trans ?_
  exact family_map_eq _ n _

end Fix

end Realization

end AtlasOfSpheres

end
