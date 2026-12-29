import AtlasOfSpheres.Theory.Realization.SphereSuspension
import AtlasOfSpheres.Theory.Realization.RealizationMaps
import AtlasOfSpheres.Theory.Realization.StableRealization
import AtlasOfSpheres.Theory.Stable.Motivic.MotivicSpectrum
import AtlasOfSpheres.Theory.Stable.Classical.ClassicalSpectrum

/-!
# Betti realization on spectra, as the right adjoint: the motivic spectrum of a classical spectrum

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a realization functor `R` over a base `S` with trivial action (the complex points) and a
spectrum of spaces `Y`, the mapping presheaves `U ↦ Sing Map(T(U), Y_m)` are motivically fibrant
(`MappingPresheaf.lean`). Those of even level form a motivic spectrum `G(Y)` over `S`
(`CircleSpectrum.motivic`): the structure map `S¹ ∧ G_n ∧ 𝔾ₘ ⟶ G_{n+1}` is the bonding map of `Y`
along the constant circle and then along the realization of `𝔾ₘ`, retracted to the circle.

This is what Betti realization needs on spectra in one direction: a map `X ⟶ G(Y)` of motivic
spectra, or of `SH(S)`, is what the adjunction would turn into a map `Re X ⟶ Y`. No functor on the
stable homotopy categories is built, and no left adjoint.

## Main definitions

* `CircleSpectrum`: spaces `Z_m` with bonding maps `S¹ × Z_m → Z_{m+1}`, `Z_0` included.
* `CircleSpectrum.ofClassical Y`: that of a classical spectrum, with `Z_{m+1} = Y_m` (the space of
  level `m + 1`) and `Z_0 = Ω Y_0`.
* `CircleSpectrum.motivic R l G Z`: the motivic spectrum `G(Z)`.
* `ClassicalSpectrum.toPi`: the class in `π_k(Y)` of a class of a homotopy group of a level.
* `CircleSpectrum.realize`: the homomorphism `π_{s,w}(G(Y))(U) ⟶ π_s(Y)` at a point of `T(U)`.

## What is not proved

That `G` is the right adjoint of Betti realization on the stable homotopy categories, and that it
preserves stable equivalences. The statements of the atlas use it for one spectrum `Y` at a time,
with no functor.
-/

open CategoryTheory Limits Opposite MonoidalCategory TauCeti AlgebraicGeometry unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open EqSpace

/-- The circle as the space of the bonding maps: the cube `I` modulo its ends. -/
abbrev bondCircle : TopCat.{0} := TopCat.of (RepSphere 0 1)

/-- The loop `I → S¹` around the circle. -/
def bondLoop : C(I, bondCircle) := (repCube 1).comp ⟨fun t _ ↦ t, by fun_prop⟩

lemma bondLoop_zero : bondLoop 0 = RepSphere.pt 0 1 := repCube_boundary 1 _ ⟨0, Or.inl rfl⟩

lemma bondLoop_one : bondLoop 1 = RepSphere.pt 0 1 := repCube_boundary 1 _ ⟨0, Or.inr rfl⟩

/-- *A spectrum of spaces with a level `0`*: pointed spaces `Z_m` with maps `S¹ × Z_m → Z_{m+1}`
that collapse the wedge. The spaces carry the trivial self-map. -/
structure CircleSpectrum : Type 1 where
  /-- The space of level `m`. -/
  level : ℕ → EqSpace.{0}
  act_level (m : ℕ) (x : (level m).X) : (level m).act x = x
  /-- The bonding map. -/
  bond (m : ℕ) : Pairing bondCircle (RepSphere.pt 0 1) (level m) (level (m + 1))

namespace CircleSpectrum

/-! ### The spectrum of a classical spectrum -/

/-- The level `m + 1` of a classical spectrum, with the trivial self-map. -/
def classicalSpace (Y : ClassicalSpectrum) (m : ℕ) : EqSpace.{0} where
  X := TopCat.of (Y.obj m).carrier
  act := .id _
  pt := (Y.obj m).basepoint
  act_pt := rfl

/-- The levels: `Ω Y_0` in level `0`, then the spaces of `Y`. -/
def classicalLevel (Y : ClassicalSpectrum) : ℕ → EqSpace.{0}
  | 0 => (classicalSpace Y 0).loops false
  | m + 1 => classicalSpace Y m

/-- The bonding map of `Y`, on the cube `I¹` in place of the interval. -/
def cubeBond (Y : ClassicalSpectrum) (m : ℕ) :
    C((Fin 1 → I) × (Y.obj m).carrier, (Y.obj (m + 1)).carrier) :=
  (Y.σ m).toContinuousMap.comp
    ⟨fun q ↦ ReducedSuspension.mk (q.2, q.1 0),
      (ReducedSuspension.mk).continuous.comp (by fun_prop)⟩

/-- The bonding map of `Y` takes the basepoint of the suspension to the basepoint. -/
lemma sigma_basepoint (Y : ClassicalSpectrum) (m : ℕ) (p : (Y.obj m).carrier × I)
    (hp : (ReducedSuspension.mk p : ReducedSuspension _ (Y.obj m).basepoint) =
      ReducedSuspension.basepoint) :
    (Y.σ m).toContinuousMap (ReducedSuspension.mk p) = (Y.obj (m + 1)).basepoint :=
  (congrArg (Y.σ m).toContinuousMap hp).trans (Y.σ m).map_basepoint

lemma cubeBond_boundary (Y : ClassicalSpectrum) (m : ℕ) (t : Fin 1 → I)
    (ht : t ∈ Cube.boundary (Fin 1)) (z : (Y.obj m).carrier) :
    cubeBond Y m (t, z) = (Y.obj (m + 1)).basepoint := by
  obtain ⟨i, hi⟩ := ht
  rw [Subsingleton.elim i 0] at hi
  refine sigma_basepoint Y m _ (ReducedSuspension.mk_eq_basepoint (Or.inr ?_))
  exact hi

lemma cubeBond_pt (Y : ClassicalSpectrum) (m : ℕ) (t : Fin 1 → I) :
    cubeBond Y m (t, (Y.obj m).basepoint) = (Y.obj (m + 1)).basepoint :=
  sigma_basepoint Y m _ (ReducedSuspension.mk_basepoint _)

/-- The bonding map of level `m + 1`. -/
def classicalBond (Y : ClassicalSpectrum) (m : ℕ) :
    C(bondCircle × (Y.obj m).carrier, (Y.obj (m + 1)).carrier) :=
  ⟨fun q ↦ descendFun (Y.obj (m + 1)).basepoint (cubeBond Y m) q.1 q.2,
    continuous_descendFun _ _ (cubeBond_boundary Y m)⟩

lemma classicalBond_cube (Y : ClassicalSpectrum) (m : ℕ) (t : Fin 1 → I) (z : (Y.obj m).carrier) :
    classicalBond Y m (repCube 1 t, z) = cubeBond Y m (t, z) :=
  descendFun_repCube _ _ (cubeBond_boundary Y m) t z

lemma classicalBond_pt (Y : ClassicalSpectrum) (m : ℕ) (c : bondCircle) :
    classicalBond Y m (c, (Y.obj m).basepoint) = (Y.obj (m + 1)).basepoint := by
  by_cases hc : c = RepSphere.pt 0 1
  · exact dite_eq_left hc
  · obtain ⟨t, rfl⟩ := exists_repCube_eq 1 c hc
    rw [classicalBond_cube, cubeBond_pt]

/-- *The spectrum with a level `0` of a classical spectrum.* -/
def ofClassical (Y : ClassicalSpectrum) : CircleSpectrum where
  level := classicalLevel Y
  act_level
    | 0, _ => Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
    | _ + 1, _ => rfl
  bond
    | 0 =>
      { ν := sphereEval false 1 (classicalSpace Y 0)
        right := fun c ↦ sphereEval_pt_right false 1 _ c
        act := fun c _ ↦ congrArg (fun x ↦ sphereEval false 1 (classicalSpace Y 0) (c, x))
          (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl))
        left := fun k ↦ sphereEval_pt_left false 1 _ k }
    | m + 1 =>
      { ν := classicalBond Y m
        right := classicalBond_pt Y m
        act := fun _ _ ↦ rfl
        left := fun _ ↦ dite_eq_left rfl }

end CircleSpectrum

/-! ### The motivic spectrum -/

namespace CircleSpectrum

open Realization PtSSet MotSpaceFtOn

variable {S : Scheme.{0}} (R : Realization S Unit) (l : R.GmLoop false) (G : GmSphere l false)
  (Z : CircleSpectrum)

/-- The bonding map along the constant circle `S¹`. -/
def circleBond (m : ℕ) : circle S ⊗ R.space (Z.level m) ⟶ R.space (Z.level (m + 1)) :=
  (Functor.const _).map (circleTop bondLoop bondLoop_zero bondLoop_one) ▷ _ ≫
    R.spacePair₁ (Z.bond m)

/-- The bonding map along `𝔾ₘ`, retracted to the circle. -/
def gmBond (m : ℕ) : R.space (Z.level m) ⊗ gm S ⟶ R.space (Z.level (m + 1)) :=
  _ ◁ R.gmToSpace l (G := rep false 0 1) G.g G.g_one G.g_act ≫
    R.spaceSmash (K₁ := Z.level m) (K₂ := rep false 0 1) (K₃ := Z.level (m + 1))
      (μ := (Z.bond m).ν.comp ContinuousMap.prodSwap)
      (hl := fun y ↦ (Z.bond m).right y) (hr := fun x ↦ (Z.bond m).left x)
      (ha := fun x y ↦ (congrArg (fun x ↦ (Z.bond m).ν (y, x)) (Z.act_level m x)).trans
        (Z.act_level (m + 1) _).symm)

/-- *The motivic spectrum `G(Z)`*: the mapping presheaves of the spaces of even level. -/
def motivic : MotSpectrumOn S where
  obj n := R.space (Z.level (2 * n))
  «σ» n := (Z.circleBond R (2 * n) ▷ gm S) ≫ Z.gmBond R l G (2 * n + 1)

/-- The bonding map as a family of loops `S¹ → Z_{m+1}`, from the loop of the middle third to the
loop of the circle itself. -/
def gmFam (m : ℕ) : Family (TopCat.of I) (Z.level m) ((Z.level (m + 1)).loops false) where
  ν := ⟨fun p ↦ ⟨⟨fun t ↦ (Z.bond m).ν (bondLoop (param (p.1, t)), p.2),
      (Z.bond m).ν.continuous.comp (by fun_prop)⟩, by
      change (Z.bond m).ν (bondLoop (param (p.1, 0)), p.2) = _
      rw [param_zero, bondLoop_zero]
      exact (Z.bond m).left p.2, by
      change (Z.bond m).ν (bondLoop (param (p.1, 1)), p.2) = _
      rw [param_one, bondLoop_one]
      exact (Z.bond m).left p.2⟩, by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (Z.bond m).ν.continuous.comp (by fun_prop)⟩
  right r := Subtype.ext (ContinuousMap.ext fun _ ↦ (Z.bond m).right _)
  act r k := Subtype.ext (ContinuousMap.ext fun t ↦
    (congrArg (fun x ↦ (Z.bond m).ν (bondLoop (param (r, t)), x)) (Z.act_level m k)).trans
      (Z.act_level (m + 1) _).symm)

/-- The adjoint of the `𝔾ₘ`-bonding map, at a point of `𝔾ₘ × V`. -/
lemma gmAdjoint_gmBond_apply (m : ℕ) (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (y : ((R.space (Z.level m)).obj V).right.obj n) (w) (u : PUnit.{1})
    (z : R.T.obj V.unop.gmProdObj) :
    ((R.maps (Z.level (m + 1)) V.unop.gmProdObj).toSSetObjEquiv n
      (((gmAdjoint (Z.gmBond R l G m ≫ 𝟙 _)).app V).right.app n y) w).val (u, z) =
      (Z.bond m).ν (G.g (R.gmEquiv V.unop z).1,
        ((R.maps (Z.level m) V.unop).toSSetObjEquiv n y w).val (u, (R.gmEquiv V.unop z).2)) := by
  rw [← R.gmEquiv_proj V.unop z, ← gmPoint_taut]
  rfl

/-- *The `𝔾ₘ`-bonding map is the loop of the circle*: the loop of its adjoint is the family at
the parameter `midParam`. -/
lemma gmBond_loops (m : ℕ) :
    gmHomotopyFiberLift (gmAdjoint (Z.gmBond R l G m ≫ 𝟙 _)) (gmAdjoint_gmRestrict _) ≫
      fibreToLoops l (Z.level (m + 1)) = 𝟙 _ ≫ R.spaceMap (Z.gmFam m) (0 : I) := by
  rw [Category.id_comp]
  ext V : 3
  apply loops_hom_ext
  intro n y w x t
  refine (fibreToLoopsApp_apply l _ V n _ w x t).trans ?_
  refine Eq.trans (b := (Z.bond m).ν (bondLoop (midParam t),
    ((R.maps (Z.level m) V.unop).toSSetObjEquiv n y w).val x)) ?_ ?_
  · unfold loopVal
    split_ifs with ht
    · refine (congrArg
        (fun a ↦ ((R.maps (Z.level (m + 1)) V.unop.gmProdObj).toSSetObjEquiv n a w).val
        (x.1, (R.gmEquiv V.unop).symm (l.e (midParam t), x.2)))
          (fibreMap_lift _ _ V n _)).trans ?_
      refine (Z.gmAdjoint_gmBond_apply R l G m V n y w _ _).trans ?_
      rw [Homeomorph.apply_symm_apply]
      exact congrArg (fun r ↦ (Z.bond m).ν (r, _)) (G.g_loop _)
    · have hm := midParam_of_lt (not_le.1 ht)
      have hp : bondLoop (midParam t) = RepSphere.pt 0 1 := repCube_boundary 1 _ ⟨0, hm⟩
      rw [hp]
      refine Eq.trans ?_ ((Z.bond m).left _).symm
      exact congrArg (fun a : R.maps (Z.level (m + 1)) V.unop ↦ a.val x)
        (fibrePath_lift _ _ V n _ w _)
  · exact congrArg (fun r ↦ (Z.bond m).ν (bondLoop r, _)) (param_left t).symm

end CircleSpectrum

/-! ### The class in `π_k(Y)` of a class of a level -/

namespace ClassicalSpectrum

variable (Y : ClassicalSpectrum)

/-- `a` suspensions of a class of `πₘ₊₂(Y.obj j)`. -/
def up (m j : ℕ) : (a : ℕ) → (Y.term m j ⟶ Y.term (m + a) (j + a))
  | 0 => 𝟙 _
  | a + 1 => up m j a ≫ Y.termSusp (m + a) (j + a)

/-- Suspension commutes with the renumbering of degrees and spaces. -/
lemma cast_termSusp {m m' i i' : ℕ} (hm : m = m') (hi : i = i') :
    eqToHom (by rw [hm, hi] : Y.term m i = Y.term m' i') ≫ Y.termSusp m' i' =
      Y.termSusp m i ≫ eqToHom (by rw [hm, hi]) := by
  subst hm hi
  simp

/-- Suspending once before `a` suspensions is suspending once after them. -/
lemma termSusp_up (m j a : ℕ) :
    Y.termSusp m j ≫ Y.up (m + 1) (j + 1) a =
      Y.up m j a ≫ Y.termSusp (m + a) (j + a) ≫
        eqToHom (by rw [Nat.add_right_comm m a 1, Nat.add_right_comm j a 1]) := by
  induction a with
  | zero => exact (Category.comp_id _).trans ((Category.comp_id _).symm.trans
      (Category.id_comp _).symm)
  | succ a ih =>
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (Y.up m j a ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (Y.termSusp (m + a) (j + a) ≫ ·) ?_)
    exact Y.cast_termSusp (Nat.add_right_comm m a 1) (Nat.add_right_comm j a 1)

/-- The inclusion of the term `i` of the sequence of `π_s(Y)`. -/
def legAt (s : ℤ) (i : ℕ) :
    Y.term (piDegree s + i) (piStart s + i) ⟶ homotopyData.stablePi Y s 0 :=
  colimit.ι (Y.sequence s) i

lemma termSusp_legAt (s : ℤ) (i : ℕ) :
    Y.termSusp (piDegree s + i) (piStart s + i) ≫ Y.legAt s (i + 1) = Y.legAt s i :=
  (congrArg (· ≫ Y.legAt s (i + 1)) (Y.sequence_map_succ s i).symm).trans
    (colimit.w (Y.sequence s) (homOfLE (i.le_add_right 1)))

lemma add_piStart_eq {m j : ℕ} {s : ℤ} (h : (m : ℤ) + 2 = s + j + 1) :
    m + piStart s = piDegree s + j := by
  have := piDegree_add s
  omega

/-- *The class in `π_s(Y)` of a class of `πₘ₊₂` of the space of level `j + 1`*, `s = m + 1 - j`. -/
def toPi (m j : ℕ) (s : ℤ) (h : (m : ℤ) + 2 = s + j + 1) :
    Y.term m j ⟶ homotopyData.stablePi Y s 0 :=
  Y.up m j (piStart s) ≫
    eqToHom (by rw [add_piStart_eq h, Nat.add_comm j]) ≫ Y.legAt s j

/-- The class in `π_s(Y)` does not change under suspension. -/
lemma termSusp_toPi (m j : ℕ) (s : ℤ) (h : (m : ℤ) + 2 = s + j + 1)
    (h' : ((m + 1 : ℕ) : ℤ) + 2 = s + (j + 1 : ℕ) + 1) :
    Y.termSusp m j ≫ Y.toPi (m + 1) (j + 1) s h' = Y.toPi m j s h := by
  have e₁ := add_piStart_eq h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Y.termSusp_up m j _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (Y.up m j (piStart s) ≫ ·) ?_)
  have e₂ : j + piStart s = piStart s + j := Nat.add_comm _ _
  refine (Category.assoc _ _ _).trans ?_
  rw [eqToHom_trans_assoc]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (Y.termSusp_legAt s j))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (Y.cast_termSusp e₁ e₂).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rfl

end ClassicalSpectrum

/-! ### Loops as higher homotopy classes -/

section LoopsVal

variable (K : EqSpace.{0}) (w : ℕ)

/-- The value of a fixed point of the `w`-fold loops at a point of the sphere `S^w`. -/
def loopsEval : C(RepSphere 0 w × ((EqSpace.loopsIter false w) K).Fix, K.X) :=
  (sphereEval false w K).comp ⟨fun x ↦ (x.1, x.2.val), by fun_prop⟩

/-- *A class of the homotopy groups of the `w`-fold loops of `K` as a class of the homotopy groups
of `K`*, for an order of the coordinates of the cube. -/
def loopsVal {n i : ℕ} (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) :
    HomotopyGroup (Fin (n + 1)) ((EqSpace.loopsIter false w) K).Fix
      ((EqSpace.loopsIter false w) K).fixPt →* HomotopyGroup (Fin (i + 1)) K.X K.pt :=
  (HomotopyGroup.congrMulEquiv cb).toMonoidHom.comp
    (extProdHom (loopsEval K w) (fun p ↦ sphereEval_pt_left false w K p.val)
      (m₀ := ((EqSpace.loopsIter false w) K).fixPt)
      (fun y ↦ sphereEval_pt_right false w K y) (repCube w) (repCube_boundary w))

lemma loopsVal_mk {n i : ℕ} (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1))
    (γ : GenLoop (Fin (n + 1)) ((EqSpace.loopsIter false w) K).Fix
      ((EqSpace.loopsIter false w) K).fixPt) :
    ∃ δ : GenLoop (Fin (i + 1)) K.X K.pt,
      (∀ t, δ t = cubeEval false w K
        (fun j ↦ t (cb (.inr j)), (γ fun j ↦ t (cb (.inl j))).val)) ∧
        loopsVal K w cb ⟦γ⟧ = ⟦δ⟧ := by
  refine ⟨_, fun t ↦ ?_, HomotopyGroup.congrEquiv_mk _ _⟩
  refine (GenLoop.congr_apply _ _ t).trans ?_
  exact sphereEval_repCube false w K _ _

end LoopsVal

/-! ### The two suspensions -/

namespace CircleSpectrum

open Realization

variable (Y : ClassicalSpectrum)

/-- The class of `(t, r) ↦ β(r, γ t)`, `β` the bonding map of level `j + 2`, is the suspension
of the class of `γ`. -/
lemma susp_eq_of_apply (j m : ℕ) (δ : GenLoop (Fin (m + 2)) (Y.obj j).carrier (Y.obj j).basepoint)
    (Q : GenLoop (Fin (m + 3)) (Y.obj (j + 1)).carrier (Y.obj (j + 1)).basepoint)
    (hQ : ∀ t, Q t = classicalBond Y j
      (repCube 1 fun _ ↦ t (Fin.last _), δ (Fin.init t))) :
    (⟦Q⟧ : HomotopyGroup.Pi (m + 3) (Y.obj (j + 1)).carrier (Y.obj (j + 1)).basepoint) =
      (ClassicalSpectrum.susp (Y.σ j) m).hom ⟦δ⟧ :=
  (ClassicalSpectrum.susp_mk (Y.σ j) m δ Q fun t ↦
    (hQ t).trans (classicalBond_cube Y j _ _)).symm

/-- *The suspension by `S¹` in a new simplicial coordinate is the suspension of `Y`.* -/
theorem loopsVal_circle (j w n m : ℕ) (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (m + 2))
    (x : HomotopyGroup (Fin (n + 1))
      ((EqSpace.loopsIter false w) (classicalSpace Y j)).Fix
      ((EqSpace.loopsIter false w) (classicalSpace Y j)).fixPt) :
    loopsVal (classicalSpace Y (j + 1)) w (n := n + 1) (i := m + 2) (stepIndex 0 1 cb)
      (HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom
        (m₀ := ((EqSpace.loopsIter false w) (classicalSpace Y j)).fixPt)
        (m₀' := ((EqSpace.loopsIter false w) (classicalSpace Y (j + 1))).fixPt)
        (((ofClassical Y).bond (j + 1)).loopsIter false w).fix
        (fun k ↦ Subtype.ext ((((ofClassical Y).bond (j + 1)).loopsIter false w).left k.val))
        (((ofClassical Y).bond (j + 1)).loopsIter false w).fix_pt (repCube 1)
        (repCube_boundary 1) x)) =
      (ClassicalSpectrum.susp (Y.σ j) m).hom (loopsVal (classicalSpace Y j) w cb x) := by
  induction x using Quotient.inductionOn with | h γ
  obtain ⟨δ, hδ, e⟩ := loopsVal_mk _ w cb γ
  rw [e]
  refine (congrArg _ (HomotopyGroup.congrEquiv_mk _ _)).trans ?_
  obtain ⟨Q, hQ, e'⟩ := loopsVal_mk (classicalSpace Y (j + 1)) w (n := n + 1) (i := m + 2)
    (stepIndex 0 1 cb) (GenLoop.congr _ finSumFinEquiv (extLoop
      (m₀ := ((EqSpace.loopsIter false w) (classicalSpace Y j)).fixPt)
      (m₀' := ((EqSpace.loopsIter false w) (classicalSpace Y (j + 1))).fixPt)
      (((ofClassical Y).bond (j + 1)).loopsIter false w).fix
      (fun k ↦ Subtype.ext ((((ofClassical Y).bond (j + 1)).loopsIter false w).left k.val))
      (((ofClassical Y).bond (j + 1)).loopsIter false w).fix_pt (repCube 1)
      (repCube_boundary 1) γ))
  refine e'.trans (susp_eq_of_apply Y j m δ Q fun t ↦ ?_)
  refine (hQ t).trans ?_
  refine Eq.trans ?_ (congrArg (fun y ↦ classicalBond Y j
    (repCube 1 fun _ ↦ t (Fin.last _), y)) (hδ (Fin.init t))).symm
  have h := Family.cubeEval_loopsIter false w ((ofClassical Y).bond (j + 1)).toFamily
    (fun k ↦ t (stepIndex 0 1 cb (.inr k)))
    (repCube 1 fun k ↦ t (stepIndex 0 1 cb (.inl (Fin.natAdd (n + 1) k))))
    (γ fun k ↦ t (stepIndex 0 1 cb (.inl (Fin.castAdd 1 k)))).val
  rw [← Pairing.loopsIter_toFamily] at h
  refine h.trans ?_
  have h₁ (k : Fin w) : stepIndex 0 1 cb (.inr k) = (cb (.inr k)).castSucc :=
    stepIndex_inl 0 1 cb (.inr k)
  have h₂ (k : Fin (n + 1)) : stepIndex 0 1 cb (.inl (Fin.castAdd 1 k)) = (cb (.inl k)).castSucc :=
    stepIndex_inl 0 1 cb (.inl k)
  have h₃ (k : Fin 1) : stepIndex 0 1 cb (.inl (Fin.natAdd (n + 1) k)) = Fin.last (m + 2) :=
    stepIndex_inr 0 1 cb (.inl k)
  simp only [h₁, h₂, h₃]
  rfl

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop false}

/-- *The suspension by `S¹` in a new loop coordinate is the suspension of `Y`.* -/
theorem loopsVal_gm (j w n m : ℕ) (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (m + 2))
    (x : HomotopyGroup (Fin (n + 1))
      ((EqSpace.loopsIter false w) (classicalSpace Y j)).Fix
      ((EqSpace.loopsIter false w) (classicalSpace Y j)).fixPt) :
    loopsVal (classicalSpace Y (j + 1)) (w + 1) (n := n) (i := m + 2) (stepIndex 1 0 cb)
      (HomotopyGroup.map (x := ((EqSpace.loopsIter false w) (classicalSpace Y j)).fixPt)
        (y := ((EqSpace.loopsIter false (w + 1)) (classicalSpace Y (j + 1))).fixPt)
        ((((ofClassical Y).gmFam (j + 1)).loopsIter false w).fix.comp
          ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
        ((((ofClassical Y).gmFam (j + 1)).loopsIter false w).fix_pt _) x) =
      (ClassicalSpectrum.susp (Y.σ j) m).hom (loopsVal (classicalSpace Y j) w cb x) := by
  induction x using Quotient.inductionOn with | h γ
  obtain ⟨δ, hδ, e⟩ := loopsVal_mk _ w cb γ
  rw [e]
  obtain ⟨Q, hQ, e'⟩ := loopsVal_mk (classicalSpace Y (j + 1)) (w + 1) (n := n) (i := m + 2)
    (stepIndex 1 0 cb)
    (GenLoop.map (x := ((EqSpace.loopsIter false w) (classicalSpace Y j)).fixPt)
      (y := ((EqSpace.loopsIter false (w + 1)) (classicalSpace Y (j + 1))).fixPt)
      ((((ofClassical Y).gmFam (j + 1)).loopsIter false w).fix.comp
        ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
      ((((ofClassical Y).gmFam (j + 1)).loopsIter false w).fix_pt _) γ)
  refine Eq.trans ?_ (e'.trans (susp_eq_of_apply Y j m δ Q fun t ↦ ?_))
  · rfl
  refine (hQ t).trans ?_
  refine Eq.trans ?_ (congrArg (fun y ↦ classicalBond Y j
    (repCube 1 fun _ ↦ t (Fin.last _), y)) (hδ (Fin.init t))).symm
  have h := Family.cubeEval_loopsIter false w ((ofClassical Y).gmFam (j + 1))
    (fun k ↦ t (stepIndex 1 0 cb (.inr k.castSucc))) (1 : I)
    (γ fun k ↦ t (stepIndex 1 0 cb (.inl k))).val
  refine (congrArg (fun p ↦ EqSpace.loops.path p (t (stepIndex 1 0 cb (.inr (Fin.last w))))) h
    ).trans ?_
  have h₁ (k : Fin w) : stepIndex 1 0 cb (.inr k.castSucc) = (cb (.inr k)).castSucc :=
    stepIndex_inl 1 0 cb (.inr k)
  have h₂ (k : Fin (n + 1)) : stepIndex 1 0 cb (.inl k) = (cb (.inl k)).castSucc :=
    stepIndex_inl 1 0 cb (.inl k)
  have h₃ : stepIndex 1 0 cb (.inr (Fin.last w)) = Fin.last (m + 2) :=
    stepIndex_inr 1 0 cb (.inr 0)
  simp only [h₁, h₂, h₃]
  exact congrArg (fun r ↦ classicalBond Y j (repCube 1 fun _ ↦ r, _)) (param_right _)

end CircleSpectrum

/-! ### The homomorphism `π_{s,w}(G(Y))(U) ⟶ π_s(Y)` -/

namespace CircleSpectrum

open Realization MotSpaceFtOn MotSpectrumOn

section Levels

variable {S : Scheme.{0}} {R : Realization S Unit} (l : R.GmLoop false) {U : SmFtSite S}
  (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- The homotopy presheaves of `Map(T(-), K)` at a fixed point, as homotopy groups of the fixed
points of the iterated loops of `K`. -/
def levelPi (K : EqSpace.{0}) (n w : ℕ) :
    (motivicPiPresheaf (R.space K) n w).obj (op U) →*
      HomotopyGroup (Fin (n + 1)) ((EqSpace.loopsIter false w) K).Fix
        ((EqSpace.loopsIter false w) K).fixPt :=
  (R.piGrpToFix _ x hx n).comp ((piMap l (𝟙 (R.space K)) n w).app (op U)).hom

variable (G : GmSphere l false) (Z : CircleSpectrum) (m : ℕ)

/-- The suspension by `S¹` on the homotopy groups of the levels. -/
lemma levelPi_circle (n w : ℕ)
    (a : (motivicPiPresheaf (R.space (Z.level m)) n w).obj (op U)) :
    levelPi l x hx (Z.level (m + 1)) (n + 1) w
        (((circleSuspension (Z.circleBond R m) n w).app (op U)).hom a) =
      HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom
        (m₀ := ((EqSpace.loopsIter false w) (Z.level m)).fixPt)
        (m₀' := ((EqSpace.loopsIter false w) (Z.level (m + 1))).fixPt)
        ((Z.bond m).loopsIter false w).fix
        (fun k ↦ Subtype.ext (((Z.bond m).loopsIter false w).left k.val))
        ((Z.bond m).loopsIter false w).fix_pt (repCube 1) (repCube_boundary 1)
        (levelPi l x hx (Z.level m) n w a)) := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (circleSuspension_piMap l
    (f := 𝟙 (R.space (Z.level m))) (f' := 𝟙 (R.space (Z.level (m + 1)))) (Z.bond m) bondLoop
    bondLoop_zero bondLoop_one (Z.circleBond R m) (by
      rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl) n w)
  refine (congrArg (R.piGrpToFix _ x hx (n + 1)) h).trans ?_
  exact piGrpToFix_pairPi x hx ((Z.bond m).loopsIter false w) bondLoop bondLoop_zero bondLoop_one
    (repCube 1) (repCube_boundary 1)
    (fun s ↦ congrArg (repCube 1) (funext fun i ↦ congrArg s (Subsingleton.elim i 0))) n _

include G in
/-- The suspension by `𝔾ₘ` on the homotopy groups of the levels. -/
lemma levelPi_gm (n w : ℕ) (a : (motivicPiPresheaf (R.space (Z.level m)) n w).obj (op U)) :
    levelPi l x hx (Z.level (m + 1)) n (w + 1)
        (((gmSuspension (Z.gmBond R l G m) n w).app (op U)).hom a) =
      HomotopyGroup.map (x := ((EqSpace.loopsIter false w) (Z.level m)).fixPt)
        (y := ((EqSpace.loopsIter false (w + 1)) (Z.level (m + 1))).fixPt)
        (((Z.gmFam m).loopsIter false w).fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
        (((Z.gmFam m).loopsIter false w).fix_pt _) (levelPi l x hx (Z.level m) n w a) := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (gmSuspension_piMap l
    (𝟙 (R.space (Z.level m))) (𝟙 (R.space (Z.level (m + 1)))) (Z.gmFam m) (0 : I)
    (Z.gmBond R l G m) (Z.gmBond_loops R l G m) n w)
  refine (congrArg (R.piGrpToFix _ x hx n) h).trans ?_
  refine (piGrpToFix_spaceMap x hx _ _ n _).trans ?_
  exact family_map_eq _ n _

end Levels

section Terms

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop false} (G : GmSphere l false)
  {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x) (Y : ClassicalSpectrum)
  (N m w : ℕ) (s : ℤ) (hs : s = ((m + w + 1 : ℕ) : ℤ) - (2 * N : ℕ))

include hs in
lemma degree_eq (n : ℕ) :
    ((m + w + 2 * n + 1 : ℕ) : ℤ) + 2 = s + (2 * (N + n) + 1 : ℕ) + 1 := by
  omega

/-- The term `n + 1` of the sequence of `π_{s,w}(G(Y))` to `π_s(Y)`. -/
def topTerm (n : ℕ) :
    (motivicPiPresheaf (R.space ((ofClassical Y).level (2 * (N + n + 1)))) (m + n + 1)
      (w + n + 1)).obj (op U) →* Multiplicative (Y.Pi s) :=
  (AddMonoidHom.toMultiplicativeRight
    (show Additive (HomotopyGroup.Pi (m + w + 2 * n + 3) (Y.obj (2 * (N + n) + 1)).carrier
        (Y.obj (2 * (N + n) + 1)).basepoint) →+ Y.Pi s from
      (Y.toPi (m + w + 2 * n + 1) (2 * (N + n) + 1) s (degree_eq N m w s hs n)).hom)).comp
    ((loopsVal (classicalSpace Y (2 * (N + n) + 1)) (w + n + 1) (i := m + w + 2 * n + 2)
      (cubeOrder m w (n + 1))).comp
      (levelPi l x hx (classicalSpace Y (2 * (N + n) + 1)) (m + n + 1) (w + n + 1)))

/-- The term `n` of the sequence to `π_s(Y)`, through the next term. -/
def leg (n : ℕ) :
    ((((ofClassical Y).motivic R l G).piSequence N m w).obj n).obj (op U) →*
      Multiplicative (Y.Pi s) :=
  (topTerm (l := l) x hx Y N m w s hs n).comp
    (((((ofClassical Y).motivic R l G).piSequence N m w).map
      (homOfLE (n.le_add_right 1))).app (op U)).hom

lemma piSequence_step (n : ℕ)
    (a : ((((ofClassical Y).motivic R l G).piSequence N m w).obj n).obj (op U)) :
    (((((ofClassical Y).motivic R l G).piSequence N m w).map
        (homOfLE (n.le_add_right 1))).app (op U)).hom a =
      (((gmSuspension ((ofClassical Y).gmBond R l G (2 * (N + n) + 1)) (m + n + 1) (w + n)).app
        (op U)).hom (((circleSuspension ((ofClassical Y).circleBond R (2 * (N + n))) (m + n)
          (w + n)).app (op U)).hom a)) := by
  have h₁ : (((ofClassical Y).motivic R l G).piSequence N m w).map (homOfLE (n.le_add_right 1)) =
      motivicSuspension (((ofClassical Y).motivic R l G).σ (N + n)) (m + n) (w + n) :=
    (MotSpectrumOn.homotopyData S).piSequence_map_succ ((ofClassical Y).motivic R l G) N m w n
  have h₂ := motivicSuspension_eq_circle_comp_gm
    ((ofClassical Y).circleBond R (2 * (N + n)))
    ((ofClassical Y).gmBond R l G (2 * (N + n) + 1)) (m + n) (w + n)
  exact congrArg (fun φ ↦ (φ.app (op U)).hom a) (h₁.trans h₂)

lemma topTerm_step (n : ℕ)
    (a : ((((ofClassical Y).motivic R l G).piSequence N m w).obj (n + 1)).obj (op U)) :
    topTerm (l := l) x hx Y N m w s hs (n + 1)
        ((((((ofClassical Y).motivic R l G).piSequence N m w).map
          (homOfLE ((n + 1).le_add_right 1))).app (op U)).hom a) =
      topTerm (l := l) x hx Y N m w s hs n a := by
  rw [piSequence_step]
  set j := 2 * (N + n) + 1 with hj
  set y := loopsVal (classicalSpace Y j) (w + n + 1) (i := m + w + 2 * n + 2)
    (cubeOrder m w (n + 1)) (levelPi l x hx (classicalSpace Y j) (m + n + 1) (w + n + 1) a)
  have hc := (congrArg (loopsVal (classicalSpace Y (j + 1)) (w + n + 1)
      (n := m + n + 2) (i := m + w + 2 * n + 3) (stepIndex 0 1 (cubeOrder m w (n + 1))))
    (levelPi_circle l x hx (ofClassical Y) (j + 1) (m + n + 1) (w + n + 1) a)).trans
    (loopsVal_circle Y j (w + n + 1) (m + n + 1) (m + w + 2 * n + 1) (cubeOrder m w (n + 1)) _)
  have hg := (congrArg (loopsVal (classicalSpace Y (j + 2)) (w + n + 2)
      (n := m + n + 2) (i := m + w + 2 * n + 4) (cubeOrder m w (n + 2)))
    (levelPi_gm l x hx G (ofClassical Y) (j + 2) (m + n + 2) (w + n + 1)
      (((circleSuspension ((ofClassical Y).circleBond R (j + 1)) (m + n + 1) (w + n + 1)).app
        (op U)).hom a))).trans
    (loopsVal_gm Y (j + 1) (w + n + 1) (m + n + 2) (m + w + 2 * n + 2)
      (stepIndex 0 1 (cubeOrder m w (n + 1))) _)
  have h := hg.trans (congrArg (ClassicalSpectrum.susp (Y.σ (j + 1)) (m + w + 2 * n + 2)).hom hc)
  refine (congrArg (fun z ↦ (Y.toPi (m + w + 2 * n + 3) (j + 2) s
    (degree_eq N m w s hs (n + 1))).hom (Additive.ofMul z)) h).trans ?_
  have h₁ := Y.termSusp_toPi (m + w + 2 * n + 2) (j + 1) s (by
    have := degree_eq N m w s hs n
    omega) (degree_eq N m w s hs (n + 1))
  have h₂ := Y.termSusp_toPi (m + w + 2 * n + 1) j s (degree_eq N m w s hs n) (by
    have := degree_eq N m w s hs n
    omega)
  refine (ConcreteCategory.congr_hom h₁ _).trans ?_
  exact ConcreteCategory.congr_hom h₂ (Additive.ofMul y)

lemma leg_step (n : ℕ)
    (a : ((((ofClassical Y).motivic R l G).piSequence N m w).obj n).obj (op U)) :
    leg G x hx Y N m w s hs (n + 1)
        ((((((ofClassical Y).motivic R l G).piSequence N m w).map
          (homOfLE (n.le_add_right 1))).app (op U)).hom a) =
      leg G x hx Y N m w s hs n a :=
  topTerm_step G x hx Y N m w s hs n _

end Terms

/-- *The homomorphism `π_{s,w}(G(Y))(ℂ) ⟶ π_s(Y)`* for a classical spectrum `Y`: what Betti
realization does to a class that comes through `G(Y)`. -/
def complexRealize (Y : ClassicalSpectrum) (s w : ℤ) :
    (baseSections (.of ℂ) AddCommGrpCat.{0}).obj
      (((ofClassical Y).motivic complexRealization complexGmLoop complexGmSphere).stablePi s w) →+
      Y.Pi s :=
  colimSectionsHom (.of ℂ) _ (leg complexGmSphere (basePt (.refl ℂ ℂ)) (basePt_fixed _) Y
    (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) s
    (stablePi_stem s w)) fun n ↦ leg_step _ _ _ _ _ _ _ _ _ n

end CircleSpectrum

end AtlasOfSpheres

end
