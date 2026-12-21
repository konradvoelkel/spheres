import AtlasOfSpheres.Theory.Realization.SingularPointed
import AtlasOfSpheres.Theory.Realization.MappingPresheaf
import AtlasOfSpheres.Theory.Motivic.MotivicLoopsPi
import AtlasOfSpheres.Theory.Motivic.MotivicNaturality
import TauCeti.Topology.Homotopy.MappingPath.Fiber

/-!
# Loops in `𝔾ₘ` of the mapping presheaf of a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a realization `T` and a pointed space `K` with a self-map, the pointed motivic space
`U ↦ Sing Map(T(U), K)` (`Realization.space`) is fibrant. A loop in the points of `𝔾ₘ` at the unit
(`Realization.GmLoop`) turns its `𝔾ₘ`-loops into its loops: a point of the homotopy fibre of
`Map(𝔾ₘ × U, K) ⟶ Map(U, K)` is a map `m` on `𝔾ₘ × U` and a path `p` from its restriction to the
constant map, and its loop runs backwards along `p` on the first third of the interval, along the
loop in `𝔾ₘ` (through `m`) on the middle third and forwards along `p` on the last third.

## Main definitions

* `EqSpace`: a pointed space with a based self-map; `EqSpace.loops ε`, its loops, the self-map
  reversing the loops for `ε = true`.
* `Realization.space K`: the pointed motivic space `U ↦ Sing Map(T(U), K)`.
* `Realization.GmLoop ε`: a loop in the points of `𝔾ₘ` at the unit, compatible with the action.
* `Realization.fibreToLoops`: the map from the simplicial homotopy fibre of the `𝔾ₘ`-restriction
  to `Realization.space (K.loops ε)`.

## Generality

Any realization `R : Realization S Unit` over any base scheme, any pointed space with a self-map.

## References

None read for this file: the construction of the loop is ours.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory TauCeti unitInterval Convexity
  AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

/-! ### Pointed spaces with a self-map and their loops -/

/-- A pointed space with a based self-map (an involution, or the identity). -/
structure EqSpace : Type (u + 1) where
  /-- The space. -/
  X : TopCat.{u}
  /-- The self-map. -/
  act : C(X, X)
  /-- The base point. -/
  pt : X
  act_pt : act pt = pt

/-- The reversal of the interval (`ε = true`) or the identity (`ε = false`). -/
def flip (ε : Bool) : C(I, I) :=
  if ε then ⟨unitInterval.symm, unitInterval.continuous_symm⟩ else .id I

/-- `flip ε` is an involution. -/
lemma flip_flip (ε : Bool) (t : I) : flip ε (flip ε t) = t := by
  cases ε
  · rfl
  · exact unitInterval.symm_symm t

namespace EqSpace

/-- The loops of a pointed space with a self-map: the self-map acts on the values and, for
`ε = true`, reverses the loops. -/
def loops (ε : Bool) (K : EqSpace.{u}) : EqSpace.{u} where
  X := TopCat.of {p : C(I, K.X) // p 0 = K.pt ∧ p 1 = K.pt}
  act :=
    { toFun p := ⟨K.act.comp (p.val.comp (flip ε)), by
        obtain ⟨h₀, h₁⟩ := p.property
        cases ε <;> simp [flip, h₀, h₁, K.act_pt]⟩
      continuous_toFun := by fun_prop }
  pt := ⟨ContinuousMap.const _ K.pt, rfl, rfl⟩
  act_pt := Subtype.ext (by ext; exact K.act_pt)

/-- The path of a loop. -/
def loops.path {ε : Bool} {K : EqSpace.{u}} (p : (loops ε K).X) : C(I, K.X) := p.val

/-- The self-map of the loop space applies the self-map of `K` to the values and, for `ε = true`,
reverses the loop. -/
lemma loops.act_apply {ε : Bool} {K : EqSpace.{u}} (p : (loops ε K).X) (t : I) :
    loops.path ((loops ε K).act p) t = K.act (loops.path p (flip ε t)) := rfl

/-- The `w`-fold loops `loops ε (⋯ (loops ε K))`, by recursion on the innermost loop:
`loopsIter ε (w + 1) K` is `loopsIter ε w (loops ε K)` by definition. This is `(loops ε)^[w] K`
(`loopsIter_eq_iterate`), but Lean's `Nat.iterate` recurses on the outermost application; the
realization of the iterated `𝔾ₘ`-loops (`gmLoopsIter`) adds a loop on the inside, and is built on
this unfolding. -/
def loopsIter (ε : Bool) (w : ℕ) : EqSpace.{u} → EqSpace.{u} :=
  Nat.rec (motive := fun _ ↦ EqSpace.{u} → EqSpace.{u}) (fun K ↦ K) (fun _ f K ↦ f (loops ε K)) w

@[simp]
lemma loopsIter_zero (ε : Bool) (K : EqSpace.{u}) : loopsIter ε 0 K = K :=
  rfl

lemma loopsIter_succ (ε : Bool) (w : ℕ) (K : EqSpace.{u}) :
    loopsIter ε (w + 1) K = loopsIter ε w (loops ε K) :=
  rfl

/-- The outermost loop of `loopsIter ε (w + 1) K` can be taken last. -/
lemma loopsIter_succ' (ε : Bool) (w : ℕ) : ∀ K : EqSpace.{u},
    loopsIter ε (w + 1) K = loops ε (loopsIter ε w K) :=
  Nat.rec (motive := fun w ↦ ∀ K : EqSpace.{u}, loopsIter ε (w + 1) K = loops ε (loopsIter ε w K))
    (fun _ ↦ rfl) (fun _ ih K ↦ ih (loops ε K)) w

/-- `loopsIter ε w` is the `w`-th iterate of `loops ε`. -/
lemma loopsIter_eq_iterate (ε : Bool) (w : ℕ) : ∀ K : EqSpace.{u},
    loopsIter ε w K = (loops ε)^[w] K :=
  Nat.rec (motive := fun w ↦ ∀ K : EqSpace.{u}, loopsIter ε w K = (loops ε)^[w] K)
    (fun _ ↦ rfl) (fun w ih K ↦ (loopsIter_succ' ε w K).trans (congrArg (loops ε) (ih K))) w

end EqSpace

namespace Realization

variable {S : Scheme.{u}} (R : Realization S Unit)

/-- The space of equivariant maps `T(U) ⟶ K`. -/
abbrev maps (K : EqSpace.{u}) (U : SmFtSite S) : TopCat.{u} :=
  TopCat.of (EqMaps (prodAct (fun _ : Unit ↦ ContinuousMap.id PUnit.{u + 1}) (R.actOn U))
    fun _ ↦ K.act)

/-- The constant map at the base point. -/
def mapsPt (K : EqSpace.{u}) (U : SmFtSite S) : R.maps K U :=
  ⟨ContinuousMap.const _ K.pt, fun _ _ ↦ K.act_pt.symm⟩

/-- **The pointed space `U ↦ Sing Map(T(U), K)`**, equivariant maps. -/
def space (K : EqSpace.{u}) : MotSpaceFtOn S where
  obj U := PtSSet.sing (R.maps K U.unop) (R.mapsPt K U.unop)
  map f := PtSSet.singMap (TopCat.ofHom (R.res _ _ f.unop)) rfl
  map_id U := by
    ext : 1
    exact (R.mapPresheaf (fun _ ↦ ContinuousMap.id PUnit.{u + 1}) fun _ ↦ K.act).map_id U
  map_comp f g := by
    ext : 1
    exact (R.mapPresheaf (fun _ ↦ ContinuousMap.id PUnit.{u + 1}) fun _ ↦ K.act).map_comp f g

/-- The pointed space `U ↦ Sing Map(T(U), K)` is fibrant, since the mapping presheaf is motivically
fibrant (`Realization.isMotivicFibrant_mapPresheaf`). -/
instance (K : EqSpace.{u}) : (R.space K).IsFibrant :=
  ⟨R.isMotivicFibrant_mapPresheaf (fun _ ↦ ContinuousMap.id PUnit.{u + 1}) fun _ ↦ K.act⟩

/-- A loop in the points of `𝔾ₘ` at the unit, compatible with the action. -/
structure GmLoop (ε : Bool) where
  /-- The unit of the points of `𝔾ₘ`. -/
  one : R.Gm
  gmEquiv_unit (U : SmFtSite S) (x : R.T.obj U) :
    R.gmEquiv U (R.T.map ((SmFtSite.gmUnit S).app U) x) = (one, x)
  /-- The loop. -/
  e : C(I, R.Gm)
  e_zero : e 0 = one
  e_one : e 1 = one
  act_e (t : I) : R.actGm () (e t) = e (flip ε t)

/-! ### The loop of a path and a map on `𝔾ₘ × U`

Outside the middle third of the interval the loop runs along the path (backwards on the first third,
forwards on the last), on the middle third along the loop in `𝔾ₘ`. -/

/-- The parameter on the middle third. -/
def midParam : C(I, I) :=
  ⟨fun t ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (3 * t - 1), by fun_prop⟩

/-- The parameter outside the middle third. -/
def outParam : C(I, I) :=
  ⟨fun t ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (3 * abs ((t : ℝ) - 1 / 2) - 1 / 2), by fun_prop⟩

/-- The distance to the middle of the interval. -/
def midDist (t : I) : ℝ := abs ((t : ℝ) - 1 / 2)

/-- The distance to the middle of the interval is continuous. -/
@[fun_prop]
lemma continuous_midDist : Continuous midDist := by unfold midDist; fun_prop

/-- The distance to the middle is invariant under `flip ε`. -/
lemma midDist_flip (ε : Bool) (t : I) : midDist (flip ε t) = midDist t := by
  cases ε
  · rfl
  · change abs ((1 - t : ℝ) - 1 / 2) = abs ((t : ℝ) - 1 / 2)
    rw [abs_sub_comm]
    congr 1
    ring

/-- The parameter outside the middle third is invariant under `flip ε`. -/
lemma outParam_flip (ε : Bool) (t : I) : outParam (flip ε t) = outParam t := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one (3 * midDist (flip ε t) - 1 / 2) = _
  rw [midDist_flip]
  rfl

/-- The parameter on the middle third commutes with `flip ε`. -/
lemma midParam_flip (ε : Bool) (t : I) : midParam (flip ε t) = flip ε (midParam t) := by
  cases ε
  · rfl
  · apply Subtype.ext
    change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (1 - t : ℝ) - 1) : I) : ℝ) =
      1 - ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1) : I) : ℝ)
    rw [Set.coe_projIcc, Set.coe_projIcc]
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- On the boundary of the middle third the parameter outside it is `0` and the parameter on it is
at an end point, so the two pieces of a loop agree there. -/
lemma params_of_midDist {t : I} (h : midDist t = 1 / 6) :
    outParam t = 0 ∧ (midParam t = 0 ∨ midParam t = 1) := by
  constructor
  · apply Subtype.ext
    change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * midDist t - 1 / 2) : I) : ℝ) = 0
    rw [h, Set.coe_projIcc]
    norm_num
  · rcases (abs_eq (by norm_num)).1 h with h | h
    · right
      apply Subtype.ext
      change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1) : I) : ℝ) = 1
      rw [Set.coe_projIcc, show 3 * (t : ℝ) - 1 = 1 by linarith]
      norm_num
    · left
      apply Subtype.ext
      change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1) : I) : ℝ) = 0
      rw [Set.coe_projIcc, show 3 * (t : ℝ) - 1 = 0 by linarith]
      norm_num

variable {R}
variable {ε : Bool} (l : R.GmLoop ε) (K : EqSpace.{u}) (U : SmFtSite S)

/-- The homotopy fibre of the restriction `Map(𝔾ₘ × U, K) ⟶ Map(U, K)` along the unit section: a
map on `𝔾ₘ × U` and a path from its restriction to the constant map. -/
def fibreSpace : TopCat.{u} :=
  TopCat.of (MappingPathFiber (B := R.maps K ((SmFtSite.gmProd S).obj U)) (K := R.maps K U)
    (R.res _ _ ((SmFtSite.gmUnit S).app U)) (R.mapsPt K U))

include l in
/-- The inverse of `gmEquiv` sends the unit of `𝔾ₘ` to the unit section `U ⟶ 𝔾ₘ × U`. -/
lemma gmEquiv_symm_one (x : R.T.obj U) :
    (R.gmEquiv U).symm (l.one, x) = R.T.map ((SmFtSite.gmUnit S).app U) x := by
  rw [Homeomorph.symm_apply_eq, l.gmEquiv_unit]

/-- The value of the loop of a path `p` and a map `m` on `𝔾ₘ × U`. -/
def loopVal (p : C(I, R.maps K U)) (m : R.maps K ((SmFtSite.gmProd S).obj U))
    (x : PUnit.{u + 1} × R.T.obj U) (t : I) : K.X :=
  if midDist t ≤ 1 / 6 then m (x.1, (R.gmEquiv U).symm (l.e (midParam t), x.2))
  else p (outParam t) x

/-- The loops are natural in the scheme. -/
lemma loopVal_res {U U' : SmFtSite S} (f : U' ⟶ U) (p : C(I, R.maps K U))
    (m : R.maps K ((SmFtSite.gmProd S).obj U)) (x : PUnit.{u + 1} × R.T.obj U') (t : I) :
    loopVal l K U' (PtSSet.pathSpaceMap (TopCat.ofHom (R.res _ _ f)) p)
      (R.res _ _ ((SmFtSite.gmProd S).map f) m) x t = loopVal l K U p m (x.1, R.T.map f x.2) t := by
  unfold loopVal
  split_ifs
  · refine congrArg (fun y ↦ m (x.1, y)) ?_
    change R.T.map ((SmFtSite.gmProd S).map f) ((R.gmEquiv U').symm _) = _
    rw [Homeomorph.eq_symm_apply, R.gmEquiv_natural, Homeomorph.apply_symm_apply]
  · rfl

/-- The loop of constant maps is constant. -/
lemma loopVal_const (p : C(I, R.maps K U)) (m : R.maps K ((SmFtSite.gmProd S).obj U))
    (hp : ∀ t, p t = R.mapsPt K U) (hm : m = R.mapsPt K _) (x : PUnit.{u + 1} × R.T.obj U) (t : I) :
    loopVal l K U p m x t = K.pt := by
  unfold loopVal
  split_ifs
  · rw [hm]; rfl
  · rw [hp]; rfl

/-- The value of the loop. -/
def fibreLoopFun (q : fibreSpace (R := R) K U) (x : PUnit.{u + 1} × R.T.obj U) (t : I) : K.X :=
  loopVal l K U q.val.2 q.val.1 x t

/-- The value of the loop is jointly continuous in the point of the homotopy fibre, the point of
`T(U)` and the time. -/
lemma continuous_fibreLoopFun :
    Continuous fun z : (fibreSpace (R := R) K U × (PUnit.{u + 1} × R.T.obj U)) × I ↦
      fibreLoopFun l K U z.1.1 z.1.2 z.2 := by
  refine Continuous.if_le ?_ ?_ (continuous_midDist.comp continuous_snd) continuous_const ?_
  · have h : Continuous fun z : (fibreSpace (R := R) K U × (PUnit.{u + 1} × R.T.obj U)) × I ↦
        z.1.1.val.1.val := by fun_prop
    exact h.eval (by fun_prop)
  · have h : Continuous fun z : (fibreSpace (R := R) K U × (PUnit.{u + 1} × R.T.obj U)) × I ↦
        (z.1.1.val.2 (outParam z.2)).val :=
      continuous_subtypeVal.comp (Continuous.eval (by fun_prop) (by fun_prop))
    exact h.eval (by fun_prop)
  · rintro ⟨⟨q, x⟩, t⟩ h
    obtain ⟨h₀, h₁⟩ := params_of_midDist h
    have he : l.e (midParam t) = l.one := by
      rcases h₁ with h₁ | h₁ <;> rw [h₁]
      exacts [l.e_zero, l.e_one]
    change q.val.1 (x.1, (R.gmEquiv U).symm (l.e (midParam t), x.2)) = q.val.2 (outParam t) x
    rw [he, gmEquiv_symm_one, h₀, q.property.1]
    rfl

/-- The loop of a path and a map on `𝔾ₘ × U`, as a map `U ⟶ Ω K`. -/
def fibreLoop : C(fibreSpace (R := R) K U, R.maps (K.loops ε) U) := by
  have hc := continuous_fibreLoopFun l K U
  have h₀ (q x) (t : I) (ht : midDist t = 1 / 2) : fibreLoopFun l K U q x t = K.pt := by
    have hp : outParam t = 1 := by
      apply Subtype.ext
      change ((Set.projIcc (0 : ℝ) 1 zero_le_one (3 * midDist t - 1 / 2) : I) : ℝ) = 1
      rw [ht, Set.coe_projIcc]
      norm_num
    rw [fibreLoopFun, loopVal, ite_eq_right (by rw [ht]; norm_num), hp, q.property.2]
    rfl
  let f (q : fibreSpace (R := R) K U) (x : PUnit.{u + 1} × R.T.obj U) : (K.loops ε).X :=
    ⟨⟨fun t ↦ fibreLoopFun l K U q x t, hc.comp (by fun_prop : Continuous fun t : I ↦ ((q, x), t))⟩,
      h₀ q x 0 (by norm_num [midDist, abs_of_pos]), h₀ q x 1 (by norm_num [midDist, abs_of_pos])⟩
  have hf : Continuous fun z : fibreSpace (R := R) K U × (PUnit.{u + 1} × R.T.obj U) ↦ f z.1 z.2 :=
    (ContinuousMap.continuous_of_continuous_uncurry _ hc).subtype_mk _
  refine ⟨fun q ↦ ⟨⟨f q, hf.comp (by fun_prop : Continuous fun x ↦ (q, x))⟩, fun _ x ↦ ?_⟩, ?_⟩
  · apply Subtype.ext
    ext t
    change fibreLoopFun l K U q (x.1, R.actOn U () x.2) t =
      K.act (fibreLoopFun l K U q x (flip ε t))
    unfold fibreLoopFun loopVal
    rw [midDist_flip, outParam_flip]
    split_ifs
    · refine Eq.trans (congrArg (fun y ↦ q.val.1 (x.1, y)) ?_) (q.val.1.property () _)
      change (R.gmEquiv U).symm _ = R.actOn _ () ((R.gmEquiv U).symm _)
      rw [Homeomorph.symm_apply_eq]
      refine Eq.trans ?_ (R.gmEquiv_act U () _).symm
      rw [Homeomorph.apply_symm_apply, l.act_e, midParam_flip, flip_flip]
    · exact (q.val.2 _).property () x
  · exact (ContinuousMap.continuous_of_continuous_uncurry _ hf).subtype_mk _

/-- The loop of a point of the homotopy fibre evaluates as `fibreLoopFun`. -/
lemma fibreLoop_apply (q : fibreSpace (R := R) K U) (x : PUnit.{u + 1} × R.T.obj U) (t : I) :
    EqSpace.loops.path (fibreLoop l K U q x) t = fibreLoopFun l K U q x t := rfl

/-! ### The simplicial homotopy fibre -/

open MotSpaceFtOn PtSSet SSet

variable (V : (SmFtSite S)ᵒᵖ)

/-- The continuous paths of the points of the simplicial homotopy fibre. -/
def fibrePath : ((gmHomotopyFiber (R.space K)).obj V).right ⟶
    TopCat.toSSet.obj (pathSpace (R.maps K V.unop)) :=
  ((gmHomotopyFiberPath (R.space K)).app V).right ≫
    pathTop (R.maps K V.unop) (R.mapsPt K V.unop)

/-- The maps on `𝔾ₘ × V` of the points of the simplicial homotopy fibre. -/
def fibreMap : ((gmHomotopyFiber (R.space K)).obj V).right ⟶
    TopCat.toSSet.obj (R.maps K ((SmFtSite.gmProd S).obj V.unop)) :=
  ((gmHomotopyFiberπ (R.space K)).app V).right

/-- The path of a point of the simplicial homotopy fibre starts at the restriction of its map along
the unit section. -/
lemma fibrePath_zero (n : SimplexCategoryᵒᵖ)
    (z : ((gmHomotopyFiber (R.space K)).obj V).right.obj n) (w) :
    ((pathSpace _).toSSetObjEquiv n ((fibrePath K V).app n z) w : C(I, R.maps K V.unop)) 0 =
      R.res _ _ ((SmFtSite.gmUnit S).app V.unop)
        (TopCat.toSSetObjEquiv (R.maps K _) n ((fibreMap K V).app n z) w) :=
  pathTop_zero _ ((((gmHomotopyFiberπ (R.space K)).app V).right ≫
    ((R.space K).map ((SmFtSite.gmUnit S).app V.unop).op).right).app n z)
      (congrArg (fun g : ((gmHomotopyFiber (R.space K)).obj V).right ⟶ _ ↦ g.app n z)
        (gmHomotopyFiber_condition (R.space K) V)).symm w

/-- The path of a point of the simplicial homotopy fibre ends at the base point. -/
lemma fibrePath_one (n : SimplexCategoryᵒᵖ)
    (z : ((gmHomotopyFiber (R.space K)).obj V).right.obj n) (w) :
    ((pathSpace _).toSSetObjEquiv n ((fibrePath K V).app n z) w : C(I, R.maps K V.unop)) 1 =
      R.mapsPt K V.unop :=
  pathTop_one (((gmHomotopyFiberPath (R.space K)).app V).right.app n z) w

/-- The simplices of the simplicial homotopy fibre as families of points of the homotopy fibre. -/
def fibreTop : ((gmHomotopyFiber (R.space K)).obj V).right ⟶
    TopCat.toSSet.obj (fibreSpace (R := R) K V.unop) :=
  pairMap (A := R.maps K ((SmFtSite.gmProd S).obj V.unop)) (B := pathSpace (R.maps K V.unop)) _
    (fibreMap K V) (fibrePath K V) fun n z w ↦ ⟨fibrePath_zero K V n z w, fibrePath_one K V n z w⟩

/-- The paths of the points of the simplicial homotopy fibre are natural in the scheme. -/
lemma fibrePath_natural {V V' : (SmFtSite S)ᵒᵖ} (f : V ⟶ V') :
    ((gmHomotopyFiber (R.space K)).map f).right ≫ fibrePath K V' =
      fibrePath K V ≫ TopCat.toSSet.map (pathSpaceMap (TopCat.ofHom (R.res _ _ f.unop))) := by
  refine Eq.trans ?_ ((congrArg (((gmHomotopyFiberPath (R.space K)).app V).right ≫ ·)
    (pathTop_natural (TopCat.ofHom (R.res _ _ f.unop)) (rfl : _ = R.mapsPt K V'.unop))).trans
      (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (fun g ↦ g.right ≫ pathTop (R.maps K V'.unop) (R.mapsPt K V'.unop))
    ((gmHomotopyFiberPath (R.space K)).naturality f)

/-- The maps on `𝔾ₘ × V` of the points of the simplicial homotopy fibre are natural in the scheme.
-/
lemma fibreMap_natural {V V' : (SmFtSite S)ᵒᵖ} (f : V ⟶ V') :
    ((gmHomotopyFiber (R.space K)).map f).right ≫ fibreMap K V' =
      fibreMap K V ≫ TopCat.toSSet.map
        (TopCat.ofHom (R.res _ _ ((SmFtSite.gmProd S).map f.unop))) :=
  congrArg (fun g ↦ g.right) ((gmHomotopyFiberπ (R.space K)).naturality f)

/-- **The loop of a point of the homotopy fibre**, over one scheme. -/
def fibreToLoopsApp : ((gmHomotopyFiber (R.space K)).obj V).right ⟶
    TopCat.toSSet.obj (R.maps (K.loops ε) V.unop) :=
  fibreTop K V ≫ TopCat.toSSet.map (TopCat.ofHom (fibreLoop l K V.unop))

/-- The loops, in terms of the path and the map on `𝔾ₘ × V`. -/
lemma fibreToLoopsApp_apply (n : SimplexCategoryᵒᵖ)
    (z : ((gmHomotopyFiber (R.space K)).obj V).right.obj n) (w)
    (x : PUnit.{u + 1} × R.T.obj V.unop) (t : I) :
    EqSpace.loops.path ((TopCat.toSSetObjEquiv (R.maps (K.loops ε) V.unop) n
      ((fibreToLoopsApp l K V).app n z) w) x) t =
    loopVal l K V.unop ((pathSpace _).toSSetObjEquiv n ((fibrePath K V).app n z) w)
      (TopCat.toSSetObjEquiv (R.maps K _) n ((fibreMap K V).app n z) w) x t := rfl

/-- The path of the base point of the simplicial homotopy fibre is the constant path at the base
point. -/
lemma hom_fibrePath : ((gmHomotopyFiber (R.space K)).obj V).hom ≫ fibrePath K V =
    (paths (sing (R.maps K V.unop) (R.mapsPt K V.unop))).hom ≫
      pathTop (R.maps K V.unop) (R.mapsPt K V.unop) :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pathTop (R.maps K V.unop) (R.mapsPt K V.unop))
      (Under.w ((gmHomotopyFiberPath (R.space K)).app V)))

/-- The path of the base point is constant at the base point, pointwise. -/
lemma fibrePath_point {n : SimplexCategoryᵒᵖ} (a : (Δ[0] : SSet.{u}).obj n) (w) (t : I) :
    pathVal (((gmHomotopyFiber (R.space K)).obj V).hom ≫ fibrePath K V) n a w t =
      R.mapsPt K V.unop :=
  (congrArg (fun g ↦ pathVal g n a w t) (hom_fibrePath K V)).trans
    (pathTop_point (R.maps K V.unop) (R.mapsPt K V.unop) a w t)

/-- The map on `𝔾ₘ × V` of the base point of the simplicial homotopy fibre is the base point. -/
lemma hom_fibreMap : ((gmHomotopyFiber (R.space K)).obj V).hom ≫ fibreMap K V =
    (sing (R.maps K ((SmFtSite.gmProd S).obj V.unop)) (R.mapsPt K _)).hom :=
  Under.w ((gmHomotopyFiberπ (R.space K)).app V)

/-- A value of a family of maps. -/
def mapVal {A : SSet.{u}} {X : TopCat.{u}} (g : A ⟶ TopCat.toSSet.obj X) (n : SimplexCategoryᵒᵖ)
    (a : A.obj n) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) : X :=
  X.toSSetObjEquiv n (g.app n a) w

/-- The value of the base point of `Sing X` is the base point of `X`. -/
lemma mapVal_sing_hom (X : TopCat.{u}) (x₀ : X) {n : SimplexCategoryᵒᵖ}
    (a : (Δ[0] : SSet.{u}).obj n) (w) : mapVal (sing X x₀).hom n a w = x₀ := rfl

/-- The map on `𝔾ₘ × V` of the base point of the simplicial homotopy fibre is the base point,
pointwise. -/
lemma fibreMap_point {n : SimplexCategoryᵒᵖ} (a : (Δ[0] : SSet.{u}).obj n) (w) :
    mapVal (((gmHomotopyFiber (R.space K)).obj V).hom ≫ fibreMap K V) n a w = R.mapsPt K _ :=
  (congrArg (fun g ↦ mapVal g n a w) (hom_fibreMap K V)).trans (mapVal_sing_hom _ _ a w)

/-- Maps into `Map(V, Ω K)` are determined by the values of their loops. -/
lemma loops_hom_ext {T : SSet.{u}} {V : (SmFtSite S)ᵒᵖ}
    {f g : T ⟶ TopCat.toSSet.obj (R.maps (K.loops ε) V.unop)}
    (h : ∀ n (z : T.obj n) w x t,
      EqSpace.loops.path ((TopCat.toSSetObjEquiv (R.maps (K.loops ε) V.unop) n (f.app n z) w) x) t =
        EqSpace.loops.path
          ((TopCat.toSSetObjEquiv (R.maps (K.loops ε) V.unop) n (g.app n z) w) x) t) : f = g := by
  ext n z
  apply (TopCat.toSSetObjEquiv (R.maps (K.loops ε) V.unop) _).injective
  ext w x
  exact Subtype.ext (ContinuousMap.ext fun t ↦ h n z w x t)

/-- **The loop of a point of the homotopy fibre**: the map of pointed spaces from the homotopy
fibre of `Map(𝔾ₘ × U, K) ⟶ Map(U, K)` to `Map(U, Ω K)`. -/
def fibreToLoops : gmHomotopyFiber (R.space K) ⟶ R.space (K.loops ε) where
  app V := Under.homMk (fibreToLoopsApp l K V) (by
    apply loops_hom_ext
    intro n a w x t
    exact (fibreToLoopsApp_apply l K V n _ w x t).trans (loopVal_const l K _ _ _
      (fibrePath_point K V a w) (fibreMap_point K V a w) x t))
  naturality V V' f := by
    ext : 1
    apply loops_hom_ext
    intro n z w x t
    have h₁ : (fibrePath K V').app n (((gmHomotopyFiber (R.space K)).map f).right.app n z) = _ :=
      congrArg (fun g ↦ g.app n z) (fibrePath_natural K f)
    have h₂ : (fibreMap K V').app n (((gmHomotopyFiber (R.space K)).map f).right.app n z) = _ :=
      congrArg (fun g ↦ g.app n z) (fibreMap_natural K f)
    refine (fibreToLoopsApp_apply l K V' n _ w x t).trans ?_
    refine Eq.trans ?_ (fibreToLoopsApp_apply l K V n z w (x.1, R.T.map f.unop x.2) t).symm
    exact (congrArg₂ (fun p m ↦ loopVal l K V'.unop ((pathSpace _).toSSetObjEquiv n p w)
      (TopCat.toSSetObjEquiv (R.maps K _) n m w) x t) h₁ h₂).trans (loopVal_res l K f.unop _ _ x t)

end Realization

end AtlasOfSpheres
