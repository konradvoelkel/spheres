import AtlasOfSpheres.Theory.Realization.RealizationLoops
import AtlasOfSpheres.Theory.Equivariant.RepCubeSign

/-!
# Iterated loops as maps on cubes and on representation spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
-/

universe u

open CategoryTheory TauCeti unitInterval Topology

noncomputable section

namespace AtlasOfSpheres

namespace EqSpace

variable (ε : Bool)

/-- The value of a `w`-fold loop at a point of the cube. The loop coordinate of `K.loops ε` in
`(EqSpace.loopsIter ε w) (K.loops ε)` is the last coordinate of the cube. -/
def cubeEval : (w : ℕ) → (K : EqSpace.{u}) → C((Fin w → I) × ((EqSpace.loopsIter ε w) K).X, K.X)
  | 0, _ => ⟨Prod.snd, continuous_snd⟩
  | w + 1, K => ⟨fun q ↦ loops.path (cubeEval w (K.loops ε) (fun i ↦ q.1 i.castSucc, q.2))
      (q.1 (Fin.last w)), by
        have h : Continuous fun q : (Fin (w + 1) → I) × ((EqSpace.loopsIter ε (w + 1)) K).X ↦
            (cubeEval w (K.loops ε) (fun i ↦ q.1 i.castSucc, q.2)).1 :=
          continuous_subtypeVal.comp ((ContinuousMap.continuous _).comp (by fun_prop))
        exact h.eval (by fun_prop)⟩

/-- Evaluating a `(w + 1)`-fold iterated loop at a cube point evaluates the last coordinate on the
loop built from the first `w` coordinates. -/
lemma cubeEval_succ (w : ℕ) (K : EqSpace.{u}) (s : Fin (w + 1) → I)
    (p : ((EqSpace.loopsIter ε (w + 1)) K).X) : cubeEval ε (w + 1) K (s, p) =
      loops.path (cubeEval ε w (K.loops ε) (fun i ↦ s i.castSucc, p)) (s (Fin.last w)) := rfl

/-- Evaluation at a point of the boundary of the cube gives the base point. -/
lemma cubeEval_boundary (w : ℕ) (K : EqSpace.{u}) (s : Fin w → I)
    (hs : s ∈ Cube.boundary (Fin w)) (p : ((EqSpace.loopsIter ε w) K).X) :
    cubeEval ε w K (s, p) = K.pt := by
  induction w generalizing K with
  | zero => exact hs.choose.elim0
  | succ w ih =>
    rw [cubeEval_succ]
    obtain ⟨i, hi⟩ := hs
    induction i using Fin.lastCases with
    | last =>
      rcases hi with hi | hi <;> rw [hi]
      · exact (cubeEval ε w (K.loops ε) _).2.1
      · exact (cubeEval ε w (K.loops ε) _).2.2
    | cast i =>
      exact congrArg (fun p ↦ loops.path p (s (Fin.last w)))
        (ih (K.loops ε) (fun i ↦ s i.castSucc) ⟨i, hi⟩ p)

/-- Evaluating the base point of the iterated loop space gives the base point. -/
lemma cubeEval_pt (w : ℕ) (K : EqSpace.{u}) (s : Fin w → I) :
    cubeEval ε w K (s, ((EqSpace.loopsIter ε w) K).pt) = K.pt := by
  induction w generalizing K with
  | zero => rfl
  | succ w ih =>
    rw [cubeEval_succ]
    exact congrArg (fun p ↦ loops.path p (s (Fin.last w))) (ih (K.loops ε) _)

/-- Evaluation intertwines the involution on the iterated loop space with the involution on `K`,
reflecting the cube coordinates. -/
lemma cubeEval_act (w : ℕ) (K : EqSpace.{u}) (s : Fin w → I) (p : ((EqSpace.loopsIter ε w) K).X) :
    cubeEval ε w K (s, ((EqSpace.loopsIter ε w) K).act p) =
      K.act (cubeEval ε w K (fun i ↦ flip ε (s i), p)) := by
  induction w generalizing K with
  | zero => rfl
  | succ w ih =>
    rw [cubeEval_succ]
    exact congrArg (fun p ↦ loops.path p (s (Fin.last w))) (ih (K.loops ε) _ p)

/-- **The value of a `w`-fold loop at a point of the sphere `S^{wσ}`**, the cube modulo its
boundary. -/
def sphereEval (w : ℕ) (K : EqSpace.{u}) : C(RepSphere 0 w × ((EqSpace.loopsIter ε w) K).X, K.X) :=
  ⟨fun q ↦ descendFun K.pt (cubeEval ε w K) q.1 q.2,
    continuous_descendFun K.pt (cubeEval ε w K) (cubeEval_boundary ε w K)⟩

/-- On the image of a cube point in the representation sphere, `sphereEval` agrees with
`cubeEval`. -/
lemma sphereEval_repCube (w : ℕ) (K : EqSpace.{u}) (s : Fin w → I) (p : ((EqSpace.loopsIter ε w) K).X) :
    sphereEval ε w K (repCube w s, p) = cubeEval ε w K (s, p) :=
  descendFun_repCube K.pt (cubeEval ε w K) (cubeEval_boundary ε w K) s p

/-- Evaluating at the base point of the sphere gives the base point. -/
lemma sphereEval_pt_left (w : ℕ) (K : EqSpace.{u}) (p : ((EqSpace.loopsIter ε w) K).X) :
    sphereEval ε w K (RepSphere.pt 0 w, p) = K.pt :=
  descendFun_pt K.pt (cubeEval ε w K) p

/-- Evaluating the base point of the iterated loop space at any point of the sphere gives the base
point. -/
lemma sphereEval_pt_right (w : ℕ) (K : EqSpace.{u}) (y : RepSphere 0 w) :
    sphereEval ε w K (y, ((EqSpace.loopsIter ε w) K).pt) = K.pt := by
  by_cases hy : y = RepSphere.pt 0 w
  · rw [hy, sphereEval_pt_left]
  · obtain ⟨s, rfl⟩ := exists_repCube_eq w y hy
    rw [sphereEval_repCube, cubeEval_pt]

/-- A fixed point of the `w`-fold loops with reversal is an equivariant map on `S^{wσ}`. -/
lemma sphereEval_neg_one (w : ℕ) (K : EqSpace.{u}) (y : RepSphere 0 w)
    (p : ((EqSpace.loopsIter true w) K).X) (hp : ((EqSpace.loopsIter true w) K).act p = p) :
    sphereEval true w K ((-1 : C₂) • y, p) = K.act (sphereEval true w K (y, p)) := by
  by_cases hy : y = RepSphere.pt 0 w
  · rw [hy, RepSphere.pt_mem_fixedPoints, sphereEval_pt_left, K.act_pt]
  · obtain ⟨s, rfl⟩ := exists_repCube_eq w y hy
    rw [← repCube_symm, sphereEval_repCube, sphereEval_repCube]
    conv_lhs => rw [← hp]
    rw [cubeEval_act]
    refine congrArg (fun t ↦ K.act (cubeEval true w K (t, p))) (funext fun i ↦ ?_)
    exact unitInterval.symm_symm (s i)

/-! ### Representation spheres -/

/-- The representation sphere `S^{m+nσ}` as a pointed space with the self-map `σ` (`c = true`) or
the identity (`c = false`). -/
def rep (c : Bool) (m n : ℕ) : EqSpace.{0} where
  X := TopCat.of (RepSphere m n)
  act := if c then ⟨fun x ↦ (-1 : C₂) • x, continuous_const_smul _⟩ else .id _
  pt := RepSphere.pt m n
  act_pt := by
    cases c
    · rfl
    · exact RepSphere.pt_mem_fixedPoints _

/-- The fixed points of the `w`-fold loops of `S^{m+nσ}` are based equivariant maps on `S^{wσ}`. -/
def toBased (w m n : ℕ) : C({p : ((EqSpace.loopsIter true w) (rep true m n)).X // ((EqSpace.loopsIter true w)
    (rep true m n)).act p = p}, BasedEquivariantMaps C₂ (RepSphere 0 w) (RepSphere.pt 0 w)
      (RepSphere m n) (RepSphere.pt m n)) where
  toFun p := ⟨⟨fun y ↦ sphereEval true w (rep true m n) (y, p.1),
      (sphereEval true w (rep true m n)).continuous.comp (Continuous.prodMk_left p.1)⟩,
    sphereEval_pt_left true w _ p.1, fun g y ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, one_smul]
      · exact sphereEval_neg_one w (rep true m n) y p.1 p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (sphereEval true w (rep true m n)).continuous.comp
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))

/-- The base point of the iterated loop space of the representation sphere corresponds to the
constant based map. -/
lemma toBased_pt (w m n : ℕ) : toBased w m n ⟨((EqSpace.loopsIter true w) (rep true m n)).pt,
    ((EqSpace.loopsIter true w) (rep true m n)).act_pt⟩ =
      BasedEquivariantMaps.const RepSphere.pt_mem_fixedPoints :=
  Subtype.ext (ContinuousMap.ext fun y ↦ sphereEval_pt_right true w (rep true m n) y)

end EqSpace

end AtlasOfSpheres

end
