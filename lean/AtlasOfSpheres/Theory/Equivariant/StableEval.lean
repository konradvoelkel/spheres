import AtlasOfSpheres.Theory.Realization.SphereSuspension
import AtlasOfSpheres.Theory.Realization.SmashSuspension

/-!
# Iterated loops of representation spheres as maps on cubes, and suspensions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A class of `π_{n+1}` of the (fixed points of the) `w`-fold loops of `S^{d+qσ}`, read on the cube
`I^{n+1} × I^w`, is a class of `π_{n+1+w}(S^{d+q})`, for an order of the coordinates of the cube
and of the sphere (`cubeVal`). With the new coordinates placed last, both suspensions of
`SphereSuspension.lean` become TauCeti's suspension (`cubeVal_circle`, `cubeVal_sign`).
-/

open CategoryTheory TauCeti Topology
open scoped unitInterval

noncomputable section

namespace AtlasOfSpheres

open EqSpace RepSphere Realization AlgebraicGeometry

/-- Reindexing the coordinates of a sphere by `r` and then identifying it with the standard sphere
by `β` is identifying it by `r.trans β`. -/
lemma PSph.toSphere_reindex {J J' : Type} [Fintype J] [Fintype J'] {k : ℕ} (r : J ≃ J')
    (β : J' ≃ Fin k) (x : PSph J) :
    PSph.toSphere β (PSph.reindex r x) = PSph.toSphere (r.trans β) x := by
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [PSph.toSphere_last, PSph.toSphere_last, PSph.reindex_apply]
    rfl
  · obtain ⟨j, rfl⟩ := (r.trans β).surjective i
    rw [PSph.toSphere_castSucc]
    refine (PSph.toSphere_castSucc β _ (r j)).trans ?_
    rw [PSph.reindex_apply, Option.map_some, Equiv.symm_apply_apply]

/-- An order of two groups of coordinates with a further one (`a + b = 1`) at the end. -/
def stepIndex {m n k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)] (e : Fin n ⊕ Fin m ≃ Fin k) :
    Fin (n + b) ⊕ Fin (m + a) ≃ Fin (k + 1) :=
  (smashIndex m n a b).symm.trans (PSph.sucIndex (Fin b ⊕ Fin a) e)

/-- `stepIndex` sends the coordinates of the first factor of the smash to the same coordinates in
`Fin (k + 1)`. -/
lemma stepIndex_inl {m n k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)] (e : Fin n ⊕ Fin m ≃ Fin k)
    (x : Fin n ⊕ Fin m) : stepIndex a b e (smashIndex m n a b (.inl x)) = (e x).castSucc :=
  (congrArg _ (Equiv.symm_apply_apply _ _)).trans (PSph.sucIndex_inl e x)

/-- `stepIndex` sends the coordinates of the new factor of the smash to the last index. -/
lemma stepIndex_inr {m n k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)] (e : Fin n ⊕ Fin m ≃ Fin k)
    (u : Fin b ⊕ Fin a) : stepIndex a b e (smashIndex m n a b (.inr u)) = Fin.last k :=
  (congrArg _ (Equiv.symm_apply_apply _ _)).trans (PSph.sucIndex_inr e u)

/-- The representation sphere with ordered coordinates. -/
def repToSphere {d q k : ℕ} (β : Fin q ⊕ Fin d ≃ Fin k) : RepSphere d q ≃ₜ Sphere k :=
  (RepSphere.toPSph d q).trans (PSph.toSphere β)

/-- The ordered-coordinate identification sends the base point to the base point. -/
lemma repToSphere_pt {d q k : ℕ} (β : Fin q ⊕ Fin d ≃ Fin k) :
    repToSphere β (RepSphere.pt d q) = Sphere.pt k :=
  (PSph.toSphere_eq_iff β _).2 RepSphere.toPSph_pt

/-- Under the ordered-coordinate identifications, the smash of representation spheres corresponds to
the smash of the underlying spheres. -/
lemma repToSphere_smash {d q k : ℕ} (a b : ℕ) [Unique (Fin b ⊕ Fin a)]
    (β : Fin q ⊕ Fin d ≃ Fin k) (x : RepSphere d q) (c : RepSphere a b) :
    repToSphere (stepIndex a b β) (RepSphere.smash d q a b (x, c)) =
      PSph.toSphere (PSph.sucIndex (Fin b ⊕ Fin a) β)
        (PSph.smash _ _ ((PSph.toSphere β).symm (repToSphere β x), RepSphere.toPSph a b c)) := by
  refine (congrArg (PSph.toSphere _) (RepSphere.toPSph_smash x c)).trans ?_
  rw [PSph.toSphere_reindex]
  have h : (smashIndex d q a b).trans (stepIndex a b β) = PSph.sucIndex (Fin b ⊕ Fin a) β :=
    Equiv.ext fun x ↦ congrArg (PSph.sucIndex (Fin b ⊕ Fin a) β) (Equiv.symm_apply_apply _ _)
  rw [h]
  exact congrArg (fun y ↦ PSph.toSphere _ (PSph.smash _ _ (y, _)))
    (Homeomorph.symm_apply_apply _ _).symm

namespace EqSpace

/-- Evaluation of iterated loops commutes with a family of maps of equivariant spaces. -/
lemma Family.cubeEval_loopsIter (ε : Bool) {C : TopCat.{0}} (w : ℕ) {K K' : EqSpace.{0}}
    (Φ : Family C K K') (s : Fin w → I) (c : C) (p : ((EqSpace.loops ε)^[w] K).X) :
    cubeEval ε w K' (s, (Φ.loopsIter ε w).ν (c, p)) = Φ.ν (c, cubeEval ε w K (s, p)) := by
  induction w generalizing K K' with
  | zero => rfl
  | succ w ih =>
    rw [cubeEval_succ, cubeEval_succ]
    exact congrArg (fun p ↦ EqSpace.loops.path p (s (Fin.last w)))
      (ih (Φ.loops ε) (fun i ↦ s i.castSucc) p)

end EqSpace

section Val

variable {S : Scheme.{0}} (ε c : Bool) {d q n w i k : ℕ}

/-- The value of a fixed point of the `w`-fold loops at a point of `S^{wσ}`. -/
def fixEval (d q w : ℕ) : C(RepSphere 0 w × ((loops ε)^[w] (rep c d q)).Fix, RepSphere d q) :=
  (sphereEval ε w (rep c d q)).comp ⟨fun x ↦ (x.1, x.2.1), by fun_prop⟩

/-- **A class of the homotopy groups of the `w`-fold loops of `S^{d+qσ}` as a class of the homotopy
groups of `S^{d+q}`**, for an order of the coordinates of the cube and of the sphere. -/
def cubeVal (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) (β : Fin q ⊕ Fin d ≃ Fin k) :
    HomotopyGroup (Fin (n + 1)) ((loops ε)^[w] (rep c d q)).Fix ((loops ε)^[w] (rep c d q)).fixPt →*
      SpherePi k (i + 1) :=
  (HomotopyGroup.homeomorphMulEquivOfEq (repToSphere β) (repToSphere_pt β)).toMonoidHom.comp
    ((HomotopyGroup.congrMulEquiv cb).toMonoidHom.comp
      (extProdHom (fixEval ε c d q w) (fun p ↦ sphereEval_pt_left ε w (rep c d q) p.1)
        (m₀ := ((loops ε)^[w] (rep c d q)).fixPt)
        (fun y ↦ sphereEval_pt_right ε w (rep c d q) y) (repCube w) (repCube_boundary w)))

/-- The value of `cubeVal` on a class `⟦γ⟧` is the class of an explicit loop `δ` in `Sphere k`,
obtained by evaluating the cube coordinates. -/
lemma cubeVal_mk (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) (β : Fin q ⊕ Fin d ≃ Fin k)
    (γ : GenLoop (Fin (n + 1)) ((loops ε)^[w] (rep c d q)).Fix ((loops ε)^[w] (rep c d q)).fixPt) :
    ∃ δ : GenLoop (Fin (i + 1)) (Sphere k) (Sphere.pt k),
      (∀ t, δ t = repToSphere β (cubeEval ε w (rep c d q)
        (fun j ↦ t (cb (.inr j)), (γ fun j ↦ t (cb (.inl j))).1))) ∧
        cubeVal ε c cb β ⟦γ⟧ = ⟦δ⟧ := by
  refine ⟨_, fun t ↦ ?_, congrArg (HomotopyGroup.homeomorphMulEquivOfEq (repToSphere β)
    (repToSphere_pt β)) (HomotopyGroup.congrEquiv_mk _ _)⟩
  refine (GenLoop.map_apply _ _ _ t).trans (congrArg (repToSphere β) ?_)
  refine (GenLoop.congr_apply _ _ t).trans ?_
  exact sphereEval_repCube ε w (rep c d q) _ _

/-- **The suspension by `S¹` in the last simplicial coordinate is TauCeti's suspension.** -/
theorem cubeVal_circle [NeZero k] (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1))
    (β : Fin q ⊕ Fin d ≃ Fin k)
    (x : HomotopyGroup (Fin (n + 1)) ((loops ε)^[w] (rep c d q)).Fix
      ((loops ε)^[w] (rep c d q)).fixPt) :
    cubeVal ε c (d := d + 1) (n := n + 1) (stepIndex 0 1 cb) (stepIndex 1 0 β)
      (HomotopyGroup.congrMulEquiv finSumFinEquiv (extProdHom
        (m₀ := ((loops ε)^[w] (rep c d q)).fixPt) (m₀' := ((loops ε)^[w] (rep c (d + 1) q)).fixPt)
        ((circlePairing c d q).loopsIter ε w).fix
        (fun k ↦ Subtype.ext (((circlePairing c d q).loopsIter ε w).left k.1))
        ((circlePairing c d q).loopsIter ε w).fix_pt circleCube circleCube_boundary x)) =
      sphereSuspensionHom k i (cubeVal ε c cb β x) := by
  induction x using Quotient.inductionOn with | h γ
  obtain ⟨δ, hδ, e⟩ := cubeVal_mk ε c cb β γ
  rw [e]
  refine (congrArg _ (HomotopyGroup.congrEquiv_mk _ _)).trans ?_
  obtain ⟨Q, hQ, e'⟩ := cubeVal_mk ε c (d := d + 1) (n := n + 1) (stepIndex 0 1 cb)
    (stepIndex 1 0 β) (GenLoop.congr _ finSumFinEquiv (extLoop
        (m₀ := ((loops ε)^[w] (rep c d q)).fixPt) (m₀' := ((loops ε)^[w] (rep c (d + 1) q)).fixPt)
        ((circlePairing c d q).loopsIter ε w).fix
        (fun k ↦ Subtype.ext (((circlePairing c d q).loopsIter ε w).left k.1))
        ((circlePairing c d q).loopsIter ε w).fix_pt circleCube circleCube_boundary γ))
  refine e'.trans (PSph.mk_eq_sphereSuspensionHom β
    (fun s ↦ toPSph 1 0 (circleCube fun _ ↦ s)) over_circleCube δ Q fun t ↦ ?_)
  rw [hQ, hδ]
  refine Eq.trans (congrArg (repToSphere _) ?_) (repToSphere_smash 1 0 β _ _)
  have h := Family.cubeEval_loopsIter ε w (circlePairing c d q).toFamily
    (fun j ↦ t (stepIndex 0 1 cb (.inr j))) (circleCube fun j ↦ t (stepIndex 0 1 cb
      (.inl (Fin.natAdd (n + 1) j)))) (γ fun j ↦ t (stepIndex 0 1 cb (.inl (Fin.castAdd 1 j)))).1
  rw [← Pairing.loopsIter_toFamily] at h
  refine h.trans ?_
  have h₁ (j : Fin w) : stepIndex 0 1 cb (.inr j) = (cb (.inr j)).castSucc :=
    stepIndex_inl 0 1 cb (.inr j)
  have h₂ (j : Fin (n + 1)) : stepIndex 0 1 cb (.inl (Fin.castAdd 1 j)) = (cb (.inl j)).castSucc :=
    stepIndex_inl 0 1 cb (.inl j)
  have h₃ (j : Fin 1) : stepIndex 0 1 cb (.inl (Fin.natAdd (n + 1) j)) = Fin.last (i + 1) :=
    stepIndex_inr 0 1 cb (.inl j)
  simp only [h₁, h₂, h₃]
  rfl

/-- **The suspension by `S^σ` in the last loop coordinate is TauCeti's suspension.** -/
theorem cubeVal_sign [NeZero k] {R : Realization S Unit} {l : R.GmLoop ε} (G : GmSphere l c)
    (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) (β : Fin q ⊕ Fin d ≃ Fin k)
    (x : HomotopyGroup (Fin (n + 1)) ((loops ε)^[w] (rep c d q)).Fix
      ((loops ε)^[w] (rep c d q)).fixPt) :
    cubeVal ε c (q := q + 1) (w := w + 1) (stepIndex 1 0 cb) (stepIndex 0 1 β)
      (HomotopyGroup.map (x := ((loops ε)^[w] (rep c d q)).fixPt)
        (y := ((loops ε)^[w + 1] (rep c d (q + 1))).fixPt)
        (((gmFamily G d q).loopsIter ε w).fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
        (((gmFamily G d q).loopsIter ε w).fix_pt _) x) =
      sphereSuspensionHom k i (cubeVal ε c cb β x) := by
  induction x using Quotient.inductionOn with | h γ
  obtain ⟨δ, hδ, e⟩ := cubeVal_mk ε c cb β γ
  rw [e]
  obtain ⟨Q, hQ, e'⟩ := cubeVal_mk ε c (q := q + 1) (w := w + 1) (stepIndex 1 0 cb)
    (stepIndex 0 1 β) (GenLoop.map (x := ((loops ε)^[w] (rep c d q)).fixPt)
        (y := ((loops ε)^[w + 1] (rep c d (q + 1))).fixPt)
        (((gmFamily G d q).loopsIter ε w).fix.comp ⟨fun k ↦ ((1 : I), k), by fun_prop⟩)
        (((gmFamily G d q).loopsIter ε w).fix_pt _) γ)
  refine Eq.trans ?_ (e'.trans (PSph.mk_eq_sphereSuspensionHom β
    (fun s ↦ toPSph 0 1 (repCube 1 fun _ ↦ s)) over_repCube δ Q fun t ↦ ?_))
  · rfl
  rw [hQ, hδ]
  refine Eq.trans (congrArg (repToSphere _) ?_) (repToSphere_smash 0 1 β _ _)
  have h := Family.cubeEval_loopsIter ε w (gmFamily G d q)
    (fun j ↦ t (stepIndex 1 0 cb (.inr j.castSucc))) (1 : I)
      (γ fun j ↦ t (stepIndex 1 0 cb (.inl j))).1
  refine (congrArg (fun p ↦ loops.path p (t (stepIndex 1 0 cb (.inr (Fin.last w))))) h).trans ?_
  have h₁ (j : Fin w) : stepIndex 1 0 cb (.inr j.castSucc) = (cb (.inr j)).castSucc :=
    stepIndex_inl 1 0 cb (.inr j)
  have h₂ (j : Fin (n + 1)) : stepIndex 1 0 cb (.inl j) = (cb (.inl j)).castSucc :=
    stepIndex_inl 1 0 cb (.inl j)
  have h₃ : stepIndex 1 0 cb (.inr (Fin.last w)) = Fin.last (i + 1) :=
    stepIndex_inr 1 0 cb (.inr 0)
  simp only [h₁, h₂, h₃]
  exact congrArg (fun r ↦ RepSphere.smash d q 0 1 (_, repCube 1 fun _ ↦ r)) (param_right _)

end Val

end AtlasOfSpheres

end
