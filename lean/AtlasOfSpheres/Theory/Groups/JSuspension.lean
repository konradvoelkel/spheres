import AtlasOfSpheres.Theory.Groups.JHomomorphism

/-!
# The loop-space shift and the suspension of spheres

Steps (1) and (2) towards `StableJ` (`Theory/Groups/JStable.lean`), that `J` commutes with
suspension up to sign. `jHom` (`Theory/Groups/JHomomorphism.lean`) reads a family of cube loops in
`Ωⁿ Sⁿ` as a class in `πₘ₊₁₊ₙ(Sⁿ)` through `piGenLoopMulEquiv`, the shift of TauCeti's iterated
loop spaces.
This file computes that shift on representatives, shows that it carries "one more cube
direction, suspended by `σ : Sⁿ × I → Sⁿ⁺¹`" to TauCeti's suspension `E` of spheres, and
concludes that `E ∘ Jₙ` is `J` of the suspended family.

## Main results

* `JSuspension.piIteratedLoopSpaceMulEquiv_mk`, `JSuspension.piGenLoopMulEquiv_mk`: the shift
  `π_(m+1)(Ωⁿ X) ≃* π_(m+1+n)(X)` sends a family `p` of cube loops to `p` read as one cube, the
  homotopy directions first.
* `JSuspension.sphereSuspensionHom_piGenLoopMulEquiv`: if `F' s u = σ(F s (init u), u last)`, then
  `E` sends the class of `F` to the class of `F'`.
* `JSuspension.familyJ`: `J` of any family `R : SO(l) → Ωᵏ Sᵏ`; `jHomSucc` is `J` of `rotateLoop`.
* `JSuspension.suspLoop`: the suspension `Ωⁿ Sⁿ → Ωⁿ⁺¹ Sⁿ⁺¹`, `f ↦ (u ↦ σ(f (init u), u last))`; it
  commutes with the translation `translateLoop` and the path `translatePath` of `jHomSucc`.
* `JSuspension.sphereSuspensionHom_jHomSucc`: `E ∘ Jₙ` is `J` of the suspended family
  `A ↦ σ(A · qₙ, ·)`.

## What comes next

`Theory/Groups/JSuspensionHomotopy.lean` deforms the suspended family `A ↦ σ(A · qₙ, ·)` to
`A ↦ diag(A, 1) · qₙ₊₁` and concludes `E ∘ Jₙ = Jₙ₊₁ ∘ (A ↦ diag(1, A))`
(`sphereSuspensionHom_jHomSucc_eq`).
-/

namespace AtlasOfSpheres

open scoped unitInterval Topology Topology.Homotopy
open HomotopyGroup TauCeti TauCeti.BasedTopologicalSpace

namespace JSuspension

/-- **The shift `π_(m+1)(Ω^[k] X) ≃* π_(m+1+k)(X)` on representatives**: a family of iterated
loops whose cube loops are `p` goes to the cube `p` read in `m + 1 + k` directions, the homotopy
directions first. -/
theorem piIteratedLoopSpaceMulEquiv_mk :
    (k : ℕ) → (X : BasedTopologicalSpace.{0}) → (m : ℕ) →
    (q : Ω^ (Fin (m + 1)) (X.iteratedLoopSpace k).carrier (X.iteratedLoopSpace k).basepoint) →
    (p : Ω^ (Fin (m + 1)) (Ω^ (Fin k) X.carrier X.basepoint) GenLoop.const) →
    (∀ s, iteratedLoopSpaceHomeomorph k X (q s) = p s) →
      X.piIteratedLoopSpaceMulEquiv k m ⟦q⟧ =
        ⟦GenLoop.congr X.basepoint finSumFinEquiv (GenLoop.genLoopGenLoopEquiv X.basepoint p)⟧
  | 0, X, m, q, p, h => by
    rw [piIteratedLoopSpaceMulEquiv_zero]
    change (⟦q⟧ : HomotopyGroup (Fin (m + 1 + 0)) X.carrier X.basepoint) = _
    refine congrArg (fun r ↦ (⟦r⟧ : HomotopyGroup (Fin (m + 1 + 0)) X.carrier X.basepoint))
      (GenLoop.ext _ _ fun t ↦ ?_)
    change q t = p (fun i ↦ t ((finSumFinEquiv : Fin (m + 1) ⊕ Fin 0 ≃ _) (Sum.inl i)))
      (fun i ↦ t ((finSumFinEquiv : Fin (m + 1) ⊕ Fin 0 ≃ _) (Sum.inr i)))
    rw [← h]
    exact (iteratedLoopSpaceHomeomorph_zero_apply X _ _).symm
  | k + 1, X, m, q, p, h => by
    let p' : Ω^ (Fin (m + 1)) (Ω^ (Fin k) X.loopSpace.carrier X.loopSpace.basepoint)
        GenLoop.const :=
      GenLoop.map ⟨iteratedLoopSpaceHomeomorph k X.loopSpace,
        (iteratedLoopSpaceHomeomorph k X.loopSpace).continuous⟩
        (iteratedLoopSpaceHomeomorph_basepoint k X.loopSpace) q
    have ih := piIteratedLoopSpaceMulEquiv_mk k X.loopSpace m q p' fun _ ↦ rfl
    refine (DFunLike.congr_fun (piIteratedLoopSpaceMulEquiv_succ X k m) ⟦q⟧).trans ?_
    refine (congrArg (fun b ↦ congrMulEquiv (finCongr (by omega : m + k + 2 = m + 1 + (k + 1)))
      (pathLoopSpaceMulEquiv (X := X.carrier) (x := X.basepoint) (m + k)
        (congrMulEquiv (finCongr (by omega : m + 1 + k = m + k + 1)) b))) ih).trans ?_
    refine (congrArg (congrMulEquiv (finCongr (by omega : m + k + 2 = m + 1 + (k + 1))))
      ((congrArg (pathLoopSpaceMulEquiv (X := X.carrier) (x := X.basepoint) (m + k))
        (congrMulEquiv_mk (X := Path X.basepoint X.basepoint) (x := Path.refl X.basepoint)
          (finCongr (by omega : m + 1 + k = m + k + 1)) _)).trans
        (pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph _ _))).trans
      ((congrMulEquiv_mk _ _).trans ?_)
    refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
    have key : ∀ s₁ s₂ v₁ v₂ r₁ r₂, s₁ = s₂ → v₁ = v₂ → r₁ = r₂ →
        (iteratedLoopSpaceHomeomorph k X.loopSpace (q s₁) v₁ : Path X.basepoint X.basepoint) r₁ =
          (iteratedLoopSpaceHomeomorph k X.loopSpace (q s₂) v₂ : Path X.basepoint X.basepoint)
            r₂ := by
      rintro _ _ _ _ _ _ rfl rfl rfl; rfl
    refine (key _ _ _ _ _ _ ?_ ?_ ?_).trans
      ((iteratedLoopSpaceHomeomorph_succ_apply X k (q _) _).symm.trans
        (congrArg (fun g : Ω^ (Fin (k + 1)) X.carrier X.basepoint ↦ g _) (h _)))
    all_goals
      (try funext i)
      simp only [Homeomorph.sumArrowHomeomorphProdArrow, Equiv.sumArrowEquivProdArrow,
        ContinuousMap.coe_mk, Function.comp_apply, Equiv.toFun_as_coe, Equiv.coe_fn_mk]
      congr 1
    -- the loop parameter: `m + k + 1` on both sides
    ext; simp; omega

/-- **`piGenLoopMulEquiv` on representatives**: a family `p` of cube loops goes to `p` read as one
cube in `m + 1 + n` directions, the homotopy directions first. -/
theorem piGenLoopMulEquiv_mk (X : BasedTopologicalSpace.{0}) (n m : ℕ)
    (p : Ω^ (Fin (m + 1)) (Ω^ (Fin n) X.carrier X.basepoint) GenLoop.const) :
    piGenLoopMulEquiv X n m ⟦p⟧ =
      ⟦GenLoop.congr X.basepoint finSumFinEquiv (GenLoop.genLoopGenLoopEquiv X.basepoint p)⟧ :=
  piIteratedLoopSpaceMulEquiv_mk n X m _ p fun s ↦
    (iteratedLoopSpaceHomeomorph n X).apply_symm_apply (p s)

/-- **The loop-space shift turns the suspension of cube loops into the suspension of spheres.**
If `F'` is `F` with one more cube direction, the last, along which `σ : Sⁿ × I → Sⁿ⁺¹` suspends,
then the suspension `E : π_(m+n+1)(Sⁿ) → π_(m+n+2)(Sⁿ⁺¹)` carries the class of `F` to that of
`F'`, both read through `piGenLoopMulEquiv`. -/
theorem sphereSuspensionHom_piGenLoopMulEquiv {n m : ℕ} [NeZero n]
    (F : Ω^ (Fin (m + 1)) (Ω^ (Fin n) (Sphere n) (Sphere.pt n)) GenLoop.const)
    (F' : Ω^ (Fin (m + 1)) (Ω^ (Fin (n + 1)) (Sphere (n + 1)) (Sphere.pt (n + 1))) GenLoop.const)
    (hF : ∀ s u, F' s u = sphereSuspensionMap n (F s (Fin.init u), u (Fin.last n))) :
    sphereSuspensionHom n (m + n)
        (congrMulEquiv (finCongr (by omega : m + 1 + n = m + n + 1))
          (piGenLoopMulEquiv ⟨Sphere n, Sphere.pt n⟩ n m ⟦F⟧)) =
      congrMulEquiv (finCongr (by omega : m + 1 + (n + 1) = m + n + 2))
        (piGenLoopMulEquiv ⟨Sphere (n + 1), Sphere.pt (n + 1)⟩ (n + 1) m ⟦F'⟧) := by
  rw [piGenLoopMulEquiv_mk, piGenLoopMulEquiv_mk, congrMulEquiv_mk, congrMulEquiv_mk]
  refine sphereSuspensionHom_mk _ _ fun t ↦ ?_
  simp only [GenLoop.congr_apply, GenLoop.genLoopGenLoopEquiv_apply, hF]
  -- the cube directions match by `congr`; the suspension direction is `m + n + 1` on both sides
  congr 3
  ext; simp; omega

/-! ### Suspending a cube loop in one more direction -/

/-- The path `translatePath j q` of `jHomSucc` at time `t`, pointwise: `q` along the parameter of
mathlib's `reflTransSymm`. -/
theorem translatePath_apply {N X : Type*} [TopologicalSpace X] [DecidableEq N] {x : X} (j : N)
    (q : GenLoop N X x) (t : I) (u : N → I) :
    translatePath j q t u = GenLoop.toLoop j q
      ⟨Path.Homotopy.reflTransSymmAux (σ t, u j), Path.Homotopy.reflTransSymmAux_mem_I _⟩
      (Cube.splitAt j u).2 :=
  rfl

section Susp

variable (n : ℕ) [NeZero n]

/-- `(f, u) ↦ σ(f (init u), u last)`: a cube loop in `Sⁿ` suspended along one more cube direction,
the last. -/
noncomputable def suspCube :
    C(GenLoop (Fin n) (Sphere n) (Sphere.pt n) × (Fin (n + 1) → I), Sphere (n + 1)) where
  toFun x := sphereSuspensionMap n (x.1 (Fin.init x.2), x.2 (Fin.last n))
  continuous_toFun := by
    refine (sphereSuspensionMap n).continuous.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (show Continuous fun x : GenLoop (Fin n) (Sphere n) (Sphere.pt n) × (Fin (n + 1) → I) ↦
          fun i : Fin n ↦ x.2 i.castSucc by fun_prop))
    · exact (continuous_apply _).comp continuous_snd

/-- `suspCube` sends the boundary of the cube to the base point when the loop does. -/
theorem suspCube_boundary (f : GenLoop (Fin n) (Sphere n) (Sphere.pt n)) (u : Fin (n + 1) → I)
    (hu : u ∈ Cube.boundary (Fin (n + 1))) : suspCube n (f, u) = Sphere.pt (n + 1) := by
  obtain ⟨i, hi⟩ := hu
  refine sphereSuspensionMap_eq_sphereNorthPole_iff.2 ?_
  induction i using Fin.lastCases with
  | last => exact Or.inr hi
  | cast k => exact Or.inl (f.property _ ⟨k, hi⟩)

/-- The suspension `Ωⁿ Sⁿ → Ωⁿ⁺¹ Sⁿ⁺¹`, `f ↦ (u ↦ σ(f (init u), u last))`. -/
noncomputable def suspLoop :
    C(GenLoop (Fin n) (Sphere n) (Sphere.pt n), GenLoop (Fin (n + 1)) (Sphere (n + 1))
      (Sphere.pt (n + 1))) where
  toFun f := ⟨(suspCube n).curry f, fun u hu ↦ suspCube_boundary n f u hu⟩
  continuous_toFun := Continuous.subtype_mk (suspCube n).curry.continuous _

variable {n}

/-- `suspLoop n f` at `u` is the suspension of `f (init u)` at the height `u last`. -/
theorem suspLoop_apply (f : GenLoop (Fin n) (Sphere n) (Sphere.pt n)) (u : Fin (n + 1) → I) :
    suspLoop n f u = sphereSuspensionMap n (f (Fin.init u), u (Fin.last n)) :=
  rfl

/-- The suspension of the constant loop is the constant loop. -/
theorem suspLoop_const :
    suspLoop n (GenLoop.const : GenLoop (Fin n) (Sphere n) (Sphere.pt n)) = GenLoop.const :=
  GenLoop.ext _ _ fun _ ↦ sphereSuspensionMap_eq_sphereNorthPole_iff.2 (Or.inl rfl)

/-- `toLoop` in a direction `j` of `Sⁿ` commutes with the suspension. -/
theorem toLoop_suspLoop (j : Fin n) (g : GenLoop (Fin n) (Sphere n) (Sphere.pt n)) (s : I)
    (v : { k // k ≠ j.castSucc } → I) :
    GenLoop.toLoop j.castSucc (suspLoop n g) s v =
      sphereSuspensionMap n (GenLoop.toLoop j g s
        (fun k ↦ v ⟨k.val.castSucc, fun h ↦ k.property (Fin.castSucc_injective _ h)⟩),
        v ⟨Fin.last n, (Fin.castSucc_lt_last j).ne'⟩) := by
  rw [GenLoop.toLoop_apply, GenLoop.toLoop_apply, suspLoop_apply]
  congr 2
  · congr 1
    funext i
    simp only [Fin.init, Cube.insertAt, Homeomorph.funSplitAt_symm_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [dite_eq_right (fun h' ↦ h (Fin.castSucc_injective _ h')), dite_eq_right h]
  · simp only [Cube.insertAt, Homeomorph.funSplitAt_symm_apply]
    rw [dite_eq_right (Fin.castSucc_lt_last j).ne']

/-- The translation `f ↦ f · q⁻¹` of `jHomSucc` commutes with the suspension. -/
theorem suspLoop_translateLoop (j : Fin n) (q f : GenLoop (Fin n) (Sphere n) (Sphere.pt n)) :
    suspLoop n (translateLoop j q f) = translateLoop j.castSucc (suspLoop n q) (suspLoop n f) := by
  refine GenLoop.ext _ _ fun u ↦ ?_
  simp only [translateLoop, ContinuousMap.coe_mk, suspLoop_apply, GenLoop.fromLoop_apply,
    Path.trans_apply, Path.symm_apply, Fin.init, Function.comp_apply]
  split_ifs <;> rw [toLoop_suspLoop] <;> rfl

/-- The path of `jHomSucc` from `q · q⁻¹` to the constant loop commutes with the suspension. -/
theorem suspLoop_translatePath (j : Fin n) (q : GenLoop (Fin n) (Sphere n) (Sphere.pt n))
    (t : I) : suspLoop n (translatePath j q t) = translatePath j.castSucc (suspLoop n q) t := by
  -- both sides are `toLoop` of `q`, or of its suspension, at the same parameter of `reflTransSymm`
  refine GenLoop.ext _ _ fun u ↦ ?_
  rw [suspLoop_apply, translatePath_apply, translatePath_apply, toLoop_suspLoop]
  rfl

end Susp

/-! ### `J` of a family of cube loops, and its suspension -/

/-- `J` of a family `R : G → Ωᵏ Sᵏ`: the class of `s ↦ R(a s) · R(1)⁻¹`, moved to the constant loop
along `translatePath` and read in `πₘ₊₁₊ₖ(Sᵏ)`. `jHomSucc` is `J` of the family `rotateLoop`
(`jHomSucc_eq_familyJ`). -/
noncomputable def familyJ (l k m : ℕ) (hk : 0 < k)
    (R : C(SO l, GenLoop (Fin k) (Sphere k) (Sphere.pt k))) :
    SOPi l (m + 1) →* SpherePi k (m + 1 + k) :=
  (((piGenLoopMulEquiv ⟨Sphere k, Sphere.pt k⟩ k m).toMonoidHom.comp
    (homotopyGroupMulEquivOfPath (N := Fin (m + 1))
      (translatePath ⟨0, hk⟩ (R 1))).toMonoidHom).comp
    (HomotopyGroup.mapHom (N := Fin (m + 1)) (translateLoop ⟨0, hk⟩ (R 1)) rfl)).comp
    (HomotopyGroup.mapHom (N := Fin (m + 1)) R rfl)

/-- `jHomSucc` is `familyJ` of the family `A ↦ A · qₙ`. -/
theorem jHomSucc_eq_familyJ (n m : ℕ) (hn : 0 < n) (a : SOPi n (m + 1)) :
    jHomSucc n m hn a = familyJ n n m hn (rotateLoop n) a := by
  induction a using Quotient.inductionOn with
  | h α => rfl

/-- Transport of homotopy classes along two paths that agree pointwise, from base points that are
equal, of representatives that agree pointwise. -/
theorem homotopyGroupTransport_congr_of_eq {N X : Type*} [Fintype N]
    [TopologicalSpace X] {x x' z : X} (h : x = x') (γ : Path x z) (γ' : Path x' z)
    (hγ : ∀ t, γ t = γ' t) (f : Ω^ N X x) (f' : Ω^ N X x') (hf : ∀ s, f s = f' s) :
    homotopyGroupTransport γ (⟦f⟧ : HomotopyGroup N X x) = homotopyGroupTransport γ' ⟦f'⟧ := by
  subst h
  obtain rfl : γ = γ' := Path.ext (funext hγ)
  obtain rfl : f = f' := GenLoop.ext _ _ hf
  rfl

/-- **Step (2): the suspension of `J` is `J` of the suspended family.** `E ∘ Jₙ` is `J` of the
family `A ↦ σ(A · qₙ, ·)` in `Ωⁿ⁺¹ Sⁿ⁺¹`. -/
theorem sphereSuspensionHom_jHomSucc (n m : ℕ) [NeZero n] (hn : 0 < n) (a : SOPi n (m + 1)) :
    sphereSuspensionHom n (m + n)
        (congrMulEquiv (finCongr (by omega : m + 1 + n = m + n + 1)) (jHomSucc n m hn a)) =
      congrMulEquiv (finCongr (by omega : m + 1 + (n + 1) = m + n + 2))
        (familyJ n (n + 1) m (Nat.succ_pos n) ((suspLoop n).comp (rotateLoop n)) a) := by
  let j : Fin n := ⟨0, hn⟩
  let q := cubeCollapse n
  let T := translateLoop j q
  obtain ⟨F, hF⟩ := Quotient.exists_rep (homotopyGroupMulEquivOfPath (N := Fin (m + 1))
    (translatePath j q) (HomotopyGroup.map T rfl (HomotopyGroup.map (rotateLoop n) rfl a)))
  have hJ : jHomSucc n m hn a = piGenLoopMulEquiv ⟨Sphere n, Sphere.pt n⟩ n m ⟦F⟧ :=
    (jHomSucc_eq_familyJ n m hn a).trans (congrArg (piGenLoopMulEquiv _ n m) hF.symm)
  rw [hJ, sphereSuspensionHom_piGenLoopMulEquiv F (GenLoop.map (suspLoop n) suspLoop_const F)
    fun _ _ ↦ rfl]
  refine congrArg _ (congrArg (piGenLoopMulEquiv ⟨Sphere (n + 1), Sphere.pt (n + 1)⟩ (n + 1) m) ?_)
  have e1 : (⟦GenLoop.map (suspLoop n) suspLoop_const F⟧ : HomotopyGroup (Fin (m + 1))
      (GenLoop (Fin (n + 1)) (Sphere (n + 1)) (Sphere.pt (n + 1))) GenLoop.const) =
      HomotopyGroup.map (suspLoop n) suspLoop_const
        (homotopyGroupTransport (translatePath j q)
          (HomotopyGroup.map T rfl (HomotopyGroup.map (rotateLoop n) rfl a))) :=
    congrArg (HomotopyGroup.map (suspLoop n) suspLoop_const) hF
  refine e1.trans ((map_homotopyGroupTransport_of_homotopic (suspLoop n) _ suspLoop_const
    (P := ((translatePath j q).map (suspLoop n).continuous).cast rfl suspLoop_const.symm)
    (Path.Homotopic.refl _) _).trans ?_)
  induction a using Quotient.inductionOn with
  | h α =>
    refine (homotopyGroupTransport_congr_of_eq (suspLoop_translateLoop j q q) _ _
      (suspLoop_translatePath j q) _
      (GenLoop.map (translateLoop j.castSucc (suspLoop n q)) rfl
        (GenLoop.map (suspLoop n) rfl (GenLoop.map (rotateLoop n) rfl α)))
      fun s ↦ suspLoop_translateLoop j q _).trans ?_
    rfl

end JSuspension

end AtlasOfSpheres
