import AtlasOfSpheres.Theory.Groups.JHomomorphism

/-!
# The loop-space shift and the suspension of spheres

First step towards `StableJ` (`Theory/Groups/JStable.lean`), that `J` commutes with suspension up to
sign. `jHom` (`Theory/Groups/JHomomorphism.lean`) reads a family of cube loops in `Ωⁿ Sⁿ` as a
class in `πₘ₊₁₊ₙ(Sⁿ)` through `piGenLoopMulEquiv`, the shift of TauCeti's iterated loop spaces.
This file computes that shift on representatives and shows that it carries "one more cube
direction, suspended by `σ : Sⁿ × I → Sⁿ⁺¹`" to TauCeti's suspension `E` of spheres.

## Main results

* `JSuspension.piIteratedLoopSpaceMulEquiv_mk`, `JSuspension.piGenLoopMulEquiv_mk`: the shift
  `π_(m+1)(Ωⁿ X) ≃* π_(m+1+n)(X)` sends a family `p` of cube loops to `p` read as one cube, the
  homotopy directions first.
* `JSuspension.sphereSuspensionHom_piGenLoopMulEquiv`: if `F' s u = σ(F s (init u), u last)`, then
  `E` sends the class of `F` to the class of `F'`.

## What is missing for `StableJ`

The rest of the plan (estimate: three packages): the suspended family commutes with the translation
by `q⁻¹` and with the path `translatePath` of `jHomSucc` (mathlib's `reflTransSymm` is an explicit
formula, so pointwise); the homotopy between `σ(A · qₙ, ·)` and `(A ⊕ 1) · qₙ₊₁`, through TauCeti's
radial `σ`, which is not rotation-equivariant on the nose; and `StableJ` itself by induction along
the stabilizations.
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
    show (⟦q⟧ : HomotopyGroup (Fin (m + 1 + 0)) X.carrier X.basepoint) = _
    refine congrArg (fun r ↦ (⟦r⟧ : HomotopyGroup (Fin (m + 1 + 0)) X.carrier X.basepoint))
      (GenLoop.ext _ _ fun t ↦ ?_)
    show q t = p (fun i ↦ t ((finSumFinEquiv : Fin (m + 1) ⊕ Fin 0 ≃ _) (Sum.inl i)))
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

end JSuspension

end AtlasOfSpheres
