module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantUnderlying
public import AtlasOfSpheres.Theory.Equivariant.EquivariantRange
public import AtlasOfSpheres.Theory.Classical.Freudenthal

/-!
# The loop map of a sphere into the loops of its suspension

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a map `sm : X × Z → X'` that is constant on `X × {z₀}` and a cube `κ : Iᴷ → Z` that is `z₀` on
the boundary, `loopMap` is `X → Ωᴷ X'`, `x ↦ (s ↦ sm (x, κ s))`. For the smash map of a
representation sphere `S^{d + qσ}` with a circle (`S¹` or `S^σ`) this is the map
`Sᵏ → ΩSᵏ⁺¹`, `k = d + q`, of Freudenthal's theorem, and it is `(2k - 1)`-connected
(`isNConnected_loopMap_smash`): on `π_{m+1}` it is TauCeti's suspension
(`loopMap_smash_suspension`, from `underlying_suspension_core`), which is bijective for
`m + 2 < 2k` and onto for `m + 2 ≤ 2k` (`Freudenthal.lean`).
-/

@[expose] public section

open TauCeti Metric Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

section LoopMap

variable {X Z X' K : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace X']
  {z₀ : Z} {x₀' : X'}

/-- **The loop map** `X → Ωᴷ X'`, `x ↦ (s ↦ sm (x, κ s))`. -/
def loopMap (sm : C(X × Z, X')) (hsm : ∀ x, sm (x, z₀) = x₀') (κ : C(I^K, Z))
    (hκ : ∀ s ∈ Cube.boundary K, κ s = z₀) : C(X, Ω^ K X' x₀') where
  toFun x := ⟨sm.comp ⟨fun s ↦ (x, κ s), by fun_prop⟩, fun s hs ↦ by
    change sm (x, κ s) = x₀'
    rw [hκ s hs, hsm]⟩
  continuous_toFun := Continuous.subtype_mk
    (sm.comp ((ContinuousMap.id X).prodMap κ)).curry.continuous _

/-- The loop `loopMap sm hsm κ hκ x` takes the value `sm (x, κ s)` at `s`. -/
@[simp]
theorem loopMap_apply (sm : C(X × Z, X')) (hsm : ∀ x, sm (x, z₀) = x₀') (κ : C(I^K, Z))
    (hκ : ∀ s ∈ Cube.boundary K, κ s = z₀) (x : X) (s : I^K) :
    loopMap sm hsm κ hκ x s = sm (x, κ s) := rfl

/-- If `sm (x₀, ·)` is constant at the base point, `loopMap` at `x₀` is the constant loop. -/
theorem loopMap_basepoint (sm : C(X × Z, X')) (hsm : ∀ x, sm (x, z₀) = x₀') (κ : C(I^K, Z))
    (hκ : ∀ s ∈ Cube.boundary K, κ s = z₀) {x₀ : X} (h : ∀ z, sm (x₀, z) = x₀') :
    loopMap sm hsm κ hκ x₀ = GenLoop.const :=
  GenLoop.ext _ _ fun s ↦ h (κ s)

end LoopMap

/-- **Connectivity from one base point.** A map of path connected spaces that is injective on
`π_{m+1}` for `m + 2 < N` and onto for `m + 2 ≤ N`, at one base point, is `(N - 1)`-connected. -/
theorem isNConnected_of_basepoint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) {x₀ : X} {y₀ : Y} (h₀ : f x₀ = y₀)
    (N : ℕ)
    (hinj : ∀ m, m + 2 < N → Function.Injective (HomotopyGroup.map (N := Fin (m + 1)) f h₀))
    (hsurj : ∀ m, m + 2 ≤ N → Function.Surjective (HomotopyGroup.map (N := Fin (m + 1)) f h₀)) :
    f.IsNConnected (N - 1) := by
  subst h₀
  refine ⟨fun y ↦ ⟨x₀, PathConnectedSpace.joined _ _⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · refine (ContinuousMap.injective_map_iff_of_path _ (PathConnectedSpace.somePath x₀ x)).1 ?_
    rcases k with _ | m
    · have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) x₀).1 inferInstance
      exact Function.injective_of_subsingleton _
    · exact hinj m (by omega)
  · refine (ContinuousMap.surjective_map_iff_of_path _ (PathConnectedSpace.somePath x₀ x)).1 ?_
    rcases k with _ | m
    · have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) (f x₀)).1
        inferInstance
      exact fun y ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
    · exact hsurj m (by omega)

section Sphere

variable {d q a' b' : ℕ} [Unique (Fin b' ⊕ Fin a')] (κ : C(I^(Fin 1), RepSphere a' b'))
  (hκ₀ : ∀ s ∈ Cube.boundary (Fin 1), κ s = RepSphere.pt a' b')

/-- The loop map of `S^{d + qσ}` for the smash product with a circle. -/
abbrev sphereLoopMap (d q : ℕ) :
    C(RepSphere d q, Ω^ (Fin 1) (RepSphere (d + a') (q + b')) (RepSphere.pt (d + a') (q + b'))) :=
  loopMap (RepSphere.smash d q a' b') (RepSphere.isSmash d q a' b').apply_right κ hκ₀

omit [Unique (Fin b' ⊕ Fin a')] in
/-- At the base point of the representation sphere, `sphereLoopMap` is the constant loop. -/
theorem sphereLoopMap_pt (d q : ℕ) :
    sphereLoopMap κ hκ₀ d q (RepSphere.pt d q) = GenLoop.const :=
  loopMap_basepoint _ _ _ _ (RepSphere.isSmash d q a' b').apply_left

variable (hκ : ∀ s : I, PSph.Over (RepSphere.toPSph a' b' (κ fun _ ↦ s)) s)
include hκ

/-- **On `π_{m+1}` the loop map is TauCeti's suspension**, read through an order `β` of the
coordinates of the sphere and the loop-space shift. -/
theorem loopMap_smash_suspension {k : ℕ} [NeZero k] (β : Fin q ⊕ Fin d ≃ Fin k) (m : ℕ)
    (x : HomotopyGroup (Fin (m + 1)) (RepSphere d q) (RepSphere.pt d q)) :
    HomotopyGroup.homeomorphEquivOfEq (repToSphere (stepIndex a' b' β)) (repToSphere_pt _)
      (HomotopyGroup.congrEquiv (finSumFinEquiv : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2))
        (HomotopyGroup.loopSpaceEquiv (HomotopyGroup.map (sphereLoopMap κ hκ₀ d q)
          (sphereLoopMap_pt κ hκ₀ d q) x))) =
      sphereSuspensionHom k m
        (HomotopyGroup.homeomorphEquivOfEq (repToSphere β) (repToSphere_pt β) x) := by
  induction x using Quotient.inductionOn with
  | h γ =>
    erw [HomotopyGroup.map_mk, HomotopyGroup.loopSpaceEquiv_mk, HomotopyGroup.congrEquiv_mk,
      HomotopyGroup.homeomorphEquivOfEq_apply, HomotopyGroup.map_mk,
      HomotopyGroup.homeomorphEquivOfEq_apply, HomotopyGroup.map_mk]
    refine underlying_suspension_core β (fun s ↦ κ fun _ ↦ s) hκ _ _ (fun t ↦ γ t)
      (fun t ↦ GenLoop.map_apply _ _ _ t) fun t ↦ ?_
    erw [GenLoop.map_apply, GenLoop.congr_apply, GenLoop.genLoopGenLoopEquiv_apply,
      GenLoop.map_apply]
    change repToSphere (stepIndex a' b' β) (RepSphere.smash d q a' b'
      (γ fun i ↦ t (finSumFinEquiv (m := m + 1) (n := 1) (Sum.inl i)),
        κ fun j ↦ t (finSumFinEquiv (m := m + 1) (n := 1) (Sum.inr j)))) = _
    have h1 : (fun j : Fin 1 ↦ t (finSumFinEquiv (m := m + 1) (n := 1) (Sum.inr j))) =
        fun _ ↦ t (Fin.last (m + 1)) :=
      funext fun j ↦ congrArg t (Fin.ext (by simp))
    rw [h1]
    rfl

/-- **The loop map `Sᵏ → ΩSᵏ⁺¹` is `(2k - 1)`-connected**, for `k = d + q ≥ 1`. -/
theorem isNConnected_sphereLoopMap (hk : 1 ≤ d + q) :
    (sphereLoopMap κ hκ₀ d q).IsNConnected (2 * (d + q) - 1) := by
  have : NeZero (q + d) := ⟨by omega⟩
  let β : Fin q ⊕ Fin d ≃ Fin (q + d) := finSumFinEquiv
  -- the two spaces are path connected
  have hX : PathConnectedSpace (RepSphere d q) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) (RepSphere.pt d q)).2
      (subsingleton_pi_repSphere (by omega) _)
  have hΩ₀ : Subsingleton (HomotopyGroup (Fin 0)
      (Ω^ (Fin 1) (RepSphere (d + a') (q + b')) (RepSphere.pt (d + a') (q + b'))) GenLoop.const) := by
    have h1 : Subsingleton (π_ 1 (RepSphere (d + a') (q + b')) (RepSphere.pt _ _)) := by
      have hu : a' + b' = 1 := by
        have := (Fintype.card_sum (α := Fin b') (β := Fin a')).symm.trans Fintype.card_unique
        simp only [Fintype.card_fin] at this
        omega
      exact subsingleton_pi_repSphere (by omega) _
    exact ((HomotopyGroup.loopSpaceEquiv (M := Fin 0) (N := Fin 1)).trans
      (HomotopyGroup.congrEquiv (finSumFinEquiv : Fin 0 ⊕ Fin 1 ≃ Fin (0 + 1)))).subsingleton
  have hΩ : PathConnectedSpace
      (Ω^ (Fin 1) (RepSphere (d + a') (q + b')) (RepSphere.pt (d + a') (q + b'))) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) GenLoop.const).2 hΩ₀
  -- the square with the suspension
  have hsq (m : ℕ) : sphereSuspensionHom (q + d) m ∘
      HomotopyGroup.homeomorphEquivOfEq (repToSphere β) (repToSphere_pt β) =
      (HomotopyGroup.homeomorphEquivOfEq (repToSphere (stepIndex a' b' β)) (repToSphere_pt _) ∘
        HomotopyGroup.congrEquiv (finSumFinEquiv : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2)) ∘
          HomotopyGroup.loopSpaceEquiv) ∘ HomotopyGroup.map (sphereLoopMap κ hκ₀ d q)
            (sphereLoopMap_pt κ hκ₀ d q) :=
    funext fun x ↦ (loopMap_smash_suspension κ hκ₀ hκ β m x).symm
  have hbij (m : ℕ) : Function.Bijective
      (HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 2)) (repToSphere (stepIndex a' b' β))
        (repToSphere_pt _) ∘
        HomotopyGroup.congrEquiv (finSumFinEquiv : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2)) ∘
          HomotopyGroup.loopSpaceEquiv) :=
    (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))
  have hsurj (m : ℕ) (hm : m + 2 ≤ 2 * (d + q)) : Function.Surjective
      (HomotopyGroup.map (N := Fin (m + 1)) (sphereLoopMap κ hκ₀ d q)
        (sphereLoopMap_pt κ hκ₀ d q)) := by
    have h := (Freudenthal.surjective_sphereSuspensionHom (n := q + d) (k := m) (by omega)).comp
      (Equiv.surjective (HomotopyGroup.homeomorphEquivOfEq (repToSphere β) (repToSphere_pt β)))
    rw [hsq m] at h
    exact (Function.Surjective.of_comp_iff' (hbij m) _).1 h
  have hinj (m : ℕ) (hm : m + 2 < 2 * (d + q)) : Function.Injective
      (HomotopyGroup.map (N := Fin (m + 1)) (sphereLoopMap κ hκ₀ d q)
        (sphereLoopMap_pt κ hκ₀ d q)) := by
    have h := (Freudenthal.bijective_sphereSuspensionHom (n := q + d) (k := m) (by omega)
      (by omega)).1.comp
      (Equiv.injective (HomotopyGroup.homeomorphEquivOfEq (repToSphere β) (repToSphere_pt β)))
    rw [hsq m] at h
    exact Function.Injective.of_comp h
  exact isNConnected_of_basepoint _ (sphereLoopMap_pt κ hκ₀ d q) (2 * (d + q)) hinj hsurj

/-- The same with the exponents of the suspended sphere rewritten, as in the smash maps of the
suspensions. -/
theorem isNConnected_loopMap_congr_smash {m' n' : ℕ} (h₁ : d + a' = m') (h₂ : q + b' = n')
    (hsm : ∀ x, ((RepSphere.congr h₁ h₂).toContinuousMap.comp (RepSphere.smash d q a' b'))
      (x, RepSphere.pt a' b') = RepSphere.pt m' n') (hk : 1 ≤ d + q) :
    (loopMap ((RepSphere.congr h₁ h₂).toContinuousMap.comp (RepSphere.smash d q a' b')) hsm κ
      hκ₀).IsNConnected (2 * (d + q) - 1) := by
  subst h₁ h₂
  exact isNConnected_sphereLoopMap κ hκ₀ hκ hk

end Sphere

end AtlasOfSpheres
