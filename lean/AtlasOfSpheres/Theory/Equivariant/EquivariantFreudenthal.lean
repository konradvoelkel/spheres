module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantConjMaps
public import AtlasOfSpheres.Theory.Equivariant.EquivariantStableRange

/-!
# The equivariant suspension theorem

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Both suspensions of `π^{C₂}_{a,b}(S^{p,q})` are bijective in the stable range `a ≤ 2p - 2`,
`a - b ≤ 2(p - q) - 2`, `a - b ≤ p - 2`, and onto when each bound is one larger
(`c2SuspensionsBijective`, `c2SuspensionsSurjective`). With `EquivariantStableRange.lean` this
proves the atlas statements `c2_freudenthal_iso` and `c2_freudenthal_edge` (`Maps.lean`): the
stabilization `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a-p,b-q}` is bijective in the stable range and onto
at its edge.

**The trivial suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q})`
(`bijective_c2Suspension`, `surjective_c2Suspension`; the bound `a - b ≤ p - 2` is not needed for
it). Through the loop-space shift it is the map induced on `π_{a-b}` by
`Map_*(S^{bσ}, S^{p,q})^{C₂} → Ω Map_*(S^{bσ}, S^{p+1,q})^{C₂}`, `f ↦ (s ↦ f ∧ κ(s))`
(`c2Suspension_eq`), and this map is induced by the map of `C₂`-spaces
`S^{p,q} → ΩS^{p+1,q}`, `x ↦ (s ↦ x ∧ κ(s))` (`signLoopsHomeomorph_signMapsMap`). On the underlying
spaces that map is `(2p - 1)`-connected (Freudenthal's theorem, `SphereLoopMap.lean`); on the fixed
points it is `(2(p - q) - 1)`-connected (`isNConnected_trivLoopMaps_zero`: there the suspension is
the suspension of `S^{p-q}`, `c2FixedPoints_c2Suspension`). The free cells of `S^{bσ}` are then
added one by one (`EquivariantCompression.lean`).

**The sign suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1})`
(`bijective_c2SignSuspension`, `surjective_c2SignSuspension`; of the bound
`a - b ≤ 2(p - q) - 2` only `q < p` is used). It is induced by `f ↦ f ∧ id_{S^σ}`, which is the map induced by the
adjoint `S^{p,q} → Ω^σ S^{p+1,q+1}` of the smash map, a map of `C₂`-spaces for the conjugation
action on the based maps out of `S^σ` (`EquivariantConjMaps.lean`). On the underlying spaces the
adjoint is again the map of Freudenthal's theorem, `(2p - 1)`-connected; on the fixed points the
suspension does not change the fixed points (`c2FixedPoints_c2SignSuspension`) and the fixed-point
map of `S^{p+1,q+1}` is bijective below `p`, so it is `(p - 1)`-connected
(`isNConnected_smashRight_zero`). This is where the bound `a - b ≤ p - 2` comes from.

## References

The sources of the atlas statements `c2_freudenthal_iso` and `c2_freudenthal_edge`:

* T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (2.6) and (2.8)–(2.10).
* J. P. May et al., *Equivariant homotopy and cohomology theory*, CBMS 91 (1996),
  Theorem IX.1.4.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

/-! ## The trivial suspension -/

section Trivial

variable (p q : ℕ) (hq : q ≤ p)

/-- The loops of `S^{p+1,q}` as a `C₂`-space. -/
abbrev TrivLoops : Type :=
  FixedLoops (pt_mem_fixedPoints (m := p + 1 - q) (n := q)) (Fin 1)

/-- `S^{p,q} → ΩS^{p+1,q}`, `x ↦ (s ↦ x ∧ κ(s))`. -/
def trivLoopMap : C(RepSphere (p - q) q, TrivLoops p q) :=
  loopMap (trivSmash p q hq) (isSmash_trivSmash p q hq).apply_right circleCube circleCube_boundary

/-- `trivLoopMap` is a based equivariant map. -/
theorem isBasedEquivariant_trivLoopMap :
    IsBasedEquivariant (trivLoopMap p q hq) (pt (p - q) q) (FixedLoops.const _ (Fin 1)) where
  base := loopMap_basepoint _ _ _ _ (isSmash_trivSmash p q hq).apply_left
  smul u x := Subtype.ext <| ContinuousMap.ext fun s ↦ by
    have h := (isSmash_trivSmash p q hq).map_smul u x (circleCube s)
    rw [smul_eq_self] at h
    exact h

/-- The loop map on the based `C₂`-maps out of `S^{bσ}`: `f ↦ (s ↦ f ∧ κ(s))`, along the
meridians. -/
def trivLoopMaps (b : ℕ) :
    C(SignMaps (RepSphere (p - q) q) (pt (p - q) q) b,
      Ω^ (Fin 1) (SignMaps (RepSphere (p + 1 - q) q) (pt (p + 1 - q) q) b)
        (BasedEquivariantMaps.const pt_mem_fixedPoints)) :=
  loopMap ((meridian (isSmash_trivSmash p q hq) fun u z ↦ smul_eq_self u z).comp
      ⟨Prod.swap, continuous_swap⟩)
    (fun f ↦ meridian_basepoint pt_mem_fixedPoints (isSmash_trivSmash p q hq)
      (fun u z ↦ smul_eq_self u z) f) circleCube
    circleCube_boundary

/-- `trivLoopMaps` sends the constant map to the constant loop. -/
theorem trivLoopMaps_const (b : ℕ) :
    trivLoopMaps p q hq b (BasedEquivariantMaps.const pt_mem_fixedPoints) = GenLoop.const :=
  loopMap_basepoint _ _ _ _ fun z ↦
    meridian_const pt_mem_fixedPoints pt_mem_fixedPoints (isSmash_trivSmash p q hq)
      (fun u z ↦ smul_eq_self u z) z

/-- The loop map on the maps is the map induced by the loop map. -/
theorem signLoopsHomeomorph_signMapsMap (b : ℕ)
    (f : SignMaps (RepSphere (p - q) q) (pt (p - q) q) b) :
    signLoopsHomeomorph _ b (signMapsMap (isBasedEquivariant_trivLoopMap p q hq) b f) =
      trivLoopMaps p q hq b f :=
  Subtype.ext <| ContinuousMap.ext fun _ ↦ Subtype.ext <| ContinuousMap.ext fun _ ↦ by
    erw [signLoopsHomeomorph_apply, signMapsMap_apply, loopMap_apply, loopMap_apply,
      meridian_apply]

/-- **The trivial suspension is the loop map on the maps**, through the loop-space shift. -/
theorem c2Suspension_eq (a b : ℕ) (hb : b ≤ a) (x : C2Pi p q a b) :
    c2Suspension p q a b hq hb x =
      HomotopyGroup.congrEquiv (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b)))
        (HomotopyGroup.loopSpaceEquiv (HomotopyGroup.map (trivLoopMaps p q hq b)
          (trivLoopMaps_const p q hq b) x)) := by
  induction x using Quotient.inductionOn with
  | h γ =>
    refine congrArg (HomotopyGroup.congrEquiv _) ?_
    erw [HomotopyGroup.map_mk (trivLoopMaps p q hq b) (trivLoopMaps_const p q hq b) γ,
      HomotopyGroup.loopSpaceEquiv_mk
        (GenLoop.map (trivLoopMaps p q hq b) (trivLoopMaps_const p q hq b) γ)]
    erw [extProd_mk]
    congr 1
    refine GenLoop.ext _ _ fun t ↦ ?_
    erw [extLoop_apply, GenLoop.genLoopGenLoopEquiv_apply, GenLoop.map_apply]
    rfl

/-- The trivial suspension as a bijection after the map induced by the loop map. -/
theorem c2Suspension_eq_comp (a b : ℕ) (hb : b ≤ a) :
    c2Suspension p q a b hq hb =
      (HomotopyGroup.loopSpaceEquiv.trans (HomotopyGroup.congrEquiv
        (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b))))) ∘
        HomotopyGroup.map (trivLoopMaps p q hq b) (trivLoopMaps_const p q hq b) :=
  funext fun x ↦ c2Suspension_eq p q hq a b hb x

/-- **On the fixed points the loop map is `(2(p - q) - 1)`-connected**: there the trivial
suspension is the suspension of `S^{p-q}`. -/
theorem isNConnected_trivLoopMaps_zero (h : 1 ≤ p - q) :
    (trivLoopMaps p q hq 0).IsNConnected (2 * (p - q) - 1) := by
  have : NeZero (p - q) := ⟨by omega⟩
  have hX : PathConnectedSpace (SignMaps (RepSphere (p - q) q) (pt (p - q) q) 0) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0)
      (BasedEquivariantMaps.const pt_mem_fixedPoints)).2
      (have := subsingleton_spherePi_of_lt (n := p - q) (i := 0 - 0) (by omega)
      (c2FixedPoints_bijective (p := p) (q := q) (a := 0) (b := 0) hq le_rfl
        (.inl rfl)).1.subsingleton)
  have hY₁ : Subsingleton (C2Pi (p + 1) q 1 0) :=
    have := subsingleton_spherePi_of_lt (n := p + 1 - q) (i := 1 - 0) (by omega)
    (c2FixedPoints_bijective (p := p + 1) (q := q) (a := 1) (b := 0) (by omega) (by omega)
      (.inl rfl)).1.subsingleton
  have hY₀ : Subsingleton (HomotopyGroup (Fin 0)
      (Ω^ (Fin 1) (SignMaps (RepSphere (p + 1 - q) q) (pt (p + 1 - q) q) 0)
        (BasedEquivariantMaps.const pt_mem_fixedPoints)) GenLoop.const) :=
    ((HomotopyGroup.loopSpaceEquiv (M := Fin 0) (N := Fin 1)).trans
      (HomotopyGroup.congrEquiv (finSumFinEquiv : Fin 0 ⊕ Fin 1 ≃ Fin (0 + 1)))).subsingleton
  have hY : PathConnectedSpace
      (Ω^ (Fin 1) (SignMaps (RepSphere (p + 1 - q) q) (pt (p + 1 - q) q) 0)
        (BasedEquivariantMaps.const pt_mem_fixedPoints)) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) GenLoop.const).2 hY₀
  have hφ (m : ℕ) := c2FixedPoints_bijective (p := p) (q := q) (a := m + 1) (b := 0) hq
    (Nat.zero_le _) (.inl rfl)
  have hφ' (m : ℕ) := c2FixedPoints_bijective (p := p + 1) (q := q) (a := m + 1 + 1) (b := 0)
    (by omega) (Nat.zero_le _) (.inl rfl)
  have key (m : ℕ) : SpherePi.cast (by omega : p + 1 - q = p - q + 1)
      (by omega : m + 1 + 1 - 0 = m + 2) ∘
      c2FixedPoints (p + 1) q (m + 1 + 1) 0 ∘ c2Suspension p q (m + 1) 0 hq (Nat.zero_le _) =
      TauCeti.sphereSuspensionHom (p - q) m ∘ SpherePi.cast rfl rfl ∘
        c2FixedPoints p q (m + 1) 0 :=
    funext fun x ↦ c2FixedPoints_c2Suspension p q (m + 1) 0 m hq (Nat.zero_le _) rfl x
  refine isNConnected_of_basepoint _ (trivLoopMaps_const p q hq 0) (2 * (p - q))
    (fun m hm ↦ ?_) fun m hm ↦ ?_
  · have hall : Function.Injective (SpherePi.cast (by omega : p + 1 - q = p - q + 1)
        (by omega : m + 1 + 1 - 0 = m + 2) ∘
        c2FixedPoints (p + 1) q (m + 1 + 1) 0 ∘ c2Suspension p q (m + 1) 0 hq (Nat.zero_le _)) := by
      rw [key m]
      exact (Freudenthal.bijective_sphereSuspensionHom (n := p - q) (k := m) (by omega)
        (by omega)).1.comp ((SpherePi.cast_bijective _ _).comp (hφ m)).1
    have h1 : Function.Injective (c2Suspension p q (m + 1) 0 hq (Nat.zero_le _)) :=
      Function.Injective.of_comp (Function.Injective.of_comp hall)
    rw [c2Suspension_eq_comp] at h1
    exact (Equiv.comp_injective _ _).1 h1
  · have hall : Function.Surjective (SpherePi.cast (by omega : p + 1 - q = p - q + 1)
        (by omega : m + 1 + 1 - 0 = m + 2) ∘
        c2FixedPoints (p + 1) q (m + 1 + 1) 0 ∘ c2Suspension p q (m + 1) 0 hq (Nat.zero_le _)) := by
      rw [key m]
      exact (Freudenthal.surjective_sphereSuspensionHom (n := p - q) (k := m) (by omega)).comp
        ((SpherePi.cast_bijective _ _).comp (hφ m)).2
    have h1 : Function.Surjective (c2Suspension p q (m + 1) 0 hq (Nat.zero_le _)) :=
      (Function.Surjective.of_comp_iff' ((SpherePi.cast_bijective _ _).comp (hφ' m)) _).1 hall
    rw [c2Suspension_eq_comp] at h1
    exact (Equiv.comp_surjective _ _).1 h1

/-- **The loop map on the based `C₂`-maps out of `S^{bσ}` compresses `n`-cubes** for
`n ≤ 2(p - q) - 1` and `n + b ≤ 2p - 1`. -/
theorem cubeCompression_trivLoopMaps {n b : ℕ} (h₁ : n + 1 ≤ 2 * (p - q))
    (h₂ : n + b + 1 ≤ 2 * p) : CubeCompression n (trivLoopMaps p q hq b) := by
  have h0 : CubeCompression n (signMapsMap (isBasedEquivariant_trivLoopMap p q hq) 0) :=
    ((isNConnected_trivLoopMaps_zero p q hq (by omega)).cubeCompression (by omega)).conj
      (Homeomorph.refl _) (signLoopsHomeomorph _ 0)
      fun f ↦ (signLoopsHomeomorph_signMapsMap p q hq 0 f).symm
  have hu (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ b) : CubeCompression (n + j) (trivLoopMap p q hq) :=
    (isNConnected_loopMap_congr_smash circleCube circleCube_boundary (fun s ↦ over_circleCube s)
      (by omega : p - q + 1 = p + 1 - q) (rfl : q + 0 = q)
      (isSmash_trivSmash p q hq).apply_right (by omega)).cubeCompression (by omega)
  exact (cubeCompression_signMapsMap_of_zero (isBasedEquivariant_trivLoopMap p q hq) h0 b hu).conj
    (Homeomorph.refl _) (signLoopsHomeomorph _ b).symm fun f ↦
      ((signLoopsHomeomorph _ b).symm_apply_eq.2
        (signLoopsHomeomorph_signMapsMap p q hq b f).symm).symm

/-- **The trivial suspension is bijective in the stable range.** -/
theorem bijective_c2Suspension {a b : ℕ} (hb : b ≤ a) (h : C2StableRange p q a b) :
    Function.Bijective (c2Suspension p q a b hq hb) := by
  unfold C2StableRange at h
  rw [c2Suspension_eq_comp]
  exact (Equiv.bijective _).comp
    ((cubeCompression_trivLoopMaps p q hq (by omega) (by omega)).bijective_map
      (cubeCompression_trivLoopMaps p q hq (by omega) (by omega)) _)

/-- **The trivial suspension is onto up to the edge of the stable range.** -/
theorem surjective_c2Suspension {a b : ℕ} (hb : b ≤ a) (h : C2EdgeRange p q a b) :
    Function.Surjective (c2Suspension p q a b hq hb) := by
  unfold C2EdgeRange at h
  rw [c2Suspension_eq_comp]
  exact (Equiv.surjective _).comp
    ((cubeCompression_trivLoopMaps p q hq (by omega) (by omega)).surjective_map _)

end Trivial

/-! ## The sign suspension -/

section Sign

variable (p q : ℕ)

/-- The based maps `S^σ → S^{p+1,q+1}` as a `C₂`-space, `Ω^σ S^{p+1,q+1}`. -/
abbrev SignLoops : Type :=
  ConjMaps (pt_mem_fixedPoints (m := 0) (n := 1))
    (pt_mem_fixedPoints (m := p + 1 - (q + 1)) (n := q + 1))

/-- `S^{p,q} → Ω^σ S^{p+1,q+1}`, `x ↦ (z ↦ x ∧ z)`. -/
def signLoopMap : C(RepSphere (p - q) q, SignLoops p q) :=
  conjAdjoint _ _ (isSmash_signSmash p q)

/-- **On the fixed points the sign suspension is `(p - 1)`-connected**: there it does not change
the fixed points, and the fixed-point map of `S^{p+1,q+1}` is bijective below `p`. -/
theorem isNConnected_smashRight_zero (hq : q ≤ p) (h : 1 ≤ p - q) :
    (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 0 0 1)).IsNConnected (p - 1) := by
  have hX : PathConnectedSpace (SignMaps (RepSphere (p - q) q) (pt (p - q) q) 0) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0)
      (BasedEquivariantMaps.const pt_mem_fixedPoints)).2
      (have := subsingleton_spherePi_of_lt (n := p - q) (i := 0 - 0) (by omega)
      (c2FixedPoints_bijective (p := p) (q := q) (a := 0) (b := 0) hq le_rfl
        (.inl rfl)).1.subsingleton)
  have hY₀ : Subsingleton (C2Pi (p + 1) (q + 1) 1 1) :=
    have := subsingleton_spherePi_of_lt (n := p + 1 - (q + 1)) (i := 1 - 1) (by omega)
    (c2FixedPoints_bijective (p := p + 1) (q := q + 1) (a := 1) (b := 1) (by omega) le_rfl
      (.inr (by omega))).1.subsingleton
  have hY : PathConnectedSpace (BasedEquivariantMaps C₂ (RepSphere (0 + 0) (0 + 1))
      (pt (0 + 0) (0 + 1)) (RepSphere (p + 1 - (q + 1)) (q + 1)) (pt (p + 1 - (q + 1)) (q + 1))) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0)
      (BasedEquivariantMaps.const pt_mem_fixedPoints)).2 hY₀
  have hbij (m : ℕ) (hm : m + 2 ≤ p) :
      Function.Bijective (c2SignSuspension p q (m + 1) 0) := by
    have hφ := c2FixedPoints_bijective (p := p) (q := q) (a := m + 1) (b := 0) hq
      (Nat.zero_le _) (.inl rfl)
    have hφ' := c2FixedPoints_bijective (p := p + 1) (q := q + 1) (a := m + 1 + 1) (b := 0 + 1)
      (by omega) (by omega) (.inr (by omega))
    have key : c2FixedPoints (p + 1) (q + 1) (m + 1 + 1) (0 + 1) ∘ c2SignSuspension p q (m + 1) 0 =
        SpherePi.cast (by omega) (by omega) ∘ c2FixedPoints p q (m + 1) 0 :=
      funext fun x ↦ c2FixedPoints_c2SignSuspension p q (m + 1) 0 x
    have hall : Function.Bijective
        (c2FixedPoints (p + 1) (q + 1) (m + 1 + 1) (0 + 1) ∘ c2SignSuspension p q (m + 1) 0) := by
      rw [key]
      exact (SpherePi.cast_bijective _ _).comp hφ
    exact (Function.Bijective.of_comp_iff' hφ' _).1 hall
  refine isNConnected_of_basepoint _ (smashRight_const pt_mem_fixedPoints pt_mem_fixedPoints
    (isSmash_signSmash p q) (RepSphere.isSmash 0 0 0 1)) p (fun m hm ↦ ?_) fun m hm ↦ ?_
  · exact (Equiv.comp_injective _ (HomotopyGroup.congrEquiv
      (finCongr (by omega : m + 1 - 0 = m + 1 + 1 - (0 + 1))))).1 (hbij m (by omega)).1
  · exact (Equiv.comp_surjective _ (HomotopyGroup.congrEquiv
      (finCongr (by omega : m + 1 - 0 = m + 1 + 1 - (0 + 1))))).1 (hbij m hm).2

/-- **Smashing with `S^σ` compresses `n`-cubes of based `C₂`-maps out of `S^{bσ}`** for
`n ≤ p - 1` and `n + b ≤ 2p - 1`. -/
theorem cubeCompression_smashRight (hq : q ≤ p) (h : 1 ≤ p - q) {n b : ℕ} (h₁ : n + 1 ≤ p)
    (h₂ : n + b + 1 ≤ 2 * p) :
    CubeCompression n (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1)) := by
  have he := isBasedEquivariant_conjAdjoint (pt_mem_fixedPoints (m := 0) (n := 1))
    (pt_mem_fixedPoints (m := p + 1 - (q + 1)) (n := q + 1)) (isSmash_signSmash p q)
  have h0 : CubeCompression n (signMapsMap he 0) :=
    ((isNConnected_smashRight_zero p q hq h).cubeCompression (by omega)).conj
      (Homeomorph.refl _) (signConjHomeomorph _ _ (RepSphere.isSmash 0 0 0 1))
      fun f ↦ (signConjHomeomorph_signMapsMap _ _ (isSmash_signSmash p q)
        (RepSphere.isSmash 0 0 0 1) f).symm
  have hu (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ b) : CubeCompression (n + j) (signLoopMap p q) :=
    ((isNConnected_loopMap_congr_smash (repCube 1) (repCube_boundary 1) (fun s ↦ over_repCube s)
      (by omega : p - q + 0 = p + 1 - (q + 1)) (rfl : q + 1 = q + 1)
      (isSmash_signSmash p q).apply_right (by omega)).cubeCompression (by omega)).conj
      (Homeomorph.refl _) (signLoopHomeomorph _) fun _ ↦ rfl
  exact (cubeCompression_signMapsMap_of_zero he h0 b hu).conj
    (Homeomorph.refl _) (signConjHomeomorph _ _ (RepSphere.isSmash 0 b 0 1)).symm fun f ↦
      ((signConjHomeomorph _ _ (RepSphere.isSmash 0 b 0 1)).symm_apply_eq.2
        (signConjHomeomorph_signMapsMap _ _ (isSmash_signSmash p q)
          (RepSphere.isSmash 0 b 0 1) f).symm).symm

/-- **The sign suspension is bijective in the stable range.** -/
theorem bijective_c2SignSuspension (hq : q ≤ p) {a b : ℕ} (hb : b ≤ a)
    (h : C2StableRange p q a b) : Function.Bijective (c2SignSuspension p q a b) := by
  unfold C2StableRange at h
  exact (Equiv.bijective _).comp
    ((cubeCompression_smashRight p q hq (by omega) (by omega) (by omega)).bijective_map
      (cubeCompression_smashRight p q hq (by omega) (by omega) (by omega)) _)

/-- **The sign suspension is onto up to the edge of the stable range.** -/
theorem surjective_c2SignSuspension (hq : q ≤ p) {a b : ℕ} (hb : b ≤ a)
    (h : C2EdgeRange p q a b) : Function.Surjective (c2SignSuspension p q a b) := by
  unfold C2EdgeRange at h
  exact (Equiv.surjective _).comp
    ((cubeCompression_smashRight p q hq (by omega) (by omega) (by omega)).surjective_map _)

end Sign

/-! ## The stable range -/

/-- **The equivariant suspension theorem for `C₂` and the representation spheres**: both
suspensions are bijective in the stable range. -/
theorem c2SuspensionsBijective : C2SuspensionsBijective where
  trivial p q _ _ hq hb h := bijective_c2Suspension p q hq hb h
  sign p q _ _ hq hb h := bijective_c2SignSuspension p q hq hb h

/-- Both suspensions are onto up to the edge of the stable range. -/
theorem c2SuspensionsSurjective : C2SuspensionsSurjective where
  trivial p q _ _ hq hb h := surjective_c2Suspension p q hq hb h
  sign p q _ _ hq hb h := surjective_c2SignSuspension p q hq hb h

end AtlasOfSpheres
