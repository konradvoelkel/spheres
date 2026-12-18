import AtlasOfSpheres.Theory.Equivariant.EquivariantLoopFixed
import AtlasOfSpheres.Theory.Equivariant.EquivariantStableZero
import AtlasOfSpheres.Theory.Classical.FirstStem

/-!
# The `C₂`-equivariant stable stems `0` and `1` in weight `3`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The based `C₂`-maps `S^{3σ} → X` are the based `C₂`-maps `S^σ → Ω^σ Ω^σ X`
(`signMapsThreeHomeomorph`, twice the adjunction of `EquivariantConjMaps.lean`). For `X = Sᵖ` with
trivial action `EquivariantLoopFixed.lean` then gives, for `p ≥ 4`,

* `π^{C₂}_{p,3}(S^{p,0}) ≅ π_p(Sᵖ) / 2 = ℤ/2` (`c2Pi_zero_three_self`), since `π_{p-1}(Sᵖ) = 0`;
* `π^{C₂}_{p+1,3}(S^{p,0}) ≅ π_{p+1}(Sᵖ) = ℤ/2` (`c2Pi_zero_three_succ`), since `2` kills
  `π_{p+1}(Sᵖ)` and is injective on `π_p(Sᵖ)`.

Both lie in the stable range of the equivariant suspension theorem (`EquivariantFreudenthal.lean`),
so they are the stable stems `π^{C₂}_{0,3}` and `π^{C₂}_{1,3}` (`c2StablePi_zero_three`,
`c2StablePi_one_three`): the cohomotopy groups of the suspended real projective plane
`S^{3σ}/C₂`, in the two degrees where no extension problem occurs.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)

/-! ## Algebra -/

/-- A quotient of `ℤ` by the doubles is `ℤ/2`, written for multiplicative groups. -/
theorem nonempty_addEquiv_zmod_two_of_ker {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (hk : ∀ g, f g = 1 ↔ ∃ h, g = h * h) (e : Additive G ≃+ ℤ) :
    Nonempty (Additive H ≃+ ZMod 2) := by
  let F : ℤ →+ Additive H := f.toAdditive.comp e.symm.toAddMonoidHom
  have hF (n : ℤ) : F (n + n) = 0 := by
    change Additive.ofMul (f (e.symm (n + n)).toMul) = 0
    rw [map_add]
    exact congrArg Additive.ofMul ((hk _).2 ⟨(e.symm n).toMul, rfl⟩)
  have h2 : F ((2 : ℕ) : ℤ) = 0 := hF 1
  let φ : ZMod 2 →+ Additive H := ZMod.lift 2 ⟨F, h2⟩
  have hφ (n : ℤ) : φ n = F n := ZMod.lift_coe 2 ⟨F, h2⟩ n
  refine ⟨(AddEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x hx ↦ ?_, fun a ↦ ?_⟩).symm⟩
  · by_contra hne
    obtain rfl : x = 1 := by
      revert hne
      generalize x = y
      decide +revert
    have h1 : F 1 = 0 := by
      rw [← hφ]; simpa using hx
    obtain ⟨h, hh⟩ := (hk _).1 (congrArg Additive.toMul h1)
    have h3 : e (e.symm 1) = e (Additive.ofMul h) + e (Additive.ofMul h) :=
      (congrArg e (congrArg Additive.ofMul hh)).trans (map_add e _ _)
    rw [AddEquiv.apply_symm_apply] at h3
    omega
  · obtain ⟨g, hg⟩ := hf a.toMul
    refine ⟨(e (Additive.ofMul g) : ℤ), ?_⟩
    rw [hφ]
    change Additive.ofMul (f (e.symm (e (Additive.ofMul g))).toMul) = a
    rw [AddEquiv.symm_apply_apply]
    exact congrArg Additive.ofMul hg

/-! ## Maps out of `S^{3σ}` -/

section Three

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X)

theorem signConjHomeomorph_const {Z : Type} [TopologicalSpace Z] [MulAction C₂ Z] {z₀ : Z}
    [ContinuousConstSMul C₂ Z] (hz₀ : z₀ ∈ fixedPoints C₂ Z)
    {W : Type} [TopologicalSpace W] [MulAction C₂ W] {w₀ : W} {b : ℕ}
    {sY : C(RepSphere 0 b × Z, W)} (hY : IsSmash C₂ (pt 0 b) z₀ w₀ sY)
    [CompactSpace Z] [LocallyCompactSpace Z] [T2Space W] [LocallyCompactSpace W] :
    signConjHomeomorph hz₀ hx₀ hY
        (BasedEquivariantMaps.const (ConjMaps.const_mem_fixedPoints hz₀ hx₀)) =
      BasedEquivariantMaps.const hx₀ :=
  Subtype.ext <| ContinuousMap.ext fun w ↦ by
    obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
    exact signConjHomeomorph_apply hz₀ hx₀ hY _ y z

local notation "W" => ConjMaps hpt hx₀
local notation "hW" => ConjMaps.const_mem_fixedPoints hpt hx₀
local notation "L" => ConjMaps hpt (ConjMaps.const_mem_fixedPoints hpt hx₀)
local notation "cL" => ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints hpt hx₀)
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt (ConjMaps.const_mem_fixedPoints hpt hx₀)

/-- **The based `C₂`-maps `S^{3σ} → X` are the based `C₂`-maps `S^σ → Ω^σ Ω^σ X`.** -/
def signMapsThreeHomeomorph : SignMaps L cL 1 ≃ₜ SignMaps X x₀ 3 :=
  (signConjHomeomorph hpt hW (isSmash 0 1 0 1)).trans
    (signConjHomeomorph hpt hx₀ (isSmash 0 2 0 1))

theorem signMapsThreeHomeomorph_const :
    signMapsThreeHomeomorph hx₀ (BasedEquivariantMaps.const hL) = BasedEquivariantMaps.const hx₀ :=
  (congrArg (signConjHomeomorph hpt hx₀ (isSmash 0 2 0 1))
    (signConjHomeomorph_const hW hpt (isSmash 0 1 0 1))).trans
    (signConjHomeomorph_const hx₀ hpt (isSmash 0 2 0 1))

end Three

/-! ## The spheres with trivial action -/

section Sphere

variable (p : ℕ)

/-- The homotopy groups of `S^{p,0}`, indexed by a finite type, are those of `Sᵖ`. -/
def trivSphereEquiv (M : Type*) [Fintype M] (k : ℕ) (hk : Fintype.card M = k) :
    HomotopyGroup M (RepSphere (p - 0) 0) (pt (p - 0) 0) ≃ SpherePi p k :=
  (HomotopyGroup.congrEquiv (Fintype.equivFinOfCardEq hk)).trans
    (HomotopyGroup.homeomorphEquivOfEq (c2UnderlyingHomeomorph p 0 (Nat.zero_le p))
      (c2UnderlyingHomeomorph_pt p 0 (Nat.zero_le p)))

/-- The homotopy groups of `S^{p,0}`, indexed by a finite type, are those of `Sᵖ`, as groups. -/
def trivSphereMulEquiv (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M] (k : ℕ) [NeZero k]
    (hk : Fintype.card M = k) :
    HomotopyGroup M (RepSphere (p - 0) 0) (pt (p - 0) 0) ≃* SpherePi p k :=
  (HomotopyGroup.congrMulEquiv (Fintype.equivFinOfCardEq hk)).trans
    (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph p 0 (Nat.zero_le p))
      (c2UnderlyingHomeomorph_pt p 0 (Nat.zero_le p)))

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - 0) 0 ∈ fixedPoints C₂ (RepSphere (p - 0) 0))

/-- **`π^{C₂}_{p,3}(S^{p,0}) ≅ ℤ/2` for `p ≥ 4`**: the quotient of `π_p(Sᵖ)` by the doubles. -/
theorem c2Pi_zero_three_self (hp : 4 ≤ p) [NeZero (p - 3)] :
    Nonempty (Additive (C2Pi p 0 p 3) ≃+ ZMod 2) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  have : NeZero p := ⟨by omega⟩
  have : Subsingleton (HomotopyGroup ((Fin (p - 3) ⊕ Fin (0 + 1)) ⊕ Fin 1)
      (RepSphere (p - 0) 0) (pt (p - 0) 0)) :=
    have := subsingleton_spherePi_of_lt (n := p) (i := p - 1) (by omega)
    (trivSphereEquiv p _ (p - 1) (by simp; omega)).subsingleton
  obtain ⟨hsurj, hker⟩ := signFiberMap_loopLoop_of_subsingleton hX htriv (M := Fin (p - 3))
  obtain ⟨e⟩ := spherePi_self' p (by omega)
  have eG := ((loopLoopLoopMulEquiv hX (M := Fin (p - 3))).trans
    (trivSphereMulEquiv p _ p (by simp; omega))).toAdditive.trans e
  obtain ⟨e2⟩ := nonempty_addEquiv_zmod_two_of_ker _ hsurj hker eG
  exact ⟨(HomotopyGroup.homeomorphMulEquivOfEq (signMapsThreeHomeomorph hX)
    (signMapsThreeHomeomorph_const hX)).symm.toAdditive.trans e2⟩

/-- **`π^{C₂}_{p+1,3}(S^{p,0}) ≅ ℤ/2` for `p ≥ 4`**: it is `π_{p+1}(Sᵖ)`, since `2` kills that group
and is injective on `π_p(Sᵖ)`. -/
theorem c2Pi_zero_three_succ (hp : 4 ≤ p) [NeZero (p + 1 - 3)] :
    Nonempty (Additive (C2Pi p 0 (p + 1) 3) ≃+ ZMod 2) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  have : NeZero p := ⟨by omega⟩
  have : NeZero (p - 3) := ⟨by omega⟩
  obtain ⟨e1⟩ := FirstStem.spherePi_succ' (n := p) (i := p + 1) (by omega) rfl
  obtain ⟨e0⟩ := spherePi_self' p (by omega)
  let E1 := ((loopLoopLoopMulEquiv hX (M := Option (Fin (p - 3)))).trans
    (trivSphereMulEquiv p _ (p + 1) (by simp; omega))).toAdditive.trans e1
  let E0 := ((loopLoopLoopMulEquiv hX (M := Fin (p - 3))).trans
    (trivSphereMulEquiv p _ p (by simp; omega))).toAdditive.trans e0
  have h2 (g : HomotopyGroup (Option (Fin (p - 3))) (Ω^ (Fin (0 + 1))
      (ConjMaps hpt (ConjMaps.const_mem_fixedPoints hpt hX))
      (ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints hpt hX))) GenLoop.const) : g * g = 1 := by
    have h : E1 (Additive.ofMul (g * g)) = 0 := by
      rw [ofMul_mul, map_add]
      exact CharTwo.add_self_eq_zero _
    exact congrArg Additive.toMul (E1.injective (h.trans (map_zero E1).symm))
  have hinj (g : HomotopyGroup (Fin (p - 3)) (Ω^ (Fin (0 + 1))
      (ConjMaps hpt (ConjMaps.const_mem_fixedPoints hpt hX))
      (ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints hpt hX))) GenLoop.const)
      (hg : g * g = 1) : g = 1 := by
    have h : E0 (Additive.ofMul g) + E0 (Additive.ofMul g) = 0 := by
      rw [← map_add, ← ofMul_mul, hg]
      exact map_zero E0
    have h0 : E0 (Additive.ofMul g) = 0 := by omega
    exact congrArg Additive.toMul (E0.injective (h0.trans (map_zero E0).symm))
  have hb := bijective_signFiberMap_loopLoop hX htriv (M' := Fin (p - 3)) h2 hinj
  let c := HomotopyGroup.congrMulEquiv
    (X := SignMaps (ConjMaps hpt (ConjMaps.const_mem_fixedPoints hpt hX))
      (ConjMaps.const hpt (ConjMaps.const_mem_fixedPoints hpt hX)) 1)
    (x := BasedEquivariantMaps.const (ConjMaps.const_mem_fixedPoints hpt
      (ConjMaps.const_mem_fixedPoints hpt hX)))
    (Fintype.equivFinOfCardEq (α := Option (Fin (p - 3))) (n := p + 1 - 3) (by simp; omega))
  exact ⟨((((HomotopyGroup.homeomorphMulEquivOfEq (signMapsThreeHomeomorph hX)
    (signMapsThreeHomeomorph_const hX)).symm.trans c.symm).trans
      (MulEquiv.ofBijective _ hb).symm).toAdditive).trans E1⟩

end Sphere

/-! ## The stable stems -/

/-- `π^{C₂}_{0,3} ≅ ℤ/2`. -/
theorem c2StablePi_zero_three : Nonempty (C2StablePi 0 3 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := c2Pi_zero_three_self 4 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 0) (a := 4) (b := 3) (s := 0) (w := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans e⟩

/-- `π^{C₂}_{1,3} ≅ ℤ/2`. -/
theorem c2StablePi_one_three : Nonempty (C2StablePi 1 3 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := c2Pi_zero_three_succ 4 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 0) (a := 5) (b := 3) (s := 1) (w := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans e⟩

end AtlasOfSpheres
