import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsStable
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Basic

/-!
# `Spin(n)` with the involution of the split form

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the atlas `c2_spin`.

The compact group `Spin(n)` is TauCeti's `realCliffordSpinGroupZero n`, in the Clifford algebra of
the sum of `n` squares. The reflection `δ` of `ℝⁿ` that changes the sign of every second coordinate
preserves the form, so it induces an involution of `Spin(n)` (`spinInvolution`), which lies over the
conjugation `A ↦ δAδ` of `SO(n)`.

This is the involution of the split form. The real points of the split `Spinₙ` are the spin group of
a form with `⌈n/2⌉` positive and `⌊n/2⌋` negative squares; complex conjugation maps the maximal
compact subgroup `Spin(n)` of the complex points to itself, and there it is the involution above.
Its fixed points are, up to a double covering, `SO(⌈n/2⌉) × SO(⌊n/2⌋)`.

## Main definitions

* `spinSign n`: the isometry `δ` of `ℝⁿ`.
* `spinInvolution n`, `C2SpinPi n a b`: the involution, and `π^{C₂}_{a,b}(Spin(n))`.
* `C2SpinStablePi a b`, `C2SpinStableGroup a b`, `stabC2Spin n a b`: the
  colimit along `Spin(n) → Spin(n + 1)`, as for `SU`
  (`EquivariantGroupsStable.lean`).
* `C2GroupIso`: an isomorphism of topological groups that respects the involutions, and
  `C2GroupIso.onPi`, the map on `π^{C₂}_{a,b}`.

## Main results

* `card_spinSign`: `δ` has `⌊n/2⌋` signs `-1`.
* `spinInvolution_action`: the involution lies over the conjugation by `δ`.
* `C2GroupIso.bijective_onPi`: an isomorphism is bijective on `π^{C₂}_{a,b}`.

## What is and is not proved

Not proved: the comparison with the complex points of the split group; the fixed points.

## Generality

Only the form that is a sum of squares over `ℝ`; `C2GroupIso` is for all topological groups.

## References

None read for this file; the atlas items cite A. Keurentjes for the fixed groups.
-/

open TauCeti CliffordAlgebra QuadraticMap

noncomputable section

namespace AtlasOfSpheres

/-! ### Isomorphisms of groups with involution -/

/-- An isomorphism of topological groups that respects the involutions. -/
structure C2GroupIso {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (θ : GroupInvolution G) (η : GroupInvolution H) where
  /-- The isomorphism. -/
  iso : G ≃ₜ* H
  /-- It respects the involutions. -/
  map_involution : ∀ g, iso (θ.toHom g) = η.toHom (iso g)

namespace C2GroupIso

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {θ : GroupInvolution G} {η : GroupInvolution H} (e : C2GroupIso θ η) (a b : ℕ)

/-- The map `π^{C₂}_{a,b}(G) → π^{C₂}_{a,b}(H)` of an isomorphism. -/
def onPi : θ.C2GroupPi a b → η.C2GroupPi a b :=
  θ.piMapGroup η ⟨e.iso, e.iso.continuous⟩ (map_one e.iso) e.map_involution a b

/-- An isomorphism is bijective on `π^{C₂}_{a,b}`. -/
theorem bijective_onPi : Function.Bijective (e.onPi a b) :=
  (HomotopyGroup.homeomorphEquivOfEq (N := Fin (a - b))
    (BasedEquivariantMaps.postcompHomeomorph (X := θ.Space) (X' := η.Space)
      (y₀ := RepSphere.pt 0 b) e.iso.toHomeomorph (map_one e.iso)
      (θ.spaceMap_smul η ⟨e.iso, e.iso.continuous⟩ e.map_involution))
    (BasedEquivariantMaps.postcomp_const (θ.spaceMap η ⟨e.iso, e.iso.continuous⟩) (map_one e.iso)
      (θ.spaceMap_smul η ⟨e.iso, e.iso.continuous⟩ e.map_involution)
      θ.one_mem_fixedPoints η.one_mem_fixedPoints)).bijective

end C2GroupIso

/-! ### The sign change -/

/-- The signs `1, -1, 1, -1, …`. -/
def altSign (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

/-- The square of a sign is `1`. -/
lemma altSign_mul_self (i : ℕ) : altSign i * altSign i = 1 := by
  unfold altSign; split_ifs <;> norm_num

/-- *The number of signs `-1`* among the first `n` is `⌊n/2⌋`. -/
lemma card_spinSign (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ altSign i = -1).card = n / 2 := by
  rw [Finset.card_filter]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    refine (congrArg (· + _) ih).trans ?_
    rw [Fin.val_last, altSign]
    split_ifs with h h' h' <;> first | omega | norm_num at h'

/-- *The isometry `δ`*, which changes the sign of every second coordinate of `ℝⁿ`. -/
def spinSign (n : ℕ) : realCliffordForm n 0 →qᵢ realCliffordForm n 0 where
  toLinearMap := LinearMap.pi fun i ↦ altSign i • LinearMap.proj i
  map_app' v := by
    simp only [realCliffordForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    change altSign i * v i * (altSign i * v i) = v i * v i
    rw [mul_mul_mul_comm, altSign_mul_self, one_mul]

/-- The coordinates of `δv`. -/
lemma spinSign_apply (n : ℕ) (v : Fin (n + 0) → ℝ) (i : Fin (n + 0)) :
    spinSign n v i = altSign i * v i := rfl

/-- `δ² = 1`. -/
lemma spinSign_comp_spinSign (n : ℕ) : (spinSign n).comp (spinSign n) = .id _ := by
  refine QuadraticMap.Isometry.ext fun v ↦ funext fun i ↦ ?_
  change altSign i * (altSign i * v i) = v i
  rw [← mul_assoc, altSign_mul_self, one_mul]

/-- `δ` commutes with the inclusion `ℝⁿ → ℝⁿ⁺¹`. -/
lemma spinSign_inclusion (n : ℕ) :
    (realCliffordSpinInclusionIsometry n).comp (spinSign n) =
      (spinSign (n + 1)).comp (realCliffordSpinInclusionIsometry n) := by
  refine QuadraticMap.Isometry.ext fun v ↦ ?_
  rw [Isometry.comp_apply, Isometry.comp_apply, realCliffordSpinInclusionIsometry_apply,
    realCliffordSpinInclusionIsometry_apply]
  refine funext fun i ↦ ?_
  rw [spinSign_apply]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

/-! ### The involution -/

/-- The involution of the split form on `Spin(n)`: the automorphism induced by `δ`. -/
def spinInvolution (n : ℕ) : GroupInvolution (realCliffordSpinGroupZero n) where
  toHom := (spinSign n).spinGroupMap
  invol g := by
    rw [Isometry.spinGroupMap_spinGroupMap, spinSign_comp_spinSign, Isometry.spinGroupMap_id]
    rfl
  cont := (spinSign n).continuous_spinGroupMap

/-- *The involution lies over the conjugation by `δ`*: with the action of `Spin(n)` on `ℝⁿ`,
`θ(g)(δv) = δ(g v)`. -/
lemma spinInvolution_action (n : ℕ) (g : realCliffordSpinGroupZero n) (v : Fin (n + 0) → ℝ) :
    spinVectorAction _ ((spinInvolution n).toHom g) (spinSign n v) =
      spinSign n (spinVectorAction _ g v) :=
  (spinSign n).spinGroupMap_spinVectorAction g v

/-- `π^{C₂}_{a,b}(Spin(n))`, for the involution of the split form. -/
abbrev C2SpinPi (n a b : ℕ) : Type := (spinInvolution n).C2GroupPi a b

/-! ### The stable group -/

/-- The groups `Spin(n)` with their involutions and the inclusions. -/
def spinC2System : C2StageSystem where
  G n := realCliffordSpinGroupZero n
  θ := spinInvolution
  B n := ⟨realCliffordSpinInclusion n, continuous_realCliffordSpinInclusion n⟩
  map_one n := map_one (realCliffordSpinInclusion n)
  map_involution n g := by
    change realCliffordSpinInclusion n ((spinSign n).spinGroupMap g) =
      (spinSign (n + 1)).spinGroupMap (realCliffordSpinInclusion n g)
    rw [realCliffordSpinInclusion_eq_spinGroupMap, Isometry.spinGroupMap_spinGroupMap,
      Isometry.spinGroupMap_spinGroupMap, spinSign_inclusion]

/-- `π^{C₂}_{a,b}(Spin)`, the stable group with the involutions of the split forms. -/
abbrev C2SpinStablePi (a b : ℕ) : Type := spinC2System.StablePi a b

/-- `π^{C₂}_{a,b}(Spin)` as a group, for `a - b ≥ 1`. -/
abbrev C2SpinStableGroup (a b : ℕ) [NeZero (a - b)] : Type := spinC2System.StableGroup a b

/-- `π^{C₂}_{a,b}(Spin(n)) → π^{C₂}_{a,b}(Spin)`, the atlas map `stab_c2spin`. -/
def stabC2Spin (n a b : ℕ) : C2SpinPi n a b → C2SpinStablePi a b := spinC2System.toStable a b n

end AtlasOfSpheres
