import AtlasOfSpheres.Theory.Groups.ClassicalGroups
import AtlasOfSpheres.Theory.Equivariant.Equivariant

/-!
# `SU(n)` and `Sp(n)` with the involution of the split form

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the atlases `c2_su` and `c2_sp`
(SPEC §13.57).

A group `G` with an automorphism `θ`, `θ ∘ θ = id`, is a `C₂`-space with a fixed base point `1`
(`GroupInvolution`, `GroupInvolution.Space`). Its homotopy groups are those of the representation
spheres (`Equivariant.lean`) with this target:
`π^{C₂}_{a,b}(G) = π_{a-b}(Map_*(S^{bσ}, G)^{C₂})` (`C2GroupPi`).

* `suInvolution n`: complex conjugation of the entries of `SU(n)`; the fixed points are the real
  matrices (`suInvolution_eq_self_iff`), so `SO(n)`.
* `spInvolution n`: conjugation of the entries of `Sp(n)` by the quaternion `i`; the fixed points
  are the matrices with entries in `ℂ ⊆ ℍ` (`spInvolution_eq_self_iff`), so `U(n)`.

These are the maximal compact subgroups of `SLₙ(ℝ)` and `Sp₂ₙ(ℝ)`, as for the split forms.

## What is not proved

* That these `C₂`-spaces are, up to equivariant homotopy, the complex points of the split groups.

That the two fixed groups are homeomorphic to `SO(n)` and `U(n)`, and the first values, are in
`EquivariantGroupsValues.lean`.
-/

namespace AtlasOfSpheres

open MulAction
open scoped Quaternion

/-- A continuous automorphism of a topological group whose square is the identity. -/
structure GroupInvolution (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The automorphism. -/
  toHom : G →* G
  /-- Its square is the identity. -/
  invol : ∀ g, toHom (toHom g) = g
  /-- It is continuous. -/
  cont : Continuous toHom

namespace GroupInvolution

variable {G : Type*} [Group G] [TopologicalSpace G] (θ : GroupInvolution G)

/-- The group `G` as a `C₂`-space, `-1` acting by `θ`. -/
@[nolint unusedArguments]
def Space (_ : GroupInvolution G) : Type _ := G

instance : Group θ.Space := inferInstanceAs (Group G)

instance : TopologicalSpace θ.Space := inferInstanceAs (TopologicalSpace G)

open Classical in
/-- The action of `u = ±1`: `-1` acts by `θ`. -/
noncomputable def act (u : C₂) (g : G) : G := if u = 1 then g else θ.toHom g

lemma act_one (g : G) : θ.act 1 g = g := ite_eq_left rfl

lemma act_neg_one (g : G) : θ.act (-1) g = θ.toHom g := ite_eq_right (by decide)

lemma act_mul (u v : C₂) (g : G) : θ.act (u * v) g = θ.act u (θ.act v g) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_mul, act_one]
  rcases Int.units_eq_one_or v with rfl | rfl
  · rw [mul_one, act_one]
  · rw [neg_mul_neg, one_mul, act_one, act_neg_one, act_neg_one, θ.invol]

/-- `-1` acts by `θ`. -/
noncomputable instance : MulAction C₂ θ.Space where
  smul := θ.act
  one_smul := θ.act_one
  mul_smul := θ.act_mul

lemma neg_one_smul_eq (g : θ.Space) : (-1 : C₂) • g = θ.toHom g :=
  θ.act_neg_one g

/-- The action is continuous. -/
lemma continuous_smul_const (u : C₂) : Continuous fun g : θ.Space ↦ u • g := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact continuous_id.congr fun g ↦ (one_smul C₂ g).symm
  · exact Continuous.congr (f := fun g : θ.Space ↦ (θ.toHom g : θ.Space)) θ.cont
      fun g ↦ (θ.neg_one_smul_eq g).symm

/-- A point is fixed by `C₂` exactly if `θ` fixes it. -/
lemma mem_fixedPoints_iff (g : θ.Space) : g ∈ fixedPoints C₂ θ.Space ↔ θ.toHom g = g := by
  refine ⟨fun h ↦ (θ.neg_one_smul_eq g).symm.trans (h (-1)), fun h u ↦ ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ _
  · exact (θ.neg_one_smul_eq g).trans h

lemma one_mem_fixedPoints : (1 : θ.Space) ∈ fixedPoints C₂ θ.Space :=
  (θ.mem_fixedPoints_iff 1).2 (map_one θ.toHom)

/-- `π^{C₂}_{a,b}(G) = π_{a-b}(Map_*(S^{bσ}, G)^{C₂})`, for `b ≤ a`: a group for `a - b ≥ 1`,
abelian for `a - b ≥ 2`, and a pointed set for `a = b`. -/
abbrev C2GroupPi (a b : ℕ) : Type _ :=
  EquivariantHomotopyGroup C₂ (RepSphere 0 b) (RepSphere.pt 0 b) θ.Space 1 (Fin (a - b))
    θ.one_mem_fixedPoints

end GroupInvolution

/-! ## `SU(n)` with complex conjugation -/

/-- Complex conjugation of the entries, on `SU(n)`. -/
noncomputable def suInvolution (n : ℕ) : GroupInvolution (SU n) where
  toHom := ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp
      (Matrix.specialUnitaryGroup (Fin n) ℂ).subtype).codRestrict _ fun A ↦ by
    obtain ⟨A, hA⟩ := A
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · have h := congrArg (starRingEnd ℂ).mapMatrix hA.1
      rw [map_mul, map_one] at h
      exact h
    · have h := congrArg (starRingEnd ℂ) hA.2
      rw [RingHom.map_det, map_one] at h
      exact h
  invol A := by
    ext i j
    exact Complex.conj_conj _
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.matrix_map Complex.continuous_conj

/-- Conjugation fixes exactly the matrices with real entries. -/
lemma suInvolution_eq_self_iff {n : ℕ} (A : SU n) :
    (suInvolution n).toHom A = A ↔ ∀ i j, ∃ r : ℝ, (r : ℂ) = A.1 i j := by
  rw [Subtype.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  exact Complex.conj_eq_iff_real.trans (exists_congr fun r ↦ eq_comm)

/-- `π^{C₂}_{a,b}(SU(n))`, for complex conjugation on `SU(n)`. -/
abbrev C2SUPi (n a b : ℕ) : Type := (suInvolution n).C2GroupPi a b

/-! ## `Sp(n)` with conjugation by `i` -/

/-- Conjugation of a quaternion by `i`: `a + bi + cj + dk ↦ a + bi - cj - dk`. -/
def quaternionInvolution : ℍ[ℝ] →⋆ₐ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp
  map_star' q := by ext <;> simp

/-- This is `q ↦ i q i⁻¹`, written without the inverse. -/
lemma quaternionInvolution_mul_i (q : ℍ[ℝ]) :
    quaternionInvolution q * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * q := by
  ext <;> simp [quaternionInvolution]

lemma continuous_quaternionInvolution : Continuous quaternionInvolution :=
  LinearMap.continuous_of_finiteDimensional quaternionInvolution.toAlgHom.toLinearMap

/-- Conjugation of the entries by the quaternion `i`, on `Sp(n)`. -/
noncomputable def spInvolution (n : ℕ) : GroupInvolution (CompactSp n) where
  toHom := (quaternionInvolution.toAlgHom.toRingHom.mapMatrix.toMonoidHom.comp
      (unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])).subtype).codRestrict _ fun A ↦ by
    have hs : ∀ B : Matrix (Fin n) (Fin n) ℍ[ℝ],
        star (quaternionInvolution.toAlgHom.toRingHom.mapMatrix B) =
          quaternionInvolution.toAlgHom.toRingHom.mapMatrix (star B) := fun B ↦ by
      ext1 i j
      exact (map_star quaternionInvolution (B j i)).symm
    obtain ⟨A, hA⟩ := A
    rw [Unitary.mem_iff] at hA
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · have h := congrArg quaternionInvolution.toAlgHom.toRingHom.mapMatrix hA.1
      rw [map_mul, map_one, ← hs] at h
      exact h
    · have h := congrArg quaternionInvolution.toAlgHom.toRingHom.mapMatrix hA.2
      rw [map_mul, map_one, ← hs] at h
      exact h
  invol A := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    change quaternionInvolution (quaternionInvolution (A.1 i j)) = A.1 i j
    ext <;> simp [quaternionInvolution]
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.matrix_map continuous_quaternionInvolution

/-- The involution fixes exactly the matrices with entries in `ℂ = ℝ + ℝi`. -/
lemma spInvolution_eq_self_iff {n : ℕ} (A : CompactSp n) :
    (spInvolution n).toHom A = A ↔ ∀ i j, (A.1 i j).imJ = 0 ∧ (A.1 i j).imK = 0 := by
  rw [Subtype.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  change quaternionInvolution (A.1 i j) = A.1 i j ↔ _
  rw [Quaternion.ext_iff]
  simp [quaternionInvolution, neg_eq_self]

/-- `π^{C₂}_{a,b}(Sp(n))`, for conjugation by `i` on `Sp(n)`. -/
abbrev C2SpPi (n a b : ℕ) : Type := (spInvolution n).C2GroupPi a b

end AtlasOfSpheres
