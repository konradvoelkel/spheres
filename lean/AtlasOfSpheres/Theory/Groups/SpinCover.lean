import AtlasOfSpheres.Theory.Groups.SpinFive
import TauCeti.Topology.Algebra.Quaternion.SpecialOrthogonal

/-!
# The spin coverings `Sp(1) → SO(3)` and `Sp(2) → SO(5)` as one map

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas map `spin_cover_sp` exists between two pairs of groups. `SpinCover.map n m h` is that map
`Sp(n) → SO(m)`, where `h` says that `(n, m)` is `(1, 3)` or `(2, 5)`:

* `rotThree : Sp(1) → SO(3)`, the conjugation of the imaginary quaternions by a unit quaternion
  (TauCeti, `Quaternion.unitaryToSpecialOrthogonalGroup`) on the entry of a `1 × 1` matrix
  (`entry : Sp(1) ≃ₜ unitary ℍ`); it is onto with kernel `{±1}` (TauCeti), so a covering map by
  `MonoidHom.isCoveringMap_of_finite_ker`, like the next one.
* `SpinFive.rotSO : Sp(2) → SO(5)` (`SpinFive.lean`).

`spinCoverSp n m i h` is the induced homomorphism `πᵢ(Sp(n)) → πᵢ(SO(m))`, and it is bijective for
`i ≥ 2` (`spinCoverSp_bijective`), because a covering map induces isomorphisms on the higher
homotopy groups (TauCeti, `HomotopyGroup.map_bijective`). This proves the map rule
`spin_cover_sp_iso`.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, 6.17.
-/

open Matrix Quaternion TauCeti
open scoped Quaternion

noncomputable section

namespace AtlasOfSpheres.SpinCover

open SpinFive

/-- The entry of a `1 × 1` matrix of `Sp(1)` is a unit quaternion. -/
theorem entry_mem (A : CompactSp 1) : A.val 0 0 ∈ unitary ℍ[ℝ] := by
  have h1 : (star A.val * A.val) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 0 := by
    rw [Unitary.star_mul_self_of_mem A.property]
  have h2 : (A.val * star A.val) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 0 := by
    rw [Unitary.mul_star_self_of_mem A.property]
  simp only [Fin.isValue, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, star_apply,
      Finset.sum_singleton, one_apply_eq] at h1 h2
  exact Unitary.mem_iff.2 ⟨h1, h2⟩

/-- A unit quaternion, as a `1 × 1` matrix of `Sp(1)`. -/
theorem of_mem (q : unitary ℍ[ℝ]) :
    (Matrix.of fun _ _ : Fin 1 ↦ (q : ℍ[ℝ])) ∈ unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Unitary.star_mul_self_of_mem q.property,
        Unitary.mul_star_self_of_mem q.property]

/-- `Sp(1)` is the group of unit quaternions. -/
def entry : CompactSp 1 ≃ₜ unitary ℍ[ℝ] where
  toFun A := ⟨A.val 0 0, entry_mem A⟩
  invFun q := ⟨Matrix.of fun _ _ ↦ (q : ℍ[ℝ]), of_mem q⟩
  left_inv A := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i; fin_cases j; rfl
  right_inv q := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtypeVal

/-- The entry of a product of $1 \times 1$ matrices is the product of the entries. -/
theorem entry_mul (A B : CompactSp 1) : entry (A * B) = entry A * entry B := by
  refine Subtype.ext ?_
  change (A.val * B.val) 0 0 = A.val 0 0 * B.val 0 0
  simp [Matrix.mul_apply]

/-- **The covering `Sp(1) → SO(3)`**: the conjugation of the imaginary quaternions by a unit
quaternion (TauCeti), on the `1 × 1` matrices. -/
def rotThree : CompactSp 1 →* SO 3 where
  toFun A := unitaryToSpecialOrthogonalGroup (R := ℝ) (entry A)
  map_one' := by
    have : entry 1 = 1 := Subtype.ext (by
      change (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 0 = 1
      simp)
    rw [this, map_one]
  map_mul' A B := by rw [entry_mul, map_mul]

/-- $\mathrm{Sp}(1) \to \mathrm{SO}(3)$ is continuous. -/
theorem continuous_rotThree : Continuous rotThree :=
  continuous_unitaryToSpecialOrthogonalGroup.comp entry.continuous

/-- `Sp(1) → SO(3)` is onto (TauCeti: every rotation of `ℝ³` is the conjugation by a unit
quaternion). -/
theorem surjective_rotThree : Function.Surjective rotThree :=
  unitaryToSpecialOrthogonalGroup_surjective.comp entry.surjective

/-- **The kernel of `Sp(1) → SO(3)` is `{±1}`** (TauCeti: a unit quaternion acts trivially
exactly if it is `±1`). -/
theorem coe_ker_rotThree :
    (rotThree.ker : Set (CompactSp 1)) = entry ⁻¹' ({1, -1} : Set (unitary ℍ[ℝ])) :=
  Set.ext fun _ ↦ MonoidHom.mem_ker.trans unitaryToSpecialOrthogonalGroup_eq_one_iff

/-- The kernel of `Sp(1) → SO(3)` is contained in `{±1}` (`coe_ker_rotThree`). -/
theorem ker_rotThree_subset :
    (rotThree.ker : Set (CompactSp 1)) ⊆ entry ⁻¹' ({1, -1} : Set (unitary ℍ[ℝ])) :=
  coe_ker_rotThree.subset

/-- **`Sp(1) → SO(3)` is a covering map**: a continuous surjective homomorphism of a compact group
with a finite kernel (`MonoidHom.isCoveringMap_of_finite_ker`). -/
theorem isCoveringMap_rotThree : IsCoveringMap rotThree :=
  rotThree.isCoveringMap_of_finite_ker continuous_rotThree surjective_rotThree
    ((Set.Finite.preimage entry.injective.injOn (Set.toFinite _)).subset ker_rotThree_subset)

/-- The spin coverings in low rank: `Sp(1) → SO(3)` and `Sp(2) → SO(5)`. -/
def map (n m : ℕ) (h : n = 1 ∧ m = 3 ∨ n = 2 ∧ m = 5) : C(CompactSp n, SO m) :=
  if h1 : n = 1 ∧ m = 3 then by
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rotThree, continuous_rotThree⟩
  else by
    obtain ⟨rfl, rfl⟩ := h.resolve_left h1
    exact ⟨rotSO, continuous_rotSO⟩

/-- The spin coverings send $1$ to $1$. -/
theorem map_one' (n m : ℕ) (h : n = 1 ∧ m = 3 ∨ n = 2 ∧ m = 5) : map n m h 1 = 1 := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact map_one rotThree
  · exact map_one rotSO

/-- The spin coverings $\mathrm{Sp}(1) \to \mathrm{SO}(3)$ and $\mathrm{Sp}(2) \to \mathrm{SO}(5)$
are covering maps (`isCoveringMap_rotThree`, `isCoveringMap_rotSO`). -/
theorem isCoveringMap_map (n m : ℕ) (h : n = 1 ∧ m = 3 ∨ n = 2 ∧ m = 5) :
    IsCoveringMap (map n m h) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact isCoveringMap_rotThree
  · exact isCoveringMap_rotSO

end AtlasOfSpheres.SpinCover

namespace AtlasOfSpheres

/-- The map of `πᵢ` induced by the spin covering `Sp(n) → SO(m)`, for `(n, m) = (1, 3)` and
`(2, 5)`, a homomorphism of the additive groups. -/
def spinCoverSp (n m i : ℕ) [NeZero i] (h : n = 1 ∧ m = 3 ∨ n = 2 ∧ m = 5) :
    Additive (CompactSpPi n i) →+ Additive (SOPi m i) :=
  (HomotopyGroup.mapHom (N := Fin i) (SpinCover.map n m h) (SpinCover.map_one' n m h)).toAdditive

/-- **A covering induces isomorphisms on `πᵢ` for `i ≥ 2`**: `πᵢ(Sp(1)) ≅ πᵢ(SO(3))` and
`πᵢ(Sp(2)) ≅ πᵢ(SO(5))`. -/
theorem spinCoverSp_bijective (n m i : ℕ) [NeZero i] (h : n = 1 ∧ m = 3 ∨ n = 2 ∧ m = 5)
    (hi : 2 ≤ i) : Function.Bijective (spinCoverSp n m i h) := by
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 hi
  exact HomotopyGroup.map_bijective (N := Fin i) (SpinCover.isCoveringMap_map n m h)
    (SpinCover.map_one' n m h)

end AtlasOfSpheres
