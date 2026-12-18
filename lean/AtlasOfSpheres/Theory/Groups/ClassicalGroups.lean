import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.FirstColumn
import TauCeti.Topology.Algebra.Quaternion.Symplectic.FirstColumn
import TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary

/-!
# The classical groups, their block embeddings and their homotopy groups

`SU(n)`, `SO(n)` and the compact symplectic group `Sp(n)`, as mathlib's matrix groups with the
topology of matrices, and their homotopy groups at the identity (SPEC §13.34): groups for `i ≥ 1`
by mathlib's instance.

## Main definitions

* `SU n`, `SO n`, `CompactSp n` and `SUPi n i`, `SOPi n i`, `CompactSpPi n i`: the groups and their
  homotopy groups.
* `unitaryBlock K n`, `specialUnitaryBlock K n`: the block embeddings `B ↦ diag(1, B)` of
  `U(n)` in `U(n + 1)` and of `SU(n)` in `SU(n + 1)` over `K`, as continuous maps.
* `spBlock n`, `suBlock n`, `soBlock n`: these for `K = ℍ`, `ℂ`, `ℝ`.

## Main results

* `isNConnected_unitaryBlock`, `isNConnected_specialUnitaryBlock`: the block embeddings over `K`
  are `m`-connected for `m + 2 ≤ d (n + 1)`, `d` the real dimension of `K`.
* `isNConnected_spBlock`, `isNConnected_suBlock`, `isNConnected_soBlock`: the three cases,
  `(4n + 2)`-, `2n`- and `(n - 1)`-connected.

## Generality

The three families are one. Let `K` be a real normed division algebra with an involution whose norm
form is the norm, `ā a = ‖a‖²` (`StarNormSqClass K`, with the instances `ℝ`, `ℂ`, `ℍ`); mathlib has
no class for these three algebras, and a normed division algebra alone has no involution. The
unitary group `U(n)` of the standard Hermitian form on `Kⁿ` is `unitary (Matrix (Fin n) (Fin n) K)`:
it is `O(n)`, `U(n)`, `Sp(n)`. For it, before any determinant, the following is proved once
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn`): the first column
`U(n + 1) → S(Kⁿ⁺¹)` and the embedding `B ↦ diag(1, B)` of `U(n)` are a fibre sequence
(`TauCeti.isFiberSequence_unitaryFirstColumn`), and this embedding is `(d (n + 1) - 2)`-connected.
The determinant exists for commutative `K`, that is for `ℝ` and `ℂ`, and then the same holds for
its kernel `SU(n)`, for `n ≥ 1`
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.FirstColumn`). So
`Sp(n)` is the unitary group over `ℍ`, and `SO(n)`, `SU(n)` are the special unitary groups over `ℝ`,
`ℂ`; the names of this file are abbreviations of these instances.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, (6.11) and (6.12)
  (p. 216): the bundles `G(n) → G(n + 1) → S^{d(n+1)-1}` for `d = 1, 2, 4` and the stable range.
  Read for the atlas (`docs/VERIFICATION.md`), not again for this file.
-/

namespace AtlasOfSpheres

open scoped Quaternion

/-- The special unitary group `SU(n)`. -/
abbrev SU (n : ℕ) : Type := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- The rotation group `SO(n)`. -/
abbrev SO (n : ℕ) : Type := Matrix.specialOrthogonalGroup (Fin n) ℝ

/-- The compact symplectic group `Sp(n)`: the unitary `n × n` matrices over the quaternions. -/
abbrev CompactSp (n : ℕ) : Type := unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])

/-- `πᵢ(SU(n))` at the identity. -/
abbrev SUPi (n i : ℕ) : Type := HomotopyGroup.Pi i (SU n) 1

/-- `πᵢ(SO(n))` at the identity. -/
abbrev SOPi (n i : ℕ) : Type := HomotopyGroup.Pi i (SO n) 1

/-- `πᵢ(Sp(n))` at the identity. -/
abbrev CompactSpPi (n i : ℕ) : Type := HomotopyGroup.Pi i (CompactSp n) 1

/-! ## The block embeddings over `K` -/

section Unitary

variable (K : Type*) [Semiring K] [StarRing K] [TopologicalSpace K]

/-- The block embedding `U(n) → U(n + 1)`, `B ↦ diag(1, B)`, over `K`, as a continuous map. -/
def unitaryBlock (n : ℕ) :
    C(unitary (Matrix (Fin n) (Fin n) K), unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :=
  ⟨Matrix.unitaryOneBlockSucc K n, Matrix.continuous_unitaryOneBlockSucc⟩

/-- The block embedding sends `1` to `1`. -/
lemma unitaryBlock_one (n : ℕ) : unitaryBlock K n 1 = 1 :=
  map_one (Matrix.unitaryOneBlockSucc K n)

variable {K} in
/-- The block embedding sends `B` to `diag(1, B)`. -/
lemma coe_unitaryBlock_apply {n : ℕ} (B : unitary (Matrix (Fin n) (Fin n) K)) :
    (unitaryBlock K n B).val = Matrix.cornerBlockSucc 1 B.val :=
  Matrix.coe_unitaryOneBlockSucc B

/-- **`U(n) → U(n + 1)` over `K` is `m`-connected for `m + 2 ≤ d (n + 1)`**, `d` the real
dimension of `K`: the fibre inclusion of the first column `U(n + 1) → S(Kⁿ⁺¹)`. -/
theorem isNConnected_unitaryBlock (K : Type*) [NormedDivisionRing K] [StarRing K]
    [NormedAlgebra ℝ K] [StarNormSqClass K] [FiniteDimensional ℝ K] (n : ℕ) {m : ℕ}
    (hm : m + 2 ≤ (n + 1) * Module.finrank ℝ K) : (unitaryBlock K n).IsNConnected m :=
  TauCeti.isNConnected_unitaryOneBlockSucc K n hm

end Unitary

section SpecialUnitary

variable (K : Type*) [CommRing K] [StarRing K] [TopologicalSpace K]

/-- The block embedding `SU(n) → SU(n + 1)`, `B ↦ diag(1, B)`, over a commutative `K`, as a
continuous map. -/
def specialUnitaryBlock (n : ℕ) :
    C(Matrix.specialUnitaryGroup (Fin n) K, Matrix.specialUnitaryGroup (Fin (n + 1)) K) :=
  ⟨Matrix.specialUnitaryOneBlockSucc K n, Matrix.continuous_specialUnitaryOneBlockSucc⟩

/-- The block embedding sends `1` to `1`. -/
lemma specialUnitaryBlock_one (n : ℕ) : specialUnitaryBlock K n 1 = 1 :=
  map_one (Matrix.specialUnitaryOneBlockSucc K n)

variable {K} in
/-- The block embedding sends `B` to `diag(1, B)`. -/
lemma coe_specialUnitaryBlock_apply {n : ℕ} (B : Matrix.specialUnitaryGroup (Fin n) K) :
    (specialUnitaryBlock K n B).val = Matrix.cornerBlockSucc 1 B.val :=
  rfl

/-- **`SU(n) → SU(n + 1)` over `K` is `m`-connected for `m + 2 ≤ d (n + 1)`**, `d` the real
dimension of `K`: for `n ≥ 1` the fibre inclusion of the first column `SU(n + 1) → S(Kⁿ⁺¹)`. -/
theorem isNConnected_specialUnitaryBlock (K : Type*) [NormedField K] [StarRing K]
    [NormedAlgebra ℝ K] [StarNormSqClass K] [FiniteDimensional ℝ K] (n : ℕ) {m : ℕ}
    (hm : m + 2 ≤ (n + 1) * Module.finrank ℝ K) : (specialUnitaryBlock K n).IsNConnected m :=
  TauCeti.isNConnected_specialUnitaryOneBlockSucc K n hm

end SpecialUnitary

/-! ## The three families -/

/-- The block embedding `SU(n) → SU(n + 1)`, `A ↦ diag(1, A)`. -/
noncomputable abbrev suBlock (n : ℕ) : C(SU n, SU (n + 1)) := specialUnitaryBlock ℂ n

/-- `suBlock n` sends `1` to `1`. -/
lemma suBlock_one (n : ℕ) : suBlock n 1 = 1 := specialUnitaryBlock_one ℂ n

/-- The block embedding `SO(n) → SO(n + 1)`, `A ↦ diag(1, A)`. -/
noncomputable abbrev soBlock (n : ℕ) : C(SO n, SO (n + 1)) := specialUnitaryBlock ℝ n

/-- `soBlock n` sends `1` to `1`. -/
lemma soBlock_one (n : ℕ) : soBlock n 1 = 1 := specialUnitaryBlock_one ℝ n

/-- The block embedding `Sp(n) → Sp(n + 1)`, `A ↦ diag(1, A)`. -/
noncomputable abbrev spBlock (n : ℕ) : C(CompactSp n, CompactSp (n + 1)) := unitaryBlock ℍ[ℝ] n

/-- `spBlock n` sends `1` to `1`. -/
lemma spBlock_one (n : ℕ) : spBlock n 1 = 1 := unitaryBlock_one ℍ[ℝ] n

/-- `SU(n) → SU(n + 1)` is `2n`-connected: the sphere `SU(n + 1) / SU(n)` is `S^{2n+1}`. -/
theorem isNConnected_suBlock (n m : ℕ) (hm : m ≤ 2 * n) : (suBlock n).IsNConnected m :=
  isNConnected_specialUnitaryBlock ℂ n (by rw [Complex.finrank_real_complex]; omega)

/-- `SO(n) → SO(n + 1)` is `(n - 1)`-connected: the sphere `SO(n + 1) / SO(n)` is `Sⁿ`. -/
theorem isNConnected_soBlock (n m : ℕ) (hm : m + 1 ≤ n) : (soBlock n).IsNConnected m :=
  isNConnected_specialUnitaryBlock ℝ n (by rw [Module.finrank_self]; omega)

/-- `Sp(n) → Sp(n + 1)` is `(4n + 2)`-connected: the sphere `Sp(n + 1) / Sp(n)` is `S^{4n+3}`. -/
theorem isNConnected_spBlock (n m : ℕ) (hm : m ≤ 4 * n + 2) : (spBlock n).IsNConnected m :=
  isNConnected_unitaryBlock ℍ[ℝ] n (by rw [Quaternion.finrank_eq_four]; omega)

end AtlasOfSpheres
