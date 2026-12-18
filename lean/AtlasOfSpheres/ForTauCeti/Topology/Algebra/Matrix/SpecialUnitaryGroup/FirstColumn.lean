/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The first-column fibration `SU(n) → SU(n + 1) → S(Kⁿ⁺¹)` over `K = ℝ, ℂ`

Let `K` be a commutative real normed division algebra with an involution whose norm form is the
norm (`StarNormSqClass K`): the real or the complex numbers. Over such a `K` a unitary matrix has a
determinant, a scalar of norm `1`, and the special unitary group `SU(n)` is its kernel: the special
orthogonal group `SO(n)` over `ℝ`, the special unitary group `SU(n)` over `ℂ`. This file carries
the first-column fibration of the unitary groups
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn`) over to the special
unitary groups. The determinant comes in at one place: the local section `s` of the first column
of `U(n + 1)` is replaced by `x ↦ s(x) diag(1, …, 1, det s(x)⁻¹)`, which has determinant `1` and,
for `n ≥ 1`, the same first column.

## Main definitions

* `Matrix.specialUnitaryOneBlockSucc α n`: the block embedding `SU(n) → SU(n + 1)`,
  `B ↦ diag(1, B)`, over a commutative star ring.
* `Matrix.specialUnitaryOneBlockSuccEquivRange α n`: `SU(n)` is isomorphic, as a topological
  group, to the image of the block embedding.
* `TauCeti.specialUnitaryFirstColumn K n`: the first column `SU(n + 1) → S(Kⁿ⁺¹)`.
* `TauCeti.specialUnitaryFirstColumnFiberHomeomorph K n`: `SU(n)` is the fibre over `e₀`.

## Main results

* `Matrix.mem_range_specialUnitaryOneBlockSucc_iff`: the block subgroup `diag(1, SU(n))` is the
  stabilizer of `e₀` in `SU(n + 1)`.
* `TauCeti.specialUnitaryFirstColumn_eq_iff`: the fibres of the first column are the cosets of
  the block subgroup.
* `TauCeti.exists_specialUnitaryFirstColumn_localSection`,
  `TauCeti.surjective_specialUnitaryFirstColumn`: for `n ≥ 1` the first column of `SU(n + 1)` has
  a continuous section near `e₀` and is surjective.
* `TauCeti.bijective_specialUnitaryFirstColumn_one`: `SU(2) → S(K²)` is bijective.
* `TauCeti.exists_trivialization_specialUnitaryFirstColumn`,
  `TauCeti.specialUnitaryFirstColumn_mem_serreFibrations`: for `n ≥ 1` it is locally trivial with
  fibre `SU(n)`, and a Serre fibration.
* `TauCeti.isNConnected_specialUnitaryOneBlockSucc`: the block embedding `SU(n) → SU(n + 1)` is
  `m`-connected for `m + 2 ≤ d (n + 1)`, with `d` the real dimension of `K`.

## Generality

The block embedding and its image are defined over any commutative star ring. The fibration is
stated for a `NormedField K` with `StarRing K`, `NormedAlgebra ℝ K` and `StarNormSqClass K`, and
its proof is the general statement about a group acting on the sphere through `U(n + 1)`
(`TauCeti.exists_trivialization_unitaryFirstColumn_comp`), applied to the inclusion of
`SU(n + 1)`. The hypothesis `n ≠ 0` of the fibration is necessary: `SU(1)` is a point, the sphere
of `K` is not. The connectivity theorem holds for `n = 0` as well, where both groups are points.

TauCeti has the fibration over an `RCLike` field, with the block in the coordinates
`Fin (1 + n)` and a Gram–Schmidt section (`TauCeti.specialUnitarySphereMap`,
`TauCeti.specialUnitarySphereMap_mem_serreFibrations`), and the connectivity of the block
embedding over `ℝ` (`Matrix.SpecialOrthogonalGroup.isNConnected_fromBlocksOne`).

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §7 and §25.
* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV §6.
-/

@[expose] public section

noncomputable section

open Matrix Metric Set Topology

namespace Matrix

/-! ### The block embedding of the special unitary groups -/

section Algebra

variable {α : Type*} [CommRing α] [StarRing α] {m : ℕ}

variable (α m) in
/-- The **block-diagonal embedding** `B ↦ diag(1, B)` of the special unitary group `SU(m)` in
`SU(m + 1)`: the entry `1` occupies the corner indexed by `0`, and `B` the indices `Fin.succ`. -/
def specialUnitaryOneBlockSucc :
    specialUnitaryGroup (Fin m) α →* specialUnitaryGroup (Fin (m + 1)) α where
  toFun B := ⟨cornerBlockSucc 1 B.val, mem_specialUnitaryGroup_iff.2
    ⟨cornerBlockSucc_mem_unitary_iff.2 ⟨one_mem _, (mem_specialUnitaryGroup_iff.1 B.property).1⟩,
      by rw [det_cornerBlockSucc, one_mul, (mem_specialUnitaryGroup_iff.1 B.property).2]⟩⟩
  map_one' := Subtype.ext cornerBlockSucc_one
  map_mul' A B := Subtype.ext <| by simp

/-- The block embedding sends `B` to `diag(1, B)`. -/
theorem coe_specialUnitaryOneBlockSucc (B : specialUnitaryGroup (Fin m) α) :
    (specialUnitaryOneBlockSucc α m B : Matrix (Fin (m + 1)) (Fin (m + 1)) α) =
      cornerBlockSucc 1 B.val :=
  (rfl)

/-- The block embedding of the special unitary groups is that of the unitary groups. -/
theorem inclusion_specialUnitaryOneBlockSucc (B : specialUnitaryGroup (Fin m) α) :
    Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (specialUnitaryOneBlockSucc α m B) =
      unitaryOneBlockSucc α m (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup B) :=
  Subtype.ext
    (coe_unitaryOneBlockSucc (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup B)).symm

/-- The block embedding `B ↦ diag(1, B)` of the special unitary groups is injective. -/
theorem specialUnitaryOneBlockSucc_injective :
    Function.Injective (specialUnitaryOneBlockSucc α m) := fun _ _ h ↦
  Subtype.ext (cornerBlockSucc_inj.1 (congrArg Subtype.val h)).2

/-- **The block subgroup `diag(1, SU(m))` is the stabilizer of `e₀` in `SU(m + 1)`**: a special
unitary matrix is `diag(1, B)` for a special unitary matrix `B` exactly when it fixes `e₀`. -/
theorem mem_range_specialUnitaryOneBlockSucc_iff {A : specialUnitaryGroup (Fin (m + 1)) α} :
    A ∈ (specialUnitaryOneBlockSucc α m).range ↔ A.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  refine Iff.trans ⟨?_, ?_⟩ (mem_range_unitaryOneBlockSucc_iff
    (A := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup A))
  · rintro ⟨B, rfl⟩
    exact ⟨_, (inclusion_specialUnitaryOneBlockSucc B).symm⟩
  · rintro ⟨B, hB⟩
    have hval : cornerBlockSucc 1 B.val = A.val :=
      (coe_unitaryOneBlockSucc B).symm.trans (congrArg Subtype.val hB)
    have hdet := (mem_specialUnitaryGroup_iff.1 A.property).2
    rw [← hval, det_cornerBlockSucc, one_mul] at hdet
    exact ⟨⟨B.val, mem_specialUnitaryGroup_iff.2 ⟨B.property, hdet⟩⟩, Subtype.ext hval⟩

/-- The special unitary group of `1 × 1` matrices is trivial: the entry is the determinant. -/
instance subsingleton_specialUnitaryGroup_fin_one :
    Subsingleton (specialUnitaryGroup (Fin 1) α) :=
  ⟨fun A B ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
    have hA := (mem_specialUnitaryGroup_iff.1 A.property).2
    have hB := (mem_specialUnitaryGroup_iff.1 B.property).2
    rw [det_fin_one] at hA hB
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hA, hB]⟩

end Algebra

section Topology

variable {α : Type*} [CommRing α] [StarRing α] [TopologicalSpace α] {m : ℕ}

/-- The block embedding `B ↦ diag(1, B)` of the special unitary groups is continuous. -/
@[fun_prop]
theorem continuous_specialUnitaryOneBlockSucc : Continuous (specialUnitaryOneBlockSucc α m) :=
  continuous_induced_rng.2 (continuous_const.matrix_cornerBlockSucc continuous_subtypeVal)

/-- The block embedding `B ↦ diag(1, B)` of the special unitary groups is a topological
embedding. -/
theorem isEmbedding_specialUnitaryOneBlockSucc :
    IsEmbedding (specialUnitaryOneBlockSucc α m) :=
  ⟨IsInducing.subtypeVal.of_comp_iff.1
    (((isEmbedding_cornerBlockSucc.comp (isEmbedding_prodMkRight (1 : α))).isInducing).comp
      IsInducing.subtypeVal), specialUnitaryOneBlockSucc_injective⟩

variable (α m) in
/-- **The block embedding `B ↦ diag(1, B)` is an isomorphism of topological groups from `SU(m)`
onto its image** in `SU(m + 1)`. -/
def specialUnitaryOneBlockSuccEquivRange :
    specialUnitaryGroup (Fin m) α ≃ₜ* (specialUnitaryOneBlockSucc α m).range :=
  (⟨specialUnitaryOneBlockSucc α m, continuous_specialUnitaryOneBlockSucc⟩ :
    _ →ₜ* _).equivRangeOfIsEmbedding isEmbedding_specialUnitaryOneBlockSucc

/-- The isomorphism onto the image sends `B` to `diag(1, B)`. -/
@[simp]
theorem coe_specialUnitaryOneBlockSuccEquivRange_apply (B : specialUnitaryGroup (Fin m) α) :
    (specialUnitaryOneBlockSuccEquivRange α m B : specialUnitaryGroup (Fin (m + 1)) α) =
      specialUnitaryOneBlockSucc α m B := by
  rw [specialUnitaryOneBlockSuccEquivRange, ContinuousMonoidHom.equivRangeOfIsEmbedding_apply]
  simp

end Topology

end Matrix

namespace TauCeti

universe u

variable {K : Type u} [NormedField K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K] {n : ℕ}

/-! ### The first column of a special unitary matrix -/

variable (K n) in
/-- **The first column** `SU(n + 1) → S(Kⁿ⁺¹)`, `A ↦ A e₀`: the restriction of
`TauCeti.unitaryFirstColumn` to the special unitary group. -/
def specialUnitaryFirstColumn :
    specialUnitaryGroup (Fin (n + 1)) K → sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 :=
  unitaryFirstColumn K n ∘ Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

/-- The first column of `A` is `A e₀`. -/
@[simp]
theorem coe_specialUnitaryFirstColumn (A : specialUnitaryGroup (Fin (n + 1)) K) :
    (specialUnitaryFirstColumn K n A : PiLp 2 fun _ : Fin (n + 1) ↦ K) =
      WithLp.toLp 2 (A.val *ᵥ Pi.single 0 1) :=
  rfl

omit [NormedAlgebra ℝ K] [StarNormSqClass K] in
/-- The inclusion of the special unitary group in the unitary group is continuous. -/
theorem continuous_inclusion_specialUnitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (Submonoid.inclusion
      (specialUnitaryGroup_le_unitaryGroup (n := ι) (α := K))) :=
  continuous_induced_rng.2 continuous_subtypeVal

variable (K n) in
/-- The first column `SU(n + 1) → S(Kⁿ⁺¹)` is continuous. -/
@[fun_prop]
theorem continuous_specialUnitaryFirstColumn : Continuous (specialUnitaryFirstColumn K n) :=
  (continuous_unitaryFirstColumn K n).comp continuous_inclusion_specialUnitaryGroup

omit [NormedAlgebra ℝ K] [StarNormSqClass K] in
/-- The block subgroup is the stabilizer of `e₀`, in the form the general statement takes. -/
private theorem mem_range_iff_inclusion (g : specialUnitaryGroup (Fin (n + 1)) K) :
    g ∈ (Matrix.specialUnitaryOneBlockSucc K n).range ↔
      (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g).val *ᵥ Pi.single 0 1 =
        Pi.single 0 1 :=
  Matrix.mem_range_specialUnitaryOneBlockSucc_iff

/-- **The fibres of the first column of `SU(n + 1)` are the left cosets of the block subgroup
`diag(1, SU(n))`.** -/
theorem specialUnitaryFirstColumn_eq_iff {A B : specialUnitaryGroup (Fin (n + 1)) K} :
    specialUnitaryFirstColumn K n A = specialUnitaryFirstColumn K n B ↔
      A⁻¹ * B ∈ (Matrix.specialUnitaryOneBlockSucc K n).range :=
  unitaryFirstColumn_comp_eq_iff (G := specialUnitaryGroup (Fin (n + 1)) K)
    (ι := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)
    (H := (Matrix.specialUnitaryOneBlockSucc K n).range) mem_range_iff_inclusion A B

/-- **The fibre of the first column of `SU(n + 1)` over `e₀` is the block subgroup
`diag(1, SU(n))`.** -/
theorem specialUnitaryFirstColumn_eq_one_iff {A : specialUnitaryGroup (Fin (n + 1)) K} :
    specialUnitaryFirstColumn K n A = specialUnitaryFirstColumn K n 1 ↔
      A ∈ (Matrix.specialUnitaryOneBlockSucc K n).range := by
  rw [eq_comm, specialUnitaryFirstColumn_eq_iff, inv_one, one_mul]

variable (K n) in
/-- **The fibre of the first column of `SU(n + 1)` over `e₀` is `SU(n)`**, through
`B ↦ diag(1, B)`. -/
def specialUnitaryFirstColumnFiberHomeomorph :
    specialUnitaryGroup (Fin n) K ≃ₜ
      specialUnitaryFirstColumn K n ⁻¹' {specialUnitaryFirstColumn K n 1} :=
  (Matrix.specialUnitaryOneBlockSuccEquivRange K n).toHomeomorph.trans
    ((Homeomorph.refl _).subtype fun _ ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, specialUnitaryFirstColumn_eq_one_iff]
      rfl)

/-- The fibre homeomorphism sends `B` to `diag(1, B)`. -/
@[simp]
theorem coe_specialUnitaryFirstColumnFiberHomeomorph_apply (B : specialUnitaryGroup (Fin n) K) :
    (specialUnitaryFirstColumnFiberHomeomorph K n B : specialUnitaryGroup (Fin (n + 1)) K) =
      Matrix.specialUnitaryOneBlockSucc K n B := by
  simp [specialUnitaryFirstColumnFiberHomeomorph, ContinuousMulEquiv.toHomeomorph_eq_ofClass]

variable (K) in
/-- **A continuous local section of the first column of `SU(n + 1)`**, for `n ≥ 1`: the section
`s` of the first column of `U(n + 1)`, with its last column multiplied by `det s(x)⁻¹`. -/
theorem exists_specialUnitaryFirstColumn_localSection (hn : n ≠ 0) :
    ∃ U : Set (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1),
      IsOpen U ∧ unitaryFirstColumn K n 1 ∈ U ∧
      ∃ s : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 → specialUnitaryGroup (Fin (n + 1)) K,
        ContinuousOn s U ∧ ∀ x ∈ U, unitaryFirstColumn K n
          (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (s x)) = x := by
  obtain ⟨U, hU, h1, -, s, hs, hsec⟩ := exists_unitaryFirstColumn_localSection K n
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ hn (Fin.last_eq_zero_iff.1 h.symm)
  refine ⟨U, hU, h1, fun x ↦ UnitaryGroup.toSpecialUnitaryAt (Fin.last n) (s x),
    (UnitaryGroup.continuous_toSpecialUnitaryAt _).comp_continuousOn hs, fun x hx ↦ ?_⟩
  exact (Subtype.ext (congrArg (WithLp.toLp 2)
    (UnitaryGroup.toSpecialUnitaryAt_mulVec_single h0 (s x)))).trans (hsec x hx)

variable (K) in
/-- **The first column of `SU(n + 1)` is surjective**, for `n ≥ 1`: a unitary matrix with first
column `x` becomes special unitary when its last column is multiplied by the inverse of its
determinant. -/
theorem surjective_specialUnitaryFirstColumn (hn : n ≠ 0) :
    Function.Surjective (specialUnitaryFirstColumn K n) := fun x ↦ by
  obtain ⟨A, rfl⟩ := surjective_unitaryFirstColumn K n x
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ hn (Fin.last_eq_zero_iff.1 h.symm)
  exact ⟨UnitaryGroup.toSpecialUnitaryAt (Fin.last n) A, Subtype.ext (congrArg (WithLp.toLp 2)
    (UnitaryGroup.toSpecialUnitaryAt_mulVec_single h0 A))⟩

variable (K) in
/-- **The first column `SU(2) → S(K²)` is bijective**: the fibre `SU(1)` is a point. Over `ℝ` this
is `SO(2) ≅ S¹`, over `ℂ` it is `SU(2) ≅ S³`. -/
theorem bijective_specialUnitaryFirstColumn_one :
    Function.Bijective (specialUnitaryFirstColumn K 1) := by
  refine ⟨fun A B h ↦ ?_, surjective_specialUnitaryFirstColumn K one_ne_zero⟩
  obtain ⟨C, hC⟩ := specialUnitaryFirstColumn_eq_iff.1 h
  rw [Subsingleton.elim C 1, map_one] at hC
  exact inv_mul_eq_one.1 hC.symm

/-- **The first column of `SU(n + 1)` is locally trivial**, for `n ≥ 1`: around every point of the
sphere the map `SU(n + 1) → S(Kⁿ⁺¹)` has a local trivialization with fibre `SU(n)`. -/
theorem exists_trivialization_specialUnitaryFirstColumn (hn : n ≠ 0)
    (b : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :
    ∃ e : Bundle.Trivialization (specialUnitaryGroup (Fin n) K) (specialUnitaryFirstColumn K n),
      b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := exists_trivialization_unitaryFirstColumn_comp
    (G := specialUnitaryGroup (Fin (n + 1)) K)
    (ι := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)
    (H := (Matrix.specialUnitaryOneBlockSucc K n).range)
    continuous_inclusion_specialUnitaryGroup mem_range_iff_inclusion
    (surjective_specialUnitaryFirstColumn K hn)
    (exists_specialUnitaryFirstColumn_localSection K hn) b
  exact ⟨e.transFiberHomeomorph
    (Matrix.specialUnitaryOneBlockSuccEquivRange K n).symm.toHomeomorph, he⟩

variable (K) in
/-- **The first column `SU(n + 1) → S(Kⁿ⁺¹)` is a Serre fibration**, for `n ≥ 1`. -/
theorem specialUnitaryFirstColumn_mem_serreFibrations (hn : n ≠ 0) :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom
        ⟨specialUnitaryFirstColumn K n, continuous_specialUnitaryFirstColumn K n⟩ :
        _root_.TopCat.of (specialUnitaryGroup (Fin (n + 1)) K) ⟶
          _root_.TopCat.of (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1)) :=
  TopCat.mem_serreFibrations_of_exists_trivialization
    (exists_trivialization_specialUnitaryFirstColumn hn)

variable (K) in
/-- **The block embedding `SU(n) → SU(n + 1)`, `B ↦ diag(1, B)`, is `(d (n + 1) - 2)`-connected**,
with `d` the real dimension of `K`: for `n ≥ 1` it is the inclusion of the fibre of the first
column, a Serre fibration over a sphere of dimension `d (n + 1) - 1`, and for `n = 0` both groups
are points. So it is bijective on `π_k` for `k + 2 < d (n + 1)` and onto for
`k + 2 = d (n + 1)`. -/
theorem isNConnected_specialUnitaryOneBlockSucc [FiniteDimensional ℝ K] (n : ℕ) {m : ℕ}
    (hm : m + 2 ≤ (n + 1) * Module.finrank ℝ K) :
    (⟨Matrix.specialUnitaryOneBlockSucc K n, Matrix.continuous_specialUnitaryOneBlockSucc⟩ :
      C(specialUnitaryGroup (Fin n) K, specialUnitaryGroup (Fin (n + 1)) K)).IsNConnected m := by
  rcases eq_or_ne n 0 with rfl | hn
  · let _ : Unique (specialUnitaryGroup (Fin 0) K) := uniqueOfSubsingleton 1
    let _ : Unique (specialUnitaryGroup (Fin (0 + 1)) K) :=
      @uniqueOfSubsingleton _ Matrix.subsingleton_specialUnitaryGroup_fin_one 1
    convert (Homeomorph.homeomorphOfUnique (specialUnitaryGroup (Fin 0) K)
      (specialUnitaryGroup (Fin (0 + 1)) K)).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected
        m using 1
    ext B : 1
    exact Subsingleton.elim _ _
  · have h := isNConnected_subtype_of_unitaryFirstColumn_comp
      (G := specialUnitaryGroup (Fin (n + 1)) K)
      (ι := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)
      (H := (Matrix.specialUnitaryOneBlockSucc K n).range)
      continuous_inclusion_specialUnitaryGroup mem_range_iff_inclusion
      (surjective_specialUnitaryFirstColumn K hn)
      (exists_specialUnitaryFirstColumn_localSection K hn) hm
    convert h.comp ((Matrix.specialUnitaryOneBlockSuccEquivRange K n).toHomeomorph.toHomotopyEquiv
      |>.isWeakHomotopyEquivalence.isNConnected m) using 1
    ext B : 1
    exact (Matrix.coe_specialUnitaryOneBlockSuccEquivRange_apply B).symm

end TauCeti
