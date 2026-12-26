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

Let $`K` be a commutative real normed division algebra with an involution whose norm form is the
norm (`StarNormSqClass K`): the real or the complex numbers. Over such a $`K` a unitary matrix has a
determinant, a scalar of norm $`1`, and the special unitary group $`SU(n)` is its kernel: the
special orthogonal group $`SO(n)` over $`\mathbb{R}`, the special unitary group $`SU(n)` over
$`\mathbb{C}`. This file carries the first-column fibration of the unitary groups
(`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.FirstColumn`) over to the special
unitary groups. The determinant comes in at three places, each short: the block embedding keeps it
(`Matrix.det_cornerBlockSucc`, TauCeti); the stabilizer of $`e_0` in $`SU(n+1)` is
$`\operatorname{diag}(1, SU(n))`; and the local section $`s` of the first column of $`U(n+1)` is
replaced by $`x \mapsto s(x) \operatorname{diag}(1, \dots, 1, \det s(x)^{-1})`, which has
determinant $`1` and, for $`n \ge 1`, the same first column.

## Main definitions

* `Matrix.specialUnitaryOneBlockSucc α n`: the block embedding $`SU(n) \to SU(n+1)`,
  $`B \mapsto \operatorname{diag}(1, B)`, over a commutative star ring.
* `Matrix.specialUnitaryOneBlockSuccEquivRange α n`: $`SU(n)` is isomorphic, as a topological
  group, to the image of the block embedding.
* `TauCeti.specialUnitaryFirstColumn K n`: the first column $`SU(n+1) \to S(K^{n+1})`.
* `TauCeti.specialUnitarySphereMulAction`: the action of $`SU(n)` on the unit sphere of $`K^n`
  (not a global instance).

## Main results

* `Matrix.mem_range_specialUnitaryOneBlockSucc_iff`: the block subgroup
  $`\operatorname{diag}(1, SU(n))` is the stabilizer of $`e_0` in $`SU(n+1)`.
* `TauCeti.specialUnitaryFirstColumn_eq_iff`: the fibres of the first column are the cosets of
  the block subgroup.
* `TauCeti.exists_specialUnitaryFirstColumn_localSection`,
  `TauCeti.surjective_specialUnitaryFirstColumn`: for $`n \ge 1` the first column of $`SU(n+1)` has
  a continuous section near $`e_0` and is surjective.
* `TauCeti.bijective_specialUnitaryFirstColumn_one`: $`SU(2) \to S(K^2)` is bijective.
* `TauCeti.isFiberSequence_specialUnitaryFirstColumn`: for $`n \ge 1` the fibre sequence
  $`SU(n) \to SU(n+1) \to S(K^{n+1})`, and from it
  `TauCeti.exists_trivialization_specialUnitaryFirstColumn`,
  `TauCeti.specialUnitaryFirstColumn_mem_serreFibrations`.
* `TauCeti.isNConnected_specialUnitaryOneBlockSucc`: the block embedding $`SU(n) \to SU(n+1)` is
  $`m`-connected for $`m + 2 \le d(n+1)`, with $`d = \dim_{\mathbb{R}} K`.

## Generality

The block embedding and its image are defined over any commutative star ring. The fibration is
stated for a `NormedField K` with `StarRing K`, `NormedAlgebra ℝ K` and `StarNormSqClass K`, which
is what the proofs use; the fields with these four are those of mathlib's `RCLike`. Its proof is
the statement about orbit maps (`TauCeti.isFiberSequence_orbitMap`) for the action of $`SU(n+1)`
on the sphere, as for the unitary group. The hypothesis $`n \ne 0` of the fibre sequence is
necessary: $`SU(1)` is a point, the sphere of $`K` is not. The connectivity theorem holds for
$`n = 0` as well, where both groups are points.

TauCeti has the fibration over an `RCLike` field, with the block in the coordinates
`Fin (1 + n)` and a Gram–Schmidt section (`TauCeti.specialUnitarySphereMap`,
`TauCeti.specialUnitarySphereMap_mem_serreFibrations`), and the connectivity of the block
embedding over $`\mathbb{R}` (`Matrix.SpecialOrthogonalGroup.isNConnected_fromBlocksOne`); the
fibre sequences in those coordinates are in
`AtlasOfSpheres.ForTauCeti.Topology.Grassmannian.SphereBundle.FiberSequence`.

## References

* M. Mimura, H. Toda, _Topology of Lie groups, I and II_, AMS 1991, Ch. IV, (6.11) and (6.12)
  (p. 216). Read for the atlas (`docs/VERIFICATION.md`), not again for this file.
* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951: not read for
  this file.
-/

@[expose] public section

noncomputable section

open Matrix Metric MulAction Set Topology

namespace Matrix

/-! ### The block embedding of the special unitary groups -/

section Algebra

variable {α : Type*} [CommRing α] [StarRing α] {m : ℕ}

variable (α m) in
/-- The *block-diagonal embedding* `B ↦ diag(1, B)` of the special unitary group `SU(m)` in
`SU(m + 1)`: the entry `1` occupies the corner indexed by `0`, and `B` the indices `Fin.succ`. -/
def specialUnitaryOneBlockSucc :
    specialUnitaryGroup (Fin m) α →* specialUnitaryGroup (Fin (m + 1)) α where
  toFun B := ⟨cornerBlockSucc 1 B.val, mem_specialUnitaryGroup_iff.2
    ⟨cornerBlockSucc_mem_unitary_iff.2 ⟨one_mem _, (mem_specialUnitaryGroup_iff.1 B.property).1⟩,
      by rw [det_cornerBlockSucc, one_mul, (mem_specialUnitaryGroup_iff.1 B.property).2]⟩⟩
  map_one' := Subtype.ext cornerBlockSucc_one
  map_mul' A B := Subtype.ext <| by simp

/-- The block embedding sends `B` to `diag(1, B)`. -/
lemma coe_specialUnitaryOneBlockSucc (B : specialUnitaryGroup (Fin m) α) :
    (specialUnitaryOneBlockSucc α m B : Matrix (Fin (m + 1)) (Fin (m + 1)) α) =
      cornerBlockSucc 1 B.val :=
  (rfl)

/-- The block embedding of the special unitary groups is that of the unitary groups. -/
lemma inclusion_specialUnitaryOneBlockSucc (B : specialUnitaryGroup (Fin m) α) :
    Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (specialUnitaryOneBlockSucc α m B) =
      unitaryOneBlockSucc α m (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup B) :=
  Subtype.ext
    (coe_unitaryOneBlockSucc (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup B)).symm

/-- The block embedding `B ↦ diag(1, B)` of the special unitary groups is injective. -/
lemma specialUnitaryOneBlockSucc_injective :
    Function.Injective (specialUnitaryOneBlockSucc α m) := fun _ _ h ↦
  Subtype.ext (cornerBlockSucc_inj.1 (congrArg Subtype.val h)).2

/-- *The block subgroup `diag(1, SU(m))` is the stabilizer of `e₀` in `SU(m + 1)`*: a special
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
lemma continuous_specialUnitaryOneBlockSucc : Continuous (specialUnitaryOneBlockSucc α m) :=
  continuous_induced_rng.2 (continuous_const.matrix_cornerBlockSucc continuous_subtypeVal)

/-- The block embedding `B ↦ diag(1, B)` of the special unitary groups is a topological
embedding. -/
lemma isEmbedding_specialUnitaryOneBlockSucc :
    IsEmbedding (specialUnitaryOneBlockSucc α m) :=
  ⟨IsInducing.subtypeVal.of_comp_iff.1
    (((isEmbedding_cornerBlockSucc.comp (isEmbedding_prodMkRight (1 : α))).isInducing).comp
      IsInducing.subtypeVal), specialUnitaryOneBlockSucc_injective⟩

variable (α m) in
/-- *The block embedding `B ↦ diag(1, B)` is an isomorphism of topological groups from `SU(m)`
onto its image* in `SU(m + 1)`. -/
def specialUnitaryOneBlockSuccEquivRange :
    specialUnitaryGroup (Fin m) α ≃ₜ* (specialUnitaryOneBlockSucc α m).range :=
  (⟨specialUnitaryOneBlockSucc α m, continuous_specialUnitaryOneBlockSucc⟩ :
    _ →ₜ* _).equivRangeOfIsEmbedding isEmbedding_specialUnitaryOneBlockSucc

/-- The isomorphism onto the image sends `B` to `diag(1, B)`. -/
@[simp]
lemma coe_specialUnitaryOneBlockSuccEquivRange_apply (B : specialUnitaryGroup (Fin m) α) :
    (specialUnitaryOneBlockSuccEquivRange α m B : specialUnitaryGroup (Fin (m + 1)) α) =
      specialUnitaryOneBlockSucc α m B := by
  rw [specialUnitaryOneBlockSuccEquivRange, ContinuousMonoidHom.equivRangeOfIsEmbedding_apply]
  simp

end Topology

end Matrix

namespace TauCeti

universe u

/-- The inclusion of the special unitary group in the unitary group is continuous. -/
lemma continuous_inclusion_specialUnitaryGroup {α ι : Type*} [CommRing α] [StarRing α]
    [TopologicalSpace α] [Fintype ι] [DecidableEq ι] :
    Continuous (Submonoid.inclusion
      (specialUnitaryGroup_le_unitaryGroup (n := ι) (α := α))) :=
  continuous_induced_rng.2 continuous_subtypeVal

variable {K : Type u} [NormedField K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K] {n : ℕ}

attribute [local instance] StarNormSqClass.toStarModule StarNormSqClass.toNormedStarGroup

/-! ### The first column of a special unitary matrix -/

variable (K n) in
/-- *The first column* $`SU(n+1) \to S(K^{n+1})`, $`A \mapsto A e_0`: the restriction of
`TauCeti.unitaryFirstColumn` to the special unitary group. -/
def specialUnitaryFirstColumn :
    specialUnitaryGroup (Fin (n + 1)) K → sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 :=
  unitaryFirstColumn K n ∘ Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

/-- The first column of `A` is `A e₀`. -/
@[simp]
lemma coe_specialUnitaryFirstColumn (A : specialUnitaryGroup (Fin (n + 1)) K) :
    (specialUnitaryFirstColumn K n A : PiLp 2 fun _ : Fin (n + 1) ↦ K) =
      WithLp.toLp 2 (A.val *ᵥ Pi.single 0 1) :=
  rfl

/-- The first column of the unit matrix is `e₀`. -/
lemma specialUnitaryFirstColumn_one :
    specialUnitaryFirstColumn K n 1 = ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ :=
  unitaryFirstColumn_one

variable (K n) in
/-- The first column $`SU(n+1) \to S(K^{n+1})` is continuous. -/
@[fun_prop]
lemma continuous_specialUnitaryFirstColumn : Continuous (specialUnitaryFirstColumn K n) :=
  (continuous_unitaryFirstColumn K n).comp continuous_inclusion_specialUnitaryGroup

/-- *The fibres of the first column of $`SU(n+1)` are the left cosets of the block subgroup
$`\operatorname{diag}(1, SU(n))`.*

Proof: two special unitary matrices have the same first column if and only if $`A^{-1} B` fixes
$`e_0` (`unitaryFirstColumn_eq_unitaryFirstColumn_iff`), and the special unitary matrices that fix
$`e_0` are the block subgroup (`Matrix.mem_range_specialUnitaryOneBlockSucc_iff`). -/
theorem specialUnitaryFirstColumn_eq_iff {A B : specialUnitaryGroup (Fin (n + 1)) K} :
    specialUnitaryFirstColumn K n A = specialUnitaryFirstColumn K n B ↔
      A⁻¹ * B ∈ (Matrix.specialUnitaryOneBlockSucc K n).range := by
  rw [specialUnitaryFirstColumn, Function.comp_apply, Function.comp_apply,
    unitaryFirstColumn_eq_unitaryFirstColumn_iff, ← map_inv, ← map_mul,
    Matrix.mem_range_unitaryOneBlockSucc_iff, Matrix.mem_range_specialUnitaryOneBlockSucc_iff]
  rfl

/-- *The fibre of the first column of $`SU(n+1)` over $`e_0` is the block subgroup
$`\operatorname{diag}(1, SU(n))`.* -/
theorem specialUnitaryFirstColumn_eq_one_iff {A : specialUnitaryGroup (Fin (n + 1)) K} :
    specialUnitaryFirstColumn K n A = specialUnitaryFirstColumn K n 1 ↔
      A ∈ (Matrix.specialUnitaryOneBlockSucc K n).range := by
  rw [eq_comm, specialUnitaryFirstColumn_eq_iff, inv_one, one_mul]

variable (K) in
/-- *A continuous local section of the first column of $`SU(n+1)`*, for $`n \ge 1`, on an open
set that contains $`e_0`.

Proof: take the section $`s` of the first column of $`U(n+1)`
(`exists_unitaryFirstColumn_localSection`) and multiply the last column of $`s(x)` by
$`\det s(x)^{-1}` (`Matrix.UnitaryGroup.toSpecialUnitaryAt`, TauCeti). The result has determinant
$`1` and, since the last column is not the first, the same first column. -/
theorem exists_specialUnitaryFirstColumn_localSection (hn : n ≠ 0) :
    ∃ U : Set (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1),
      IsOpen U ∧ specialUnitaryFirstColumn K n 1 ∈ U ∧
      ∃ s : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 → specialUnitaryGroup (Fin (n + 1)) K,
        ContinuousOn s U ∧ ∀ x ∈ U, specialUnitaryFirstColumn K n (s x) = x := by
  obtain ⟨U, hU, h1, -, s, hs, hsec⟩ := exists_unitaryFirstColumn_localSection K n
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ hn (Fin.last_eq_zero_iff.1 h.symm)
  refine ⟨U, hU, h1, fun x ↦ UnitaryGroup.toSpecialUnitaryAt (Fin.last n) (s x),
    (UnitaryGroup.continuous_toSpecialUnitaryAt _).comp_continuousOn hs, fun x hx ↦ ?_⟩
  exact (Subtype.ext (congrArg (WithLp.toLp 2)
    (UnitaryGroup.toSpecialUnitaryAt_mulVec_single h0 (s x)))).trans (hsec x hx)

variable (K) in
/-- *The first column of $`SU(n+1)` is surjective*, for $`n \ge 1`: a unitary matrix with first
column $`x` (`surjective_unitaryFirstColumn`) becomes special unitary when its last column is
multiplied by the inverse of its determinant. -/
theorem surjective_specialUnitaryFirstColumn (hn : n ≠ 0) :
    Function.Surjective (specialUnitaryFirstColumn K n) := fun x ↦ by
  obtain ⟨A, rfl⟩ := surjective_unitaryFirstColumn K n x
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ hn (Fin.last_eq_zero_iff.1 h.symm)
  exact ⟨UnitaryGroup.toSpecialUnitaryAt (Fin.last n) A, Subtype.ext (congrArg (WithLp.toLp 2)
    (UnitaryGroup.toSpecialUnitaryAt_mulVec_single h0 A))⟩

variable (K) in
/-- *The first column $`SU(2) \to S(K^2)` is bijective.* Over $`\mathbb{R}` this is
$`SO(2) \cong S^1`, over $`\mathbb{C}` it is $`SU(2) \cong S^3`.

Proof: it is surjective (`surjective_specialUnitaryFirstColumn`), and two matrices with the same
first column differ by an element of $`\operatorname{diag}(1, SU(1))`
(`specialUnitaryFirstColumn_eq_iff`), where $`SU(1)` is a point. -/
theorem bijective_specialUnitaryFirstColumn_one :
    Function.Bijective (specialUnitaryFirstColumn K 1) := by
  refine ⟨fun A B h ↦ ?_, surjective_specialUnitaryFirstColumn K one_ne_zero⟩
  obtain ⟨C, hC⟩ := specialUnitaryFirstColumn_eq_iff.1 h
  rw [Subsingleton.elim C 1, map_one] at hC
  exact inv_mul_eq_one.1 hC.symm

/-! ### The fibre sequence `SU(n) → SU(n + 1) → S(Kⁿ⁺¹)` -/

/-- *The special unitary group acts on the unit sphere of $`K^n`*, through the unitary group
(`unitarySphereMulAction`). A definition, to be used as a local instance, as that one. -/
abbrev specialUnitarySphereMulAction {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MulAction (specialUnitaryGroup ι K) (sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :=
  letI := unitarySphereMulAction (K := K) (ι := ι)
  MulAction.compHom _ (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

/-- The action of the special unitary group on the unit sphere of $`K^n` is continuous. -/
lemma continuousSMul_specialUnitarySphere {ι : Type*} [Fintype ι] [DecidableEq ι] :
    @ContinuousSMul (specialUnitaryGroup ι K) (sphere (0 : PiLp 2 fun _ : ι ↦ K) 1)
      specialUnitarySphereMulAction.toSMul _ _ :=
  letI := unitarySphereMulAction (K := K) (ι := ι)
  haveI := continuousSMul_unitarySphere (K := K) (ι := ι)
  MulAction.continuousSMul_compHom continuous_inclusion_specialUnitaryGroup

attribute [local instance] specialUnitarySphereMulAction continuousSMul_specialUnitarySphere

/-- The block subgroup is the stabilizer of `e₀`, and the section is one of the orbit map of
`e₀`: the hypotheses of the statements about orbit maps. -/
private lemma orbitMap_hypotheses (hn : n ≠ 0) :
    (∀ g : specialUnitaryGroup (Fin (n + 1)) K,
      g ∈ range (Matrix.specialUnitaryOneBlockSucc K n) ↔
        specialUnitaryFirstColumn K n g = ⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩) ∧
    ∃ U : Set (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1),
      IsOpen U ∧ (⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ :
        sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) ∈ U ∧
      ∃ s : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1 → specialUnitaryGroup (Fin (n + 1)) K,
        ContinuousOn s U ∧ ∀ x ∈ U, specialUnitaryFirstColumn K n (s x) = x := by
  have hrange (g : specialUnitaryGroup (Fin (n + 1)) K) :
      g ∈ range (Matrix.specialUnitaryOneBlockSucc K n) ↔
        specialUnitaryFirstColumn K n g = specialUnitaryFirstColumn K n 1 :=
    specialUnitaryFirstColumn_eq_one_iff.symm
  have hsec := exists_specialUnitaryFirstColumn_localSection K hn
  rw [specialUnitaryFirstColumn_one] at hrange hsec
  exact ⟨hrange, hsec⟩

variable (K) in
/-- *The fibre sequence $`SU(n) \to SU(n+1) \to S(K^{n+1})`*, for $`n \ge 1`: the block embedding
$`B \mapsto \operatorname{diag}(1, B)`, then the first column $`A \mapsto A e_0`, over the point
$`e_0`.

Proof: the first column is the orbit map of $`e_0` for the action of $`SU(n+1)` on the sphere. It is
surjective (`surjective_specialUnitaryFirstColumn`) and has a continuous section near $`e_0`
(`exists_specialUnitaryFirstColumn_localSection`), and the block embedding is an embedding onto
the stabilizer of $`e_0` (`specialUnitaryFirstColumn_eq_one_iff`). Such an orbit map is a fibre
sequence (`isFiberSequence_orbitMap`). -/
theorem isFiberSequence_specialUnitaryFirstColumn (hn : n ≠ 0) :
    IsFiberSequence
      (⟨Matrix.specialUnitaryOneBlockSucc K n, Matrix.continuous_specialUnitaryOneBlockSucc⟩ :
        C(specialUnitaryGroup (Fin n) K, specialUnitaryGroup (Fin (n + 1)) K))
      ⟨specialUnitaryFirstColumn K n, continuous_specialUnitaryFirstColumn K n⟩
      (specialUnitaryFirstColumn K n 1) := by
  obtain ⟨hrange, hsec⟩ := orbitMap_hypotheses (K := K) hn
  rw [specialUnitaryFirstColumn_one]
  exact isFiberSequence_orbitMap (x₀ := (⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ :
      sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1)) _
    Matrix.isEmbedding_specialUnitaryOneBlockSucc hrange
    (surjective_specialUnitaryFirstColumn K hn) hsec

/-- *The first column of $`SU(n+1)` is locally trivial*, for $`n \ge 1`: around every point of
the sphere the map $`SU(n+1) \to S(K^{n+1})` has a local trivialization with fibre $`SU(n)`
(`exists_trivialization_orbitMap`, with the section carried to that point). -/
theorem exists_trivialization_specialUnitaryFirstColumn (hn : n ≠ 0)
    (b : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :
    ∃ e : Bundle.Trivialization (specialUnitaryGroup (Fin n) K) (specialUnitaryFirstColumn K n),
      b ∈ e.baseSet := by
  obtain ⟨hrange, hsec⟩ := orbitMap_hypotheses (K := K) hn
  exact exists_trivialization_orbitMap (x₀ := (⟨WithLp.toLp 2 (Pi.single 0 1), by simp⟩ :
      sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1))
    Matrix.isEmbedding_specialUnitaryOneBlockSucc hrange
    (surjective_specialUnitaryFirstColumn K hn) hsec b

variable (K) in
/-- *The first column $`SU(n+1) \to S(K^{n+1})` is a Serre fibration*, for $`n \ge 1`: it is the
projection of the fibre sequence `isFiberSequence_specialUnitaryFirstColumn`. -/
theorem specialUnitaryFirstColumn_mem_serreFibrations (hn : n ≠ 0) :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom
        ⟨specialUnitaryFirstColumn K n, continuous_specialUnitaryFirstColumn K n⟩ :
        _root_.TopCat.of (specialUnitaryGroup (Fin (n + 1)) K) ⟶
          _root_.TopCat.of (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1)) :=
  (isFiberSequence_specialUnitaryFirstColumn K hn).mem_serreFibrations

variable (K) in
/-- *The block embedding $`SU(n) \to SU(n+1)`, $`B \mapsto \operatorname{diag}(1, B)`, is
$`(d(n+1) - 2)`-connected*, with $`d = \dim_{\mathbb{R}} K`. So it is bijective on $`\pi_k` for
$`k + 2 < d(n+1)` and onto for $`k + 2 = d(n+1)`.

Proof: for $`n \ge 1` it is the inclusion of the fibre in the fibre sequence
`isFiberSequence_specialUnitaryFirstColumn`, over a sphere of dimension $`d(n+1) - 1`
(`IsFiberSequence.isNConnected_incl_of_sphere_piLp`). For $`n = 0` both groups are points
(`Matrix.subsingleton_specialUnitaryGroup_fin_one`). -/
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
  · exact IsFiberSequence.isNConnected_incl_of_sphere_piLp (K := K) (ι := Fin (n + 1))
      (isFiberSequence_specialUnitaryFirstColumn K hn) (by rwa [Fintype.card_fin])

end TauCeti
