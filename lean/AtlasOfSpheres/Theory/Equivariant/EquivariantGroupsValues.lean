import AtlasOfSpheres.Theory.Equivariant.EquivariantGroups
import AtlasOfSpheres.Theory.Equivariant.EquivariantRange
import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues
import AtlasOfSpheres.Theory.Groups.SpinCover
import TauCeti.Topology.Homotopy.Covering

/-!
# The first equivariant homotopy groups of `SU(n)` and `Sp(n)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`SU(n)` with complex conjugation and `Sp(n)` with conjugation by `i` (`EquivariantGroups.lean`) are
`2`-connected spaces, so evaluation at the south pole of `S^{bσ}` is an isomorphism
`π^{C₂}_{i+b,b}(G) ≅ π_i(G^{C₂})` for `i + b ≤ 2` (`GroupInvolution.bijective_c2GroupFixed`, from
`cubeLifting_evalSouth`). The fixed groups are `SO(n)` and `U(n)`.

## Main results

* `bijective_soToFixed`, `bijective_uToFixed`: `SO(n) → SU(n)^{C₂}` and `U(n) → Sp(n)^{C₂}` are
  continuous bijections of compact Hausdorff spaces, so homeomorphisms.
* `subsingleton_pi_su`: `SU(n)` is `2`-connected; `subsingleton_pi_zero_so`,
  `subsingleton_pi_zero_unitary`: `SO(n)` and `U(n)` are path-connected.
* `unitaryPi_one`: `π₁(U(n)) ≅ ℤ` for `n ≥ 1`; `soPi_degree_one`: `π₁(SO(n)) ≅ ℤ/2` for `n ≥ 3`.
* `subsingleton_c2SUPi`, `c2SUPi_one`, `subsingleton_c2SpPi`, `c2SpPi_one`: the values of the
  atlas families `c2su_connected`, `c2su_pi1`, `c2sp_connected` and `c2sp_pi1`.

The inputs: the covering `Sp(1) → SO(3)` with kernel `{±1}` (`SpinCover.lean`), `Sp(n)` is
`2`-connected (TauCeti), and the connectivity of the block embeddings (`ClassicalGroups.lean`).
TauCeti has `π₁(SO(n)) ≅ ℤ/2` as well (`specialOrthogonalGroupFundamentalGroupMulEquiv`), by the
Clifford algebra and the theory of Lie groups: some 300 modules that nothing else here imports.
-/

namespace AtlasOfSpheres

open MulAction Topology TauCeti
open scoped Quaternion Topology.Homotopy

/-! ## Fixed points in the connected range -/

namespace GroupInvolution

variable {G : Type*} [Group G] [TopologicalSpace G] (θ : GroupInvolution G)

instance : ContinuousConstSMul C₂ θ.Space := ⟨θ.continuous_smul_const⟩

instance [T2Space G] : T2Space θ.Space := inferInstanceAs (T2Space G)

/-- The unit element as a fixed point. -/
def fixedOne : fixedPoints C₂ θ.Space := ⟨1, θ.one_mem_fixedPoints⟩

/-- **Fixed points in the connected range**: `π^{C₂}_{a,b}(G) → π_{a-b}(G^{C₂})`, evaluation at the
south pole of `S^{bσ}`, is bijective if `b = 0` or `π_j(G) = 0` for `j ≤ a`. -/
theorem bijective_c2GroupFixed {a b : ℕ} (hb : b ≤ a)
    (h : b = 0 ∨ ∀ j, j ≤ a → ∀ x : G, Subsingleton (π_ j G x)) :
    Function.Bijective (HomotopyGroup.map (N := Fin (a - b)) (evalSouth θ.Space 1 b)
      (x := BasedEquivariantMaps.const θ.one_mem_fixedPoints) (y := θ.fixedOne) rfl) :=
  (cubeLifting_evalSouth θ.one_mem_fixedPoints b
    (h.imp id fun h j hj ↦ h j (by omega))).bijective_map
    (cubeLifting_evalSouth θ.one_mem_fixedPoints b
      (h.imp id fun h j hj ↦ h j (by omega))) rfl

end GroupInvolution

/-! ## Low homotopy groups of the groups and of the fixed groups -/

/-- The homotopy groups of a topological group vanish at every point if they do at `1`. -/
theorem subsingleton_pi_of_one {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] {j : ℕ}
    (h : Subsingleton (π_ j G 1)) (x : G) : Subsingleton (π_ j G x) :=
  (HomotopyGroup.homeomorphEquivOfEq (N := Fin j) (Homeomorph.mulLeft x)
    (mul_one x)).symm.subsingleton

/-- An `m`-connected map carries the vanishing of `π_j` over to its target, for `j ≤ m`. -/
theorem subsingleton_pi_of_isNConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {m j : ℕ} (hf : f.IsNConnected m) {x : X} {y : Y} (h : f x = y) (hj : j ≤ m)
    (hX : Subsingleton (π_ j X x)) : Subsingleton (π_ j Y y) := by
  subst h
  exact (hf.surjective j hj x).subsingleton

/-- `SU(n)` is `2`-connected: `SU(1)` is a point, and `SU(n) → SU(n + 1)` is `2n`-connected. -/
theorem subsingleton_pi_su {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ 2) (x : SU n) :
    Subsingleton (π_ j (SU n) x) := by
  refine subsingleton_pi_of_one ?_ x
  induction n, hn using Nat.le_induction with
  | base => infer_instance
  | succ n hn ih =>
    exact subsingleton_pi_of_isNConnected (isNConnected_suBlock n (2 * n) le_rfl) (suBlock_one n)
      (by omega) (ih 1)

/-- `SO(n)` is path-connected for `n ≥ 1`. -/
theorem subsingleton_pi_zero_so {n : ℕ} (hn : 1 ≤ n) : Subsingleton (π_ 0 (SO n) 1) := by
  induction n, hn using Nat.le_induction with
  | base => infer_instance
  | succ n hn ih =>
    exact subsingleton_pi_of_isNConnected (isNConnected_soBlock n (n - 1) (by omega))
      (soBlock_one n) (by omega) ih

/-- The unitary group `U(n)`. -/
abbrev UnitaryU (n : ℕ) : Type := unitary (Matrix (Fin n) (Fin n) ℂ)

/-- `U(n) → U(n + 1)` is `2n`-connected. -/
theorem isNConnected_uBlock (n : ℕ) : (unitaryBlock ℂ n).IsNConnected (2 * n) :=
  isNConnected_unitaryBlock ℂ n (by rw [Complex.finrank_real_complex]; omega)

/-- `U(1) → S¹` is bijective on homotopy groups. -/
theorem bijective_evalU_one (i : ℕ) : Function.Bijective (HomotopyGroup.map (N := Fin i)
    (unitaryEvalMap (n := 1) (d := 1) coordsComplex one_pos rfl)
    (unitaryEvalMap_one _ coordsComplex_one one_pos rfl)) :=
  bijective_homotopyGroupMap _ (bijective_unitaryEvalMap_one _ _) _

/-- `U(n)` is path-connected for `n ≥ 1`. -/
theorem subsingleton_pi_zero_unitary {n : ℕ} (hn : 1 ≤ n) : Subsingleton (π_ 0 (UnitaryU n) 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have := subsingleton_spherePi_of_lt (n := 1) (i := 0) one_pos
    exact (bijective_evalU_one 0).1.subsingleton
  | succ n hn ih =>
    exact subsingleton_pi_of_isNConnected (isNConnected_uBlock n) (unitaryBlock_one ℂ n) (by omega)
      ih

/-- **`π₁(U(n)) ≅ ℤ`** for `n ≥ 1`: `U(1)` is the circle, and `U(n) → U(n + 1)` is
`2n`-connected. -/
theorem unitaryPi_one {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Additive (HomotopyGroup.Pi 1 (UnitaryU n) 1) ≃+ ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨e⟩ := spherePi_one_one
    exact ⟨(MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin 1) _ _)
      (bijective_evalU_one 1)).toAdditive.trans e⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(homotopyGroupEquivOfIsNConnected (isNConnected_uBlock n) (unitaryBlock_one ℂ n) 1
      (by omega)).toAdditive.symm.trans e⟩

/-- `π₁(SO(3))` has two elements: it is in bijection with the fibre `{±1}` of the covering
`Sp(1) → SO(3)`, and `Sp(1)` is simply connected. -/
theorem card_soPi_three_one : Nat.card (SOPi 3 1) = 2 := by
  have h1 : SpinCover.rotThree 1 = 1 := map_one _
  rw [Nat.card_congr (HomotopyGroup.pi1EquivFundamentalGroup.trans
    (SpinCover.isCoveringMap_rotThree.fundamentalGroupEquivFiber ⟨1, h1⟩))]
  have h : SpinCover.rotThree ⁻¹' {1} = SpinCover.entry ⁻¹' ({1, -1} : Set (unitary ℍ[ℝ])) :=
    SpinCover.coe_ker_rotThree
  rw [h, Nat.card_preimage_of_injective SpinCover.entry.injective
    (by simp [SpinCover.entry.surjective.range_eq]), Nat.card_coe_set_eq, Set.ncard_pair]
  intro h
  have := congrArg (fun q : unitary ℍ[ℝ] ↦ (q : ℍ[ℝ]).re) h
  simp only [OneMemClass.coe_one, Unitary.coe_neg, Quaternion.re_one, Quaternion.re_neg] at this
  norm_num at this

/-- **`π₁(SO(n)) ≅ ℤ/2`** for `n ≥ 3`: a group with two elements for `n = 3`, and from there on
the block embeddings are bijective on `π₁`. -/
theorem soPi_degree_one {n : ℕ} (hn : 3 ≤ n) : Nonempty (Additive (SOPi n 1) ≃+ ZMod 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨(mulEquivOfPrimeCardEq (p := 2) (G' := Multiplicative (ZMod 2)) card_soPi_three_one
      (by simp)).toAdditiveLeft⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_soPi_succ (n := n) (i := 1) (by omega)
    exact ⟨e'.symm.trans e⟩

/-! ## The fixed groups -/

/-- `SO(n) → SU(n)^{C₂}`: a real matrix as a complex one. -/
noncomputable def soToFixed (n : ℕ) : C(SO n, fixedPoints C₂ (suInvolution n).Space) where
  toFun A := ⟨(⟨A.1.map Complex.ofRealHom, by
      obtain ⟨A, hA⟩ := A
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hA
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · have h := congrArg Complex.ofRealHom.mapMatrix hA.1
        rw [map_mul, map_one] at h
        refine Eq.trans (congrArg _ ?_) h
        ext i j
        exact Complex.conj_ofReal _
      · exact (RingHom.map_det Complex.ofRealHom A).symm.trans (by rw [hA.2, map_one])⟩ : SU n),
    ((suInvolution n).mem_fixedPoints_iff _).2
      ((suInvolution_eq_self_iff _).2 fun i j ↦ ⟨A.1 i j, rfl⟩)⟩
  continuous_toFun := ((continuous_subtypeVal.matrix_map Complex.continuous_ofReal).subtype_mk
    _).subtype_mk _

lemma soToFixed_one (n : ℕ) : soToFixed n 1 = (suInvolution n).fixedOne :=
  Subtype.ext (Subtype.ext (Complex.ofRealHom.mapMatrix.map_one))

/-- **The fixed group of `SU(n)` is `SO(n)`.** -/
theorem bijective_soToFixed (n : ℕ) : Function.Bijective (soToFixed n) := by
  constructor
  · intro A B h
    have h' := congrArg (fun C : fixedPoints C₂ (suInvolution n).Space ↦ (C.1 : SU n).1) h
    refine Subtype.ext (Matrix.ext fun i j ↦ Complex.ofReal_injective ?_)
    exact congrFun (congrFun h' i) j
  · rintro ⟨A, hA⟩
    have hr := (suInvolution_eq_self_iff A).1 (((suInvolution n).mem_fixedPoints_iff A).1 hA)
    choose B hB using hr
    have hB' : (Matrix.of B).map Complex.ofRealHom = (A : SU n).1 := Matrix.ext hB
    have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := Fin n)) :=
      Matrix.map_injective Complex.ofReal_injective
    have hAu := Matrix.mem_specialUnitaryGroup_iff.1 (A : SU n).2
    refine ⟨⟨Matrix.of B, ?_⟩, Subtype.ext (Subtype.ext hB')⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · refine hinj ?_
      rw [map_mul, map_one]
      refine Eq.trans ?_ (Matrix.mem_unitaryGroup_iff.1 hAu.1)
      rw [← hB']
      refine congrArg _ (Matrix.ext fun i j ↦ ?_)
      exact (Complex.conj_ofReal _).symm
    · refine Complex.ofReal_injective ?_
      refine (RingHom.map_det Complex.ofRealHom _).trans ?_
      exact (congrArg Matrix.det hB').trans (hAu.2.trans Complex.ofReal_one.symm)

lemma continuous_coeComplex : Continuous Quaternion.coeComplex :=
  LinearMap.continuous_of_finiteDimensional Quaternion.ofComplex.toLinearMap

lemma ofComplex_star (z : ℂ) : Quaternion.ofComplex (star z) = star (Quaternion.ofComplex z) := by
  ext <;> simp

/-- The entrywise inclusion of `ℂ` in `ℍ` commutes with the adjoint. -/
lemma mapMatrix_ofComplex_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Quaternion.ofComplex.toRingHom.mapMatrix (star A) =
      star (Quaternion.ofComplex.toRingHom.mapMatrix A) :=
  Matrix.ext fun i j ↦ ofComplex_star (A j i)

/-- `U(n) → Sp(n)^{C₂}`: a complex matrix as a quaternionic one. -/
noncomputable def uToFixed (n : ℕ) : C(UnitaryU n, fixedPoints C₂ (spInvolution n).Space) where
  toFun A := ⟨(⟨Quaternion.ofComplex.toRingHom.mapMatrix A.1, by
      rw [Unitary.mem_iff, ← mapMatrix_ofComplex_star, ← map_mul, ← map_mul,
        (Unitary.mem_iff.1 A.2).1, (Unitary.mem_iff.1 A.2).2, map_one]
      exact ⟨rfl, rfl⟩⟩ : CompactSp n),
    ((spInvolution n).mem_fixedPoints_iff _).2
      ((spInvolution_eq_self_iff _).2 fun _ _ ↦ ⟨rfl, rfl⟩)⟩
  continuous_toFun := ((continuous_subtypeVal.matrix_map continuous_coeComplex).subtype_mk
    _).subtype_mk _

lemma uToFixed_one (n : ℕ) : uToFixed n 1 = (spInvolution n).fixedOne :=
  Subtype.ext (Subtype.ext (Quaternion.ofComplex.toRingHom.mapMatrix.map_one))

/-- **The fixed group of `Sp(n)` is `U(n)`.** -/
theorem bijective_uToFixed (n : ℕ) : Function.Bijective (uToFixed n) := by
  have hc : Function.Injective Quaternion.ofComplex := Quaternion.ofComplex.toRingHom.injective
  have hinj : Function.Injective (Quaternion.ofComplex.toRingHom.mapMatrix (m := Fin n)) :=
    Matrix.map_injective hc
  constructor
  · intro A B h
    exact Subtype.ext (hinj
      (congrArg (fun C : fixedPoints C₂ (spInvolution n).Space ↦ (C.1 : CompactSp n).1) h))
  · rintro ⟨A, hA⟩
    have hr := (spInvolution_eq_self_iff A).1 (((spInvolution n).mem_fixedPoints_iff A).1 hA)
    let B : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j ↦ ⟨((A : CompactSp n).1 i j).re, ((A : CompactSp n).1 i j).imI⟩
    have hB : Quaternion.ofComplex.toRingHom.mapMatrix B = (A : CompactSp n).1 :=
      Matrix.ext fun i j ↦ QuaternionAlgebra.ext rfl rfl (hr i j).1.symm (hr i j).2.symm
    have hAu := Unitary.mem_iff.1 (A : CompactSp n).2
    refine ⟨⟨B, Unitary.mem_iff.2 ⟨hinj ?_, hinj ?_⟩⟩, Subtype.ext (Subtype.ext hB)⟩
    · rw [map_mul, map_one, mapMatrix_ofComplex_star, hB]; exact hAu.1
    · rw [map_mul, map_one, mapMatrix_ofComplex_star, hB]; exact hAu.2

/-! ## The values -/

/-- `π^{C₂}_{b,b}(SU(n))` is trivial for `n ≥ 1` and `b ≤ 2`. -/
theorem subsingleton_c2SUPi {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ 2) :
    Subsingleton (C2SUPi n b b) := by
  have h := (suInvolution n).bijective_c2GroupFixed (le_refl b)
    (.inr fun j hj x ↦ subsingleton_pi_su hn (by omega) x)
  have h' := bijective_homotopyGroupMap (N := Fin (b - b)) _ (bijective_soToFixed n)
    (soToFixed_one n)
  have : Subsingleton (HomotopyGroup (Fin (b - b)) (SO n) 1) := by
    rw [Nat.sub_self]; exact subsingleton_pi_zero_so hn
  have := h'.2.subsingleton
  exact h.1.subsingleton

/-- `π^{C₂}_{b,b}(Sp(n))` is trivial for `n ≥ 1` and `b ≤ 2`. -/
theorem subsingleton_c2SpPi {n b : ℕ} (hn : 1 ≤ n) (hb : b ≤ 2) :
    Subsingleton (C2SpPi n b b) := by
  have h := (spInvolution n).bijective_c2GroupFixed (le_refl b)
    (.inr fun j hj x ↦ subsingleton_homotopyGroup_unitary_matrix_quaternion
      (by rw [Nat.card_fin]; omega) x)
  have h' := bijective_homotopyGroupMap (N := Fin (b - b)) _ (bijective_uToFixed n)
    (uToFixed_one n)
  have : Subsingleton (HomotopyGroup (Fin (b - b)) (UnitaryU n) 1) := by
    rw [Nat.sub_self]; exact subsingleton_pi_zero_unitary hn
  have := h'.2.subsingleton
  exact h.1.subsingleton

/-- `π^{C₂}_{a,b}(G) ≅ π_{a-b}(H)` for a continuous bijection of a compact group `H` with the fixed
group, if `b = 0` or `π_j(G) = 0` for `j ≤ a`. -/
theorem nonempty_c2GroupPi_equiv {G H : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [CompactSpace H] (θ : GroupInvolution G)
    (f : C(H, fixedPoints C₂ θ.Space)) (hf : Function.Bijective f) (hf1 : f 1 = θ.fixedOne)
    {a b : ℕ} [NeZero (a - b)] (hb : b ≤ a)
    (h : b = 0 ∨ ∀ j, j ≤ a → ∀ x : G, Subsingleton (π_ j G x)) :
    Nonempty (θ.C2GroupPi a b ≃* HomotopyGroup.Pi (a - b) H 1) :=
  ⟨(MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (a - b)) (evalSouth θ.Space 1 b)
      (x := BasedEquivariantMaps.const θ.one_mem_fixedPoints) (y := θ.fixedOne) rfl)
      (θ.bijective_c2GroupFixed hb h)).trans
    (MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (a - b)) f hf1)
      (bijective_homotopyGroupMap f hf hf1)).symm⟩

/-- **`π^{C₂}_{1+b,b}(SU(n)) ≅ ℤ/2`** for `n ≥ 3` and `b ≤ 1`. -/
theorem c2SUPi_one {n a b : ℕ} [NeZero (a - b)] (hn : 3 ≤ n) (hb : b ≤ 1) (ha : a = 1 + b) :
    Nonempty (Additive (C2SUPi n a b) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := nonempty_c2GroupPi_equiv (suInvolution n) _ (bijective_soToFixed n)
    (soToFixed_one n) (a := a) (b := b) (by omega)
    (.inr fun j hj x ↦ subsingleton_pi_su (by omega) (by omega) x)
  have key (k : ℕ) [NeZero k] (hk : k = 1) :
      Nonempty (Additive (HomotopyGroup.Pi k (SO n) 1) ≃+ ZMod 2) := by
    subst hk; exact soPi_degree_one hn
  obtain ⟨e'⟩ := key (a - b) (by omega)
  exact ⟨e.toAdditive.trans e'⟩

/-- **`π^{C₂}_{1+b,b}(Sp(n)) ≅ ℤ`** for `n ≥ 1` and `b ≤ 1`. -/
theorem c2SpPi_one {n a b : ℕ} [NeZero (a - b)] (hn : 1 ≤ n) (hb : b ≤ 1) (ha : a = 1 + b) :
    Nonempty (Additive (C2SpPi n a b) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_c2GroupPi_equiv (spInvolution n) _ (bijective_uToFixed n)
    (uToFixed_one n) (a := a) (b := b) (by omega)
    (.inr fun j hj x ↦ subsingleton_homotopyGroup_unitary_matrix_quaternion
      (by rw [Nat.card_fin]; omega) x)
  have key (k : ℕ) [NeZero k] (hk : k = 1) :
      Nonempty (Additive (HomotopyGroup.Pi k (UnitaryU n) 1) ≃+ ℤ) := by
    subst hk; exact unitaryPi_one hn
  obtain ⟨e'⟩ := key (a - b) (by omega)
  exact ⟨e.toAdditive.trans e'⟩

end AtlasOfSpheres
