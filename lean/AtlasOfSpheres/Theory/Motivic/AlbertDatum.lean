import AtlasOfSpheres.Theory.Motivic.ChevalleySum
import AtlasOfSpheres.Theory.Motivic.SparseMatrix
import TauCeti.Algebra.Lie.F4.ShortRoot.Datum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Representation

/-!
# A Chevalley datum of type F₄ of rank 27

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The Lie algebra of type F₄ acts on the 27 coordinates of the split Albert algebra. This file writes
the action down as integral matrices and packages it as one of TauCeti's Chevalley data. That the
group of the datum acts by automorphisms of the Albert algebra is in `AlbertRootMatrix.lean`.

## Main definitions and results

* `eL`, `fL`, `eL2`, `fL2`, `wt`: the simple raising and lowering matrices, their divided squares,
  and the weights of the coordinates.
* `isSerreSystem`: the relations of Chevalley and Serre, checked by the kernel.
* `albertDatum`: the Chevalley datum of type F₄ on `ℚ²⁷` with the lattice `ℤ²⁷`;
  `albertDatum_weightLattice`: its weights span the weight lattice.
* `coe_sr_albertDatum`: its simple root elements are the matrices `1 + a E + a² E⁽²⁾`.

The coordinates are numbered as follows: `0`, `1`, `2` are the diagonal entries, and `3 + 8 i + j`
is the coordinate `j` of the octonion `i`, in the order `a`, `b`, `v 0`, `v 1`, `v 2`, `w 0`, `w 1`,
`w 2` of `octCrd`.

## Generality

One datum; its group is defined over every commutative ring.

## References

None was read for this file. The construction follows TauCeti's 26-dimensional datum
(`Algebra/Lie/F4/ShortRoot`).
-/

open TauCeti TauCeti.DynkinType AtlasOfSpheres.Sparse AtlasOfSpheres.Chevalley Matrix

namespace AtlasOfSpheres.AlbertF4

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The tables -/

/-- The raising matrices. -/
def eL : Fin 4 → SL 27 := ![
  [(6, 5, 1), (8, 9, -1), (14, 13, 1), (16, 17, -1), (22, 21, 1), (24, 25, -1)],
  [(4, 8, 1), (5, 3, 1), (11, 16, -1), (13, 12, -1), (25, 23, -1), (26, 22, 1)],
  [(1, 4, 1), (2, 4, -1), (3, 1, -1), (3, 2, 1), (12, 19, -1), (16, 24, 1), (17, 25, 1),
    (18, 26, 1), (20, 11, 1), (21, 13, -1), (22, 14, -1), (23, 15, -1)],
  [(0, 20, 1), (1, 20, -1), (4, 11, -1), (8, 16, 1), (9, 17, 1), (10, 18, 1), (12, 3, 1),
    (13, 5, -1), (14, 6, -1), (15, 7, -1), (19, 0, -1), (19, 1, 1)]]

/-- The lowering matrices. -/
def fL : Fin 4 → SL 27 := ![
  [(5, 6, 1), (9, 8, -1), (13, 14, 1), (17, 16, -1), (21, 22, 1), (25, 24, -1)],
  [(3, 5, 1), (8, 4, 1), (12, 13, -1), (16, 11, -1), (22, 26, 1), (23, 25, -1)],
  [(1, 3, -1), (2, 3, 1), (4, 1, 1), (4, 2, -1), (11, 20, 1), (13, 21, -1), (14, 22, -1),
    (15, 23, -1), (19, 12, -1), (24, 16, 1), (25, 17, 1), (26, 18, 1)],
  [(0, 19, -1), (1, 19, 1), (3, 12, 1), (5, 13, -1), (6, 14, -1), (7, 15, -1), (11, 4, -1),
    (16, 8, 1), (17, 9, 1), (18, 10, 1), (20, 0, 1), (20, 1, -1)]]

/-- The divided squares of the raising matrices. -/
def eL2 : Fin 4 → SL 27 := ![
  [],
  [],
  [(3, 4, -1)],
  [(19, 20, -1)]]

/-- The divided squares of the lowering matrices. -/
def fL2 : Fin 4 → SL 27 := ![
  [],
  [],
  [(4, 3, -1)],
  [(20, 19, -1)]]

/-- The weights of the coordinates. -/
def wt : Fin 27 → Fin 4 → ℤ := ![
  ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -1, 2, -1], ![0, 1, -2, 1],
  ![-1, 1, 0, -1], ![1, 0, 0, -1], ![0, 0, 0, -1], ![1, -1, 0, 1], ![-1, 0, 0, 1],
  ![0, 0, 0, 1], ![0, 1, -1, -1], ![0, -1, 1, 1], ![-1, 1, -1, 1], ![1, 0, -1, 1],
  ![0, 0, -1, 1], ![1, -1, 1, -1], ![-1, 0, 1, -1], ![0, 0, 1, -1], ![0, 0, -1, 2],
  ![0, 0, 1, -2], ![-1, 0, 1, 0], ![1, -1, 1, 0], ![0, -1, 1, 0], ![1, 0, -1, 0],
  ![-1, 1, -1, 0], ![0, 1, -1, 0]]

/-- The simple raising and lowering matrices. -/
def rL : Fin 4 ⊕ Fin 4 → SL 27 := Sum.elim eL fL

/-- Their divided squares. -/
def rL2 : Fin 4 ⊕ Fin 4 → SL 27 := Sum.elim eL2 fL2

/-- The simple generators of the Cartan subalgebra. -/
def hL (i : Fin 4) : SL 27 := diagL fun k ↦ wt k i

/-! ## The relations -/

lemma ad_pow_toMat (l m : SL 27) (k : ℕ) :
    (LieAlgebra.ad ℤ _ (toMat l) ^ k) (toMat m) = toMat ((lieL l)^[k] m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply', toMat_lieL,
      LieAlgebra.ad_apply, Ring.lie_def]

theorem isSerreSystem : IsSerreSystem ℤ CartanMatrix.F₄ᵀ (fun i ↦ toMat (hL i))
    (fun i ↦ toMat (eL i)) fun i ↦ toMat (fL i) where
  lie_H_H i j := by
    rw [Ring.lie_def, ← toMat_lieL]
    refine toMat_eq_zero ?_
    revert i j
    decide +kernel
  lie_E_F_self i := by
    rw [Ring.lie_def, ← toMat_lieL]
    refine toMat_eq ?_
    revert i
    decide +kernel
  lie_E_F_of_ne i j h := by
    rw [Ring.lie_def, ← toMat_lieL]
    refine toMat_eq_zero ?_
    revert i j
    decide +kernel
  lie_H_E i j := by
    rw [Ring.lie_def, ← toMat_lieL, ← toMat_smulS]
    refine toMat_eq ?_
    revert i j
    decide +kernel
  lie_H_F i j := by
    rw [Ring.lie_def, ← toMat_lieL, ← toMat_smulS, ← toMat_negL]
    refine toMat_eq ?_
    revert i j
    decide +kernel
  ad_pow_lie_E_E i j := by
    rw [Ring.lie_def, ← toMat_lieL, ad_pow_toMat]
    refine toMat_eq_zero ?_
    revert i j
    decide +kernel
  ad_pow_lie_F_F i j := by
    rw [Ring.lie_def, ← toMat_lieL, ad_pow_toMat]
    refine toMat_eq_zero ?_
    revert i j
    decide +kernel

/-- The integral divided powers of the simple root matrices. -/
def dp (k : Fin 4 ⊕ Fin 4) : ℕ → Matrix (Fin 27) (Fin 27) ℤ
  | 0 => 1
  | 1 => toMat (rL k)
  | 2 => toMat (rL2 k)
  | _ + 3 => 0

lemma rL_mul_self (k : Fin 4 ⊕ Fin 4) :
    toMat (rL k) * toMat (rL k) = (2 : ℤ) • toMat (rL2 k) := by
  rw [← toMat_mulS, ← toMat_smulS]
  refine toMat_eq ?_
  revert k
  decide +kernel

lemma rL_mul_rL2 (k : Fin 4 ⊕ Fin 4) : toMat (rL k) * toMat (rL2 k) = 0 := by
  rw [← toMat_mulS]
  refine toMat_eq_zero ?_
  revert k
  decide +kernel

/-! ## The representation -/

noncomputable section

/-- The rational matrix of an integral one. -/
abbrev rat (M : Matrix (Fin 27) (Fin 27) ℤ) : Matrix (Fin 27) (Fin 27) ℚ :=
  matrixIntCastLieHom ℚ M

lemma rat_eq (M : Matrix (Fin 27) (Fin 27) ℤ) : rat M = (Int.castRingHom ℚ).mapMatrix M := by
  ext a b
  exact matrixIntCastLieHom_apply ℚ M a b

/-- The rational representation of the Lie algebra presented by Serre's relations. -/
def serreRep : Matrix.ToLieAlgebra ℚ CartanMatrix.F₄ᵀ →ₗ⁅ℚ⁆ Matrix (Fin 27) (Fin 27) ℚ :=
  serreLift (isSerreSystem.map (matrixIntCastLieHom ℚ)).changeScalars

lemma serreRep_h (i : Fin 4) : serreRep (serreH ℚ CartanMatrix.F₄ᵀ i) = rat (toMat (hL i)) :=
  serreLift_serreH _ i

lemma serreRep_r (k : Fin 4 ⊕ Fin 4) :
    serreRep (serreRootGenerator CartanMatrix.F₄ᵀ k) = rat (toMat (rL k)) := by
  rcases k with i | i
  · rw [serreRootGenerator_inl]
    exact serreLift_serreE _ i
  · rw [serreRootGenerator_inr]
    exact serreLift_serreF _ i

/-- Its extension to the enveloping algebra. -/
def rep : _root_.UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ CartanMatrix.F₄ᵀ) →ₐ[ℚ]
    Module.End ℚ (Fin 27 → ℚ) :=
  _root_.UniversalEnvelopingAlgebra.lift ℚ (Matrix.toLinAlgEquiv'.toAlgHom.toLieHom.comp serreRep)

lemma rep_ι (x) : rep (_root_.UniversalEnvelopingAlgebra.ι ℚ x) =
    Matrix.toLinAlgEquiv' (serreRep x) := by
  simp [rep]

lemma dividedPower_rat (k : Fin 4 ⊕ Fin 4) (n : ℕ) :
    Associative.dividedPower n (rat (toMat (rL k))) = rat (dp k n) := by
  have h2 : rat (toMat (rL k)) ^ 2 = (2 : ℚ) • rat (toMat (rL2 k)) := by
    rw [rat_eq, rat_eq, pow_two, ← map_mul, rL_mul_self, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
    norm_num
  have h3 : rat (toMat (rL k)) ^ 3 = 0 := by
    rw [pow_succ', h2, mul_smul_comm, rat_eq, rat_eq, ← map_mul, rL_mul_rL2, map_zero, smul_zero]
  match n with
  | 0 => rw [Associative.dividedPower_zero, dp, rat_eq, map_one]
  | 1 => rw [Associative.dividedPower_one, dp]
  | 2 =>
    rw [Associative.dividedPower_def, h2, smul_smul, dp]
    norm_num
  | n + 3 =>
    rw [Associative.dividedPower_def, pow_eq_zero_of_le (by omega) h3, smul_zero, dp, rat_eq,
      map_zero]

/-- The divided powers act by the integral matrices. -/
lemma dividedPower_rep (k : Fin 4 ⊕ Fin 4) (n : ℕ) :
    Associative.dividedPower n (rep (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (serreRootGenerator CartanMatrix.F₄ᵀ k))) = Matrix.toLinAlgEquiv' (rat (dp k n)) := by
  rw [rep_ι, serreRep_r, ← dividedPower_rat]
  exact (Associative.map_dividedPower (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 27)) n _).symm

/-- The lattice `ℤ²⁷`. -/
def lattice : Submodule ℤ (Fin 27 → ℚ) := coordinateLattice (Fin 27)

/-- Its basis. -/
def latticeBasis : Module.Basis (Fin 27) ℤ lattice := coordinateLatticeBasis (Fin 27)

lemma coe_latticeBasis (a : Fin 27) :
    ((latticeBasis a : lattice) : Fin 27 → ℚ) = Pi.single a 1 := by
  rw [← Pi.basisFun_apply, latticeBasis]
  exact coe_coordinateLatticeBasis (Fin 27) a

lemma isCartanWeightVector (a : Fin 27) : UniversalEnvelopingAlgebra.IsCartanWeightVector
    (serreH ℚ CartanMatrix.F₄ᵀ) rep (wt a) ((latticeBasis a : lattice) : Fin 27 → ℚ) := by
  refine (UniversalEnvelopingAlgebra.isCartanWeightVector_iff _ _).mpr fun i ↦ ?_
  rw [coe_latticeBasis, rep_ι, serreRep_h, hL, toMat_diagL, rat_eq, toLinAlgEquiv'_apply,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _), diagonal_mulVec_single]
  ext b
  rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

lemma rep_mem_lattice {u : _root_.UniversalEnvelopingAlgebra ℚ
    (Matrix.ToLieAlgebra ℚ CartanMatrix.F₄ᵀ)} (hu : u ∈ serreKostantForm CartanMatrix.F₄ᵀ)
    {v : Fin 27 → ℚ} (hv : v ∈ lattice) : rep u v ∈ lattice := by
  rw [serreKostantForm_def] at hu
  have hs (k : Fin 4 ⊕ Fin 4) (n : ℕ) {w : Fin 27 → ℚ} (hw : w ∈ lattice) :
      Associative.dividedPower n (rep (_root_.UniversalEnvelopingAlgebra.ι ℚ
        (serreRootGenerator CartanMatrix.F₄ᵀ k))) w ∈ lattice := by
    rw [dividedPower_rep]
    exact Matrix.intCastLieHom_mulVec_mem_coordinateLattice _ hw
  refine UniversalEnvelopingAlgebra.kostantForm_apply_mem_coordinateLattice_of_pow_eq_zero
    (wt := wt) (serreRootGenerator CartanMatrix.F₄ᵀ) (serreH ℚ CartanMatrix.F₄ᵀ) rep 3 (fun k ↦ ?_)
    (fun k n _ _ hw ↦ hs k n hw) (fun a ↦ ?_) hu hv
  · have h := dividedPower_rep k 3
    rw [dp, rat_eq, map_zero, map_zero, Associative.dividedPower_def] at h
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  · rw [← coe_latticeBasis]
    exact isCartanWeightVector a

lemma span_wt : Submodule.span ℤ (Set.range wt) = ⊤ := by
  have h (k : Fin 27) : wt k ∈ Submodule.span ℤ (Set.range wt) := Submodule.subset_span ⟨k, rfl⟩
  have e3 : (Pi.single 3 1 : Fin 4 → ℤ) = wt 10 := by decide
  have e2 : (Pi.single 2 1 : Fin 4 → ℤ) = wt 10 + wt 18 := by decide
  have e1 : (Pi.single 1 1 : Fin 4 → ℤ) = wt 26 + (wt 10 + wt 18) := by decide
  have e0 : (Pi.single 0 1 : Fin 4 → ℤ) = wt 24 + (wt 10 + wt 18) := by decide
  rw [← top_le_iff, ← (Pi.basisFun ℤ (Fin 4)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  fin_cases i
  · exact e0 ▸ add_mem (h _) (add_mem (h _) (h _))
  · exact e1 ▸ add_mem (h _) (add_mem (h _) (h _))
  · exact e2 ▸ add_mem (h _) (h _)
  · exact e3 ▸ h _

/-! ## The datum -/

lemma cartan_eq : (CartanMatrix.F₄ᵀ : Matrix (Fin DynkinType.F4.rank) (Fin DynkinType.F4.rank) ℤ) =
    DynkinType.F4.cartanMatrixᵀ := rfl

/-- The representation of the Lie algebra of type F₄ on the 27 coordinates. -/
def pinnedRep : _root_.UniversalEnvelopingAlgebra ℚ (DynkinType.F4.lieAlgebra valid_F4) →ₐ[ℚ]
    Module.End ℚ (Fin 27 → ℚ) :=
  serreRepresentation valid_F4 cartan_eq rep

lemma pinnedRep_weight (a : Fin 27) : UniversalEnvelopingAlgebra.IsCartanWeightVector
    (DynkinType.lieBasis .F4 valid_F4).h pinnedRep (wt a)
      ((latticeBasis a : lattice) : Fin 27 → ℚ) :=
  isCartanWeightVector_serreRepresentation valid_F4 cartan_eq rep (isCartanWeightVector a)

/-- *The Chevalley datum of type F₄ on the 27 coordinates of the split Albert algebra.* -/
def albertDatum : ChevalleyDatum .F4 valid_F4 where
  carrier := Fin 27 → ℚ
  representation := pinnedRep
  injective_representation_ι := representation_ι_injective_of_span_int valid_F4 pinnedRep
    pinnedRep_weight (fun a h ↦ by
      rw [coe_latticeBasis] at h
      exact (Pi.single_ne_zero_iff.2 (one_ne_zero (α := ℚ))) h) span_wt
  lattice := lattice.toAddSubgroup
  representation_mem_lattice u hu v hv :=
    serreRepresentation_kostantForm_mem valid_F4 cartan_eq rep lattice.toAddSubgroup
      (fun _ hu _ hv ↦ rep_mem_lattice hu hv) u hu v hv
  span_lattice_eq_top := by
    refine top_unique ((Pi.basisFun ℚ (Fin 27)).span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨a, rfl⟩
    rw [Pi.basisFun_apply, ← coe_latticeBasis]
    exact (latticeBasis a).2
  dim := 27
  basis := latticeBasis
  weight := wt
  isCartanWeightVector_basis := pinnedRep_weight
  weightLatticeBasis := (Pi.basisFun ℤ (Fin 4)).map (LinearEquiv.ofTop _ span_wt).symm

lemma albertDatum_weightLattice : albertDatum.weightLattice = ⊤ := span_wt

lemma rop_eq (k : Fin 4 ⊕ Fin 4) : rop albertDatum k =
    rep (_root_.UniversalEnvelopingAlgebra.ι ℚ (serreRootGenerator CartanMatrix.F₄ᵀ k)) := by
  rcases k with i | i
  · rw [serreRootGenerator_inl]
    exact serreRepresentation_ι_lieBasis_e valid_F4 cartan_eq rep i
  · rw [serreRootGenerator_inr]
    exact serreRepresentation_ι_lieBasis_f valid_F4 cartan_eq rep i

lemma dividedPower_basis (k : Fin 4 ⊕ Fin 4) (n : ℕ) (s : Fin 27) :
    Associative.dividedPower n (rep (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (serreRootGenerator CartanMatrix.F₄ᵀ k))) ((latticeBasis s : lattice) : Fin 27 → ℚ) =
        ∑ r, dp k n r s • ((latticeBasis r : lattice) : Fin 27 → ℚ) := by
  simp only [coe_latticeBasis]
  rw [dividedPower_rep, toLinAlgEquiv'_apply, mulVec_single_one]
  ext r
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp [rat_eq]
  · intro b _ h
    simp [h.symm]
  · exact fun h ↦ absurd (Finset.mem_univ r) h

/-- The simple root elements of the datum, as matrices. -/
theorem coe_sr_albertDatum {A : Type*} [CommRing A] (k : Fin 4 ⊕ Fin 4) (a : Multiplicative A) :
    ((sr albertDatum A k a).1.1 : Matrix (Fin 27) (Fin 27) A) =
      (1 + a.toAdd • (toMat (rL k)).map (Int.cast : ℤ → A) +
        a.toAdd ^ 2 • (toMat (rL2 k)).map (Int.cast : ℤ → A) : Matrix (Fin 27) (Fin 27) A) := by
  have hn : rop albertDatum k ^ 3 = 0 := by
    have h := dividedPower_rep k 3
    rw [dp, rat_eq, map_zero, map_zero, Associative.dividedPower_def] at h
    rw [rop_eq]
    exact (smul_eq_zero.1 h).resolve_left (by norm_num)
  refine (coe_sr_eq albertDatum k 3 (nilpotencyClass_le_of_pow_eq_zero hn) (dp k)
    (fun n _ s ↦ ?_) a).trans ?_
  · rw [rop_eq]
    exact dividedPower_basis k n s
  · change ∑ n ∈ Finset.range 3, a.toAdd ^ n • ((dp k n).map (Int.cast : ℤ → A) :
      Matrix (Fin 27) (Fin 27) A) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul,
      pow_one, dp, dp, dp, Matrix.map_one _ Int.cast_zero Int.cast_one]

end

end AtlasOfSpheres.AlbertF4
