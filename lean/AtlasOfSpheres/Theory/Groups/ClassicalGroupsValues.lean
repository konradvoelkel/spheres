import AtlasOfSpheres.Theory.Groups.ClassicalGroupsEval
import TauCeti.Topology.Algebra.Quaternion.Unitary.HomotopyGroup
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.HomotopyGroup
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Grassmannian.SphereBundle.Exact
import TauCeti.Topology.Algebra.Quaternion.Symplectic.SimplyConnected
import AtlasOfSpheres.ForTauCeti.Topology.Algebra.GroupAction.OrbitFiberSequence

/-!
# First values of the homotopy groups of the classical groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

* `SO(2) → S¹`, `SU(2) → S³` and `Sp(1) → S³` are bijective and induce isomorphisms of homotopy
  groups (`bijective_evalSO_two`, `bijective_evalSU_two`, `bijective_evalSp_one`): the fibre of the
  first column is a point.
* `SO(n) ≅ S^{n-1} × SO(n-1)` for `n = 4, 8`: multiplication by a unit quaternion or octonion is
  a section of `SO(n) → S^{n-1}` (`splittingHomeomorph`). The case `n = 2` is the first item.
  `SO(n)` acts on `S^{n-1}` by matrix multiplication, its orbit map is TauCeti's first column
  (`smul_sphereMap_one`) and the stabilizer is the block subgroup `diag(1, SO(n-1))`
  (`mem_range_blockOne_iff`), so the splitting is the one of a group by a global section of an
  orbit map (`TauCeti.orbitSplittingHomeomorph`).
* `πᵢ(G(n)) ≅ πᵢ(G(n + 1))` in the stable range (`nonempty_suPi_succ`, `nonempty_soPi_succ`,
  `nonempty_spPi_succ`), from the connectivity of the block embeddings; so `π₃(SU(n)) ≅ ℤ` for
  `n ≥ 2`, and `π₂(SO(n)) = 0`.

The first and the third item are the statements over `K = ℝ, ℂ, ℍ` of `ClassicalGroups.lean` and
`ClassicalGroupsEval.lean` at the three algebras. The other inputs are TauCeti's: the frame
bundle `SO(1 + n) → Sⁿ` of the splittings, `π₃(S³) ≅ ℤ` and `πᵢ(SO(3)) ≅ πᵢ(S³)` for `i ≥ 2`.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, Theorem 6.5 (p. 213:
  the cross sections for `n = 2, 4, 8`) and (6.11) (p. 216: the stable range). Read for the atlas
  (`docs/VERIFICATION.md`), not again for this file.
-/

namespace AtlasOfSpheres

open scoped Quaternion
open Metric

/-! ## `SU(2)` and `Sp(1)` -/

/-- A continuous bijection from a compact space to a Hausdorff space is bijective on homotopy
groups. -/
theorem bijective_homotopyGroupMap {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : C(X, Y)) (hf : Function.Bijective f) {x : X} {y : Y}
    (h : f x = y) : Function.Bijective (HomotopyGroup.map (N := N) f h) :=
  (HomotopyGroup.homeomorphEquivOfEq (N := N)
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.continuous) h).bijective

/-- `SU(2) → S³` is bijective: the fibre `SU(1)` of the first column is a point. -/
lemma bijective_evalSUMap_two : Function.Bijective (evalSUMap (n := 2) (d := 3) two_pos rfl) :=
  bijective_specialUnitaryEvalMap_two _ _

/-- `πᵢ(SU(2)) → πᵢ(S³)` is an isomorphism. -/
theorem bijective_evalSU_two (i : ℕ) [NeZero i] :
    Function.Bijective (evalSU 2 3 i two_pos rfl) :=
  bijective_homotopyGroupMap _ bijective_evalSUMap_two (evalSUMap_one _ _)

/-- `SO(2) → S¹` is bijective: the fibre `SO(1)` of the first column is a point. -/
lemma bijective_evalSOMap_two : Function.Bijective (evalSOMap (n := 2) (d := 1) two_pos rfl) :=
  bijective_specialUnitaryEvalMap_two _ _

/-- `πᵢ(SO(2)) → πᵢ(S¹)` is an isomorphism. -/
theorem bijective_evalSO_two (i : ℕ) [NeZero i] :
    Function.Bijective (evalSO 2 1 i two_pos rfl) :=
  bijective_homotopyGroupMap _ bijective_evalSOMap_two (evalSOMap_one _ _)

/-- `Sp(1) → S³` is bijective: a unitary quaternionic matrix of size `1` is a unit quaternion. -/
lemma bijective_evalSpMap_one :
    Function.Bijective (evalSpMap (n := 1) (d := 3) one_pos rfl) :=
  bijective_unitaryEvalMap_one _ _

/-- `πᵢ(Sp(1)) → πᵢ(S³)` is an isomorphism. -/
theorem bijective_evalSp_one (i : ℕ) [NeZero i] :
    Function.Bijective (evalSp 1 3 i one_pos rfl) :=
  bijective_homotopyGroupMap _ bijective_evalSpMap_one (evalSpMap_one _ _)

/-! ## Splitting by a section -/

section Splitting

open Matrix TauCeti

variable {n : ℕ}

/-- The unit sphere of `ℝ^{1+n}`, in TauCeti's numbering. -/
abbrev ColSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1

/-- A special orthogonal matrix maps the unit sphere to itself: `A x = (A B) e₀` for a matrix
`B` with `B e₀ = x`. -/
lemma toLp_mulVec_mem_sphere [NeZero n] (A : SO (1 + n)) (x : ColSphere n) :
    WithLp.toLp 2 ((A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ x.val.ofLp) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1 := by
  obtain ⟨B, rfl⟩ := surjective_specialOrthogonalSphereMap (n := n) x
  have h := congrArg (WithLp.toLp 2) (ofLp_specialOrthogonalSphereMap_mul A B)
  rw [WithLp.toLp_ofLp] at h
  rw [← h]
  exact (specialOrthogonalSphereMap n (A * B)).property

/-- `SO(1 + n)` acts on the unit sphere of `ℝ^{1+n}` by matrix multiplication. -/
instance [NeZero n] : MulAction (SO (1 + n)) (ColSphere n) where
  smul A x := ⟨WithLp.toLp 2 ((A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ x.val.ofLp),
    toLp_mulVec_mem_sphere A x⟩
  one_smul x := Subtype.ext <| by
    change WithLp.toLp 2 (((1 : SO (1 + n)) : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ
      x.val.ofLp) = x.val
    simp
  mul_smul A B x := Subtype.ext <| by
    change WithLp.toLp 2 (((A * B : SO (1 + n)) : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ
      x.val.ofLp) = WithLp.toLp 2 ((A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ
        (B : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ x.val.ofLp)
    simp [mulVec_mulVec]

/-- The action is matrix multiplication. -/
lemma coe_smul_colSphere [NeZero n] (A : SO (1 + n)) (x : ColSphere n) :
    ((A • x : ColSphere n) : EuclideanSpace ℝ (Fin (1 + n))) =
      WithLp.toLp 2 ((A : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) *ᵥ x.val.ofLp) :=
  rfl

/-- The action is continuous. -/
instance [NeZero n] : ContinuousSMul (SO (1 + n)) (ColSphere n) where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd)))

/-- The orbit map of the first basis vector is TauCeti's first column. -/
lemma smul_sphereMap_one [NeZero n] (A : SO (1 + n)) :
    A • specialOrthogonalSphereMap n 1 = specialOrthogonalSphereMap n A := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  have h := ofLp_specialOrthogonalSphereMap_mul A 1
  rw [mul_one] at h
  exact h.symm

variable (n) in
/-- The block embedding `SO(n) → SO(1 + n)`, `B ↦ diag(1, B)`, as a continuous map. -/
noncomputable def blockOne : C(SO n, SO (1 + n)) :=
  ⟨fun B ↦ (specialOrthogonalSphereFiberHomeomorph n B).val,
    continuous_subtypeVal.comp (specialOrthogonalSphereFiberHomeomorph n).continuous⟩

/-- The block inclusion $\mathrm{SO}(n) \to \mathrm{SO}(1 + n)$ is an embedding. -/
lemma isEmbedding_blockOne : Topology.IsEmbedding (blockOne n) :=
  Topology.IsEmbedding.subtypeVal.comp (specialOrthogonalSphereFiberHomeomorph n).isEmbedding

/-- The block inclusion $\mathrm{SO}(n) \to \mathrm{SO}(1 + n)$ sends $1$ to $1$. -/
lemma blockOne_one : blockOne n 1 = 1 := by
  simp [blockOne]

/-- The image of the block embedding is the stabilizer of the first basis vector. -/
lemma mem_range_blockOne_iff [NeZero n] (A : SO (1 + n)) :
    A ∈ Set.range (blockOne n) ↔
      A • specialOrthogonalSphereMap n 1 = specialOrthogonalSphereMap n 1 := by
  rw [smul_sphereMap_one]
  constructor
  · rintro ⟨B, rfl⟩
    exact (specialOrthogonalSphereFiberHomeomorph n B).property
  · intro h
    exact ⟨(specialOrthogonalSphereFiberHomeomorph n).symm ⟨A, h⟩,
      congrArg Subtype.val ((specialOrthogonalSphereFiberHomeomorph n).apply_symm_apply ⟨A, h⟩)⟩

/-- A matrix field on the sphere whose matrix at `x` is orthogonal with first column `x`, and is `1`
at the first basis vector: an orthonormal frame, written as a section of `SO(1 + n) → Sⁿ`. -/
structure ColumnSection (n : ℕ) where
  /-- The matrix at a point. -/
  mat : ColSphere n → Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ
  continuous_mat : Continuous mat
  mul_transpose x : mat x * (mat x)ᵀ = 1
  col_zero x : (mat x).col 0 = x.val.ofLp
  mat_one : mat (specialOrthogonalSphereMap n 1) = 1

namespace ColumnSection

variable (s : ColumnSection n)

/-- The determinant is `1`: it is `±1`, and the sphere is connected. -/
theorem det_mat [NeZero n] (x : ColSphere n) : (s.mat x).det = 1 := by
  have hn : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (1 + n))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_add_of_pos_right (Nat.pos_of_neZero n)
  have : PreconnectedSpace (ColSphere n) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hn 0 1)
  refine isPreconnected_univ.eq_of_sq_eq (f := fun x ↦ (s.mat x).det) (g := fun _ ↦ (1 : ℝ))
    s.continuous_mat.matrix_det.continuousOn continuousOn_const (fun y _ ↦ ?_) (fun _ ↦ one_ne_zero)
    (Set.mem_univ (specialOrthogonalSphereMap n 1)) (by simp [s.mat_one]) (Set.mem_univ x)
  have h := congrArg Matrix.det (s.mul_transpose y)
  rw [det_mul, det_transpose, det_one] at h
  simpa [sq] using h

/-- The section as a map to `SO(1 + n)`. -/
def toSO [NeZero n] (x : ColSphere n) : SO (1 + n) :=
  ⟨s.mat x, mem_specialOrthogonalGroup_iff.2
    ⟨(mem_orthogonalGroup_iff _ _).2 (s.mul_transpose x), s.det_mat x⟩⟩

/-- The section is continuous as a map to `SO(1 + n)`. -/
lemma continuous_toSO [NeZero n] : Continuous s.toSO := s.continuous_mat.subtype_mk _

/-- The matrix of the section at `x` has first column `x`. -/
lemma sphereMap_toSO [NeZero n] (x : ColSphere n) :
    specialOrthogonalSphereMap n (s.toSO x) = x := by
  apply Subtype.ext
  rw [coe_specialOrthogonalSphereMap]
  exact congrArg (WithLp.toLp 2) (s.col_zero x)

/-- The section is the unit matrix at the base point. -/
lemma toSO_one [NeZero n] : s.toSO (specialOrthogonalSphereMap n 1) = 1 := Subtype.ext s.mat_one

/-- The section, as a section of the orbit map: `s(x) e₀ = x`. -/
lemma smul_toSO [NeZero n] (x : ColSphere n) :
    s.toSO x • specialOrthogonalSphereMap n 1 = x := by
  rw [smul_sphereMap_one, s.sphereMap_toSO]

/-- `SO(1 + n) ≅ Sⁿ × SO(n)`, `A ↦ (A e₀, B)` with `A = s(A e₀) · diag(1, B)`: the splitting of
a group by a global section of an orbit map (`TauCeti.orbitSplittingHomeomorph`), for the action
of `SO(1 + n)` on `Sⁿ`. -/
noncomputable def splittingHomeomorph [NeZero n] : SO (1 + n) ≃ₜ ColSphere n × SO n :=
  orbitSplittingHomeomorph (s := ⟨s.toSO, s.continuous_toSO⟩) isEmbedding_blockOne
    mem_range_blockOne_iff s.smul_toSO

/-- The splitting sends the unit matrix to the base point of the product. -/
lemma splittingHomeomorph_one [NeZero n] :
    s.splittingHomeomorph 1 = (specialOrthogonalSphereMap n 1, 1) :=
  orbitSplittingHomeomorph_one _ _ _ s.toSO_one blockOne_one

/-- `πᵢ(SO(1 + n)) ≅ πᵢ(Sⁿ) × πᵢ(SO(n))` (`TauCeti.orbitSplittingMulEquiv`). -/
noncomputable def splittingMulEquiv [NeZero n] (i : ℕ) [NeZero i] :
    SOPi (1 + n) i ≃*
      HomotopyGroup.Pi i (ColSphere n) (specialOrthogonalSphereMap n 1) × SOPi n i :=
  orbitSplittingMulEquiv (Fin i) (s := ⟨s.toSO, s.continuous_toSO⟩) isEmbedding_blockOne
    mem_range_blockOne_iff s.smul_toSO s.toSO_one blockOne_one

end ColumnSection

/-! ### The two frames -/

/-- The squares of the coordinates of a point of the sphere sum to `1`. -/
lemma sum_sq_colSphere (x : ColSphere n) : ∑ i, x.val.ofLp i ^ 2 = 1 := by
  have h : ‖x.val‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

/-- Multiplication by the quaternion `x`, as a matrix. -/
def quaternionMat (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x 0, -x 1, -x 2, -x 3;
    x 1, x 0, -x 3, x 2;
    x 2, x 3, x 0, -x 1;
    x 3, -x 2, x 1, x 0]

/-- Left multiplication by a quaternion of norm `1` is orthogonal. -/
theorem quaternionMat_mul_transpose (x : Fin 4 → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    quaternionMat x * (quaternionMat x)ᵀ = 1 := by
  rw [Fin.sum_univ_four] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [quaternionMat, Fin.isValue, transpose_of, Fin.zero_eta, Matrix.mul_apply, of_apply,
        cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_succ, cons_val_succ, mul_neg,
        neg_mul, neg_neg, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const,
        Finset.card_singleton, one_smul, one_apply_eq, Fin.mk_one, cons_val_one,
        Finset.sum_neg_distrib, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
        Fin.reduceFinMk, cons_val, Fin.reduceEq, one_ne_zero] <;>
      first | ring1 | linear_combination h

/-- The frame of `S³` by multiplication. -/
def quaternionSection : ColumnSection 3 where
  mat x := quaternionMat x.val.ofLp
  continuous_mat := by
    have h : Continuous fun x : ColSphere 3 ↦ x.val.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [quaternionMat, Nat.reduceAdd, Fin.isValue,
        Fin.zero_eta, of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.mk_one,
        cons_val_one, continuous_fun_neg_iff, Fin.reduceFinMk, cons_val] <;> fun_prop
  mul_transpose x := quaternionMat_mul_transpose _ (sum_sq_colSphere x)
  col_zero x := by ext i; fin_cases i <;> rfl
  mat_one := by
    rw [coe_specialOrthogonalSphereMap]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMat]

/-- Multiplication by the octonion `x`, as a matrix. -/
def octonionMat (x : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![x 0, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, -x 7;
    x 1, x 0, -x 3, x 2, -x 5, x 4, x 7, -x 6;
    x 2, x 3, x 0, -x 1, -x 6, -x 7, x 4, x 5;
    x 3, -x 2, x 1, x 0, -x 7, x 6, -x 5, x 4;
    x 4, x 5, x 6, x 7, x 0, -x 1, -x 2, -x 3;
    x 5, -x 4, x 7, -x 6, x 1, x 0, x 3, -x 2;
    x 6, -x 7, -x 4, x 5, x 2, -x 3, x 0, x 1;
    x 7, x 6, -x 5, -x 4, x 3, x 2, -x 1, x 0]

/-- Left multiplication by an octonion of norm `1` is orthogonal. -/
theorem octonionMat_mul_transpose (x : Fin 8 → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    octonionMat x * (octonionMat x)ᵀ = 1 := by
  rw [Fin.sum_univ_eight] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [octonionMat, Fin.isValue, transpose_of, Fin.zero_eta, Matrix.mul_apply, of_apply,
        cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_succ, cons_val_succ, mul_neg,
        neg_mul, neg_neg, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const,
        Finset.card_singleton, one_smul, one_apply_eq, Fin.mk_one, cons_val_one, ne_eq, zero_ne_one,
        not_false_eq_true, one_apply_ne, Fin.reduceFinMk, cons_val, Finset.sum_neg_distrib,
        Fin.reduceEq, one_ne_zero] <;> first | ring1 | linear_combination h

/-- The frame of `S⁷` by multiplication. -/
def octonionSection : ColumnSection 7 where
  mat x := octonionMat x.val.ofLp
  continuous_mat := by
    have h : Continuous fun x : ColSphere 7 ↦ x.val.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [octonionMat, Nat.reduceAdd, Fin.isValue,
        Fin.zero_eta, of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.mk_one,
        cons_val_one, continuous_fun_neg_iff, Fin.reduceFinMk, cons_val] <;> fun_prop
  mul_transpose x := octonionMat_mul_transpose _ (sum_sq_colSphere x)
  col_zero x := by ext i; fin_cases i <;> rfl
  mat_one := by
    rw [coe_specialOrthogonalSphereMap]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [octonionMat]

end Splitting

/-! ## Connectivity of the inclusions -/

section Connectivity

open Matrix TauCeti

/-- A map that is `m`-connected is an isomorphism on `πᵢ` for `1 ≤ i < m`. -/
noncomputable def homotopyGroupEquivOfIsNConnected {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {m : ℕ} (hf : f.IsNConnected m) {x : X} {y : Y}
    (h : f x = y) (i : ℕ) [NeZero i] (hi : i < m) :
    HomotopyGroup.Pi i X x ≃* HomotopyGroup.Pi i Y y :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin i) f h) (by
    subst h
    exact ⟨hf.injective i hi x, hf.surjective i hi.le x⟩)

/-- `πᵢ(SU(n)) ≅ πᵢ(SU(n + 1))` for `1 ≤ i < 2n`. -/
theorem nonempty_suPi_succ {n i : ℕ} [NeZero i] (h : i < 2 * n) :
    Nonempty (Additive (SUPi n i) ≃+ Additive (SUPi (n + 1) i)) :=
  ⟨(homotopyGroupEquivOfIsNConnected (isNConnected_suBlock n (2 * n) le_rfl) (suBlock_one n) i
    h).toAdditive⟩

/-- `πᵢ(SO(n)) ≅ πᵢ(SO(n + 1))` for `1 ≤ i < n - 1`. -/
theorem nonempty_soPi_succ {n i : ℕ} [NeZero i] (h : i + 1 < n) :
    Nonempty (Additive (SOPi n i) ≃+ Additive (SOPi (n + 1) i)) :=
  ⟨(homotopyGroupEquivOfIsNConnected (isNConnected_soBlock n (n - 1) (by omega)) (soBlock_one n) i
    (by omega)).toAdditive⟩

/-- `πᵢ(Sp(n)) ≅ πᵢ(Sp(n + 1))` for `1 ≤ i < 4n + 2`. -/
theorem nonempty_spPi_succ {n i : ℕ} [NeZero i] (h : i < 4 * n + 2) :
    Nonempty (Additive (CompactSpPi n i) ≃+ Additive (CompactSpPi (n + 1) i)) :=
  ⟨(homotopyGroupEquivOfIsNConnected (isNConnected_spBlock n (4 * n + 2) le_rfl) (spBlock_one n) i
    h).toAdditive⟩

end Connectivity

/-! ## The values -/

section Values

open TauCeti

/-- `π₃(S³) ≅ ℤ`. -/
theorem spherePi_three_three : Nonempty (Additive (SpherePi 3 3) ≃+ ℤ) := spherePi_self 1

/-- `π₃(SU(n)) ≅ ℤ` for `n ≥ 2`.

Proof: `π₃(SU(2)) ≅ π₃(S³)` by the first column (`bijective_evalSU_two`), which is `ℤ`
(`spherePi_three_three`), and from `n = 2` on the block embeddings are bijective on `π₃`
(`nonempty_suPi_succ`). -/
theorem suPi_three {n : ℕ} (hn : 2 ≤ n) : Nonempty (Additive (SUPi n 3) ≃+ ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨e⟩ := spherePi_three_three
    exact ⟨(AddEquiv.ofBijective _ (bijective_evalSU_two 3)).trans e⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_suPi_succ (n := n) (i := 3) (by omega)
    exact ⟨e'.symm.trans e⟩

/-- `πᵢ(Sp(n)) ≅ πᵢ(S³)` for `n ≥ 1` and `1 ≤ i ≤ 5`. -/
theorem spPi_low {n i : ℕ} [NeZero i] (hn : 1 ≤ n) (hi : i ≤ 5) :
    Nonempty (Additive (CompactSpPi n i) ≃+ Additive (SpherePi 3 i)) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨AddEquiv.ofBijective _ (bijective_evalSp_one i)⟩
  | succ n hn ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_spPi_succ (n := n) (i := i) (by omega)
    exact ⟨e'.symm.trans e⟩

/-- A group isomorphism between homotopy groups of unit spheres of `ℝ^{n+1}` at two base points. -/
noncomputable def spherePiMove {n i : ℕ} [NeZero i] (x : Sphere n) :
    HomotopyGroup.Pi i (Sphere n) x ≃* SpherePi n i :=
  HomotopyGroup.homeomorphMulEquivOfEq (sphereMove x (Sphere.pt n)) (sphereMove_apply _ _)

/-- `πᵢ(SO(3)) ≅ πᵢ(S³)` for `i ≥ 2` (TauCeti: `Spin(3)` is the sphere of unit quaternions). -/
theorem soPi_three {i : ℕ} [NeZero i] (hi : 2 ≤ i) :
    Nonempty (Additive (SOPi 3 i) ≃+ Additive (SpherePi 3 i)) := by
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 hi
  let e : sphere (0 : ℍ[ℝ]) 1 ≃ₜ Sphere 3 := Quaternion.unitaryHomeomorphSphere.symm.trans
    Quaternion.unitaryHomeomorphEuclideanSphere
  exact ⟨((specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere (N := Fin i)).trans
    ((HomotopyGroup.homeomorphMulEquivOfEq e rfl).trans (spherePiMove _))).toAdditive⟩

/-- `πᵢ(SO(2)) ≅ πᵢ(S¹)`. -/
theorem soPi_two (i : ℕ) [NeZero i] :
    Nonempty (Additive (SOPi 2 i) ≃+ Additive (SpherePi 1 i)) :=
  ⟨AddEquiv.ofBijective _ (bijective_evalSO_two i)⟩

/-- `πᵢ(SO(4)) ≅ πᵢ(S³) × πᵢ(S³)` for `i ≥ 2`. -/
theorem soPi_four {i : ℕ} [NeZero i] (hi : 2 ≤ i) : Nonempty
    (Additive (SOPi 4 i) ≃+ Additive (SpherePi 3 i) × Additive (SpherePi 3 i)) := by
  obtain ⟨e⟩ := soPi_three hi
  exact ⟨((quaternionSection.splittingMulEquiv i).toAdditive.trans
    (AddEquiv.prodAdditive _ _)).trans ((spherePiMove (n := 3) _).toAdditive.prodCongr e)⟩

/-- `πᵢ(SO(8)) ≅ πᵢ(SO(7)) × πᵢ(S⁷)`. -/
theorem soPi_eight (i : ℕ) [NeZero i] : Nonempty
    (Additive (SOPi 8 i) ≃+ Additive (SOPi 7 i) × Additive (SpherePi 7 i)) :=
  ⟨(((octonionSection.splittingMulEquiv i).toAdditive.trans (AddEquiv.prodAdditive _ _)).trans
    ((spherePiMove (n := 7) _).toAdditive.prodCongr (AddEquiv.refl _))).trans AddEquiv.prodComm⟩

/-- `π₂(SO(n)) = 0` for `n ≥ 3`.

Proof: `π₂(S³) = 0` (`spherePi_unit_of_lt`). For `n = 3` the group is that of `S³`
(`soPi_three`), for `n = 4` it is the product of two copies (`soPi_four`), and from `n = 4` on the
block embeddings are bijective on `π₂` (`nonempty_soPi_succ`). -/
theorem soPi_degree_two {n : ℕ} (hn : 3 ≤ n) : Nonempty (Additive (SOPi n 2) ≃+ Unit) := by
  obtain ⟨e0⟩ := spherePi_unit_of_lt (n := 3) (i := 2) (by omega)
  rcases hn.lt_or_eq with h | rfl
  · induction n, (show 4 ≤ n from h) using Nat.le_induction with
    | base =>
      obtain ⟨e⟩ := soPi_four (i := 2) le_rfl
      exact ⟨(e.trans (e0.prodCongr e0)).trans AddEquiv.prodUnique⟩
    | succ n hn ih =>
      obtain ⟨e⟩ := ih (by omega) (by omega)
      obtain ⟨e'⟩ := nonempty_soPi_succ (n := n) (i := 2) (by omega)
      exact ⟨e'.symm.trans e⟩
  · obtain ⟨e⟩ := soPi_three (i := 2) le_rfl
    exact ⟨e.trans e0⟩

end Values

end AtlasOfSpheres
