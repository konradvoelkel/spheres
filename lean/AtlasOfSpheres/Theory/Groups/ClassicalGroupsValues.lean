import AtlasOfSpheres.Theory.Groups.ClassicalGroupsEval
import TauCeti.Topology.Algebra.Quaternion.Unitary.HomotopyGroup
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.HomotopyGroup
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Grassmannian.SphereBundle.Exact
import TauCeti.Topology.Algebra.Quaternion.Symplectic.SimplyConnected

/-!
# First values of the homotopy groups of the classical groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

* `SO(2) → S¹`, `SU(2) → S³` and `Sp(1) → S³` are bijective and induce isomorphisms of homotopy
  groups (`bijective_evalSO_two`, `bijective_evalSU_two`, `bijective_evalSp_one`): the fibre of the
  first column is a point.
* `SO(n) ≅ S^{n-1} × SO(n-1)` for `n = 2, 4, 8`: multiplication by a unit complex number, quaternion
  or octonion is a section of `SO(n) → S^{n-1}` (`splittingHomeomorph`).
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

/-- A matrix field on the sphere whose matrix at `x` is orthogonal with first column `x`, and is `1`
at the first basis vector: an orthonormal frame, written as a section of `SO(1 + n) → Sⁿ`. -/
structure ColumnSection (n : ℕ) where
  /-- The matrix at a point. -/
  mat : ColSphere n → Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ
  continuous_mat : Continuous mat
  mul_transpose x : mat x * (mat x)ᵀ = 1
  col_zero x : (mat x).col 0 = x.1.ofLp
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

/-- The evaluation map is determined on products by its value on the second factor. -/
lemma sphereMap_mul_congr (A : SO (1 + n)) {B C : SO (1 + n)}
    (h : specialOrthogonalSphereMap n B = specialOrthogonalSphereMap n C) :
    specialOrthogonalSphereMap n (A * B) = specialOrthogonalSphereMap n (A * C) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  rw [ofLp_specialOrthogonalSphereMap_mul, ofLp_specialOrthogonalSphereMap_mul, h]

/-- Multiplying `A` by the inverse of the section at its first column gives a matrix of the
fibre over the base point. -/
lemma sphereMap_inv_mul [NeZero n] (A : SO (1 + n)) :
    specialOrthogonalSphereMap n ((s.toSO (specialOrthogonalSphereMap n A))⁻¹ * A) =
      specialOrthogonalSphereMap n 1 := by
  rw [sphereMap_mul_congr _ (s.sphereMap_toSO (specialOrthogonalSphereMap n A)).symm,
    inv_mul_cancel]

/-- `SO(1 + n) ≅ Sⁿ × SO(n)`, `A ↦ (A e₀, B)` with `A = s(A e₀) · diag(1, B)`. -/
noncomputable def splittingHomeomorph [NeZero n] : SO (1 + n) ≃ₜ ColSphere n × SO n where
  toFun A := (specialOrthogonalSphereMap n A, (specialOrthogonalSphereFiberHomeomorph n).symm
    ⟨(s.toSO (specialOrthogonalSphereMap n A))⁻¹ * A, s.sphereMap_inv_mul A⟩)
  invFun y := s.toSO y.1 * (specialOrthogonalSphereFiberHomeomorph n y.2).1
  left_inv A := by simp
  right_inv y := by
    have h : specialOrthogonalSphereMap n
        (s.toSO y.1 * (specialOrthogonalSphereFiberHomeomorph n y.2).1) = y.1 := by
      rw [sphereMap_mul_congr _ (specialOrthogonalSphereFiberHomeomorph n y.2).2, mul_one,
        s.sphereMap_toSO]
    refine Prod.ext h ?_
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    simp only [h, inv_mul_cancel_left]
  continuous_toFun := by
    have h := continuous_specialOrthogonalSphereMap n
    exact h.prodMk ((specialOrthogonalSphereFiberHomeomorph n).symm.continuous.comp
      (((s.continuous_toSO.comp h).inv.mul continuous_id).subtype_mk _))
  continuous_invFun := (s.continuous_toSO.comp continuous_fst).mul
    (continuous_subtypeVal.comp
      ((specialOrthogonalSphereFiberHomeomorph n).continuous.comp continuous_snd))

/-- The splitting sends the unit matrix to the base point of the product. -/
lemma splittingHomeomorph_one [NeZero n] :
    s.splittingHomeomorph 1 = (specialOrthogonalSphereMap n 1, 1) := by
  refine Prod.ext rfl ?_
  change (specialOrthogonalSphereFiberHomeomorph n).symm _ = 1
  rw [Homeomorph.symm_apply_eq, specialOrthogonalSphereFiberHomeomorph_one]
  apply Subtype.ext
  simp [s.toSO_one]

/-- `πᵢ(SO(1 + n)) ≅ πᵢ(Sⁿ) × πᵢ(SO(n))`. -/
noncomputable def splittingMulEquiv [NeZero n] (i : ℕ) [NeZero i] :
    SOPi (1 + n) i ≃*
      HomotopyGroup.Pi i (ColSphere n) (specialOrthogonalSphereMap n 1) × SOPi n i :=
  (HomotopyGroup.homeomorphMulEquivOfEq s.splittingHomeomorph s.splittingHomeomorph_one).trans
    (HomotopyGroup.prodMulEquiv _ _)

end ColumnSection

/-! ### The three frames -/

/-- The squares of the coordinates of a point of the sphere sum to `1`. -/
lemma sum_sq_colSphere (x : ColSphere n) : ∑ i, x.1.ofLp i ^ 2 = 1 := by
  have h : ‖x.1‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

/-- Multiplication by the complex number `x`, as a matrix. -/
def complexMat (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0, -x 1;
    x 1, x 0]

/-- Multiplication by a complex number of norm `1` is orthogonal. -/
theorem complexMat_mul_transpose (x : Fin 2 → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    complexMat x * (complexMat x)ᵀ = 1 := by
  rw [Fin.sum_univ_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

/-- The frame of `S¹` by multiplication. -/
def complexSection : ColumnSection 1 where
  mat x := complexMat x.1.ofLp
  continuous_mat := by
    have h : Continuous fun x : ColSphere 1 ↦ x.1.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [complexMat] <;> fun_prop
  mul_transpose x := complexMat_mul_transpose _ (sum_sq_colSphere x)
  col_zero x := by ext i; fin_cases i <;> rfl
  mat_one := by
    rw [coe_specialOrthogonalSphereMap]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexMat]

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
    simp [quaternionMat, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first | ring1 | linear_combination h

/-- The frame of `S³` by multiplication. -/
def quaternionSection : ColumnSection 3 where
  mat x := quaternionMat x.1.ofLp
  continuous_mat := by
    have h : Continuous fun x : ColSphere 3 ↦ x.1.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [quaternionMat] <;> fun_prop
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
    simp [octonionMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

/-- The frame of `S⁷` by multiplication. -/
def octonionSection : ColumnSection 7 where
  mat x := octonionMat x.1.ofLp
  continuous_mat := by
    have h : Continuous fun x : ColSphere 7 ↦ x.1.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [octonionMat] <;> fun_prop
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
