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

* `SU(2) → S³` and `Sp(1) → S³` are homeomorphisms (`bijective_evalSU_two`, `bijective_evalSp_one`).
* `SO(n) ≅ S^{n-1} × SO(n-1)` for `n = 2, 4, 8`: multiplication by a unit complex number, quaternion
  or octonion is a section of `SO(n) → S^{n-1}` (`splittingHomeomorph`).
* `SU(n) → SU(n+1)` is `2n`-connected and `SO(n) → SO(n+1)` is `(n-1)`-connected, from the Serre
  fibrations over the spheres; so `π₃(SU(n)) ≅ ℤ` for `n ≥ 2`, and `π₂(SO(n)) = 0`.

The inputs are TauCeti's: the fibrations, the long exact sequence, `π₃(S³) ≅ ℤ` and
`πᵢ(SO(3)) ≅ πᵢ(S³)` for `i ≥ 2`.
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

theorem bijective_evalSUMap_two : Function.Bijective (evalSUMap (n := 2) (d := 3) two_pos rfl) := by
  constructor
  · intro A B h
    have h' := (realCoords coordsComplex (n := 2) (d := 3) rfl).injective (congrArg Subtype.val h)
    have h0 : A.1 0 1 = B.1 0 1 := congrFun (congrArg WithLp.ofLp h') 0
    have h1 : A.1 1 1 = B.1 1 1 := congrFun (congrArg WithLp.ofLp h') 1
    have key (C : SU 2) : star C.1 = C.1.adjugate := by
      have hC := Matrix.mem_specialUnitaryGroup_iff.1 C.2
      have h2 := Matrix.mem_unitaryGroup_iff.1 hC.1
      calc star C.1 = C.1.adjugate * C.1 * star C.1 := by rw [Matrix.adjugate_mul, hC.2]; simp
        _ = _ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    have k (C : SU 2) : star (C.1 0 0) = C.1 1 1 ∧ star (C.1 1 0) = - C.1 0 1 := by
      have := key C
      rw [Matrix.adjugate_fin_two] at this
      exact ⟨by simpa using congrFun (congrFun this 0) 0, by simpa using congrFun (congrFun this 0) 1⟩
    apply Subtype.ext
    ext i j
    fin_cases j
    · fin_cases i
      · exact star_injective ((k A).1.trans (h1.trans (k B).1.symm))
      · exact star_injective ((k A).2.trans ((congrArg Neg.neg h0).trans (k B).2.symm))
    · fin_cases i
      · exact h0
      · exact h1
  · intro x
    let v := (realCoords coordsComplex (n := 2) (d := 3) rfl).symm x.1
    have hv : v 0 * star (v 0) + v 1 * star (v 1) = 1 := by
      have h : ‖v‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simp
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_one, Fin.sum_univ_two] at h
      have h' := congrArg (algebraMap ℝ ℂ) h
      rw [map_add, map_one, ← star_mul_self_complex, ← star_mul_self_complex] at h'
      rw [mul_comm (v 0), mul_comm (v 1)]
      exact h'
    refine ⟨⟨!![star (v 1), v 0; -star (v 0), v 1], ?_⟩, ?_⟩
    · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
          simp at hv <;> first | ring1 | linear_combination hv
      · rw [Matrix.det_fin_two]
        simp at hv ⊢
        linear_combination hv
    · apply Subtype.ext
      change realCoords coordsComplex (n := 2) (d := 3) rfl _ = x.1
      rw [← LinearIsometryEquiv.eq_symm_apply]
      ext i
      fin_cases i <;> rfl

/-- `πᵢ(SU(2)) → πᵢ(S³)` is an isomorphism. -/
theorem bijective_evalSU_two (i : ℕ) [NeZero i] :
    Function.Bijective (evalSU 2 3 i two_pos rfl) :=
  bijective_homotopyGroupMap _ bijective_evalSUMap_two (evalSUMap_one _ _)

theorem bijective_evalSpMap_one :
    Function.Bijective (evalSpMap (n := 1) (d := 3) one_pos rfl) := by
  constructor
  · intro A B h
    have h' := (realCoords coordsQuaternion (n := 1) (d := 3) rfl).injective
      (congrArg Subtype.val h)
    apply Subtype.ext
    ext1 i j
    rw [Subsingleton.elim j 0]
    exact congrFun (congrArg WithLp.ofLp h') i
  · intro x
    let v := (realCoords coordsQuaternion (n := 1) (d := 3) rfl).symm x.1
    have hv : ‖v 0‖ = 1 := by
      have h : ‖v‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simp
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_one, Fin.sum_univ_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    refine ⟨(TauCeti.unitaryMatrixQuaternionUniqueHomeomorphSphere (Fin 1)).symm
      ⟨v 0, by simpa using hv⟩, ?_⟩
    apply Subtype.ext
    change realCoords coordsQuaternion (n := 1) (d := 3) rfl _ = x.1
    rw [← LinearIsometryEquiv.eq_symm_apply]
    ext1 i
    rw [Subsingleton.elim i 0]
    change ((TauCeti.unitaryMatrixQuaternionUniqueHomeomorphSphere (Fin 1)).symm _).val 0 _ = _
    rw [TauCeti.coe_unitaryMatrixQuaternionUniqueHomeomorphSphere_symm_apply]
    rfl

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

theorem continuous_toSO [NeZero n] : Continuous s.toSO := s.continuous_mat.subtype_mk _

theorem sphereMap_toSO [NeZero n] (x : ColSphere n) :
    specialOrthogonalSphereMap n (s.toSO x) = x := by
  apply Subtype.ext
  rw [coe_specialOrthogonalSphereMap]
  exact congrArg (WithLp.toLp 2) (s.col_zero x)

theorem toSO_one [NeZero n] : s.toSO (specialOrthogonalSphereMap n 1) = 1 := Subtype.ext s.mat_one

/-- The evaluation map is determined on products by its value on the second factor. -/
theorem sphereMap_mul_congr (A : SO (1 + n)) {B C : SO (1 + n)}
    (h : specialOrthogonalSphereMap n B = specialOrthogonalSphereMap n C) :
    specialOrthogonalSphereMap n (A * B) = specialOrthogonalSphereMap n (A * C) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  rw [ofLp_specialOrthogonalSphereMap_mul, ofLp_specialOrthogonalSphereMap_mul, h]

theorem sphereMap_inv_mul [NeZero n] (A : SO (1 + n)) :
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

theorem splittingHomeomorph_one [NeZero n] :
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

theorem sum_sq_colSphere (x : ColSphere n) : ∑ i, x.1.ofLp i ^ 2 = 1 := by
  have h : ‖x.1‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

/-- Multiplication by the complex number `x`, as a matrix. -/
def complexMat (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0, -x 1;
    x 1, x 0]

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

theorem quaternionMat_mul_transpose (x : Fin 4 → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    quaternionMat x * (quaternionMat x)ᵀ = 1 := by
  rw [Fin.sum_univ_four] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> first | ring1 | linear_combination h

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

/-- The inclusion `A ↦ diag(1, A)` of `SU(n)` over `ℝ` or `ℂ` is `m`-connected if the sphere
`SU(1 + n) / SU(n)` has dimension at least `m + 1`. -/
theorem isNConnected_fromBlocksOne (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [NeZero n] {m : ℕ}
    (hm : m + 2 ≤ Module.finrank ℝ (EuclideanSpace 𝕜 (Fin (1 + n)))) :
    ∃ f : C(specialUnitaryGroup (Fin n) 𝕜, specialUnitaryGroup (Fin (1 + n)) 𝕜),
      f 1 = 1 ∧ f.IsNConnected m := by
  let p : _root_.TopCat.of (specialUnitaryGroup (Fin (1 + n)) 𝕜) ⟶
      _root_.TopCat.of (sphere (0 : EuclideanSpace 𝕜 (Fin (1 + n))) 1) :=
    _root_.TopCat.ofHom ⟨specialUnitarySphereMap n, continuous_specialUnitarySphereMap 𝕜 n⟩
  have hfib : (p.fiberι (specialUnitarySphereMap n 1)).hom.IsNConnected m :=
    TopCat.isNConnected_fiberι_of_mem_serreFibrations
      specialUnitarySphereMap_mem_serreFibrations fun k hk ↦
        subsingleton_homotopyGroup_sphere_of_lt
          (n := Module.finrank ℝ (EuclideanSpace 𝕜 (Fin (1 + n))) - 1) (by omega)
          (by rw [Nat.card_fin]; omega) _
  let φ := specialUnitarySphereFiberHomeomorph 𝕜 n
  refine ⟨(p.fiberι (specialUnitarySphereMap n 1)).hom.comp ⟨φ, φ.continuous⟩, ?_,
    hfib.comp (φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected m)⟩
  change (φ 1).1 = 1
  rw [specialUnitarySphereFiberHomeomorph_one]

/-- `πᵢ(SU(n)) ≅ πᵢ(SU(n + 1))` for `1 ≤ i < 2n`. -/
theorem nonempty_suPi_succ {n i : ℕ} [NeZero i] (h : i < 2 * n) :
    Nonempty (Additive (SUPi n i) ≃+ Additive (SUPi (n + 1) i)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, h1, hf⟩ := isNConnected_fromBlocksOne ℂ n (m := 2 * n) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega)
  rw [Nat.add_comm n 1]
  exact ⟨(homotopyGroupEquivOfIsNConnected hf h1 i h).toAdditive⟩

/-- `πᵢ(SO(n)) ≅ πᵢ(SO(n + 1))` for `1 ≤ i < n - 1`. -/
theorem nonempty_soPi_succ {n i : ℕ} [NeZero i] (h : i + 1 < n) :
    Nonempty (Additive (SOPi n i) ≃+ Additive (SOPi (n + 1) i)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f, h1, hf⟩ := isNConnected_fromBlocksOne ℝ n (m := n - 1) (by
    rw [finrank_euclideanSpace_fin]; omega)
  rw [Nat.add_comm n 1]
  exact ⟨(homotopyGroupEquivOfIsNConnected hf h1 i (by omega)).toAdditive⟩

/-- `πᵢ(Sp(n)) ≅ πᵢ(Sp(n + 1))` for `1 ≤ i < 4n + 2`. -/
theorem nonempty_spPi_succ {n i : ℕ} [NeZero i] (h : i < 4 * n + 2) :
    Nonempty (Additive (CompactSpPi n i) ≃+ Additive (CompactSpPi (n + 1) i)) :=
  ⟨(homotopyGroupEquivOfIsNConnected (isNConnected_unitaryOneBlockSucc_quaternion n)
    (map_one (Matrix.unitaryOneBlockSucc ℍ[ℝ] n)) i h).toAdditive⟩

end Connectivity

/-! ## The values -/

section Values

open TauCeti

theorem spherePi_three_three : Nonempty (Additive (SpherePi 3 3) ≃+ ℤ) := spherePi_self 1

/-- `π₃(SU(n)) ≅ ℤ` for `n ≥ 2`. -/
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
    Nonempty (Additive (SOPi 2 i) ≃+ Additive (SpherePi 1 i)) := by
  have : Subsingleton (SO 1) := ⟨fun A B ↦ by
    have h (C : SO 1) : C.1 = 1 := by
      ext a b
      have := (Matrix.mem_specialOrthogonalGroup_iff.1 C.2).2
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, ← Matrix.det_fin_one C.1, this]
      simp
    exact Subtype.ext ((h A).trans (h B).symm)⟩
  have : Subsingleton (SOPi 1 i) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact congrArg _ (GenLoop.ext _ _ fun _ ↦ Subsingleton.elim _ _)
  have : Unique (SOPi 1 i) := Unique.mk' _
  exact ⟨((complexSection.splittingMulEquiv i).trans
    (MulEquiv.prodUnique.trans (spherePiMove (n := 1) _))).toAdditive⟩

/-- `πᵢ(SO(4)) ≅ πᵢ(S³) × πᵢ(S³)` for `i ≥ 2`. -/
theorem soPi_four {i : ℕ} [NeZero i] (hi : 2 ≤ i) : Nonempty
    (Additive (SOPi 4 i) ≃+ Additive (SpherePi 3 i) × Additive (SpherePi 3 i)) := by
  obtain ⟨e⟩ := soPi_three hi
  exact ⟨((quaternionSection.splittingMulEquiv i).toAdditive.trans (AddEquiv.prodAdditive _ _)).trans
    ((spherePiMove (n := 3) _).toAdditive.prodCongr e)⟩

/-- `πᵢ(SO(8)) ≅ πᵢ(SO(7)) × πᵢ(S⁷)`. -/
theorem soPi_eight (i : ℕ) [NeZero i] : Nonempty
    (Additive (SOPi 8 i) ≃+ Additive (SOPi 7 i) × Additive (SpherePi 7 i)) :=
  ⟨(((octonionSection.splittingMulEquiv i).toAdditive.trans (AddEquiv.prodAdditive _ _)).trans
    ((spherePiMove (n := 7) _).toAdditive.prodCongr (AddEquiv.refl _))).trans AddEquiv.prodComm⟩

/-- `π₂(SO(n)) = 0` for `n ≥ 3`. -/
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
