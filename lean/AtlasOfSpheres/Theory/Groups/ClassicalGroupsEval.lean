import AtlasOfSpheres.Theory.Groups.ClassicalGroups
import AtlasOfSpheres.TauCeti
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# The evaluation maps from the classical groups to the spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

A matrix `A` of `SO(n)`, `SU(n)` or `Sp(n)` sends the last basis vector `e` to its last column
`A e`, a unit vector of `Kⁿ` for `K = ℝ, ℂ, ℍ`. In real coordinates this is a map to the unit
sphere `S^{dn-1}`, `d = 1, 2, 4`, whose fibre over `e` is the group for `n - 1` (SPEC §13.34, the maps
`eval_so`, `eval_su`, `eval_sp`). The coordinates of `K` are ordered so that `1` comes last: the
identity matrix goes to the base point of the sphere.
-/

namespace AtlasOfSpheres

open scoped Quaternion
open Metric

/-! ## Real coordinates -/

section Coordinates

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {n k d : ℕ}

/-- `Kⁿ ≃ ℝ^{nk}` from an isometry `K ≃ ℝᵏ`, one entry after the other. -/
noncomputable def realCoords (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (h : n * k = d + 1) :
    PiLp 2 (fun _ : Fin n ↦ K) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ c).trans <|
    (LinearIsometryEquiv.piLpCurry ℝ 2 fun (_ : Fin n) (_ : Fin k) ↦ ℝ).symm.trans <|
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr h)))

theorem realCoords_apply (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (h : n * k = d + 1)
    (x : PiLp 2 fun _ : Fin n ↦ K) (i : Fin n) (j : Fin k) :
    realCoords c h x (finCongr h (finProdFinEquiv (i, j))) = c (x i) j := by
  simp [realCoords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Sigma.uncurry]

end Coordinates

/-- `ℝ ≃ ℝ¹`. -/
noncomputable def coordsReal : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- `ℂ ≃ ℝ²`, the imaginary part first. -/
noncomputable def coordsComplex : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.reindex (Equiv.swap 0 1)).repr

/-- `ℍ ≃ ℝ⁴`, the real part last. -/
noncomputable def coordsQuaternion : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 3))

theorem coordsReal_one : coordsReal 1 = EuclideanSpace.single (Fin.last 0) 1 := by
  ext i; fin_cases i
  have h : (1 : ℝ) = OrthonormalBasis.singleton (Fin 1) ℝ 0 := by simp
  change ((OrthonormalBasis.singleton (Fin 1) ℝ).repr 1).ofLp 0 = _
  conv_lhs => rw [h, OrthonormalBasis.repr_self]
  simp

theorem coordsComplex_one : coordsComplex 1 = EuclideanSpace.single (Fin.last 1) 1 := by
  ext i
  fin_cases i <;> simp [coordsComplex, Complex.orthonormalBasisOneI, Equiv.swap_apply_def]

theorem coordsQuaternion_one : coordsQuaternion 1 = EuclideanSpace.single (Fin.last 3) 1 := by
  ext i
  fin_cases i <;>
    simp [coordsQuaternion, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.swap_apply_def]

/-! ## The last column -/

section LastColumn

variable {K : Type*} [NormedRing K] [StarRing K] [NormedAlgebra ℝ K] {n k d : ℕ}

/-- The columns of a matrix with `A* A = 1` are unit vectors. -/
theorem sum_norm_sq_col [Nontrivial K] (hK : ∀ a : K, star a * a = algebraMap ℝ K (‖a‖ ^ 2))
    {A : Matrix (Fin n) (Fin n) K} (hA : star A * A = 1) (j : Fin n) :
    ∑ i, ‖A i j‖ ^ 2 = 1 := by
  apply (algebraMap ℝ K).injective
  have h := congrFun (congrFun hA j) j
  rw [Matrix.mul_apply] at h
  simpa [Matrix.star_apply, hK] using h

/-- The last column of a matrix with `A* A = 1`, in real coordinates. -/
noncomputable def lastColumn [Nontrivial K]
    (hK : ∀ a : K, star a * a = algebraMap ℝ K (‖a‖ ^ 2))
    (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (hn : 0 < n) (h : n * k = d + 1)
    (A : {A : Matrix (Fin n) (Fin n) K // star A * A = 1}) : Sphere d :=
  ⟨realCoords c h (WithLp.toLp 2 fun i ↦ A.1 i ⟨n - 1, by omega⟩), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, PiLp.norm_eq_of_L2]
    simp [sum_norm_sq_col hK A.2]⟩

theorem continuous_lastColumn [Nontrivial K]
    (hK : ∀ a : K, star a * a = algebraMap ℝ K (‖a‖ ^ 2))
    (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (hn : 0 < n) (h : n * k = d + 1) :
    Continuous (lastColumn hK c hn h) := by
  refine Continuous.subtype_mk ((realCoords c h).continuous.comp ?_) _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_apply_apply i _).comp continuous_subtypeVal

/-- The identity matrix goes to the base point. -/
theorem lastColumn_one [Nontrivial K] {k' : ℕ}
    (hK : ∀ a : K, star a * a = algebraMap ℝ K (‖a‖ ^ 2))
    (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k' + 1)))
    (hc : c 1 = EuclideanSpace.single (Fin.last k') 1) (hn : 0 < n) (h : n * (k' + 1) = d + 1)
    (h1 : star (1 : Matrix (Fin n) (Fin n) K) * 1 = 1) :
    lastColumn hK c hn h ⟨1, h1⟩ = Sphere.pt d := by
  apply Subtype.ext
  ext m
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr h)).surjective m
  have hl : (Fin.last d) = finCongr h (finProdFinEquiv (⟨n - 1, by omega⟩, Fin.last k')) := by
    ext
    have : (k' + 1) * n = (k' + 1) * (n - 1) + (k' + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    simp only [Fin.val_last, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    rw [Nat.mul_comm] at h
    omega
  change realCoords c h _ (finCongr h (finProdFinEquiv (i, j))) = _
  rw [realCoords_apply]
  simp only [Sphere.pt, TauCeti.coe_sphereNorthPole, hl, PiLp.single_apply, Equiv.trans_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hi : i = ⟨n - 1, by omega⟩
  · subst hi
    rw [Matrix.one_apply_eq, hc]
    simp [PiLp.single_apply]
  · rw [Matrix.one_apply_ne hi, map_zero]
    simp [hi]

end LastColumn

/-! ## The three maps -/

theorem star_mul_self_real (a : ℝ) : star a * a = algebraMap ℝ ℝ (‖a‖ ^ 2) := by
  simp [sq]

theorem star_mul_self_complex (a : ℂ) : star a * a = algebraMap ℝ ℂ (‖a‖ ^ 2) := by
  simpa using Complex.conj_mul' a

theorem star_mul_self_quaternion (a : ℍ[ℝ]) : star a * a = algebraMap ℝ ℍ[ℝ] (‖a‖ ^ 2) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]; rfl

variable {n d : ℕ}

/-- `SO(n) → S^{n-1}`, `A ↦ A e` for the last basis vector `e`. -/
noncomputable def evalSOMap (hn : 0 < n) (h : n * 1 = d + 1) : C(SO n, Sphere d) where
  toFun A := lastColumn star_mul_self_real coordsReal hn h
    ⟨A.1, (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1⟩
  continuous_toFun := (continuous_lastColumn _ _ _ _).comp
    (Continuous.subtype_mk continuous_subtypeVal _)

/-- `SU(n) → S^{2n-1}`, `A ↦ A e` for the last basis vector `e`. -/
noncomputable def evalSUMap (hn : 0 < n) (h : n * 2 = d + 1) : C(SU n, Sphere d) where
  toFun A := lastColumn star_mul_self_complex coordsComplex hn h
    ⟨A.1, Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩
  continuous_toFun := (continuous_lastColumn _ _ _ _).comp
    (Continuous.subtype_mk continuous_subtypeVal _)

/-- `Sp(n) → S^{4n-1}`, `A ↦ A e` for the last basis vector `e`. -/
noncomputable def evalSpMap (hn : 0 < n) (h : n * 4 = d + 1) : C(CompactSp n, Sphere d) where
  toFun A := lastColumn star_mul_self_quaternion coordsQuaternion hn h
    ⟨A.1, Unitary.star_mul_self_of_mem A.2⟩
  continuous_toFun := (continuous_lastColumn _ _ _ _).comp
    (Continuous.subtype_mk continuous_subtypeVal _)

theorem evalSOMap_one (hn : 0 < n) (h : n * 1 = d + 1) : evalSOMap hn h 1 = Sphere.pt d :=
  lastColumn_one star_mul_self_real _ coordsReal_one hn h (by simp)

theorem evalSUMap_one (hn : 0 < n) (h : n * 2 = d + 1) : evalSUMap hn h 1 = Sphere.pt d :=
  lastColumn_one star_mul_self_complex _ coordsComplex_one hn h (by simp)

theorem evalSpMap_one (hn : 0 < n) (h : n * 4 = d + 1) : evalSpMap hn h 1 = Sphere.pt d :=
  lastColumn_one star_mul_self_quaternion _ coordsQuaternion_one hn h (by simp)

/-- `πᵢ(SO(n)) → πᵢ(S^{n-1})`, the map of the atlas map `eval_so`. -/
noncomputable def evalSO (n d i : ℕ) [NeZero i] (hn : 0 < n) (h : n = d + 1) :
    Additive (SOPi n i) →+ Additive (SpherePi d i) :=
  (HomotopyGroup.mapHom (N := Fin i) (evalSOMap hn (by omega)) (evalSOMap_one _ _)).toAdditive

/-- `πᵢ(SU(n)) → πᵢ(S^{2n-1})`, the map of the atlas map `eval_su`. -/
noncomputable def evalSU (n d i : ℕ) [NeZero i] (hn : 0 < n) (h : 2 * n = d + 1) :
    Additive (SUPi n i) →+ Additive (SpherePi d i) :=
  (HomotopyGroup.mapHom (N := Fin i) (evalSUMap hn (by omega)) (evalSUMap_one _ _)).toAdditive

/-- `πᵢ(Sp(n)) → πᵢ(S^{4n-1})`, the map of the atlas map `eval_sp`. -/
noncomputable def evalSp (n d i : ℕ) [NeZero i] (hn : 0 < n) (h : 4 * n = d + 1) :
    Additive (CompactSpPi n i) →+ Additive (SpherePi d i) :=
  (HomotopyGroup.mapHom (N := Fin i) (evalSpMap hn (by omega)) (evalSpMap_one _ _)).toAdditive

end AtlasOfSpheres
