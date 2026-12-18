import AtlasOfSpheres.Theory.Groups.BottMap
import AtlasOfSpheres.Theory.Groups.SpinFive
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Topology.Grassmannian.SphereBundle.Exact

/-!
# The realification `SU(3) → SO(6)` and `π₄(SO(6)) = 0`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A matrix of `SU(3)` acts on `ℂ³ = ℝ⁶` by a rotation (`RealSix.realSO`; orthogonal because it preserves
the norm, of determinant one because `SU(3)` is connected). On the other side the covering
`Sp(2) → SO(5)` of `SpinFive.lean` sends `diag(1, a)`, `a` a unit quaternion, to the rotation
`diag(1, q ↦ q ā)` of `ℝ ⊕ ℍ`. Right multiplication by `ā` is complex linear for the left
multiplication by `i`, so on `ℍ = ℂ ⊕ ℂ j` it is a matrix `ψ(a)` of `SU(2)` (`RealSix.psi`), and the
two composites

`Sp(1) → Sp(2) → SO(5) → SO(6)` and `Sp(1) → SU(2) → SU(3) → SO(6)`

are the same map (`RealSix.soBlock_rotSO_spBlock`). The first is onto on `π₄` (two block embeddings
in their range of connectivity and a covering); the second passes through `π₄(SU(3)) = 0`
(`BottMap.lean`). So **`π₄(SO(6)) = 0`** (`RealSix.subsingleton_soPi_six_four`), and `π₄(SO(n)) = 0`
for `n ≥ 6` by the stabilization (`soPi_degree_four`).

One degree up, the first composite is still onto `π₅(SO(5))` and the second passes through the zero map
`π₅(SU(2)) → π₅(SU(3))`, so `π₅(SO(5)) → π₅(SO(6))` is zero (`RealSix.map_soBlock_five`). By the exact
sequence of `SO(5) → SO(6) → S⁵` (TauCeti), `π₅(SO(6))` is the kernel of `π₅(S⁵) → π₄(SO(5)) ≅ ℤ/2`:
**`π₅(SO(6)) ≅ ℤ`** (`RealSix.nonempty_soPi_six_five`).

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, §6 (the groups of low
  rank and their homotopy groups in low degrees).
-/

noncomputable section

open Matrix TauCeti Metric
open scoped Quaternion ComplexConjugate Topology.Homotopy

namespace AtlasOfSpheres.RealSix

open SpinFive BottMap

/-! ## The realification `SU(3) → SO(6)` -/

/-- `ℂ³ → ℝ⁶`, real and imaginary parts. -/
def toReal (z : Fin 3 → ℂ) : Fin 6 → ℝ :=
  ![(z 0).re, (z 0).im, (z 1).re, (z 1).im, (z 2).re, (z 2).im]

/-- `ℝ⁶ → ℂ³`. -/
def toComplex (x : Fin 6 → ℝ) : Fin 3 → ℂ := ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]

theorem toReal_toComplex (x : Fin 6 → ℝ) : toReal (toComplex x) = x := by
  ext i; fin_cases i <;> rfl

theorem toReal_add (z w : Fin 3 → ℂ) : toReal (z + w) = toReal z + toReal w := by
  ext i; fin_cases i <;> simp [toReal]

theorem toReal_smul (c : ℝ) (z : Fin 3 → ℂ) : toReal ((c : ℂ) • z) = c • toReal z := by
  ext i; fin_cases i <;> simp [toReal]

theorem toComplex_add (x y : Fin 6 → ℝ) : toComplex (x + y) = toComplex x + toComplex y := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [toComplex])

theorem toComplex_smul (c : ℝ) (x : Fin 6 → ℝ) : toComplex (c • x) = (c : ℂ) • toComplex x := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [toComplex])

/-- The norm is the same on both sides. -/
theorem toReal_dotProduct_self (z : Fin 3 → ℂ) :
    toReal z ⬝ᵥ toReal z = (star z ⬝ᵥ z).re := by
  simp [toReal, dotProduct, Fin.sum_univ_succ]
  ring

/-- A complex matrix as a real linear map of `ℝ⁶`. -/
def realLin (A : Matrix (Fin 3) (Fin 3) ℂ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := toReal (A *ᵥ toComplex x)
  map_add' x y := by rw [toComplex_add, mulVec_add, toReal_add]
  map_smul' c x := by rw [toComplex_smul, mulVec_smul, toReal_smul]; rfl

theorem realLin_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 6 → ℝ) :
    realLin A x = toReal (A *ᵥ toComplex x) := rfl

/-- A unitary matrix preserves the norm of `ℝ⁶`. -/
theorem dotProduct_realLin {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : star A * A = 1) (x : Fin 6 → ℝ) :
    realLin A x ⬝ᵥ realLin A x = x ⬝ᵥ x := by
  rw [realLin_apply, toReal_dotProduct_self, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, hA, vecMul_one, ← toReal_dotProduct_self, toReal_toComplex]

/-- The realification of a complex `3 × 3` matrix. -/
def real (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  LinearMap.toMatrix' (realLin A)

theorem real_mulVec (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 6 → ℝ) :
    real A *ᵥ x = toReal (A *ᵥ toComplex x) :=
  LinearMap.toMatrix'_mulVec _ _

theorem real_one : real 1 = 1 := by
  have : realLin 1 = LinearMap.id := LinearMap.ext fun x ↦ by
    rw [realLin_apply, one_mulVec, toReal_toComplex]; rfl
  rw [real, this, LinearMap.toMatrix'_id]

theorem real_mem_orthogonalGroup {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : star A * A = 1) :
    real A ∈ Matrix.orthogonalGroup (Fin 6) ℝ := by
  refine Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.2 fun x y ↦ ?_
  have h := dotProduct_realLin hA (x + y)
  have hx := dotProduct_realLin hA x
  have hy := dotProduct_realLin hA y
  rw [map_add] at h
  simp only [add_dotProduct, dotProduct_add] at h
  change realLin A x ⬝ᵥ realLin A x = _ at hx
  rw [real_mulVec, real_mulVec, ← realLin_apply, ← realLin_apply]
  linarith [dotProduct_comm (realLin A y) (realLin A x), dotProduct_comm y x]

theorem real_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 6) :
    real A a b = toReal (A *ᵥ toComplex (Pi.single b 1)) a := by
  have : real A a b = (real A *ᵥ Pi.single b 1) a := by simp
  rw [this, real_mulVec]

theorem continuous_toReal : Continuous toReal := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [toReal] <;> fun_prop

theorem continuous_real : Continuous real := by
  refine continuous_matrix fun a b ↦ ?_
  have h : Continuous fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ toReal (A *ᵥ toComplex (Pi.single b 1)) a :=
    (continuous_apply a).comp (continuous_toReal.comp
      (Continuous.matrix_mulVec continuous_id continuous_const))
  exact h.congr fun A ↦ (real_apply A a b).symm

theorem star_mul_self_su (A : SU 3) : star A.1 * A.1 = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1

/-- The realification of a matrix of `SU(3)` has determinant one: `SU(3)` is connected. -/
theorem det_real (A : SU 3) : (real A.1).det = 1 := by
  have hc : Continuous fun B : SU 3 ↦ (real B.1).det :=
    (continuous_real.comp continuous_subtypeVal).matrix_det
  have hsq (B : SU 3) : (real B.1).det * (real B.1).det = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 6) ℝ).1
      (real_mem_orthogonalGroup (star_mul_self_su B))
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at this
  by_contra hne
  have hneg : (real A.1).det = -1 := by
    have : ((real A.1).det - 1) * ((real A.1).det + 1) = 0 := by linear_combination hsq A
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have h1 : (real (1 : SU 3).1).det = 1 := by
    rw [OneMemClass.coe_one, real_one, Matrix.det_one]
  obtain ⟨B, hB⟩ := intermediate_value_univ A (1 : SU 3) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [hneg, h1]; constructor <;> norm_num)
  have := hsq B
  simp only at hB
  rw [hB] at this
  norm_num at this

/-- **The realification `SU(3) → SO(6)`.** -/
def realSO : C(SU 3, SO 6) where
  toFun A := ⟨real A.1, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨real_mem_orthogonalGroup (star_mul_self_su A), det_real A⟩⟩
  continuous_toFun := (continuous_real.comp continuous_subtypeVal).subtype_mk _

theorem realSO_one : realSO 1 = 1 := Subtype.ext real_one

/-! ## `Sp(1) → SU(2)` and the square -/

/-- The matrix of `q ↦ q ā` on `ℍ = ℂ ⊕ ℂ j`. -/
def psiMat (a : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨a.re, -a.imI⟩, ⟨a.imJ, -a.imK⟩; ⟨-a.imJ, -a.imK⟩, ⟨a.re, a.imI⟩]

theorem normSq_entry (A : CompactSp 1) :
    (A.1 0 0).re * (A.1 0 0).re + (A.1 0 0).imI * (A.1 0 0).imI + (A.1 0 0).imJ * (A.1 0 0).imJ +
      (A.1 0 0).imK * (A.1 0 0).imK = 1 := by
  have h : (star A.1 * A.1) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 0 := by
    rw [Unitary.star_mul_self_of_mem A.2]
  have h' := congrArg (fun q : ℍ[ℝ] ↦ q.re) h
  simp [Matrix.mul_apply] at h'
  linarith

theorem psiMat_mem (A : CompactSp 1) : psiMat (A.1 0 0) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := normSq_entry A
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [psiMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        linarith)
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [psiMat] <;> linarith

/-- `Sp(1) → SU(2)`. -/
def psi : C(CompactSp 1, SU 2) where
  toFun A := ⟨psiMat (A.1 0 0), psiMat_mem A⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    have ha : Continuous fun A : CompactSp 1 ↦ A.1 0 0 :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtypeVal)
    have hre := Quaternion.continuous_re.comp ha
    have hi := Quaternion.continuous_imI.comp ha
    have hj := Quaternion.continuous_imJ.comp ha
    have hk := Quaternion.continuous_imK.comp ha
    have hmk : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous
    fin_cases i <;> fin_cases j
    · exact hmk.comp (hre.prodMk hi.neg)
    · exact hmk.comp (hj.prodMk hk.neg)
    · exact hmk.comp (hj.neg.prodMk hk.neg)
    · exact hmk.comp (hre.prodMk hi)

theorem coe_soBlock_five (S : SO 5) :
    ((soBlock 5 S : SO 6) : Matrix (Fin 6) (Fin 6) ℝ) = cornerBlockSucc 1 S.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cornerBlockSucc_mulVec (R : Matrix (Fin 5) (Fin 5) ℝ) (x : Fin 6 → ℝ) :
    cornerBlockSucc 1 R *ᵥ x = Fin.cons (x 0) (R *ᵥ Fin.tail x) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

theorem coe_spBlock_one (A : CompactSp 1) :
    ((spBlock 1 A).1 : M2) = !![1, 0; 0, A.1 0 0] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The conjugation by `diag(1, a)` is the right multiplication by `ā` on the quaternion. -/
theorem coord_conj (a : ℍ[ℝ]) (v : Fin 5 → ℝ) :
    coord (!![1, 0; 0, a] * (vecMat v * star !![1, 0; 0, a])) =
      ![v 0, (quat v * star a).re, (quat v * star a).imI, (quat v * star a).imJ,
        (quat v * star a).imK] := by
  have hs : star !![1, 0; 0, a] = !![1, 0; 0, star a] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have h00 : (!![1, 0; 0, a] * (vecMat v * star !![1, 0; 0, a])) 0 0 = (v 0 : ℍ[ℝ]) := by
    rw [hs]
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMat]
  have h01 : (!![1, 0; 0, a] * (vecMat v * star !![1, 0; 0, a])) 0 1 = quat v * star a := by
    rw [hs]
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMat]
  simp only [coord, h00, h01]
  simp

/-- **The square**: `Sp(1) → Sp(2) → SO(5) → SO(6)` is `Sp(1) → SU(2) → SU(3) → SO(6)`. -/
theorem soBlock_rotSO_spBlock (A : CompactSp 1) :
    soBlock 5 (rotSO (spBlock 1 A)) = realSO (suBlock 2 (psi A)) := by
  refine Subtype.ext (Matrix.mulVec_injective (funext fun x ↦ ?_))
  rw [coe_soBlock_five, cornerBlockSucc_mulVec]
  change Fin.cons (x 0) (rot (spBlock 1 A).1 *ᵥ Fin.tail x) = real (suBlock 2 (psi A)).1 *ᵥ x
  rw [rot_mulVec, conjLin_apply, coe_spBlock_one, coord_conj, real_mulVec, coe_suBlock_two]
  ext i
  fin_cases i <;>
    simp [quat, toReal, toComplex, blk, psi, psiMat, Fin.sum_univ_three, mulVec, dotProduct,
      Fin.tail] <;> ring

/-! ## `π₄(SO(6)) = 0` -/

theorem psi_one : psi 1 = 1 := by
  refine Subtype.ext ?_
  change psiMat ((1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 0) = 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [psiMat])

/-- On homotopy groups, `Sp(1) → Sp(2) → SO(5) → SO(6)` is `Sp(1) → SU(2) → SU(3) → SO(6)`. -/
theorem map_soBlock_rotSO_spBlock (N : Type) (d : HomotopyGroup N (CompactSp 1) 1) :
    HomotopyGroup.map (soBlock 5) (soBlock_one 5)
        (HomotopyGroup.map (⟨rotSO, isCoveringMap_rotSO.continuous⟩ : C(CompactSp 2, SO 5))
          (map_one rotSO) (HomotopyGroup.map (spBlock 1) (spBlock_one 1) d)) =
      HomotopyGroup.map realSO realSO_one
        (HomotopyGroup.map (suBlock 2) (suBlock_one 2) (HomotopyGroup.map psi psi_one d)) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply,
    HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (ContinuousMap.ext soBlock_rotSO_spBlock) _ _ _

/-- **`π₄(SO(6)) = 0`.** Every class comes from `π₄(Sp(1))` along `Sp(1) → Sp(2) → SO(5) → SO(6)`,
and this composite is `Sp(1) → SU(2) → SU(3) → SO(6)`, which passes through `π₄(SU(3)) = 0`. -/
theorem subsingleton_soPi_six_four : Subsingleton (SOPi 6 4) := by
  suffices h : ∀ a : SOPi 6 4, a = 1 from ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro a
  have key : ∀ y (h : soBlock 5 1 = y),
      Function.Surjective (HomotopyGroup.mapHom (N := Fin 4) (soBlock 5) h) := by
    intro y h; subst h; exact (isNConnected_soBlock 5 4 (by norm_num)).surjective 4 le_rfl 1
  have key' : ∀ y (h : spBlock 1 1 = y),
      Function.Surjective (HomotopyGroup.mapHom (N := Fin 4) (spBlock 1) h) := by
    intro y h; subst h; exact (isNConnected_spBlock 1 4 (by norm_num)).surjective 4 le_rfl 1
  obtain ⟨b, rfl⟩ := key 1 (soBlock_one 5) a
  obtain ⟨c, rfl⟩ := (HomotopyGroup.map_bijective (N := Fin 4) isCoveringMap_rotSO
    (map_one rotSO)).2 b
  obtain ⟨d, rfl⟩ := key' 1 (spBlock_one 1) c
  refine (map_soBlock_rotSO_spBlock (Fin 4) d).trans ?_
  rw [BottMap.subsingleton_suPi_three_four.elim (HomotopyGroup.map (suBlock 2) (suBlock_one 2)
    (HomotopyGroup.map psi psi_one d)) 1, HomotopyGroup.map_one]

/-! ## `π₅(SO(6)) ≅ ℤ` -/

/-- **`π₅(SO(5)) → π₅(SO(6))` is zero**: it passes through `π₅(SU(2)) → π₅(SU(3))`. -/
theorem map_soBlock_five (b : SOPi 5 5) :
    HomotopyGroup.map (N := Fin 5) (soBlock 5) (soBlock_one 5) b = 1 := by
  have key' : ∀ y (h : spBlock 1 1 = y),
      Function.Surjective (HomotopyGroup.mapHom (N := Fin 5) (spBlock 1) h) := by
    intro y h; subst h; exact (isNConnected_spBlock 1 5 (by norm_num)).surjective 5 le_rfl 1
  obtain ⟨c, rfl⟩ := (HomotopyGroup.map_bijective (N := Fin 5) isCoveringMap_rotSO
    (map_one rotSO)).2 b
  obtain ⟨d, rfl⟩ := key' 1 (spBlock_one 1) c
  refine (map_soBlock_rotSO_spBlock (Fin 5) d).trans ?_
  rw [map_suBlock_five, HomotopyGroup.map_one]

/-- Every element of `π₄(SO(5)) ≅ ℤ/2` has order two. -/
theorem mul_self_soPi_five_four (b : SOPi 5 4) : b * b = 1 := by
  obtain ⟨e⟩ := soPi_five_low (i := 4) (by omega) (by omega)
  obtain ⟨e'⟩ := FirstStem.spherePi_three_four
  have h : (e.trans e') (Additive.ofMul b + Additive.ofMul b) = 0 := by
    rw [map_add]; exact CharTwo.add_self_eq_zero _
  exact (e.trans e').injective (h.trans (map_zero _).symm)

/-- TauCeti's block embedding, in the coordinates `Fin (1 + 5)`, is `soBlock 5`. -/
theorem fromBlocksOne_eq_soBlock :
    (⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 5,
        finiteOrthonormalFrame.continuous_fromBlocksOne 5⟩ :
        C(specialOrthogonalGroup (Fin 5) ℝ, specialOrthogonalGroup (Fin (1 + 5)) ℝ)) = soBlock 5 :=
  ContinuousMap.ext fun B ↦ Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- `π₅(SO(5)) → π₅(SO(6))` is zero, on the cubes indexed by `Option (Fin 4)`. -/
theorem map_fromBlocksOne_eq_one
    (c : HomotopyGroup (Option (Fin 4)) (specialOrthogonalGroup (Fin 5) ℝ) 1) :
    HomotopyGroup.map (⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 5,
        finiteOrthonormalFrame.continuous_fromBlocksOne 5⟩ :
        C(specialOrthogonalGroup (Fin 5) ℝ, specialOrthogonalGroup (Fin (1 + 5)) ℝ))
      (map_one (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 5)) c = 1 := by
  rw [HomotopyGroup.map_eq_congrEquiv_symm_comp (M := Option (Fin 4)) (N := Fin 5) _ _
    (finSuccEquiv 4).symm]
  simp only [Function.comp_apply]
  have h := map_soBlock_five (HomotopyGroup.congrEquiv (finSuccEquiv 4).symm c)
  have h' : HomotopyGroup.map (N := Fin 5) (⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 5,
        finiteOrthonormalFrame.continuous_fromBlocksOne 5⟩ :
        C(specialOrthogonalGroup (Fin 5) ℝ, specialOrthogonalGroup (Fin (1 + 5)) ℝ))
      (map_one (SpecialOrthogonalGroup.fromBlocksOne ℝ 1 5))
      (HomotopyGroup.congrEquiv (finSuccEquiv 4).symm c) = 1 := by
    simpa only [fromBlocksOne_eq_soBlock] using h
  rw [h']
  exact (HomotopyGroup.congrMulEquiv (finSuccEquiv 4).symm).symm.map_one

/-- **`π₅(SO(6)) ≅ ℤ`.** In the exact sequence of `SO(5) → SO(6) → S⁵` the map from `π₅(SO(5))` is
zero, so `π₅(SO(6))` embeds in `π₅(S⁵) ≅ ℤ`; the image is the kernel of the boundary map to
`π₄(SO(5))`, in which every element has order two. -/
theorem nonempty_soPi_six_five : Nonempty (Additive (SOPi 6 5) ≃+ ℤ) := by
  let P : HomotopyGroup (Option (Fin 4)) (specialOrthogonalGroup (Fin (1 + 5)) ℝ) 1 →*
      HomotopyGroup (Option (Fin 4)) (sphere (0 : EuclideanSpace ℝ (Fin (1 + 5))) 1)
        (specialOrthogonalSphereMap 5 1) :=
    HomotopyGroup.mapHom ⟨specialOrthogonalSphereMap 5, continuous_specialOrthogonalSphereMap 5⟩ rfl
  have hP : Function.Injective P := by
    refine (injective_iff_map_eq_one P).2 fun d hd ↦ ?_
    obtain ⟨c, rfl⟩ := (mem_range_homotopyGroupMap_fromBlocksOne_iff (n := 5)).2
      (hd.trans HomotopyGroup.mk_const_eq_one.symm)
    exact map_fromBlocksOne_eq_one c
  have hsq : ∀ y, ∃ d, P d = y * y := by
    intro y
    refine (mem_range_homotopyGroupMap_specialOrthogonalSphereMap_iff (n := 5) (N := Fin 4)).2 ?_
    rw [specialOrthogonalSphereBoundary_mul, HomotopyGroup.mk_const_eq_one]
    exact mul_self_soPi_five_four _
  let e5 : Additive (HomotopyGroup (Fin 5) (sphere (0 : EuclideanSpace ℝ (Fin (1 + 5))) 1)
      (specialOrthogonalSphereMap 5 1)) ≃+ ℤ :=
    homotopyGroupSphereAddEquivOfFinrankEq (n := 3) (by rw [finrank_euclideanSpace_fin]) _
  let c5 := (HomotopyGroup.congrMulEquiv (X := sphere (0 : EuclideanSpace ℝ (Fin (1 + 5))) 1)
    (x := specialOrthogonalSphereMap 5 1) (finSuccEquiv 4).symm).toAdditive
  let f : Additive (HomotopyGroup (Option (Fin 4)) (specialOrthogonalGroup (Fin (1 + 5)) ℝ) 1) →+
      ℤ := (e5.toAddMonoidHom.comp c5.toAddMonoidHom).comp P.toAdditive
  have hf : Function.Injective f := e5.injective.comp (c5.injective.comp hP)
  have h2 : ∀ n : ℤ, ∃ a, f a = 2 * n := by
    intro n
    obtain ⟨y, hy⟩ := (e5.surjective.comp c5.surjective) n
    obtain ⟨d, hd⟩ := hsq (Additive.toMul y)
    refine ⟨Additive.ofMul d, ?_⟩
    change e5 (c5 (Additive.ofMul (P d))) = 2 * n
    rw [hd]
    change e5 (c5 (y + y)) = 2 * n
    rw [map_add, map_add, show e5 (c5 y) = n from hy]
    ring
  obtain ⟨g⟩ := nonempty_addEquiv_int_of_two_mul f hf h2
  exact ⟨((HomotopyGroup.congrMulEquiv (X := specialOrthogonalGroup (Fin (1 + 5)) ℝ) (x := 1)
    (finSuccEquiv 4)).toAdditive).trans g⟩

end AtlasOfSpheres.RealSix

namespace AtlasOfSpheres

/-- `π₄(SO(n)) = 0` for `n ≥ 6`. -/
theorem soPi_degree_four {n : ℕ} (hn : 6 ≤ n) : Nonempty (Additive (SOPi n 4) ≃+ Unit) := by
  have h6 : Subsingleton (Additive (SOPi 6 4)) := RealSix.subsingleton_soPi_six_four
  have e6 := AddEquiv.ofBijective _ (stabSO_bijective 6 4 (by norm_num))
  have en := AddEquiv.ofBijective _ (stabSO_bijective n 4 (by omega))
  have : Subsingleton (Additive (SOPi n 4)) := (en.trans e6.symm).toEquiv.subsingleton
  exact ⟨addEquivUnitOfSubsingleton _⟩

end AtlasOfSpheres
