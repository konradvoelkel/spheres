import AtlasOfSpheres.Theory.Groups.JSuspension

/-!
# The suspension commutes with `J`

Step (3) towards `StableJ`. The main result, `sphereSuspensionHom_jHomSucc_eq`, says
`E ∘ Jₙ = Jₙ₊₁ ∘ (A ↦ diag(1, A))` on `πₘ₊₁(SO(n))`, up to the identifications of the indices and
with no sign.

The proof starts from `sphereSuspensionHom_jHomSucc` (`Theory/Groups/JSuspension.lean`):
`E ∘ Jₙ` is `J` of the suspended family `A ↦ σ(A · qₙ, ·)`. Then:

* `familyJ` does not change along a homotopy of families, even though the base loop `R(1)` moves
  (`familyJ_eq_of_homotopy`, through TauCeti's `collar`);
* the suspended family is homotopic to `A ↦ diag(A, 1) · qₙ₊₁` (`suspHomotopy`): both are
  `finitePoint` of homogeneous coordinates, through TauCeti's radial maps (`closedBallToSphere`,
  `diskHomeomorphCube`), and the straight line between the coordinates avoids `0` because they
  make an acute angle (`line_pos`);
* `J` is natural in the group (`familyJ_map`), and `diag(A, 1)` is the conjugate of the block
  embedding `diag(1, A)` by a signed cyclic shift in `SO(n + 1)` (`blockLast`), whose conjugation
  acts trivially on homotopy groups since `SO(n + 1)` is path-connected (`map_conjMap`).
-/

namespace AtlasOfSpheres

open scoped unitInterval Topology Topology.Homotopy
open HomotopyGroup TauCeti

namespace JSuspension

section Transport

variable {N X : Type*} [Fintype N] [TopologicalSpace X]

/-- **Transport along a continuous family.** If `F` is a family of cube maps whose boundary sits at
the start of the paths `G`, all ending at `z₀`, then transporting the member at time `0` along its
path gives the same class as transporting the member at time `1` along its path. The homotopy is
TauCeti's `collar` of the family. -/
theorem homotopyGroupTransport_eq_of_family {z₀ x₀ x₁ : X} (F : C(I × (I^N), X)) (G : C(I × I, X))
    (hFG : ∀ s, ∀ v ∈ Cube.boundary N, F (s, v) = G (s, 0)) (hG : ∀ s, G (s, 1) = z₀)
    (γ₀ : Path x₀ z₀) (γ₁ : Path x₁ z₀) (f₀ : Ω^ N X x₀) (f₁ : Ω^ N X x₁)
    (hf₀ : ∀ v, F (0, v) = f₀ v) (hf₁ : ∀ v, F (1, v) = f₁ v)
    (hγ₀ : ∀ t, G (0, t) = γ₀ t) (hγ₁ : ∀ t, G (1, t) = γ₁ t) :
    homotopyGroupTransport γ₀ (⟦f₀⟧ : HomotopyGroup N X x₀) = homotopyGroupTransport γ₁ ⟦f₁⟧ := by
  rw [homotopyGroupTransport_mk, homotopyGroupTransport_mk]
  refine Quotient.sound ⟨⟨⟨collar ⟨fun _ ↦ 1 / 2, continuous_const⟩ F G (fun _ ↦ le_rfl) hFG,
    fun v ↦ ?_, fun v ↦ ?_⟩, fun s v hv ↦ ?_⟩⟩
  · rw [ContinuousMap.toFun_eq_coe, collar_apply]
    change _ = GenLoop.transport γ₀ f₀ v
    rw [GenLoop.transport_apply_eq]
    norm_num [hf₀, hγ₀]
  · rw [ContinuousMap.toFun_eq_coe, collar_apply]
    change _ = GenLoop.transport γ₁ f₁ v
    rw [GenLoop.transport_apply_eq]
    norm_num [hf₁, hγ₁]
  · have hu : cubeRadius v = 1 := (cubeRadius_eq_one_iff v).2 hv
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.coe_mk]
    rw [collar_apply, hu, (GenLoop.transport γ₀ f₀).property v hv]
    norm_num [Set.projIcc_right, hG]

end Transport

section Families

variable {N X : Type*} [DecidableEq N] [TopologicalSpace X] {x : X}

/-- The translation `(q, f) ↦ f · q⁻¹` of `jHomSucc`, continuous in both loops. -/
noncomputable def translateLoop₂ (j : N) : C(GenLoop N X x × GenLoop N X x, GenLoop N X x) where
  toFun p := translateLoop j p.1 p.2
  continuous_toFun := (GenLoop.continuous_fromLoop j).comp (Path.continuous_trans.comp
    (((GenLoop.continuous_toLoop j).comp continuous_snd).prodMk
      (Path.continuous_symm.comp ((GenLoop.continuous_toLoop j).comp continuous_fst))))

/-- The path `translatePath j q`, continuous in `q` and the time. -/
noncomputable def translatePath₂ (j : N) : C(GenLoop N X x × I, GenLoop N X x) where
  toFun p := translatePath j p.1 p.2
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine Continuous.congr (f := fun p : (GenLoop N X x × I) × (N → I) ↦
        (p.1.1 : C(N → I, X)) (Cube.insertAt j
          (⟨Path.Homotopy.reflTransSymmAux (σ p.1.2, p.2 j),
            Path.Homotopy.reflTransSymmAux_mem_I _⟩, (Cube.splitAt j p.2).2))) ?_ fun p ↦ ?_
    · exact continuous_eval.comp ((continuous_subtypeVal.comp
        (continuous_fst.comp continuous_fst)).prodMk ((Cube.insertAt j).continuous.comp
          (Continuous.prodMk (Continuous.subtype_mk (Path.Homotopy.continuous_reflTransSymmAux.comp
            ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).prodMk
              ((continuous_apply j).comp continuous_snd))) _)
            (continuous_snd.comp ((Cube.splitAt j).continuous.comp continuous_snd)))))
    · change _ = translatePath j p.1.1 p.1.2 p.2
      rw [translatePath_apply]
      rfl

end Families

/-- **`J` of homotopic families agree**: along a homotopy `H` from `R₀` to `R₁`, the base loop
`H(s, 1)` moves, and the whole construction moves with it
(`homotopyGroupTransport_eq_of_family`). -/
theorem familyJ_eq_of_homotopy {l k m : ℕ} (hk : 0 < k)
    {R₀ R₁ : C(SO l, GenLoop (Fin k) (Sphere k) (Sphere.pt k))} (H : R₀.Homotopy R₁)
    (a : SOPi l (m + 1)) : familyJ l k m hk R₀ a = familyJ l k m hk R₁ a := by
  induction a using Quotient.inductionOn with
  | h α =>
  let j : Fin k := ⟨0, hk⟩
  let Q : C(I, GenLoop (Fin k) (Sphere k) (Sphere.pt k)) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I 1))
  let F : C(I × (Fin (m + 1) → I), GenLoop (Fin k) (Sphere k) (Sphere.pt k)) :=
    (translateLoop₂ j).comp ((Q.comp ContinuousMap.fst).prodMk
      (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap α.val)))
  let G : C(I × I, GenLoop (Fin k) (Sphere k) (Sphere.pt k)) :=
    (translatePath₂ j).comp (Q.prodMap (ContinuousMap.id I))
  refine congrArg (piGenLoopMulEquiv ⟨Sphere k, Sphere.pt k⟩ k m)
    (homotopyGroupTransport_eq_of_family F G (fun s v hv ↦ ?_)
      (fun s ↦ (translatePath j (Q s)).target)
      (translatePath j (R₀ 1)) (translatePath j (R₁ 1))
      (GenLoop.map (translateLoop j (R₀ 1)) rfl (GenLoop.map R₀ rfl α))
      (GenLoop.map (translateLoop j (R₁ 1)) rfl (GenLoop.map R₁ rfl α))
      (fun v ↦ ?_) (fun v ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_))
  · change translateLoop j (Q s) (H (s, α v)) = translatePath j (Q s) 0
    rw [show α v = 1 from α.property v hv, Path.source]
    rfl
  · change translateLoop j (H (0, 1)) (H (0, α v)) = translateLoop j (R₀ 1) (R₀ (α v))
    rw [H.apply_zero, H.apply_zero]
  · change translateLoop j (H (1, 1)) (H (1, α v)) = translateLoop j (R₁ 1) (R₁ (α v))
    rw [H.apply_one, H.apply_one]
  · change translatePath j (H (0, 1)) t = translatePath j (R₀ 1) t
    rw [H.apply_zero]
  · change translatePath j (H (1, 1)) t = translatePath j (R₁ 1) t
    rw [H.apply_one]

/-- **`J` is natural in the group**: `J` of a family `R` on the image of `a` under a map of groups
`φ` is `J` of the family `R ∘ φ` on `a`. -/
theorem familyJ_map {l l' k m : ℕ} (hk : 0 < k)
    (R : C(SO l', GenLoop (Fin k) (Sphere k) (Sphere.pt k))) (φ : C(SO l, SO l')) (hφ : φ 1 = 1)
    (a : SOPi l (m + 1)) :
    familyJ l' k m hk R (HomotopyGroup.map φ hφ a) = familyJ l k m hk (R.comp φ) a := by
  induction a using Quotient.inductionOn with
  | h α =>
  let j : Fin k := ⟨0, hk⟩
  refine congrArg (piGenLoopMulEquiv ⟨Sphere k, Sphere.pt k⟩ k m)
    (homotopyGroupTransport_congr_of_eq ?_ (translatePath j (R 1)) (translatePath j (R (φ 1)))
      (fun t ↦ ?_)
      (GenLoop.map (translateLoop j (R 1)) rfl (GenLoop.map R rfl (GenLoop.map φ hφ α)))
      (GenLoop.map (translateLoop j (R (φ 1))) rfl (GenLoop.map (R.comp φ) rfl α)) fun s ↦ ?_)
  · show translateLoop j (R 1) (R 1) = translateLoop j (R (φ 1)) (R (φ 1))
    rw [hφ]
  · show translatePath j (R 1) t = translatePath j (R (φ 1)) t
    rw [hφ]
  · change translateLoop j (R 1) (R (φ (α s))) = translateLoop j (R (φ 1)) (R (φ (α s)))
    rw [hφ]

/-- Conjugation by `P` on `SO(n)`. -/
noncomputable def conjMap {n : ℕ} (P : SO n) : C(SO n, SO n) where
  toFun A := P * A * P⁻¹
  continuous_toFun := by fun_prop

/-- **Conjugation acts trivially on the homotopy groups of `SO(n)`**: `SO(n)` is path-connected,
so conjugation by `P` is homotopic to the identity relative to `1`. -/
theorem map_conjMap {n m : ℕ} (P : SO n) (a : SOPi n (m + 1)) :
    HomotopyGroup.map (conjMap P) (by simp [conjMap]) a = a := by
  let γ := PathConnectedSpace.somePath P 1
  have H : (conjMap P).HomotopicRel (ContinuousMap.id (SO n)) {1} :=
    ⟨⟨⟨⟨fun p ↦ γ p.1 * p.2 * (γ p.1)⁻¹, by fun_prop⟩, fun A ↦ by simp [γ, conjMap],
      fun A ↦ by simp [γ]⟩, fun t A hA ↦ by
        rw [Set.mem_singleton_iff] at hA
        subst hA
        simp [conjMap]⟩⟩
  rw [map_eq_of_homotopicRel _ (Set.mem_singleton 1) H]
  induction a using Quotient.inductionOn with
  | h α => rfl

/-! ### Homogeneous coordinates and the radial maps of TauCeti -/

section Geometry

open Metric Matrix

variable {n : ℕ}

/-- Homogeneous coordinates: scaling `(v : b)` by `c ≠ 0` gives the same point. -/
theorem finitePoint_smul {v : Fin n → ℝ} {b : ℝ} (h : 0 < v ⬝ᵥ v + b ^ 2) {c : ℝ} (hc : c ≠ 0)
    (h' : 0 < (c • v) ⬝ᵥ (c • v) + (c * b) ^ 2) :
    finitePoint (c • v) (c * b) h' = finitePoint v b h := by
  have hd : (c • v) ⬝ᵥ (c • v) + (c * b) ^ 2 = c ^ 2 * (v ⬝ᵥ v + b ^ 2) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  apply Subtype.ext
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp only [finitePoint, PiLp.toLp_apply, Fin.snoc_last, hd]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
  · simp only [finitePoint, PiLp.toLp_apply, Fin.snoc_castSucc, hd, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- **TauCeti's `closedBallToSphere` in homogeneous coordinates**: `x ↦ (x : √(1 - ‖x‖²))`. -/
theorem closedBallToSphere_eq_finitePoint (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h : 0 < WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) ⬝ᵥ
      WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) +
        √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ 2) :
    closedBallToSphere n x = finitePoint (WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)))
      (√(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) h := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
  have hn : WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) ⬝ᵥ WithLp.ofLp (x : EuclideanSpace ℝ (Fin n))
      = ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hs : √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ 2 =
      1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))])
  apply Subtype.ext
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · rw [closedBallToSphere_apply_last]
    simp only [finitePoint, PiLp.toLp_apply, Fin.snoc_last, hn, hs]
    ring
  · rw [closedBallToSphere_apply_castSucc]
    simp only [finitePoint, PiLp.toLp_apply, Fin.snoc_castSucc, hn, hs]
    ring_nf

/-- TauCeti's homeomorphism of the disk with the cube is radial: the centred coordinates of the
image are a nonnegative multiple of the point. -/
theorem centred_diskHomeomorphCube (w : TopCat.disk.{0} n) :
    ∃ c : ℝ, 0 ≤ c ∧ centred (diskHomeomorphCube n w) =
      c • WithLp.ofLp ((w : ULift (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :
        EuclideanSpace ℝ (Fin n)) := by
  refine ⟨gauge ((EuclideanSpace.equiv (Fin n) ℝ) '' closedBall 0 1)
      ((EuclideanSpace.equiv (Fin n) ℝ) (w.down : EuclideanSpace ℝ (Fin n))) /
    gauge (closedBall 0 1) ((EuclideanSpace.equiv (Fin n) ℝ) (w.down : EuclideanSpace ℝ (Fin n))),
    div_nonneg (gauge_nonneg _) (gauge_nonneg _), ?_⟩
  funext i
  simp only [centred, diskHomeomorphCube_apply, coe_cubeHomeomorphClosedBall_symm_apply,
    coe_diskHomeomorphClosedBall_apply, ContinuousLinearEquiv.unitBallHomeomorph_apply,
    gaugeRescale_def, Pi.smul_apply, smul_eq_mul, PiLp.continuousLinearEquiv_apply]
  ring_nf

/-- The inverse is radial too: the point of the disk is a nonnegative multiple of the centred
coordinates. -/
theorem diskHomeomorphCube_symm_eq (y : Fin n → I) :
    ∃ c : ℝ, 0 ≤ c ∧ WithLp.ofLp (((diskHomeomorphCube.{0} n).symm y).down :
        EuclideanSpace ℝ (Fin n)) = c • centred y := by
  set x := WithLp.ofLp (((diskHomeomorphCube.{0} n).symm y).down : EuclideanSpace ℝ (Fin n))
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, by rw [hx, zero_smul]⟩
  obtain ⟨c, hc, h⟩ := centred_diskHomeomorphCube ((diskHomeomorphCube.{0} n).symm y)
  rw [Homeomorph.apply_symm_apply] at h
  rcases hc.lt_or_eq with hc | hc
  · exact ⟨c⁻¹, inv_nonneg.2 hc.le, by rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  · exfalso
    subst hc
    rw [zero_smul] at h
    let w₀ : TopCat.disk.{0} n := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
    obtain ⟨c₀, -, h₀⟩ := centred_diskHomeomorphCube w₀
    have h₀' : centred (diskHomeomorphCube n w₀) = centred y := by
      rw [h₀, h]; simp [w₀]
    have hy : diskHomeomorphCube n w₀ = y := by
      funext i; apply Subtype.ext
      have := congrFun h₀' i
      simp only [centred] at this
      linarith
    apply hx
    simp only [x, ← hy]
    rw [Homeomorph.symm_apply_apply]
    rfl

/-! ### The block embedding `A ↦ diag(A, 1)` -/

/-- The sign `(-1)ⁿ` that makes the cyclic shift a rotation. -/
def shiftSign (n : ℕ) : ℝ := (-1) ^ n

/-- The matrix `(v, r) ↦ ((-1)ⁿ r, v)`: the cyclic shift of coordinates, with a sign. -/
noncomputable def shiftMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal (Fin.cons (shiftSign n) 1) * Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm

/-- The shift sends `(v, r)` to `((-1)ⁿ r, v)`. -/
theorem shiftMatrix_mulVec (v : Fin n → ℝ) (r : ℝ) :
    shiftMatrix n *ᵥ Fin.snoc v r = Fin.cons (shiftSign n * r) v := by
  have h0 : (finRotate (n + 1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).2 (finRotate_last).symm
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [shiftMatrix, ← mulVec_mulVec, mulVec_diagonal, PEquiv.toMatrix_toPEquiv_mulVec, h0]
  · simp [shiftMatrix, ← mulVec_mulVec, mulVec_diagonal, PEquiv.toMatrix_toPEquiv_mulVec]

/-- The shift is a rotation: orthogonal, of determinant `(-1)ⁿ · (-1)ⁿ = 1`. -/
theorem shiftMatrix_mem : shiftMatrix n ∈ specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · have hD : diagonal (Fin.cons (shiftSign n) 1 : Fin (n + 1) → ℝ) *
        diagonal (Fin.cons (shiftSign n) 1) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [shiftSign, ← mul_pow]
      · simp
    rw [shiftMatrix, transpose_mul, transpose_permMatrix, diagonal_transpose, mul_assoc,
      ← mul_assoc (Equiv.Perm.permMatrix ℝ _), ← permMatrix_mul, inv_mul_cancel]
    simpa using hD
  · rw [shiftMatrix, det_mul, det_diagonal, det_permutation, Equiv.Perm.sign_symm, sign_finRotate]
    simp [Fin.prod_univ_succ, shiftSign, ← mul_pow]

/-- `diag(1, A) · (x, v) = (x, A v)`. -/
theorem cornerBlockSucc_one_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) (v : Fin n → ℝ) :
    cornerBlockSucc 1 A *ᵥ Fin.cons x v = Fin.cons x (A *ᵥ v) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [cornerBlockSucc_def, mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [cornerBlockSucc_def, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The shift as an element of `SO(n + 1)`. -/
noncomputable def shiftSO (n : ℕ) : SO (n + 1) := ⟨shiftMatrix n, shiftMatrix_mem⟩

/-- The block embedding with the `1` in the last corner, `A ↦ diag(A, 1)`: the conjugate of
`soBlock` by the shift. -/
noncomputable def blockLast (n : ℕ) : C(SO n, SO (n + 1)) :=
  (conjMap (shiftSO n)⁻¹).comp (soBlock n)

/-- `diag(1, 1)` is `1`. -/
theorem blockLast_one : blockLast n 1 = 1 := by
  simp [blockLast, conjMap, specialUnitaryBlock_one]

/-- `diag(A, 1)` sends `(v, r)` to `(A v, r)`. -/
theorem blockLast_mulVec (A : SO n) (v : Fin n → ℝ) (r : ℝ) :
    (blockLast n A).val *ᵥ Fin.snoc v r = Fin.snoc (A.val *ᵥ v) r := by
  have hinv : ((shiftSO n)⁻¹ : SO (n + 1)).val * shiftMatrix n = 1 := by
    rw [show ((shiftSO n)⁻¹ : SO (n + 1)).val * shiftMatrix n = ((shiftSO n)⁻¹ * shiftSO n).val
      from rfl, inv_mul_cancel]
    rfl
  have e : (blockLast n A).val =
      ((shiftSO n)⁻¹ : SO (n + 1)).val * (cornerBlockSucc 1 A.val * shiftMatrix n) := by
    rw [← mul_assoc]; rfl
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, shiftMatrix_mulVec, cornerBlockSucc_one_mulVec,
    ← shiftMatrix_mulVec, mulVec_mulVec, hinv, one_mulVec]

end Geometry

/-! ### The suspended family is homotopic to the family one dimension up -/

section Suspension

open Metric Matrix

variable {n : ℕ}

/-- `finitePoint` is continuous in its homogeneous coordinates. -/
theorem continuous_finitePoint {X : Type*} [TopologicalSpace X] {v : X → Fin n → ℝ} {b : X → ℝ}
    (hv : Continuous v) (hb : Continuous b) (h : ∀ x, 0 < v x ⬝ᵥ v x + b x ^ 2) :
    Continuous fun x ↦ finitePoint (v x) (b x) (h x) := by
  have hd := (hv.dotProduct hv).add (hb.pow 2)
  have hd0 (x : X) := (h x).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)) _
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp only [Fin.snoc_last]
    exact ((hv.dotProduct hv).sub (hb.pow 2)).div hd hd0
  · simp only [Fin.snoc_castSucc]
    exact ((continuous_const.mul hb).mul ((continuous_apply j).comp hv)).div hd hd0

/-- `finitePoint` depends only on the coordinates, not on the proof that they are not both `0`. -/
theorem finitePoint_congr {v v' : Fin n → ℝ} {b b' : ℝ} (h : 0 < v ⬝ᵥ v + b ^ 2)
    (h' : 0 < v' ⬝ᵥ v' + b' ^ 2) (hv : v = v') (hb : b = b') :
    finitePoint v b h = finitePoint v' b' h' := by
  subst hv hb; rfl

/-- The bump `∏ⱼ 4 sⱼ (1 - sⱼ)` is nonnegative on the cube. -/
theorem bump_nonneg (s : Fin n → I) : 0 ≤ bump s :=
  Finset.prod_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (by norm_num) (s j).property.1) (sub_nonneg.2 (s j).property.2)

/-- The bump is continuous. -/
theorem continuous_bump : Continuous (bump : (Fin n → I) → ℝ) := by
  unfold bump; fun_prop

/-- The centred coordinates `2 s - 1` are continuous. -/
theorem continuous_centred : Continuous (centred : (Fin n → I) → Fin n → ℝ) :=
  continuous_pi fun j ↦ by unfold centred; fun_prop

/-- The centred coordinates of `(y, t)` are those of `y` followed by `2 t - 1`. -/
theorem centred_snoc (y : Fin n → I) (t : I) :
    centred (Fin.snoc y t : Fin (n + 1) → I) = Fin.snoc (centred y) (2 * (t : ℝ) - 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [centred]

/-- The dot product of `(v, r)` and `(w, s)` is `v ⬝ w + r s`. -/
theorem snoc_dotProduct_snoc (v w : Fin n → ℝ) (r s : ℝ) :
    (Fin.snoc v r : Fin (n + 1) → ℝ) ⬝ᵥ Fin.snoc w s = v ⬝ᵥ w + r * s := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- The dot product of a point of a Euclidean space with itself is its squared norm. -/
theorem ofLp_dotProduct_self (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

/-- The length `√(|c|² + b²)` of the homogeneous coordinates of `rotateCollapse`. -/
noncomputable def hlen (s : Fin n → I) : ℝ := √(centred s ⬝ᵥ centred s + bump s ^ 2)

/-- The length of the homogeneous coordinates of `rotateCollapse` is positive. -/
theorem hlen_pos (s : Fin n → I) : 0 < hlen s :=
  Real.sqrt_pos.2 (dotProduct_self_add_bump_pos s)

/-- The point of the disk whose image under `closedBallToSphere` is `A · q(s)`. -/
noncomputable def diskPt (n : ℕ) : C(SO n × (Fin n → I), TopCat.disk.{0} n) where
  toFun p := ⟨⟨WithLp.toLp 2 ((hlen p.2)⁻¹ • (p.1.val *ᵥ centred p.2)), by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← ofLp_dotProduct_self]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_rotate]
    have h := dotProduct_self_add_bump_pos p.2
    have hl : hlen p.2 ^ 2 = centred p.2 ⬝ᵥ centred p.2 + bump p.2 ^ 2 :=
      Real.sq_sqrt h.le
    rw [← mul_assoc, ← sq, inv_pow, hl, inv_mul_le_iff₀ h]
    nlinarith [sq_nonneg (bump p.2)]⟩⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _)
    have hc := continuous_centred.comp (continuous_snd (X := SO n) (Y := Fin n → I))
    refine (Continuous.inv₀ (Real.continuous_sqrt.comp ((hc.dotProduct hc).add
      ((continuous_bump.comp continuous_snd).pow 2))) fun p ↦ (hlen_pos p.2).ne').smul
      ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec hc)

/-- TauCeti's `cubeToSphere`, read on the disk, is `closedBallToSphere`. -/
theorem cubeToSphere_diskHomeomorphCube (w : TopCat.disk.{0} n) :
    cubeToSphere n (diskHomeomorphCube n w) = closedBallToSphere n w.down := by
  change closedBallToSphere n (Homeomorph.ulift ((diskHomeomorphCube n).symm
    (diskHomeomorphCube n w))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The homogeneous coordinates `(x : √(1 - ‖x‖²))` of a point of the closed ball are not both
`0`. -/
theorem closedBall_pos (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) ⬝ᵥ WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) +
      √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ 2 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
  rw [ofLp_dotProduct_self,
    Real.sq_sqrt (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))])]
  norm_num

/-- `A · q(s)` is `cubeToSphere` of the cube point of `diskPt (A, s)`. -/
theorem rotateCollapse_eq (A : SO n) (s : Fin n → I) :
    rotateCollapse n (A, s) = cubeToSphere n (diskHomeomorphCube n (diskPt n (A, s))) := by
  rw [cubeToSphere_diskHomeomorphCube, closedBallToSphere_eq_finitePoint _ (closedBall_pos _)]
  have hpos := dotProduct_self_add_bump_pos s
  have hl : hlen s ^ 2 = centred s ⬝ᵥ centred s + bump s ^ 2 := Real.sq_sqrt hpos.le
  have hc : (hlen s)⁻¹ ≠ 0 := inv_ne_zero (hlen_pos s).ne'
  have hr := rotate_pos A s
  have hN : (hlen s)⁻¹ ^ 2 * (centred s ⬝ᵥ centred s + bump s ^ 2) = 1 := by
    rw [← hl, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hlen_pos s).ne')]
  change finitePoint (A.val *ᵥ centred s) (bump s) hr = _
  rw [← finitePoint_smul hr hc ?_]
  · refine finitePoint_congr _ _ rfl ?_
    change _ = √(1 - ‖WithLp.toLp 2 ((hlen s)⁻¹ • (A.val *ᵥ centred s))‖ ^ 2)
    rw [← ofLp_dotProduct_self, WithLp.ofLp_toLp, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_rotate, ← mul_assoc, ← sq,
      show 1 - (hlen s)⁻¹ ^ 2 * (centred s ⬝ᵥ centred s) = ((hlen s)⁻¹ * bump s) ^ 2 by
        rw [mul_pow]; linarith,
      Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (hlen_pos s).le) (bump_nonneg s))]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_pow]
    nlinarith [sq_nonneg (hlen s)⁻¹, pow_pos (inv_pos.2 (hlen_pos s)) 2]

/-- The homogeneous coordinates `(x : √(1 - ‖x‖²))` of a point of the closed ball are a unit
vector. -/
theorem closedBall_eq_one (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) ⬝ᵥ WithLp.ofLp (x : EuclideanSpace ℝ (Fin n)) +
      √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ 2 = 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
  rw [ofLp_dotProduct_self,
    Real.sq_sqrt (by nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))])]
  ring

/-- A dot product of a real vector with itself is nonnegative. -/
theorem dotProduct_self_nonneg' (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- The straight line between two homogeneous coordinates `(W : β₀)` and `(V : β₁)` stays away from
`0` if the first is a unit vector, the second is not `0`, and they make an acute angle. -/
theorem line_pos {m : ℕ} {W V : Fin m → ℝ} {β₀ β₁ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : W ⬝ᵥ W + β₀ ^ 2 = 1) (h2 : 0 < V ⬝ᵥ V + β₁ ^ 2) (h3 : 0 ≤ W ⬝ᵥ V)
    (h4 : 0 ≤ β₀) (h5 : 0 ≤ β₁) :
    0 < (a • W + b • V) ⬝ᵥ (a • W + b • V) + (a * β₀ + b * β₁) ^ 2 := by
  have e : (a • W + b • V) ⬝ᵥ (a • W + b • V) + (a * β₀ + b * β₁) ^ 2 =
      a ^ 2 * (W ⬝ᵥ W + β₀ ^ 2) + b ^ 2 * (V ⬝ᵥ V + β₁ ^ 2) + 2 * a * b * (W ⬝ᵥ V + β₀ * β₁) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm V W]
    ring
  rw [e, h1]
  have h6 : 0 ≤ 2 * a * b * (W ⬝ᵥ V + β₀ * β₁) := by positivity
  rcases ha.lt_or_eq with ha | ha
  · nlinarith [mul_nonneg (sq_nonneg b) h2.le]
  · subst ha
    have : b = 1 := by linarith
    subst this
    nlinarith

variable (n) in
/-- The point of the disk `𝔻ⁿ⁺¹` whose image under `closedBallToSphere` is `σ(A · q(u'), t)`. -/
noncomputable def suspDiskPt : C(SO n × (Fin (n + 1) → I), TopCat.disk.{0} (n + 1)) where
  toFun p := (diskHomeomorphCube (n + 1)).symm
    (Fin.snoc (diskHomeomorphCube n (diskPt n (p.1, Fin.init p.2))) (p.2 (Fin.last n)))
  continuous_toFun := by
    have hi : Continuous fun p : SO n × (Fin (n + 1) → I) ↦ (Fin.init p.2 : Fin n → I) :=
      continuous_pi fun i ↦ (continuous_apply _).comp continuous_snd
    exact (diskHomeomorphCube (n + 1)).symm.continuous.comp (Continuous.finSnoc
      ((diskHomeomorphCube n).continuous.comp ((diskPt n).continuous.comp
        (continuous_fst.prodMk hi))) ((continuous_apply _).comp continuous_snd))

/-- `σ(A · qₙ(init u), u last)` is `closedBallToSphere` of `suspDiskPt (A, u)`. -/
theorem suspLoop_rotateLoop_apply [NeZero n] (A : SO n) (u : Fin (n + 1) → I) :
    suspLoop n (rotateLoop n A) u = closedBallToSphere (n + 1) (suspDiskPt n (A, u)).down := by
  rw [suspLoop_apply]
  change sphereSuspensionMap n (rotateCollapse n (A, Fin.init u), u (Fin.last n)) =
    closedBallToSphere (n + 1) ((diskHomeomorphCube (n + 1)).symm _).down
  rw [rotateCollapse_eq, sphereSuspensionMap_cubeToSphere, ← cubeToSphere_diskHomeomorphCube,
    Homeomorph.apply_symm_apply]

/-- The centred coordinates of `u` are those of `init u` followed by `2 (u last) - 1`. -/
theorem centred_eq_snoc (u : Fin (n + 1) → I) :
    centred u = Fin.snoc (centred (Fin.init u)) (2 * (u (Fin.last n) : ℝ) - 1) := by
  conv_lhs => rw [← Fin.snoc_init_self u]
  exact centred_snoc _ _

/-- The two homogeneous vectors of the homotopy make an acute angle: their dot product is `≥ 0`. -/
theorem suspDiskPt_dotProduct_nonneg (A : SO n) (u : Fin (n + 1) → I) :
    0 ≤ WithLp.ofLp ((suspDiskPt n (A, u)).down : EuclideanSpace ℝ (Fin (n + 1))) ⬝ᵥ
      ((blockLast n A).val *ᵥ centred u) := by
  obtain ⟨μ, hμ, hW⟩ := diskHomeomorphCube_symm_eq
    (Fin.snoc (diskHomeomorphCube n (diskPt n (A, Fin.init u))) (u (Fin.last n)))
  obtain ⟨ν, hν, hy⟩ := centred_diskHomeomorphCube (diskPt n (A, Fin.init u))
  have hx : WithLp.ofLp ((diskPt n (A, Fin.init u)).down : EuclideanSpace ℝ (Fin n)) =
      (hlen (Fin.init u))⁻¹ • (A.val *ᵥ centred (Fin.init u)) := rfl
  change 0 ≤ WithLp.ofLp ((((diskHomeomorphCube (n + 1)).symm (Fin.snoc
    (diskHomeomorphCube n (diskPt n (A, Fin.init u))) (u (Fin.last n)))).down :
      EuclideanSpace ℝ (Fin (n + 1)))) ⬝ᵥ _
  rw [hW, centred_snoc, hy, hx, centred_eq_snoc, blockLast_mulVec, smul_dotProduct,
    snoc_dotProduct_snoc, smul_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact mul_nonneg hμ (add_nonneg (mul_nonneg (mul_nonneg hν
    (inv_nonneg.2 (hlen_pos _).le)) (dotProduct_self_nonneg' _)) (mul_self_nonneg _))

/-- The vector of the homogeneous coordinates of `σ(A · qₙ(u'), t)`. -/
noncomputable def suspVec (p : SO n × (Fin (n + 1) → I)) : Fin (n + 1) → ℝ :=
  WithLp.ofLp ((suspDiskPt n p).down : EuclideanSpace ℝ (Fin (n + 1)))

/-- The last homogeneous coordinate of `σ(A · qₙ(u'), t)`. -/
noncomputable def suspHt (p : SO n × (Fin (n + 1) → I)) : ℝ :=
  √(1 - ‖((suspDiskPt n p).down : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2)

/-- The point of the disk of `σ(A · qₙ(u'), t)` is continuous in `(A, u)`. -/
theorem continuous_suspDown : Continuous fun p : SO n × (Fin (n + 1) → I) ↦
    ((suspDiskPt n p).down : EuclideanSpace ℝ (Fin (n + 1))) :=
  continuous_subtypeVal.comp (continuous_uliftDown.comp (suspDiskPt n).continuous)

/-- The straight line of `suspLine` avoids `0` (`line_pos`). -/
theorem suspLine_pos (q : (I × SO n) × (Fin (n + 1) → I)) :
    0 < ((1 - (q.1.1 : ℝ)) • suspVec (q.1.2, q.2) +
        (q.1.1 : ℝ) • ((blockLast n q.1.2).val *ᵥ centred q.2)) ⬝ᵥ
      ((1 - (q.1.1 : ℝ)) • suspVec (q.1.2, q.2) +
        (q.1.1 : ℝ) • ((blockLast n q.1.2).val *ᵥ centred q.2)) +
      ((1 - (q.1.1 : ℝ)) * suspHt (q.1.2, q.2) + (q.1.1 : ℝ) * bump q.2) ^ 2 :=
  line_pos (sub_nonneg.2 q.1.1.property.2) q.1.1.property.1 (by ring) (closedBall_eq_one _)
    (rotate_pos _ _) (suspDiskPt_dotProduct_nonneg _ _) (Real.sqrt_nonneg _) (bump_nonneg _)

variable (n) in
/-- The straight line, in homogeneous coordinates, from `σ(A · qₙ, ·)` to `diag(A, 1) · qₙ₊₁`. -/
noncomputable def suspLine : C((I × SO n) × (Fin (n + 1) → I), Sphere (n + 1)) where
  toFun q := finitePoint _ _ (suspLine_pos q)
  continuous_toFun := by
    have hs : Continuous fun q : (I × SO n) × (Fin (n + 1) → I) ↦ (q.1.1 : ℝ) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
    have hp : Continuous fun q : (I × SO n) × (Fin (n + 1) → I) ↦ (q.1.2, q.2) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    have hv : Continuous fun q : (I × SO n) × (Fin (n + 1) → I) ↦
        (blockLast n q.1.2).val *ᵥ centred q.2 :=
      (continuous_subtypeVal.comp ((blockLast n).continuous.comp
        (continuous_snd.comp continuous_fst))).matrix_mulVec
        (continuous_centred.comp continuous_snd)
    have hW : Continuous fun q : (I × SO n) × (Fin (n + 1) → I) ↦ suspVec (q.1.2, q.2) :=
      (PiLp.continuous_ofLp 2 _).comp (continuous_suspDown.comp hp)
    have hB : Continuous fun q : (I × SO n) × (Fin (n + 1) → I) ↦ suspHt (q.1.2, q.2) :=
      Real.continuous_sqrt.comp (continuous_const.sub ((continuous_suspDown.comp hp).norm.pow 2))
    exact continuous_finitePoint (((continuous_const.sub hs).smul hW).add (hs.smul hv))
      (((continuous_const.sub hs).mul hB).add (hs.mul (continuous_bump.comp continuous_snd))) _

variable (n) in
/-- **The suspension of `A ↦ A · qₙ` is homotopic to `A ↦ diag(A, 1) · qₙ₊₁`.** -/
noncomputable def suspHomotopy [NeZero n] :
    ((suspLoop n).comp (rotateLoop n)).Homotopy ((rotateLoop (n + 1)).comp (blockLast n)) where
  toFun q := ⟨(suspLine n).curry q, fun u hu ↦ by
    have h0 : ‖((suspDiskPt n (q.2, u)).down : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
      have h : suspLoop n (rotateLoop n q.2) u = Sphere.pt (n + 1) :=
        (suspLoop n (rotateLoop n q.2)).property u hu
      rw [suspLoop_rotateLoop_apply] at h
      exact closedBallToSphere_eq_sphereNorthPole_iff.1 h
    change finitePoint _ _ (suspLine_pos (q, u)) = _
    refine finitePoint_zero _ ?_
    rw [suspHt, h0, bump_eq_zero hu]
    norm_num⟩
  continuous_toFun := Continuous.subtype_mk (suspLine n).curry.continuous _
  map_zero_left A := by
    refine Subtype.ext (ContinuousMap.ext fun u ↦ ?_)
    change finitePoint _ _ (suspLine_pos ((0, A), u)) = suspLoop n (rotateLoop n A) u
    rw [suspLoop_rotateLoop_apply, closedBallToSphere_eq_finitePoint _ (closedBall_pos _)]
    exact finitePoint_congr _ _ (by simp [suspVec]) (by simp [suspHt])
  map_one_left A := by
    refine Subtype.ext (ContinuousMap.ext fun u ↦ ?_)
    change finitePoint _ _ (suspLine_pos ((1, A), u)) =
      finitePoint ((blockLast n A).val *ᵥ centred u) (bump u) (rotate_pos _ _)
    exact finitePoint_congr _ _ (by simp) (by simp)

/-- `J` of the suspended family is `J` one dimension up, after the block embedding. -/
theorem familyJ_suspLoop [NeZero n] (m : ℕ) (a : SOPi n (m + 1)) :
    familyJ n (n + 1) m (Nat.succ_pos n) ((suspLoop n).comp (rotateLoop n)) a =
      jHomSucc (n + 1) m (Nat.succ_pos n)
        (HomotopyGroup.map (soBlock n) (specialUnitaryBlock_one ℝ n) a) := by
  rw [familyJ_eq_of_homotopy _ (suspHomotopy n) a, ← familyJ_map _ _ (blockLast n) blockLast_one a,
    jHomSucc_eq_familyJ]
  congr 1
  exact ((map_comp_apply (conjMap (shiftSO n)⁻¹) (by simp [conjMap]) (soBlock n)
    (specialUnitaryBlock_one ℝ n) a).symm.trans (map_conjMap _ _) :)

/-- **The suspension commutes with `J`**: `E ∘ Jₙ = Jₙ₊₁ ∘ (A ↦ diag(1, A))`, up to the
identifications of the indices, with no sign. -/
theorem sphereSuspensionHom_jHomSucc_eq (n m : ℕ) [NeZero n] (hn : 0 < n) (a : SOPi n (m + 1)) :
    sphereSuspensionHom n (m + n)
        (congrMulEquiv (finCongr (by omega : m + 1 + n = m + n + 1)) (jHomSucc n m hn a)) =
      congrMulEquiv (finCongr (by omega : m + 1 + (n + 1) = m + n + 2))
        (jHomSucc (n + 1) m (Nat.succ_pos n)
          (HomotopyGroup.map (soBlock n) (specialUnitaryBlock_one ℝ n) a)) := by
  rw [sphereSuspensionHom_jHomSucc, familyJ_suspLoop]

end Suspension

end JSuspension

end AtlasOfSpheres
