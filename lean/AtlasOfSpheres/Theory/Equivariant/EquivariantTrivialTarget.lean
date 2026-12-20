module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantFibration
public import AtlasOfSpheres.Theory.Equivariant.EquivariantHomotopy

/-!
# `C₂`-maps on `S^σ` into a space with trivial action

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

If `C₂` acts trivially on `X`, a based equivariant map `S^σ → X` is constant on the orbits
`{(s, h), (-s, h)}` of the circle `s² + h² = 1`, so it is a function of the trivial coordinate `h`
alone, based at `h = 1`. Such a map can be contracted by pulling `h` towards `1`:
`f ↦ f ∘ P_t`, where `P_t (s, h) = (√(1 - h_t²), h_t)` and `h_t = t h + (1 - t)`. Hence
`Map_*(S^σ, X)^{C₂}` is contractible (`contractibleSpace_signMaps_one`), and, in the exact sequence
of `EquivariantFibration.lean`, `π_N(Ω² X) → π_N(M₂)` is bijective
(`bijective_signFiberMap_one`).
-/

@[expose] public section

open MulAction Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

open RepSphere

section Contraction

/-- The trivial coordinate of a point of `S^σ`. -/
noncomputable def trivCoord (x : RepSphere 0 1) : ℝ := (toSphere x : RepSpace 0 1) (Sum.inr 0)

/-- The sign coordinate of a point of `S^σ`. -/
noncomputable def signCoord (x : RepSphere 0 1) : ℝ := (toSphere x : RepSpace 0 1) (Sum.inl 0)

/-- The trivial coordinate is continuous. -/
lemma continuous_trivCoord : Continuous trivCoord := continuous_coord _

/-- The sign coordinate is continuous. -/
lemma continuous_signCoord : Continuous signCoord := continuous_coord _

/-- The two coordinates of a point of `S^σ` lie on the unit circle. -/
lemma signCoord_sq_add_trivCoord_sq (x : RepSphere 0 1) :
    signCoord x ^ 2 + trivCoord x ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (toSphere x : RepSpace 0 1)
  rw [norm_eq_of_mem_sphere (toSphere x), Fintype.sum_sum_type] at h
  simpa [signCoord, trivCoord, sq_abs] using h.symm

/-- The action of `-1` does not change the trivial coordinate. -/
lemma trivCoord_neg_one_smul (x : RepSphere 0 1) :
    trivCoord ((-1 : C₂) • x) = trivCoord x :=
  toSphere_neg_one_smul_inr x 0

/-- The action of `C₂` does not change the trivial coordinate. -/
lemma trivCoord_smul (u : C₂) (x : RepSphere 0 1) : trivCoord (u • x) = trivCoord x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · exact trivCoord_neg_one_smul x

/-- The trivial coordinate lies in `[-1, 1]`. -/
lemma abs_trivCoord_le (x : RepSphere 0 1) : |trivCoord x| ≤ 1 := by
  have := signCoord_sq_add_trivCoord_sq x
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  nlinarith [sq_nonneg (signCoord x)]

/-- The point `(s, h)` of the circle `s² + h² = 1`. -/
noncomputable def circlePt (s h : ℝ) (hsh : s ^ 2 + h ^ 2 = 1) : RepSphere 0 1 :=
  toSphere.symm ⟨WithLp.toLp 2 (Sum.elim (fun _ ↦ s) fun _ ↦ h), by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simpa using hsh⟩

/-- The trivial coordinate of the point `(s, h)` is `h`. -/
lemma trivCoord_circlePt (s h : ℝ) (hsh : s ^ 2 + h ^ 2 = 1) :
    trivCoord (circlePt s h hsh) = h := by
  simp [trivCoord, circlePt]

/-- The sign coordinate of the point `(s, h)` is `s`. -/
lemma signCoord_circlePt (s h : ℝ) (hsh : s ^ 2 + h ^ 2 = 1) :
    signCoord (circlePt s h hsh) = s := by
  simp [signCoord, circlePt]

/-- A point of `S^σ` is the point of the circle with its two coordinates. -/
lemma eq_circlePt (x : RepSphere 0 1) :
    x = circlePt (signCoord x) (trivCoord x) (signCoord_sq_add_trivCoord_sq x) := by
  ext1
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [circlePt, signCoord, trivCoord]

/-- Two points of `S^σ` with the same two coordinates are equal. -/
lemma circlePt_ext {x y : RepSphere 0 1} (hs : signCoord x = signCoord y)
    (ht : trivCoord x = trivCoord y) : x = y := by
  rw [eq_circlePt x, eq_circlePt y]
  simp only [hs, ht]

/-- The base point of `S^σ` is the point `(0, 1)`. -/
lemma pt_eq_circlePt : pt 0 1 = circlePt 0 1 (by norm_num) := by
  ext1
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [circlePt, pt]

/-- The action of `-1` changes the sign of the sign coordinate. -/
lemma signCoord_neg_one_smul (x : RepSphere 0 1) :
    signCoord ((-1 : C₂) • x) = -signCoord x := toSphere_neg_one_smul_inl x 0

/-- The trivial coordinate of the base point is `1`. -/
lemma trivCoord_pt : trivCoord (pt 0 1) = 1 := by
  rw [pt_eq_circlePt, trivCoord_circlePt]

/-- The trivial coordinate pulled towards the base point `1`: `t h + (1 - t)`. -/
noncomputable def pullH (t : I) (x : RepSphere 0 1) : ℝ := t * trivCoord x + (1 - t)

/-- The pulled coordinate lies in `[-1, 1]`. -/
lemma abs_pullH_le (t : I) (x : RepSphere 0 1) : |pullH t x| ≤ 1 := by
  have h1 := abs_le.1 (abs_trivCoord_le x)
  have ht0 := t.2.1
  have ht1 := t.2.2
  rw [abs_le, pullH]
  constructor <;> nlinarith

/-- The square of the pulled coordinate is at most `1`. -/
lemma pullH_sq_le (t : I) (x : RepSphere 0 1) : pullH t x ^ 2 ≤ 1 := by
  have := abs_pullH_le t x
  nlinarith [abs_nonneg (pullH t x), sq_abs (pullH t x)]

/-- The point of the circle with the trivial coordinate pulled towards `1`. -/
noncomputable def pullPt (z : I × RepSphere 0 1) : RepSphere 0 1 :=
  circlePt (Real.sqrt (1 - pullH z.1 z.2 ^ 2)) (pullH z.1 z.2) (by
    rw [Real.sq_sqrt (by linarith [pullH_sq_le z.1 z.2])]; ring)

/-- The pulled coordinate is continuous in the time and the point. -/
lemma continuous_pullH : Continuous fun z : I × RepSphere 0 1 ↦ pullH z.1 z.2 := by
  unfold pullH
  have := continuous_trivCoord.comp continuous_snd (X := I × RepSphere 0 1)
  fun_prop

/-- The pulled point is continuous in the time and the point. -/
lemma continuous_pullPt : Continuous pullPt := by
  have hs : Continuous fun z : I × RepSphere 0 1 ↦ Real.sqrt (1 - pullH z.1 z.2 ^ 2) :=
    (continuous_const.sub (continuous_pullH.pow 2)).sqrt
  refine homeomorphSphere.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
  rcases s with j | i
  · exact hs
  · exact continuous_pullH

/-- The two points of an orbit are pulled to the same point: the pulled point depends on the
trivial coordinate only. -/
lemma pullPt_smul (t : I) (u : C₂) (x : RepSphere 0 1) : pullPt (t, u • x) = pullPt (t, x) := by
  simp only [pullPt, pullH, trivCoord_smul]

/-- At the time `0` every point is pulled to the base point. -/
lemma pullPt_zero (x : RepSphere 0 1) : pullPt (0, x) = pt 0 1 := by
  rw [pt_eq_circlePt]
  refine circlePt_ext ?_ ?_ <;> simp [pullPt, trivCoord_circlePt, signCoord_circlePt, pullH]

/-- The base point is not moved. -/
lemma pullPt_pt (t : I) : pullPt (t, pt 0 1) = pt 0 1 := by
  rw [pt_eq_circlePt]
  refine circlePt_ext ?_ ?_ <;>
    simp [pullPt, trivCoord_circlePt, signCoord_circlePt, pullH]

/-- At the time `1` a point is pulled to itself or to the other point of its orbit. -/
lemma pullPt_one (x : RepSphere 0 1) : pullPt (1, x) = x ∨ pullPt (1, x) = (-1 : C₂) • x := by
  have hsq := signCoord_sq_add_trivCoord_sq x
  have hs : Real.sqrt (1 - trivCoord x ^ 2) = |signCoord x| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rcases le_total 0 (signCoord x) with h | h
  · left
    refine circlePt_ext ?_ ?_ <;>
      simp [pullPt, trivCoord_circlePt, signCoord_circlePt, pullH, hs, abs_of_nonneg h]
  · right
    refine circlePt_ext ?_ ?_ <;>
      simp [pullPt, trivCoord_circlePt, signCoord_circlePt, pullH, hs, abs_of_nonpos h,
        signCoord_neg_one_smul, trivCoord_neg_one_smul]

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}

/-- The contraction `(t, f) ↦ f ∘ P_{1-t}` of the based equivariant maps `S^σ → X` into a space
with trivial action. -/
noncomputable def signContraction (htriv : ∀ (g : C₂) (z : X), g • z = z) :
    C(I × SignMaps X x₀ 1, SignMaps X x₀ 1) :=
  signFamily (T := I × SignMaps X x₀ 1)
    ⟨fun z ↦ z.1.2.1 (pullPt (σ z.1.1, z.2)),
      continuous_signMaps_eval (continuous_snd.comp continuous_fst)
        (continuous_pullPt.comp ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))⟩
    (fun z ↦ by
      change z.2.1 (pullPt (σ z.1, pt 0 1)) = x₀
      rw [pullPt_pt]; exact z.2.2.1)
    (fun z u y ↦ by
      change z.2.1 (pullPt (σ z.1, u • y)) = u • z.2.1 (pullPt (σ z.1, y))
      rw [pullPt_smul, htriv])

/-- The contraction starts at the identity: a map that is constant on the orbits does not change
under `P_1`, which moves a point within its orbit. -/
theorem signContraction_zero (htriv : ∀ (g : C₂) (z : X), g • z = z) (f : SignMaps X x₀ 1) :
    signContraction htriv (0, f) = f := by
  refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
  change f.1 (pullPt (σ 0, y)) = f.1 y
  rw [unitInterval.symm_zero]
  rcases pullPt_one y with h | h
  · rw [h]
  · rw [h, f.2.2, htriv]

/-- The contraction ends at the constant map: `P_0` sends every point to the base point. -/
theorem signContraction_one (htriv : ∀ (g : C₂) (z : X), g • z = z) (f : SignMaps X x₀ 1) :
    signContraction htriv (1, f) = BasedEquivariantMaps.const (fun g ↦ htriv g x₀) := by
  refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
  change f.1 (pullPt (σ 1, y)) = x₀
  rw [unitInterval.symm_one, pullPt_zero]
  exact f.2.1

/-- **For a trivial action on `X`, `Map_*(S^σ, X)^{C₂}` is contractible.** -/
theorem contractibleSpace_signMaps_one (htriv : ∀ (g : C₂) (z : X), g • z = z) :
    ContractibleSpace (SignMaps X x₀ 1) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨BasedEquivariantMaps.const (fun g ↦ htriv g x₀), ⟨{
    toFun := signContraction htriv
    continuous_toFun := (signContraction htriv).continuous
    map_zero_left := signContraction_zero htriv
    map_one_left := signContraction_one htriv }⟩⟩

end Contraction

section Exact

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}
  [ContinuousConstSMul C₂ X] (hx₀ : x₀ ∈ fixedPoints C₂ X) (b : ℕ)
  {N : Type*} [Finite N] [DecidableEq N] [Nonempty N]

omit [DecidableEq N] [Nonempty N] in
/-- The boundary map sends the class of the constant loop to the class of the constant loop. -/
theorem signBoundary_const :
    signBoundary (N := N) hx₀ b ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [signBoundary_eq_boundaryOf]
  exact (isFiberSequence_restrictEquator hx₀ b).boundaryOf_const _

variable (N) in
/-- `π_N(Ω^{b+1} X) → π_N(M_{b+1})` as a homomorphism (`signFiberMap`). -/
noncomputable def signFiberMapHom :
    HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const →*
      EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ N hx₀ :=
  HomotopyGroup.mapHom (signFiberIncl hx₀ b) (signFiberIncl_const hx₀ b)

omit [Finite N] in
/-- The homomorphism `signFiberMapHom` is the map `signFiberMap`. -/
lemma coe_signFiberMapHom : ⇑(signFiberMapHom (N := N) hx₀ b) = signFiberMap hx₀ b := rfl

/-- **`π_N(Ω^{b+1} X) → π_N(M_{b+1})` is bijective if `π_N(M_b)` and `π_{N+1}(M_b)` vanish**:
exactness at both ends of the fibre sequence `isFiberSequence_restrictEquator`. -/
theorem bijective_signFiberMap_of_subsingleton
    [Subsingleton (EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ N hx₀)]
    [Subsingleton (EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ (Option N) hx₀)] :
    Function.Bijective (signFiberMapHom (N := N) hx₀ b) :=
  (isFiberSequence_restrictEquator hx₀ b).bijective_map_incl_of_equiv (Equiv.refl (Option N))
    (signFiberIncl_const hx₀ b) inferInstance inferInstance

end Exact

/-! ## The atlas rows with a trivial action on the target -/

section Rows

/-- `C₂` acts trivially on `S^{m,0}`: the sphere has no sign coordinate. -/
theorem repSphere_zero_smul {m : ℕ} (u : C₂) (x : RepSphere m 0) : u • x = x := by
  ext1
  rw [toSphere_smul]
  ext i
  rcases i with j | i
  · exact j.elim0
  · rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signRep, signInvolution]

/-- `π^{C₂}_{a,1}(S^{p,0}) = 0`: the space `Map_*(S^σ, S^p)^{C₂}` is contractible. -/
theorem subsingleton_c2Pi_zero_one (p a : ℕ) : Subsingleton (C2Pi p 0 a 1) := by
  have := contractibleSpace_signMaps_one (X := RepSphere (p - 0) 0) (x₀ := pt (p - 0) 0)
    repSphere_zero_smul
  exact inferInstanceAs (Subsingleton (HomotopyGroup (Fin (a - 1))
    (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) 1) _))

/-- `π^{C₂}_{a,2}(S^{p,0}) ≅ πₐ(Sᵖ)` for `a - 2 ≥ 1`: the group, as a multiplicative equivalence. -/
noncomputable def c2PiTwoEquiv (p a : ℕ) [NeZero (a - 2)] [NeZero a] (ha : 2 ≤ a) :
    C2Pi p 0 a 2 ≃* SpherePi p a := by
  have := contractibleSpace_signMaps_one (X := RepSphere (p - 0) 0) (x₀ := pt (p - 0) 0)
    repSphere_zero_smul
  have hb := bijective_signFiberMap_of_subsingleton (X := RepSphere (p - 0) 0)
    (x₀ := pt (p - 0) 0) (N := Fin (a - 2)) pt_mem_fixedPoints 1
  exact ((MulEquiv.ofBijective _ hb).symm.trans
    (HomotopyGroup.loopSpaceMulEquiv.trans
      ((HomotopyGroup.congrMulEquiv (finSumFinEquiv.trans (finCongr (show a - 2 + (1 + 1) = a by omega)))).trans
        (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph p 0 (Nat.zero_le p))
          (c2UnderlyingHomeomorph_pt p 0 (Nat.zero_le p))))))

end Rows

end AtlasOfSpheres
