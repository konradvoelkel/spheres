import AtlasOfSpheres.Theory.Equivariant.RepresentationSphere
import AtlasOfSpheres.Theory.Equivariant.RepSphereSmash

/-!
# `S^V ∧ S^{V'} ≅ S^{V ⊕ V'}` for orthogonal representations of any group

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For an orthogonal representation `ρ` of a group `G` on a real inner product space `V`, the
representation sphere `S^V` is the unit sphere of `V ⊕ ℝ` with `G` acting by `ρ ⊕ 1`
(`OnePointSphere ρ`, the sphere `RepSph (plusOne ρ)` of `RepresentationSphere.lean`), based at the
pole `(0, 1)`: the one-point compactification of `V`, the pole being the point at infinity.

## The smash map without coordinates

For points `x = (v, t)` of `S(V ⊕ ℝ)` and `y = (v', t')` of `S(V' ⊕ ℝ)`, put `A = 1 - t`,
`B = 1 - t'` and `D = 2A + 2B - AB`. The map

`(x, y) ↦ ((2B/D) v, (2A/D) v', 1 - 2AB/D)`  (`LSph.smash`)

is `(x, y) ↦ s⁻¹ (s x, s y)` in the stereographic coordinates `s` from the poles, the formula of
`PSph.smash` (`RepSphereSmash.lean`) with the coordinates of `V` replaced by the vector `v`. It sends
exactly the wedge to the pole, is injective off it and onto (`LSph.smash_eq_pole_iff`,
`LSph.smash_injOn`, `LSph.smash_surjective`). It uses `v` only linearly and otherwise only `t`, so
it commutes with every pair of linear isometries `φ ⊕ 1`, `φ' ⊕ 1` (`LSph.smash_addLine`). Hence for
representations `ρ`, `ρ'` of the same group it is a `G`-map

`S^V × S^{V'} → S^{V ⊕ V'}`  (`OnePointSphere.smash`, `OnePointSphere.isSmash`)

and, for finite-dimensional `V`, `V'`, induces a homeomorphism from the smash product, TauCeti's
pointed quotient by the wedge (`OnePointSphere.smashHomeomorph`). This holds for every group `G`;
`RepSphere.smash` is the case of `C₂` and sign representations, in coordinates.
-/

open Metric MulAction Topology Filter ContinuousMap

namespace AtlasOfSpheres

/-- A function `(P / D) • v` is continuous where its norm is bounded by a continuous function
vanishing at the zeros of `D`. -/
theorem continuous_div_smul_of_norm_le {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P D g : α → ℝ} {v : α → E} (hP : Continuous P) (hD : Continuous D)
    (hv : Continuous v) (hg : Continuous g) (hb : ∀ x, ‖(P x / D x) • v x‖ ≤ g x)
    (hz : ∀ x, D x = 0 → g x = 0) : Continuous fun x => (P x / D x) • v x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : D x = 0
  · have : Tendsto (fun y => (P y / D y) • v y) (𝓝 x) (𝓝 0) :=
      squeeze_zero_norm hb (hz x hx ▸ hg.tendsto x)
    simpa [ContinuousAt, hx] using this
  · exact (hP.continuousAt.div hD.continuousAt hx).smul hv.continuousAt

/-! ## Products of linear isometries -/

section ProdIso

variable {V V' U U' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

/-- The orthogonal sum `φ ⊕ φ'` of linear isometries, on `V ⊕ V'` with the `L²` norm. -/
noncomputable def prodIso (φ : V ≃ₗᵢ[ℝ] U) (φ' : V' ≃ₗᵢ[ℝ] U') :
    WithLp 2 (V × V') ≃ₗᵢ[ℝ] WithLp 2 (U × U') where
  toFun p := WithLp.toLp 2 (φ p.fst, φ' p.snd)
  invFun p := WithLp.toLp 2 (φ.symm p.fst, φ'.symm p.snd)
  map_add' p q := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_smul' c p := by
    apply WithLp.ofLp_injective
    ext <;> simp
  left_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp
  norm_map' p := by
    simp [WithLp.prod_norm_eq_of_L2]

@[simp]
theorem prodIso_fst (φ : V ≃ₗᵢ[ℝ] U) (φ' : V' ≃ₗᵢ[ℝ] U') (p : WithLp 2 (V × V')) :
    (prodIso φ φ' p).fst = φ p.fst :=
  rfl

@[simp]
theorem prodIso_snd (φ : V ≃ₗᵢ[ℝ] U) (φ' : V' ≃ₗᵢ[ℝ] U') (p : WithLp 2 (V × V')) :
    (prodIso φ φ' p).snd = φ' p.snd :=
  rfl

/-- `φ ⊕ 1` on `V ⊕ ℝ`. -/
noncomputable abbrev addLine (φ : V ≃ₗᵢ[ℝ] U) : WithLp 2 (V × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (U × ℝ) :=
  prodIso φ (LinearIsometryEquiv.refl ℝ ℝ)

end ProdIso

/-! ## The unit sphere of `V ⊕ ℝ` and its smash map -/

/-- The unit sphere of `V ⊕ ℝ`, pointed at the pole `(0, 1)` (`LSph.pole`). -/
abbrev LSph (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type _ :=
  sphere (0 : WithLp 2 (V × ℝ)) 1

namespace LSph

variable {V V' U U' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

variable (V) in
/-- The base point: the pole `(0, 1)`, the point at infinity of `V`. -/
noncomputable def pole : LSph V :=
  ⟨WithLp.toLp 2 (0, 1), by simp⟩

@[simp]
theorem pole_fst : (pole V : WithLp 2 (V × ℝ)).fst = 0 :=
  rfl

@[simp]
theorem pole_snd : (pole V : WithLp 2 (V × ℝ)).snd = 1 :=
  rfl

theorem norm_sq_add (x : LSph V) :
    ‖(x : WithLp 2 (V × ℝ)).fst‖ ^ 2 + (x : WithLp 2 (V × ℝ)).snd ^ 2 = 1 := by
  have := WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 (V × ℝ))
  rw [norm_eq_of_mem_sphere x, Real.norm_eq_abs, sq_abs] at this
  linarith

omit [InnerProductSpace ℝ V] in
theorem mem_of_norm_sq_add (w : WithLp 2 (V × ℝ)) (h : ‖w.fst‖ ^ 2 + w.snd ^ 2 = 1) :
    w ∈ sphere (0 : WithLp 2 (V × ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
    WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, h, one_pow]

/-- `1 - height`: zero exactly at the pole. -/
noncomputable def dep (x : LSph V) : ℝ := 1 - (x : WithLp 2 (V × ℝ)).snd

theorem norm_sq (x : LSph V) : ‖(x : WithLp 2 (V × ℝ)).fst‖ ^ 2 = dep x * (2 - dep x) := by
  have := norm_sq_add x
  unfold dep
  linarith

theorem abs_snd_le (x : LSph V) : |(x : WithLp 2 (V × ℝ)).snd| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [norm_sq_add x, sq_nonneg ‖(x : WithLp 2 (V × ℝ)).fst‖]

theorem dep_nonneg (x : LSph V) : 0 ≤ dep x := by
  unfold dep
  linarith [(abs_le.1 (abs_snd_le x)).2]

theorem dep_le_two (x : LSph V) : dep x ≤ 2 := by
  unfold dep
  linarith [(abs_le.1 (abs_snd_le x)).1]

theorem dep_eq_zero_iff (x : LSph V) : dep x = 0 ↔ x = pole V := by
  constructor
  · intro h
    have h0 : ‖(x : WithLp 2 (V × ℝ)).fst‖ = 0 := by
      have := norm_sq x
      rw [h] at this
      simpa using this
    apply Subtype.ext
    apply WithLp.ofLp_injective
    ext
    · simpa using h0
    · unfold dep at h
      simp only [WithLp.ofLp_snd, pole_snd]
      linarith
  · rintro rfl
    simp [dep]

theorem continuous_fst : Continuous fun x : LSph V => (x : WithLp 2 (V × ℝ)).fst :=
  (WithLp.continuous_fst 2 V ℝ).comp continuous_subtypeVal

theorem continuous_dep : Continuous fun x : LSph V => dep x :=
  continuous_const.sub ((WithLp.continuous_snd 2 V ℝ).comp continuous_subtypeVal)

theorem norm_fst_eq_zero {x : LSph V} (h : dep x = 0) : ‖(x : WithLp 2 (V × ℝ)).fst‖ = 0 := by
  rw [(dep_eq_zero_iff x).1 h]
  simp

/-- The denominator `2A + 2B - AB` of the smash map. -/
noncomputable def den (x : LSph V) (y : LSph V') : ℝ :=
  2 * dep x + 2 * dep y - dep x * dep y

theorem two_dep_left_le_den (x : LSph V) (y : LSph V') : 2 * dep x ≤ den x y := by
  unfold den
  nlinarith [dep_nonneg y, dep_le_two x]

theorem two_dep_right_le_den (x : LSph V) (y : LSph V') : 2 * dep y ≤ den x y := by
  unfold den
  nlinarith [dep_nonneg x, dep_le_two y]

theorem den_eq_zero {x : LSph V} {y : LSph V'} (h : den x y = 0) : dep x = 0 ∧ dep y = 0 :=
  ⟨le_antisymm (by linarith [two_dep_left_le_den x y]) (dep_nonneg x),
    le_antisymm (by linarith [two_dep_right_le_den x y]) (dep_nonneg y)⟩

/-- `|c / D| ≤ 1` when `0 ≤ c ≤ D`. -/
theorem abs_div_le_one {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) : |c / d| ≤ 1 := by
  simpa using PSph.abs_mul_div_le (x := 1) hc hcd

/-- The smash map as a vector: `((2B/D) v, (2A/D) v', 1 - 2AB/D)`. -/
noncomputable def vec (x : LSph V) (y : LSph V') : WithLp 2 (WithLp 2 (V × V') × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 ((2 * dep y / den x y) • (x : WithLp 2 (V × ℝ)).fst,
    (2 * dep x / den x y) • (y : WithLp 2 (V' × ℝ)).fst), 1 - 2 * dep x * dep y / den x y)

@[simp]
theorem vec_fst_fst (x : LSph V) (y : LSph V') :
    (vec x y).fst.fst = (2 * dep y / den x y) • (x : WithLp 2 (V × ℝ)).fst :=
  rfl

@[simp]
theorem vec_fst_snd (x : LSph V) (y : LSph V') :
    (vec x y).fst.snd = (2 * dep x / den x y) • (y : WithLp 2 (V' × ℝ)).fst :=
  rfl

@[simp]
theorem vec_snd (x : LSph V) (y : LSph V') : (vec x y).snd = 1 - 2 * dep x * dep y / den x y :=
  rfl

theorem vec_mem (x : LSph V) (y : LSph V') : vec x y ∈ sphere (0 : WithLp 2 (WithLp 2 (V × V') × ℝ)) 1 := by
  apply mem_of_norm_sq_add
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [vec_fst_fst, vec_fst_snd, vec_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq]
  by_cases hD : den x y = 0
  · obtain ⟨hA, hB⟩ := den_eq_zero hD
    simp [hD, hA, hB]
  · field_simp
    unfold den
    ring

theorem continuous_vec : Continuous fun p : LSph V × LSph V' => vec p.1 p.2 := by
  have hA := continuous_dep.comp (_root_.continuous_fst (X := LSph V) (Y := LSph V'))
  have hB := continuous_dep.comp (_root_.continuous_snd (X := LSph V) (Y := LSph V'))
  have hD : Continuous fun p : LSph V × LSph V' => den p.1 p.2 :=
    ((continuous_const.mul hA).add (continuous_const.mul hB)).sub (hA.mul hB)
  refine (WithLp.prod_continuous_toLp _ _ _).comp (Continuous.prodMk ?_ ?_)
  · refine (WithLp.prod_continuous_toLp _ _ _).comp (Continuous.prodMk ?_ ?_)
    · refine continuous_div_smul_of_norm_le (continuous_const.mul hB) hD
        (continuous_fst.comp _root_.continuous_fst)
        (continuous_norm.comp (continuous_fst.comp _root_.continuous_fst)) (fun p => ?_)
        (fun p hp => norm_fst_eq_zero (den_eq_zero hp).1)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_div_le_one (by linarith [dep_nonneg p.2]) (two_dep_right_le_den p.1 p.2))
    · refine continuous_div_smul_of_norm_le (continuous_const.mul hA) hD
        (continuous_fst.comp _root_.continuous_snd)
        (continuous_norm.comp (continuous_fst.comp _root_.continuous_snd)) (fun p => ?_)
        (fun p hp => norm_fst_eq_zero (den_eq_zero hp).2)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_div_le_one (by linarith [dep_nonneg p.1]) (two_dep_left_le_den p.1 p.2))
  · refine continuous_const.sub (continuous_div_of_abs_le ((continuous_const.mul hA).mul hB) hD hB
      (fun p => ?_) (fun p hp => (den_eq_zero hp).2))
    change |2 * dep p.1 * dep p.2 / den p.1 p.2| ≤ dep p.2
    exact (PSph.abs_mul_div_le (by linarith [dep_nonneg p.1]) (two_dep_left_le_den p.1 p.2)).trans
      (abs_of_nonneg (dep_nonneg p.2)).le

variable (V V') in
/-- **The smash map** `S(V ⊕ ℝ) × S(V' ⊕ ℝ) → S(V ⊕ V' ⊕ ℝ)`, `(x, y) ↦ s⁻¹ (s x, s y)`. -/
noncomputable def smash : C(LSph V × LSph V', LSph (WithLp 2 (V × V'))) where
  toFun p := ⟨vec p.1 p.2, vec_mem p.1 p.2⟩
  continuous_toFun := continuous_vec.subtype_mk _

theorem smash_apply (x : LSph V) (y : LSph V') :
    (smash V V' (x, y) : WithLp 2 (WithLp 2 (V × V') × ℝ)) = vec x y :=
  rfl

theorem dep_smash (x : LSph V) (y : LSph V') :
    dep (smash V V' (x, y)) = 2 * dep x * dep y / den x y := by
  simp [dep, smash_apply]

/-- The smash map collapses exactly the wedge to the pole. -/
theorem smash_eq_pole_iff (x : LSph V) (y : LSph V') :
    smash V V' (x, y) = pole _ ↔ x = pole V ∨ y = pole V' := by
  rw [← dep_eq_zero_iff, dep_smash, ← dep_eq_zero_iff, ← dep_eq_zero_iff]
  constructor
  · intro h
    rcases div_eq_zero_iff.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    · exact Or.inl (den_eq_zero h).1
  · rintro (h | h) <;> simp [h]

/-- Stereographic coordinates determine a point off the pole: `v / A = v' / A'` with
`‖v‖² = A (2 - A)`, `A > 0` (and the same for `v'`) force `A = A'` and `v = v'`. -/
theorem stereo_inj {v v' : V} {A A' : ℝ} (hv : ‖v‖ ^ 2 = A * (2 - A))
    (hv' : ‖v'‖ ^ 2 = A' * (2 - A')) (hA : 0 < A) (hA' : 0 < A') (h : A⁻¹ • v = A'⁻¹ • v') :
    A = A' ∧ v = v' := by
  have e : ∀ {y : V} {C : ℝ}, ‖y‖ ^ 2 = C * (2 - C) → 0 < C → ‖C⁻¹ • y‖ ^ 2 = 2 / C - 1 :=
    fun {y C} hy hC => by
      rw [norm_smul, mul_pow, hy, Real.norm_eq_abs, abs_inv, abs_of_pos hC]
      field_simp
  have hs := e hv hA
  rw [h, e hv' hA'] at hs
  have hAA : A = A' := by
    field_simp at hs
    linarith
  subst hAA
  exact ⟨rfl, by simpa [hA.ne'] using congrArg (A • ·) h⟩

/-- The smash map is injective off the wedge. -/
theorem smash_injOn {x x' : LSph V} {y y' : LSph V'} (h : smash V V' (x, y) = smash V V' (x', y'))
    (hne : smash V V' (x, y) ≠ pole _) : x = x' ∧ y = y' := by
  have hw : vec x y = vec x' y' := congrArg Subtype.val h
  have hc : 2 * dep x * dep y / den x y = 2 * dep x' * dep y' / den x' y' := by
    rw [← dep_smash, ← dep_smash, h]
  have hc0 : 2 * dep x * dep y / den x y ≠ 0 := by
    rw [← dep_smash]
    exact fun h0 => hne ((dep_eq_zero_iff _).1 h0)
  have hc0' : 2 * dep x' * dep y' / den x' y' ≠ 0 := hc ▸ hc0
  have nz : ∀ {x : LSph V} {y : LSph V'}, 2 * dep x * dep y / den x y ≠ 0 →
      dep x ≠ 0 ∧ dep y ≠ 0 ∧ den x y ≠ 0 := fun h0 =>
    ⟨fun h => h0 (by simp [h]), fun h => h0 (by simp [h]), fun h => h0 (by simp [h])⟩
  obtain ⟨hA, hB, hD⟩ := nz hc0
  obtain ⟨hA', hB', hD'⟩ := nz hc0'
  have pA := lt_of_le_of_ne (dep_nonneg x) (Ne.symm hA)
  have pA' := lt_of_le_of_ne (dep_nonneg x') (Ne.symm hA')
  have pB := lt_of_le_of_ne (dep_nonneg y) (Ne.symm hB)
  have pB' := lt_of_le_of_ne (dep_nonneg y') (Ne.symm hB')
  -- the stereographic coordinates of `x` and of `y` are read off the image
  have hx : (dep x)⁻¹ • (x : WithLp 2 (V × ℝ)).fst = (dep x')⁻¹ • (x' : WithLp 2 (V × ℝ)).fst := by
    have := congrArg (fun z : WithLp 2 (WithLp 2 (V × V') × ℝ) => z.fst.fst) hw
    simp only [vec_fst_fst] at this
    have e : ∀ {x : LSph V} {y : LSph V'}, dep x ≠ 0 → dep y ≠ 0 → den x y ≠ 0 →
        (dep x)⁻¹ • (x : WithLp 2 (V × ℝ)).fst =
          (2 * dep x * dep y / den x y)⁻¹ • ((2 * dep y / den x y) • (x : WithLp 2 (V × ℝ)).fst) :=
      fun hA hB hD => by
        rw [smul_smul]
        congr 1
        field_simp
    rw [e hA hB hD, e hA' hB' hD', this, hc]
  have hy : (dep y)⁻¹ • (y : WithLp 2 (V' × ℝ)).fst =
      (dep y')⁻¹ • (y' : WithLp 2 (V' × ℝ)).fst := by
    have := congrArg (fun z : WithLp 2 (WithLp 2 (V × V') × ℝ) => z.fst.snd) hw
    simp only [vec_fst_snd] at this
    have e : ∀ {x : LSph V} {y : LSph V'}, dep x ≠ 0 → dep y ≠ 0 → den x y ≠ 0 →
        (dep y)⁻¹ • (y : WithLp 2 (V' × ℝ)).fst =
          (2 * dep x * dep y / den x y)⁻¹ • ((2 * dep x / den x y) • (y : WithLp 2 (V' × ℝ)).fst) :=
      fun hA hB hD => by
        rw [smul_smul]
        congr 1
        field_simp
    rw [e hA hB hD, e hA' hB' hD', this, hc]
  obtain ⟨eA, ex⟩ := stereo_inj (norm_sq x) (norm_sq x') pA pA' hx
  obtain ⟨eB, ey⟩ := stereo_inj (norm_sq y) (norm_sq y') pB pB' hy
  refine ⟨Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ex ?_)),
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ey ?_))⟩
  · unfold dep at eA
    simp only [WithLp.ofLp_snd]
    linarith
  · unfold dep at eB
    simp only [WithLp.ofLp_snd]
    linarith

/-- The point of `S(V ⊕ ℝ)` with stereographic coordinate `X`:
`(2X, ‖X‖² - 1) / (‖X‖² + 1)`. -/
noncomputable def ofStereo (X : V) : LSph V :=
  ⟨WithLp.toLp 2 ((2 / (‖X‖ ^ 2 + 1)) • X, (‖X‖ ^ 2 - 1) / (‖X‖ ^ 2 + 1)), by
    apply mem_of_norm_sq_add
    have hS : 0 < ‖X‖ ^ 2 + 1 := by positivity
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring⟩

theorem dep_ofStereo (X : V) : dep (ofStereo X) = 2 / (‖X‖ ^ 2 + 1) := by
  have hS : 0 < ‖X‖ ^ 2 + 1 := by positivity
  simp only [dep, ofStereo, WithLp.toLp_snd]
  field_simp
  ring

theorem ofStereo_fst (X : V) : (ofStereo X : WithLp 2 (V × ℝ)).fst = dep (ofStereo X) • X := by
  rw [dep_ofStereo]
  rfl

theorem dep_ofStereo_pos (X : V) : 0 < dep (ofStereo X) := by
  rw [dep_ofStereo]
  positivity

theorem dep_ofStereo_mul (X : V) : dep (ofStereo X) * (‖X‖ ^ 2 + 1) = 2 := by
  rw [dep_ofStereo]
  field_simp

/-- The smash map is onto. -/
theorem smash_surjective : Function.Surjective (smash V V') := by
  intro w
  by_cases hw : w = pole _
  · exact ⟨(pole V, pole V'), by rw [hw, smash_eq_pole_iff]; exact Or.inl rfl⟩
  set c := dep w with hc_def
  have hc : 0 < c := lt_of_le_of_ne (dep_nonneg w) fun h => hw ((dep_eq_zero_iff w).1 h.symm)
  let X : V := c⁻¹ • (w : WithLp 2 (WithLp 2 (V × V') × ℝ)).fst.fst
  let Y : V' := c⁻¹ • (w : WithLp 2 (WithLp 2 (V × V') × ℝ)).fst.snd
  refine ⟨(ofStereo X, ofStereo Y), ?_⟩
  set A := dep (ofStereo X) with hA_def
  set B := dep (ofStereo Y) with hB_def
  have hA : A * (‖X‖ ^ 2 + 1) = 2 := dep_ofStereo_mul X
  have hB : B * (‖Y‖ ^ 2 + 1) = 2 := dep_ofStereo_mul Y
  have hS : (‖X‖ ^ 2 + ‖Y‖ ^ 2) * c = 2 - c := by
    have := norm_sq w
    rw [WithLp.prod_norm_sq_eq_of_L2, ← hc_def] at this
    simp only [X, Y, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
    field_simp
    nlinarith [this]
  have hkey : 2 * A * B / den (ofStereo X) (ofStereo Y) = c := by
    have hD : den (ofStereo X) (ofStereo Y) * c = 2 * A * B := by
      rw [den, ← hA_def, ← hB_def]
      linear_combination (-c * B) * hA + (-c * A) * hB + A * B * hS
    have pA : 0 < A := dep_ofStereo_pos X
    have pB : 0 < B := dep_ofStereo_pos Y
    have hD0 : den (ofStereo X) (ofStereo Y) ≠ 0 := fun h => by
      rw [h, zero_mul] at hD
      nlinarith [mul_pos pA pB]
    rw [div_eq_iff hD0, ← hD]
    ring
  apply Subtype.ext
  rw [smash_apply]
  apply WithLp.ofLp_injective
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_
  · simp only [WithLp.ofLp_fst, vec_fst_fst, ofStereo_fst, ← hA_def, ← hB_def, smul_smul]
    rw [show 2 * B / den (ofStereo X) (ofStereo Y) * A =
      2 * A * B / den (ofStereo X) (ofStereo Y) by ring, hkey]
    simp only [X, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, vec_fst_snd, ofStereo_fst, ← hA_def, ← hB_def, smul_smul]
    rw [show 2 * A / den (ofStereo X) (ofStereo Y) * B =
      2 * A * B / den (ofStereo X) (ofStereo Y) by ring, hkey]
    simp only [Y, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · simp only [WithLp.ofLp_snd, vec_snd, ← hA_def, ← hB_def]
    rw [hkey, hc_def]
    unfold dep
    ring

/-! ### Naturality under linear isometries -/

/-- A linear isometry `φ` of `V` with `U` gives the homeomorphism `φ ⊕ 1` of the spheres. -/
noncomputable def map (φ : V ≃ₗᵢ[ℝ] U) : LSph V ≃ₜ LSph U :=
  (addLine φ).toHomeomorph.subtype fun x => by simp

@[simp]
theorem coe_map (φ : V ≃ₗᵢ[ℝ] U) (x : LSph V) : (map φ x : WithLp 2 (U × ℝ)) = addLine φ x :=
  rfl

theorem dep_map (φ : V ≃ₗᵢ[ℝ] U) (x : LSph V) : dep (map φ x) = dep x :=
  rfl

theorem map_pole (φ : V ≃ₗᵢ[ℝ] U) : map φ (pole V) = pole U := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  ext <;> simp [addLine]

/-- The smash map commutes with linear isometries: it uses the vector parts only linearly. -/
theorem smash_map (φ : V ≃ₗᵢ[ℝ] U) (φ' : V' ≃ₗᵢ[ℝ] U') (x : LSph V) (y : LSph V') :
    smash U U' (map φ x, map φ' y) = map (prodIso φ φ') (smash V V' (x, y)) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_ <;>
    simp [smash_apply, addLine, den, dep_map]

end LSph

/-! ## Representation spheres `S^V` of any group -/

section OnePointSphere

variable {G : Type*} [Group G]
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V']

/-- The representation `ρ ⊕ 1` on `V ⊕ ℝ`. -/
noncomputable def plusOne (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    G →* (WithLp 2 (V × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (V × ℝ)) where
  toFun g := addLine (ρ g)
  map_one' := by
    ext p
    apply WithLp.ofLp_injective
    ext <;> simp
  map_mul' g h := by
    ext p
    apply WithLp.ofLp_injective
    ext <;> simp [LinearIsometryEquiv.coe_mul]

/-- The orthogonal sum `ρ ⊕ ρ'` of two representations of `G`. -/
noncomputable def prodRep (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ' : G →* (V' ≃ₗᵢ[ℝ] V')) :
    G →* (WithLp 2 (V × V') ≃ₗᵢ[ℝ] WithLp 2 (V × V')) where
  toFun g := prodIso (ρ g) (ρ' g)
  map_one' := by
    ext p
    apply WithLp.ofLp_injective
    ext <;> simp
  map_mul' g h := by
    ext p
    apply WithLp.ofLp_injective
    ext <;> simp [LinearIsometryEquiv.coe_mul]

/-- **The representation sphere `S^V`** of an orthogonal representation `ρ` of `G` on `V`: the unit
sphere of `V ⊕ ℝ` with `G` acting by `ρ ⊕ 1`, the one-point compactification of `V`. -/
abbrev OnePointSphere (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Type _ :=
  RepSph (plusOne ρ)

namespace OnePointSphere

variable {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ' : G →* (V' ≃ₗᵢ[ℝ] V')}

theorem pole_mem_fixedSubspace :
    ((LSph.pole V : LSph V) : WithLp 2 (V × ℝ)) ∈ RepSph.fixedSubspace (plusOne ρ) := fun g => by
  apply WithLp.ofLp_injective
  ext <;> simp [plusOne]

variable (ρ) in
/-- The base point of `S^V`: the pole, the point at infinity of `V`. -/
noncomputable def pt : OnePointSphere ρ :=
  RepSph.pt (plusOne ρ) (LSph.pole V)

theorem pt_mem_fixedPoints : pt ρ ∈ fixedPoints G (OnePointSphere ρ) :=
  RepSph.pt_mem_fixedPoints pole_mem_fixedSubspace

variable (ρ) in
/-- `S^V` is the pointed sphere `S(V ⊕ ℝ)`, forgetting the action. -/
noncomputable def toLSph : OnePointSphere ρ ≃ₜ LSph V :=
  RepSph.homeomorphSphere (plusOne ρ)

theorem toLSph_pt : toLSph ρ (pt ρ) = LSph.pole V :=
  rfl

theorem toLSph_smul (g : G) (x : OnePointSphere ρ) :
    toLSph ρ (g • x) = LSph.map (ρ g) (toLSph ρ x) :=
  rfl

variable (ρ ρ') in
/-- **The smash map** `S^V × S^{V'} → S^{V ⊕ V'}`, a `G`-map (`smash_smul`) that collapses exactly
the wedge and is a bijection off it (`isSmash`). -/
noncomputable def smash :
    C(OnePointSphere ρ × OnePointSphere ρ', OnePointSphere (prodRep ρ ρ')) :=
  (toLSph (prodRep ρ ρ')).symm.toContinuousMap.comp <|
    (LSph.smash V V').comp ((toLSph ρ).toContinuousMap.prodMap (toLSph ρ').toContinuousMap)

theorem toLSph_smash (x : OnePointSphere ρ) (y : OnePointSphere ρ') :
    toLSph (prodRep ρ ρ') (smash ρ ρ' (x, y)) = LSph.smash V V' (toLSph ρ x, toLSph ρ' y) :=
  rfl

theorem smash_eq_pt_iff (x : OnePointSphere ρ) (y : OnePointSphere ρ') :
    smash ρ ρ' (x, y) = pt (prodRep ρ ρ') ↔ x = pt ρ ∨ y = pt ρ' := by
  rw [← (toLSph (prodRep ρ ρ')).injective.eq_iff, toLSph_smash, toLSph_pt, LSph.smash_eq_pole_iff,
    ← toLSph_pt (ρ := ρ), ← toLSph_pt (ρ := ρ'), (toLSph ρ).injective.eq_iff,
    (toLSph ρ').injective.eq_iff]

theorem smash_smul (g : G) (x : OnePointSphere ρ) (y : OnePointSphere ρ') :
    smash ρ ρ' (g • x, g • y) = g • smash ρ ρ' (x, y) := by
  apply (toLSph (prodRep ρ ρ')).injective
  rw [toLSph_smash, toLSph_smul, toLSph_smul, toLSph_smul, toLSph_smash, LSph.smash_map]
  rfl

variable (ρ ρ') in
/-- **`S^V ∧ S^{V'} → S^{V ⊕ V'}` is a smash map of `G`-spaces**, for every group `G`. -/
theorem isSmash : IsSmash G (pt ρ) (pt ρ') (pt (prodRep ρ ρ')) (smash ρ ρ') where
  surjective z := by
    obtain ⟨⟨a, b⟩, hab⟩ := LSph.smash_surjective (toLSph (prodRep ρ ρ') z)
    exact ⟨((toLSph ρ).symm a, (toLSph ρ').symm b), (toLSph (prodRep ρ ρ')).injective (by
      rw [toLSph_smash, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hab])⟩
  eq_basepoint_iff := smash_eq_pt_iff
  injOn a b hab hne := by
    have h' := congrArg (toLSph (prodRep ρ ρ')) hab
    rw [toLSph_smash, toLSph_smash] at h'
    have hne' : LSph.smash V V' (toLSph ρ a.1, toLSph ρ' a.2) ≠ LSph.pole _ := fun h0 =>
      hne ((toLSph (prodRep ρ ρ')).injective (by rw [toLSph_smash, h0]; rfl))
    obtain ⟨h1, h2⟩ := LSph.smash_injOn h' hne'
    exact Prod.ext ((toLSph ρ).injective h1) ((toLSph ρ').injective h2)
  map_smul := smash_smul

/-! ### The smash product `S^V ∧ S^{V'}` -/

section SmashProduct

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

instance (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : CompactSpace (OnePointSphere ρ) :=
  inferInstanceAs (CompactSpace (sphere (0 : WithLp 2 (V × ℝ)) 1))

instance (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : T2Space (OnePointSphere ρ) :=
  inferInstanceAs (T2Space (sphere (0 : WithLp 2 (V × ℝ)) 1))

variable (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (ρ' : G →* (V' ≃ₗᵢ[ℝ] V'))

/-- The pair `(S^V × S^{V'}, S^V ∨ S^{V'})`. -/
noncomputable abbrev smashPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (OnePointSphere ρ × OnePointSphere ρ'))
    {p | p.1 = pt ρ ∨ p.2 = pt ρ'}

/-- **`S^V ∧ S^{V'} ≅ S^{V ⊕ V'}`** for finite-dimensional orthogonal representations of any group:
the smash product, TauCeti's pointed quotient by the wedge, is homeomorphic to the representation
sphere of `V ⊕ V'` by the map the smash map induces. -/
noncomputable def smashHomeomorph :
    (smashPair ρ ρ').ordinaryPairQuotient ≃ₜ OnePointSphere (prodRep ρ ρ') :=
  TopPair.ordinaryPairQuotientHomeomorph (smashPair ρ ρ')
    (Y := TopCat.of (OnePointSphere (prodRep ρ ρ')))
    (TopCat.ofHom (smash ρ ρ')) (pt (prodRep ρ ρ'))
    (fun p => by
      rw [TopPair.range_ofSubset_map]
      exact smash_eq_pt_iff p.1 p.2)
    (fun p p' hp h => by
      rw [TopPair.range_ofSubset_map] at hp
      exact (isSmash ρ ρ').injOn p p' h fun h' => hp (((isSmash ρ ρ').eq_basepoint_iff _ _).1 h'))
    (fun z _ => (isSmash ρ ρ').surjective z)

end SmashProduct

end OnePointSphere

end OnePointSphere

/-! ## The representation spheres of `C₂` as an instance

`S^{m + nσ}` (`RepSphere m n`) is the representation sphere `S^V` of the sign representation on
`V = ℝ^n ⊕ ℝ^m` (`signRepV m n`), by a based `C₂`-homeomorphism (`RepSphere.toOnePoint`), and the
smash map `RepSphere.smash` is the general one, read in coordinates (`RepSphere.toLSph_smash`). -/

section Coordinates

variable {J J' : Type} [Fintype J] [Fintype J']

/-- `ℝ^J ⊕ ℝ` in the coordinates `Option J` as the orthogonal sum `ℝ^J ⊕ ℝ`, `none` being the last
line. -/
noncomputable def optionIso (J : Type) [Fintype J] :
    EuclideanSpace ℝ (Option J) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ J × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 fun j => x (some j), x none)
  invFun p := WithLp.toLp 2 fun o => Option.elim o p.snd fun j => p.fst j
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    ext o
    cases o <;> rfl
  right_inv p := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_option]
    change ∑ j, x.ofLp (some j) ^ 2 + ‖x.ofLp none‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    ring

@[simp]
theorem optionIso_fst (x : EuclideanSpace ℝ (Option J)) (j : J) :
    (optionIso J x).fst j = x (some j) :=
  rfl

@[simp]
theorem optionIso_snd (x : EuclideanSpace ℝ (Option J)) : (optionIso J x).snd = x none :=
  rfl

/-- Multiplying the coordinates `j` by signs `ε j ∈ {±1}`. -/
noncomputable def coordSign (ε : J → ℤˣ) : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if ε j = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

@[simp]
theorem coordSign_apply (ε : J → ℤˣ) (x : EuclideanSpace ℝ J) (j : J) :
    coordSign ε x j = ((ε j : ℤ) : ℝ) * x j := by
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [coordSign, h]

/-- The orthogonal sum `ℝ^J ⊕ ℝ^{J'}` as `ℝ^{J ⊕ J'}`. -/
noncomputable def sumIso (J J' : Type) [Fintype J] [Fintype J'] :
    WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ J') ≃ₗᵢ[ℝ] EuclideanSpace ℝ (J ⊕ J') :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ => ℝ).symm

@[simp]
theorem sumIso_inl (p : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ J')) (j : J) :
    sumIso J J' p (Sum.inl j) = p.fst j :=
  rfl

@[simp]
theorem sumIso_inr (p : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ J')) (j : J') :
    sumIso J J' p (Sum.inr j) = p.snd j :=
  rfl

namespace PSph

variable (J) in
/-- `PSph J`, the unit sphere of `ℝ^J ⊕ ℝ` in the coordinates `Option J`, as `LSph ℝ^J`. -/
noncomputable def toLSph : PSph J ≃ₜ LSph (EuclideanSpace ℝ J) :=
  (optionIso J).toHomeomorph.subtype fun x => by simp

@[simp]
theorem coe_toLSph (x : PSph J) :
    (toLSph J x : WithLp 2 (EuclideanSpace ℝ J × ℝ)) = optionIso J x :=
  rfl

theorem dep_toLSph (x : PSph J) : LSph.dep (toLSph J x) = dep x :=
  rfl

theorem toLSph_pole : toLSph J (pole J) = LSph.pole _ := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ rfl
  ext j
  rfl

theorem toLSph_sgn (ε : J → ℤˣ) (x : PSph J) :
    toLSph J (sgn ε x) = LSph.map (coordSign ε) (toLSph J x) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ rfl
  ext j
  simp [addLine]

theorem toLSph_reindex (r : J ≃ J') (x : PSph J) :
    toLSph J' (reindex r x) =
      LSph.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ r) (toLSph J x) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · ext j
    simp [addLine, reindex_apply, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  · simp [addLine, reindex_apply]

/-- `PSph.smash` is the coordinate-free smash map `LSph.smash`, read in coordinates. -/
theorem toLSph_smash (x : PSph J) (y : PSph J') :
    toLSph (J ⊕ J') (smash J J' (x, y)) =
      LSph.map (sumIso J J') (LSph.smash _ _ (toLSph J x, toLSph J' y)) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · ext (j | j) <;>
      simp [addLine, smash_apply, vec, LSph.smash_apply, LSph.den, den, dep_toLSph] <;> ring
  · simp [addLine, smash_apply, vec, LSph.smash_apply, LSph.den, den, dep_toLSph]

end PSph

end Coordinates

/-- The sign representation `m + nσ` of `C₂` on `ℝ^n ⊕ ℝ^m`: `-1` on the `n` sign coordinates. -/
noncomputable def signRepV (m n : ℕ) :
    C₂ →* (EuclideanSpace ℝ (Fin n ⊕ Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m)) where
  toFun u := coordSign (repSign m n u)
  map_one' := by
    ext x j
    rcases j with j | j <;> simp [repSign]
  map_mul' u v := by
    ext x j
    rcases j with j | j <;> simp [repSign, LinearIsometryEquiv.coe_mul, mul_assoc]

namespace RepSphere

variable {m n m' n' : ℕ}

variable (m n) in
/-- **`S^{m + nσ}` is the representation sphere `S^V`** of the sign representation `m + nσ` on
`V = ℝ^n ⊕ ℝ^m`, by a based `C₂`-homeomorphism (`toOnePoint_pt`, `toOnePoint_smul`). -/
noncomputable def toOnePoint : RepSphere m n ≃ₜ OnePointSphere (signRepV m n) :=
  (toPSph m n).trans ((PSph.toLSph _).trans (OnePointSphere.toLSph _).symm)

theorem toLSph_toOnePoint (x : RepSphere m n) :
    OnePointSphere.toLSph _ (toOnePoint m n x) = PSph.toLSph _ (toPSph m n x) :=
  rfl

theorem toOnePoint_pt : toOnePoint m n (pt m n) = OnePointSphere.pt (signRepV m n) := by
  apply (OnePointSphere.toLSph (signRepV m n)).injective
  rw [toLSph_toOnePoint, toPSph_pt, PSph.toLSph_pole]
  rfl

theorem toOnePoint_smul (u : C₂) (x : RepSphere m n) :
    toOnePoint m n (u • x) = u • toOnePoint m n x := by
  apply (OnePointSphere.toLSph (signRepV m n)).injective
  rw [toLSph_toOnePoint, toPSph_smul, PSph.toLSph_sgn, OnePointSphere.toLSph_smul,
    toLSph_toOnePoint]
  rfl

variable (m n m' n') in
/-- The linear isometry `ℝ^n ⊕ ℝ^m ⊕ ℝ^{n'} ⊕ ℝ^{m'} ≅ ℝ^{n+n'} ⊕ ℝ^{m+m'}` that regroups the
coordinates of `S^{m+nσ} ∧ S^{m'+n'σ}` as those of `S^{(m+m')+(n+n')σ}`. -/
noncomputable def smashIso :
    WithLp 2 (EuclideanSpace ℝ (Fin n ⊕ Fin m) × EuclideanSpace ℝ (Fin n' ⊕ Fin m')) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + n') ⊕ Fin (m + m')) :=
  (sumIso _ _).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (smashIndex m n m' n'))

/-- `smashIso` intertwines `(m + nσ) ⊕ (m' + n'σ)` with `(m + m') + (n + n')σ`. -/
theorem smashIso_equivariant (u : C₂)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n ⊕ Fin m) × EuclideanSpace ℝ (Fin n' ⊕ Fin m'))) :
    smashIso m n m' n' (prodRep (signRepV m n) (signRepV m' n') u p) =
      signRepV (m + m') (n + n') u (smashIso m n m' n' p) := by
  ext k
  obtain ⟨k, rfl⟩ := (smashIndex m n m' n').surjective k
  simp only [smashIso, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, signRepV, MonoidHom.coe_mk, OneHom.coe_mk, coordSign_apply,
    repSign_smashIndex, Equiv.symm_apply_apply]
  rcases k with k | k <;> simp [prodRep]

/-- **`RepSphere.smash` is the smash map of representation spheres**: in the coordinates of
`toOnePoint` it is `OnePointSphere.smash` followed by the regrouping `smashIso`. -/
theorem toLSph_smash (x : RepSphere m n) (y : RepSphere m' n') :
    OnePointSphere.toLSph _ (toOnePoint (m + m') (n + n') (smash m n m' n' (x, y))) =
      LSph.map (smashIso m n m' n') (OnePointSphere.toLSph _
        (OnePointSphere.smash (signRepV m n) (signRepV m' n') (toOnePoint m n x, toOnePoint m' n' y))) := by
  rw [toLSph_toOnePoint, toPSph_smash, PSph.toLSph_reindex, PSph.toLSph_smash,
    OnePointSphere.toLSph_smash, toLSph_toOnePoint, toLSph_toOnePoint]
  rfl

end RepSphere

end AtlasOfSpheres
