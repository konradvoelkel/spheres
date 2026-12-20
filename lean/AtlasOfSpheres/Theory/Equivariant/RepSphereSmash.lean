module

public import AtlasOfSpheres.Theory.Equivariant.Equivariant
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.Topology.Category.TopPair.Quotient
public import AtlasOfSpheres.Theory.Equivariant.RepresentationSphereSmash

/-!
# `S^V ∧ S^W ≅ S^{V ⊕ W}` for representation spheres of `C₂`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Smash products of pointed spheres

`PSph J` is the unit sphere of `ℝ^J ⊕ ℝ`, pointed at the pole `e_none` (`PSph.pole`). For two of
them the smash map `PSph J × PSph J' → PSph (J ⊕ J')` is `(x, y) ↦ s⁻¹ (s x, s y)` in the
stereographic coordinates `s` from the poles: with `A = 1 - x_none`, `B = 1 - y_none` and
`D = 2A + 2B - AB`,

`(x, y) ↦ (1 - 2AB/D, 2B xⱼ / D, 2A yⱼ' / D)`  (`PSph.smash`).

It sends exactly the wedge to the pole, is injective off it and onto (`PSph.smash_eq_pole_iff`,
`PSph.smash_injOn`, `PSph.smash_surjective`): in the coordinates `ℝ^{Option J} = ℝ^J ⊕ ℝ`
(`PSph.toLSph`) it is the coordinate-free smash map `LSph.smash` of `RepresentationSphereSmash.lean`
(`PSph.toLSph_smash`), and the last two are read off from there. It commutes with sign changes of
coordinates (`PSph.smash_sgn`), so with every action of `C₂` by signs. The representation sphere
`S^{m + nσ}` is `PSph (Fin n ⊕ Fin m)` with `-1` changing the signs of the `n` coordinates
(`RepSphere.toPSph`), and the smash map, reindexed, is a `C₂`-map

`S^{m + nσ} × S^{m' + n'σ} → S^{(m + m') + (n + n')σ}`  (`RepSphere.smash`)

that induces a homeomorphism from the smash product `S^{m+nσ} ∧ S^{m'+n'σ}`, TauCeti's pointed
quotient by the wedge (`RepSphere.smashHomeomorph`), and is a smash map of `C₂`-spaces
(`RepSphere.isSmash`; `IsSmash` is defined for any group in `RepresentationSphereSmash.lean`).

## The representation spheres of `C₂` as an instance

`S^{m + nσ}` is the representation sphere `S^V` of the sign representation `m + nσ` on
`V = ℝ^n ⊕ ℝ^m` (`signRepV`), by a based `C₂`-homeomorphism (`RepSphere.toOnePoint`), and
`RepSphere.smash` is `OnePointSphere.smash` followed by the regrouping of coordinates `smashIso`
(`RepSphere.toLSph_smash`).

This file is used by `EquivariantSmash.lean` (the special case `Sᴺ ∧ S^{bσ} ≅ S^{N+bσ}` of the
exponential law) and `EquivariantSuspension.lean` (the suspensions).
-/

@[expose] public section

open Metric MulAction Topology Filter ContinuousMap
open scoped unitInterval

namespace AtlasOfSpheres

namespace RepSphere

variable {m n : ℕ}

/-- `S^{m + nσ}` is compact. -/
instance : CompactSpace (RepSphere m n) :=
  inferInstanceAs (CompactSpace (sphere (0 : RepSpace m n) 1))

/-- `S^{m + nσ}` is Hausdorff. -/
instance : T2Space (RepSphere m n) :=
  inferInstanceAs (T2Space (sphere (0 : RepSpace m n) 1))

end RepSphere

/-- A vector of `ℝ^ι` whose squared coordinates sum to `1` lies on the unit sphere. -/
theorem mem_sphere_of_sum_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (h : ∑ i, x i ^ 2 = 1) : x ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, h, one_pow]

/-! ## Unit spheres in coordinates -/

/-- The squared coordinates of a point of the unit sphere of `ℝ^ι` sum to `1`. -/
theorem sum_sq_of_mem_sphere {ι : Type*} [Fintype ι] (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∑ i, (x : EuclideanSpace ℝ ι) i ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ ι)
  rw [norm_eq_of_mem_sphere x] at this
  linarith

/-- A unit `u` of `ℤ` satisfies `u² = 1` in `ℝ`. -/
theorem sq_units_int (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Unit spheres of Euclidean spaces with equivalent index types are homeomorphic. -/
noncomputable def sphereCongrIndex {α β : Type*} [Fintype α] [Fintype β] (r : α ≃ β) :
    sphere (0 : EuclideanSpace ℝ α) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ β) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ r).toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

/-- `sphereCongrIndex r` reindexes the coordinates: `(r x)_b = x_{r⁻¹ b}`. -/
theorem sphereCongrIndex_apply {α β : Type*} [Fintype α] [Fintype β] (r : α ≃ β)
    (x : sphere (0 : EuclideanSpace ℝ α) 1) (b : β) :
    (sphereCongrIndex r x : EuclideanSpace ℝ β) b = (x : EuclideanSpace ℝ α) (r.symm b) := by
  simp [sphereCongrIndex, Homeomorph.subtype, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]

/-! ## Pointed spheres `S(ℝ^J ⊕ ℝ)` and their smash map -/

/-- The unit sphere of `ℝ^J ⊕ ℝ`, the last coordinate being `none`. -/
abbrev PSph (J : Type) [Fintype J] : Type := sphere (0 : EuclideanSpace ℝ (Option J)) 1

namespace PSph

variable {J J' : Type} [Fintype J] [Fintype J']

local notation "𝔼" J => EuclideanSpace ℝ (Option J)

variable (J) in
/-- The base point: the pole `e_none`. -/
noncomputable def pole : PSph J :=
  ⟨WithLp.toLp 2 fun o => Option.elim o 1 fun _ => 0,
    mem_sphere_of_sum_sq _ (by simp [Fintype.sum_option])⟩

/-- The last coordinate of the pole is `1`. -/
@[simp]
theorem pole_none : (pole J : 𝔼 J) none = 1 :=
  rfl

/-- The other coordinates of the pole are `0`. -/
@[simp]
theorem pole_some (j : J) : (pole J : 𝔼 J) (some j) = 0 :=
  rfl

/-- `1 - height`: zero exactly at the pole. -/
noncomputable def dep (x : PSph J) : ℝ := 1 - (x : 𝔼 J) none

/-- On `PSph J` the squares of the coordinates other than `none` sum to `A (2 - A)` for
`A = 1 - x_none`. -/
theorem sum_sq (x : PSph J) : ∑ j, (x : 𝔼 J) (some j) ^ 2 = dep x * (2 - dep x) := by
  have := sum_sq_of_mem_sphere x
  rw [Fintype.sum_option] at this
  unfold dep
  linarith

/-- Every coordinate of a point of the unit sphere of `ℝ^J ⊕ ℝ` has absolute value at most `1`. -/
theorem abs_coord_le (x : PSph J) (o : Option J) : |(x : 𝔼 J) o| ≤ 1 := by
  have := PiLp.norm_apply_le (p := 2) (x : 𝔼 J) o
  rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this

/-- `1 - x_none` is nonnegative on `PSph J`. -/
theorem dep_nonneg (x : PSph J) : 0 ≤ dep x := by
  unfold dep
  linarith [(abs_le.1 (abs_coord_le x none)).2]

/-- `1 - x_none` is at most `2` on `PSph J`. -/
theorem dep_le_two (x : PSph J) : dep x ≤ 2 := by
  unfold dep
  linarith [(abs_le.1 (abs_coord_le x none)).1]

/-- `1 - x_none = 0` holds exactly at the pole. -/
theorem dep_eq_zero_iff (x : PSph J) : dep x = 0 ↔ x = pole J := by
  constructor
  · intro h
    have hs : ∑ j, (x : 𝔼 J) (some j) ^ 2 = 0 := by
      rw [sum_sq, h]
      ring
    have z (j : J) : (x : 𝔼 J) (some j) = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hs j (Finset.mem_univ _)
    apply Subtype.ext
    ext o
    rcases o with _ | j
    · unfold dep at h
      simp [pole]
      linarith
    · simp [pole, z]
  · rintro rfl
    simp [dep, pole]

/-- Each coordinate function is continuous on `PSph J`. -/
theorem continuous_coord (o : Option J) : Continuous fun x : PSph J => (x : 𝔼 J) o :=
  (PiLp.continuous_apply 2 _ o).comp continuous_subtypeVal

/-- `1 - x_none` is continuous on `PSph J`. -/
theorem continuous_dep : Continuous fun x : PSph J => dep x :=
  continuous_const.sub (continuous_coord none)

/-- `√(A (2 - A))` is continuous on `PSph J`, `A = 1 - x_none`. -/
theorem continuous_bound : Continuous fun x : PSph J => √(dep x * (2 - dep x)) :=
  Real.continuous_sqrt.comp (continuous_dep.mul (continuous_const.sub continuous_dep))

/-- Each coordinate `xⱼ` other than `none` satisfies `|xⱼ| ≤ √(A (2 - A))`. -/
theorem abs_coord_le_sqrt (x : PSph J) (j : J) :
    |(x : 𝔼 J) (some j)| ≤ √(dep x * (2 - dep x)) := by
  rw [← sum_sq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (x : 𝔼 J) (some j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- The denominator `2A + 2B - AB` of the smash map. -/
noncomputable def den (x : PSph J) (y : PSph J') : ℝ :=
  2 * dep x + 2 * dep y - dep x * dep y

/-- The denominator `D = 2A + 2B - AB` of the smash map is at least `2A`. -/
theorem two_dep_left_le_den (x : PSph J) (y : PSph J') : 2 * dep x ≤ den x y := by
  unfold den
  nlinarith [dep_nonneg y, dep_le_two x]

/-- The denominator `D = 2A + 2B - AB` of the smash map is at least `2B`. -/
theorem two_dep_right_le_den (x : PSph J) (y : PSph J') : 2 * dep y ≤ den x y := by
  unfold den
  nlinarith [dep_nonneg x, dep_le_two y]

/-- If `D = 2A + 2B - AB` vanishes, then `A = 0` and `B = 0`: both points are the pole. -/
theorem den_eq_zero {x : PSph J} {y : PSph J'} (h : den x y = 0) : dep x = 0 ∧ dep y = 0 :=
  ⟨le_antisymm (by linarith [two_dep_left_le_den x y]) (dep_nonneg x),
    le_antisymm (by linarith [two_dep_right_le_den x y]) (dep_nonneg y)⟩

/-- The smash map in coordinates: `(1 - 2AB/D, 2B xⱼ / D, 2A yⱼ' / D)`. -/
noncomputable def vec (x : PSph J) (y : PSph J') : 𝔼 (J ⊕ J') :=
  WithLp.toLp 2 fun o => Option.elim o (1 - 2 * dep x * dep y / den x y)
    (Sum.elim (fun j => 2 * dep y * (x : 𝔼 J) (some j) / den x y)
      (fun j => 2 * dep x * (y : 𝔼 J') (some j) / den x y))

/-- The smash vector lies on the unit sphere of `ℝ^{J ⊕ J'} ⊕ ℝ`. -/
theorem vec_mem (x : PSph J) (y : PSph J') : vec x y ∈ sphere (0 : 𝔼 (J ⊕ J')) 1 := by
  apply mem_sphere_of_sum_sq
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [vec, PiLp.toLp_apply, Option.elim_none, Option.elim_some, Sum.elim_inl,
    Sum.elim_inr]
  by_cases hD : den x y = 0
  · obtain ⟨hA, hB⟩ := den_eq_zero hD
    simp [hD, hA, hB]
  · simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, sum_sq]
    field_simp
    unfold den
    ring

/-- The smash vector depends continuously on the pair `(x, y)`. -/
theorem continuous_vec : Continuous fun p : PSph J × PSph J' => vec p.1 p.2 := by
  have hA := continuous_dep.comp (continuous_fst (X := PSph J) (Y := PSph J'))
  have hB := continuous_dep.comp (continuous_snd (X := PSph J) (Y := PSph J'))
  have hD : Continuous fun p : PSph J × PSph J' => den p.1 p.2 :=
    ((continuous_const.mul hA).add (continuous_const.mul hB)).sub (hA.mul hB)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun o => ?_)
  rcases o with _ | j | j
  · simp only [Option.elim_none]
    refine continuous_const.sub (continuous_div_of_abs_le ((continuous_const.mul hA).mul hB) hD hB
      (fun p => ?_) (fun p hp => (den_eq_zero hp).2))
    change |2 * dep p.1 * dep p.2 / den p.1 p.2| ≤ dep p.2
    exact (abs_mul_div_le (by linarith [dep_nonneg p.1]) (two_dep_left_le_den p.1 p.2)).trans
      (abs_of_nonneg (dep_nonneg p.2)).le
  · simp only [Option.elim_some, Sum.elim_inl]
    refine continuous_div_of_abs_le ((continuous_const.mul hB).mul
      ((continuous_coord _).comp continuous_fst)) hD
      (continuous_bound.comp continuous_fst) (fun p => ?_) (fun p hp => ?_)
    · exact (abs_mul_div_le (by linarith [dep_nonneg p.2]) (two_dep_right_le_den p.1 p.2)).trans
        (abs_coord_le_sqrt p.1 j)
    · simp [(den_eq_zero hp).1]
  · simp only [Option.elim_some, Sum.elim_inr]
    refine continuous_div_of_abs_le ((continuous_const.mul hA).mul
      ((continuous_coord _).comp continuous_snd)) hD
      (continuous_bound.comp continuous_snd) (fun p => ?_) (fun p hp => ?_)
    · exact (abs_mul_div_le (by linarith [dep_nonneg p.1]) (two_dep_left_le_den p.1 p.2)).trans
        (abs_coord_le_sqrt p.2 j)
    · simp [(den_eq_zero hp).2]

variable (J J') in
/-- **The smash map** `PSph J × PSph J' → PSph (J ⊕ J')`, `(x, y) ↦ s⁻¹ (s x, s y)`. -/
noncomputable def smash : C(PSph J × PSph J', PSph (J ⊕ J')) where
  toFun p := ⟨vec p.1 p.2, vec_mem p.1 p.2⟩
  continuous_toFun := continuous_vec.subtype_mk _

/-- The smash map sends `(x, y)` to the smash vector. -/
theorem smash_apply (x : PSph J) (y : PSph J') : (smash J J' (x, y) : 𝔼 (J ⊕ J')) = vec x y :=
  rfl

/-- `1 - x_none` of the smash `(x, y)` is `2AB/D`. -/
theorem dep_smash (x : PSph J) (y : PSph J') :
    dep (smash J J' (x, y)) = 2 * dep x * dep y / den x y := by
  simp [dep, smash_apply, vec]

/-- The smash map collapses exactly the wedge to the pole. -/
theorem smash_eq_pole_iff (x : PSph J) (y : PSph J') :
    smash J J' (x, y) = pole (J ⊕ J') ↔ x = pole J ∨ y = pole J' := by
  rw [← dep_eq_zero_iff, dep_smash, ← dep_eq_zero_iff, ← dep_eq_zero_iff]
  constructor
  · intro h
    rcases div_eq_zero_iff.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    · exact Or.inl (den_eq_zero h).1
  · rintro (h | h) <;> simp [h]

/-! ### Signs and reindexing -/

/-- Changing the signs of the coordinates `j` by `ε j ∈ {±1}`, the pole fixed. -/
noncomputable def sgn (ε : J → ℤˣ) (x : PSph J) : PSph J :=
  ⟨WithLp.toLp 2 fun o => Option.elim o ((x : 𝔼 J) none)
      fun j => ((ε j : ℤ) : ℝ) * (x : 𝔼 J) (some j),
    mem_sphere_of_sum_sq _ (by
      have := sum_sq_of_mem_sphere x
      rw [Fintype.sum_option] at this ⊢
      simpa [mul_pow, sq_units_int] using this)⟩

/-- Changing signs leaves the last coordinate unchanged. -/
@[simp]
theorem sgn_none (ε : J → ℤˣ) (x : PSph J) : (sgn ε x : 𝔼 J) none = (x : 𝔼 J) none :=
  rfl

/-- Changing signs multiplies the coordinate `j` by `ε j`. -/
@[simp]
theorem sgn_some (ε : J → ℤˣ) (x : PSph J) (j : J) :
    (sgn ε x : 𝔼 J) (some j) = ((ε j : ℤ) : ℝ) * (x : 𝔼 J) (some j) :=
  rfl

/-- Changing signs preserves `1 - x_none`. -/
theorem dep_sgn (ε : J → ℤˣ) (x : PSph J) : dep (sgn ε x) = dep x :=
  rfl

/-- The smash map commutes with sign changes: it is equivariant for every action by signs. -/
theorem smash_sgn (ε : J → ℤˣ) (ε' : J' → ℤˣ) (x : PSph J) (y : PSph J') :
    smash J J' (sgn ε x, sgn ε' y) = sgn (Sum.elim ε ε') (smash J J' (x, y)) := by
  apply Subtype.ext
  ext o
  rcases o with _ | j | j <;>
    simp only [smash_apply, vec, PiLp.toLp_apply, Option.elim_none, Option.elim_some,
      Sum.elim_inl, Sum.elim_inr, sgn_none, sgn_some, dep_sgn, den] <;> ring

/-- Reindexing `ℝ^J ⊕ ℝ` along `r : J ≃ J'`. -/
noncomputable def reindex (r : J ≃ J') : PSph J ≃ₜ PSph J' :=
  sphereCongrIndex (Equiv.optionCongr r)

/-- The coordinate `o` of `reindex r x` is the coordinate `o.map r.symm` of `x`. -/
theorem reindex_apply (r : J ≃ J') (x : PSph J) (o : Option J') :
    (reindex r x : 𝔼 J') o = (x : 𝔼 J) (o.map r.symm) := by
  rw [reindex, sphereCongrIndex_apply]
  rfl

/-- Reindexing sends the pole to the pole. -/
theorem reindex_pole (r : J ≃ J') : reindex r (pole J) = pole J' := by
  apply Subtype.ext
  ext o
  rw [reindex_apply]
  rcases o with _ | j <;> simp [pole]

/-- Reindexing along `r` commutes with sign changes whose patterns correspond under `r`. -/
theorem reindex_sgn (r : J ≃ J') {ε : J → ℤˣ} {ε' : J' → ℤˣ} (h : ∀ j, ε' (r j) = ε j)
    (x : PSph J) : reindex r (sgn ε x) = sgn ε' (reindex r x) := by
  apply Subtype.ext
  ext o
  rcases o with _ | j
  · rfl
  · rw [reindex_apply, sgn_some, reindex_apply]
    simp only [Option.map_some, sgn_some]
    rw [← h (r.symm j), Equiv.apply_symm_apply]

end PSph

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

/-- The `j` component of `optionIso x` is the coordinate `some j` of `x`. -/
@[simp]
theorem optionIso_fst (x : EuclideanSpace ℝ (Option J)) (j : J) :
    (optionIso J x).fst j = x (some j) :=
  rfl

/-- The last-line component of `optionIso x` is the coordinate `none` of `x`. -/
@[simp]
theorem optionIso_snd (x : EuclideanSpace ℝ (Option J)) : (optionIso J x).snd = x none :=
  rfl

/-- Multiplying the coordinates `j` by signs `ε j ∈ {±1}`. -/
noncomputable def coordSign (ε : J → ℤˣ) : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if ε j = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- `coordSign ε` multiplies the coordinate `j` by `ε j`. -/
@[simp]
theorem coordSign_apply (ε : J → ℤˣ) (x : EuclideanSpace ℝ J) (j : J) :
    coordSign ε x j = ((ε j : ℤ) : ℝ) * x j := by
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [coordSign, h]

/-- The orthogonal sum `ℝ^J ⊕ ℝ^{J'}` as `ℝ^{J ⊕ J'}`. -/
noncomputable def sumIso (J J' : Type) [Fintype J] [Fintype J'] :
    WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ J') ≃ₗᵢ[ℝ] EuclideanSpace ℝ (J ⊕ J') :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ => ℝ).symm

/-- The `inl j` coordinate of `sumIso p` is the `j` coordinate of `p.fst`. -/
@[simp]
theorem sumIso_inl (p : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ J')) (j : J) :
    sumIso J J' p (Sum.inl j) = p.fst j :=
  rfl

/-- The `inr j` coordinate of `sumIso p` is the `j` coordinate of `p.snd`. -/
@[simp]
theorem sumIso_inr (p : WithLp 2 (EuclideanSpace ℝ J × EuclideanSpace ℝ J')) (j : J') :
    sumIso J J' p (Sum.inr j) = p.snd j :=
  rfl

namespace PSph

variable (J) in
/-- `PSph J`, the unit sphere of `ℝ^J ⊕ ℝ` in the coordinates `Option J`, as `LSph ℝ^J`. -/
noncomputable def toLSph : PSph J ≃ₜ LSph (EuclideanSpace ℝ J) :=
  (optionIso J).toHomeomorph.subtype fun x => by simp

/-- `PSph.toLSph` acts on vectors as `optionIso`. -/
@[simp]
theorem coe_toLSph (x : PSph J) :
    (toLSph J x : WithLp 2 (EuclideanSpace ℝ J × ℝ)) = optionIso J x :=
  rfl

/-- `PSph.toLSph` preserves `1 - height`. -/
theorem dep_toLSph (x : PSph J) : LSph.dep (toLSph J x) = dep x :=
  rfl

/-- `PSph.toLSph` sends the pole to the pole. -/
theorem toLSph_pole : toLSph J (pole J) = LSph.pole _ := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ rfl
  ext j
  rfl

/-- `PSph.toLSph` carries sign changes to `LSph.map (coordSign ε)`. -/
theorem toLSph_sgn (ε : J → ℤˣ) (x : PSph J) :
    toLSph J (sgn ε x) = LSph.map (coordSign ε) (toLSph J x) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ rfl
  ext j
  simp [addLine]

/-- `PSph.toLSph` carries reindexing along `r` to the map induced by the coordinate permutation. -/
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

/-- The smash map is injective off the wedge: `LSph.smash_injOn`, read in coordinates. -/
theorem smash_injOn {x x' : PSph J} {y y' : PSph J'} (h : smash J J' (x, y) = smash J J' (x', y'))
    (hne : smash J J' (x, y) ≠ pole (J ⊕ J')) : x = x' ∧ y = y' := by
  have h' := congrArg (toLSph (J ⊕ J')) h
  rw [toLSph_smash, toLSph_smash, (LSph.map _).injective.eq_iff] at h'
  have hne' : LSph.smash _ _ (toLSph J x, toLSph J' y) ≠ LSph.pole _ := fun h0 => hne <| by
    apply (toLSph (J ⊕ J')).injective
    rw [toLSph_smash, h0, LSph.map_pole, toLSph_pole]
  obtain ⟨h1, h2⟩ := LSph.smash_injOn h' hne'
  exact ⟨(toLSph J).injective h1, (toLSph J').injective h2⟩

/-- The smash map is onto: `LSph.smash_surjective`, read in coordinates. -/
theorem smash_surjective : Function.Surjective (smash J J') := by
  intro w
  obtain ⟨⟨a, b⟩, hab⟩ := LSph.smash_surjective ((LSph.map (sumIso J J')).symm (toLSph _ w))
  refine ⟨((toLSph J).symm a, (toLSph J').symm b), (toLSph (J ⊕ J')).injective ?_⟩
  rw [toLSph_smash, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hab,
    Homeomorph.apply_symm_apply]

end PSph

end Coordinates


/-! ## Representation spheres as pointed spheres -/

/-- The coordinates `Fin n ⊕ Fin (m + 1)` of `ℝ^{nσ} ⊕ ℝ^{m+1}` as `Option (Fin n ⊕ Fin m)`, the
last trivial coordinate (the base point's) becoming `none`. -/
def repIndex (m n : ℕ) : Fin n ⊕ Fin (m + 1) ≃ Option (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun j => some (Sum.inl j)) fun i => (finSuccEquivLast i).map Sum.inr
  invFun o := Option.elim o (Sum.inr (Fin.last m)) (Sum.elim Sum.inl fun i => Sum.inr i.castSucc)
  left_inv := by
    rintro (j | i)
    · rfl
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  right_inv := by
    rintro (_ | j | i) <;> simp

/-- The sign pattern of `S^{m+nσ}` for `u ∈ C₂`: `u` on the `n` sign coordinates, `1` on the
others. -/
def repSign (m n : ℕ) (u : C₂) : Fin n ⊕ Fin m → ℤˣ :=
  Sum.elim (fun _ => u) fun _ => 1

namespace RepSphere

variable {m n : ℕ}

local notation "𝔼" J => EuclideanSpace ℝ (Option J)

variable (m n) in
/-- `S^{m + nσ}` as the pointed sphere `PSph (Fin n ⊕ Fin m)`. -/
noncomputable def toPSph : RepSphere m n ≃ₜ PSph (Fin n ⊕ Fin m) :=
  homeomorphSphere.trans (sphereCongrIndex (repIndex m n))

/-- The coordinate `o` of `toPSph x` is the coordinate `(repIndex m n).symm o` of `x`. -/
theorem toPSph_apply (x : RepSphere m n) (o : Option (Fin n ⊕ Fin m)) :
    (toPSph m n x : 𝔼 (Fin n ⊕ Fin m)) o = (toSphere x : RepSpace m n) ((repIndex m n).symm o) := by
  rw [toPSph, Homeomorph.trans_apply, sphereCongrIndex_apply]
  rfl

/-- `toPSph` sends the base point to the pole. -/
theorem toPSph_pt : toPSph m n (pt m n) = PSph.pole (Fin n ⊕ Fin m) := by
  apply Subtype.ext
  ext o
  rw [toPSph_apply]
  rcases o with _ | j | i <;> simp [pt, repIndex, PSph.pole, Fin.castSucc_ne_last]

/-- `u ∈ C₂` acts on `S^{m + nσ}` as the sign change `repSign m n u` on `PSph`. -/
theorem toPSph_smul (u : C₂) (x : RepSphere m n) :
    toPSph m n (u • x) = PSph.sgn (repSign m n u) (toPSph m n x) := by
  apply Subtype.ext
  ext o
  rcases Int.units_eq_one_or u with rfl | rfl
  · rcases o with _ | j | i <;> simp [toPSph_apply, repSign]
  · rcases o with _ | j | i <;>
      simp [toPSph_apply, repSign, toSphere_smul, signRep, repIndex]

/-- The coordinates of `S^{m+nσ} ∧ S^{m'+n'σ}`, `(Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')`, regrouped as
those of `S^{(m+m')+(n+n')σ}`. -/
def smashIndex (m n m' n' : ℕ) :
    (Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m') ≃ Fin (n + n') ⊕ Fin (m + m') :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- `smashIndex` carries the sign pattern of the smash product to that of `S^{(m+m')+(n+n')σ}`. -/
theorem repSign_smashIndex (m n m' n' : ℕ) (u : C₂) (k : (Fin n ⊕ Fin m) ⊕ (Fin n' ⊕ Fin m')) :
    repSign (m + m') (n + n') u (smashIndex m n m' n' k) =
      Sum.elim (repSign m n u) (repSign m' n' u) k := by
  rcases k with (j | i) | (j | i) <;> rfl

variable (m n) in
variable (m' n' : ℕ) in
/-- **The smash map** `S^{m+nσ} × S^{m'+n'σ} → S^{(m+m')+(n+n')σ}`, a `C₂`-map (`smash_smul`) that
collapses exactly the wedge (`smash_eq_pt_iff`) and is a bijection off it. -/
noncomputable def smash : C(RepSphere m n × RepSphere m' n', RepSphere (m + m') (n + n')) :=
  (toPSph (m + m') (n + n')).symm.toContinuousMap.comp <|
    (PSph.reindex (smashIndex m n m' n')).toContinuousMap.comp <|
      (PSph.smash _ _).comp ((toPSph m n).toContinuousMap.prodMap (toPSph m' n').toContinuousMap)

variable {m' n' : ℕ}

/-- `toPSph` carries `RepSphere.smash` to the reindexed smash map of pointed spheres. -/
theorem toPSph_smash (x : RepSphere m n) (y : RepSphere m' n') :
    toPSph (m + m') (n + n') (smash m n m' n' (x, y)) =
      PSph.reindex (smashIndex m n m' n') (PSph.smash _ _ (toPSph m n x, toPSph m' n' y)) :=
  (toPSph (m + m') (n + n')).apply_symm_apply _

/-- The smash map sends `(x, y)` to the base point exactly when `x` or `y` is a base point. -/
theorem smash_eq_pt_iff (x : RepSphere m n) (y : RepSphere m' n') :
    smash m n m' n' (x, y) = pt (m + m') (n + n') ↔ x = pt m n ∨ y = pt m' n' := by
  rw [← (toPSph (m + m') (n + n')).injective.eq_iff, toPSph_smash, toPSph_pt,
    ← PSph.reindex_pole (smashIndex m n m' n'), (PSph.reindex _).injective.eq_iff,
    PSph.smash_eq_pole_iff, ← toPSph_pt, ← toPSph_pt, (toPSph m n).injective.eq_iff,
    (toPSph m' n').injective.eq_iff]

/-- The smash map is injective off the wedge. -/
theorem smash_injOn {x x' : RepSphere m n} {y y' : RepSphere m' n'}
    (h : smash m n m' n' (x, y) = smash m n m' n' (x', y'))
    (hne : smash m n m' n' (x, y) ≠ pt (m + m') (n + n')) : x = x' ∧ y = y' := by
  have h' := congrArg (toPSph (m + m') (n + n')) h
  rw [toPSph_smash, toPSph_smash, (PSph.reindex _).injective.eq_iff] at h'
  have hne' : PSph.smash _ _ (toPSph m n x, toPSph m' n' y) ≠ PSph.pole _ := fun h0 =>
    hne ((smash_eq_pt_iff x y).2 (by
      rcases (PSph.smash_eq_pole_iff _ _).1 h0 with h1 | h1
      · exact Or.inl ((toPSph m n).injective (h1.trans toPSph_pt.symm))
      · exact Or.inr ((toPSph m' n').injective (h1.trans toPSph_pt.symm))))
  obtain ⟨h1, h2⟩ := PSph.smash_injOn h' hne'
  exact ⟨(toPSph m n).injective h1, (toPSph m' n').injective h2⟩

/-- The smash map is onto. -/
theorem smash_surjective : Function.Surjective (smash m n m' n') := by
  intro z
  obtain ⟨⟨a, b⟩, hab⟩ := PSph.smash_surjective
    ((PSph.reindex (smashIndex m n m' n')).symm (toPSph (m + m') (n + n') z))
  refine ⟨((toPSph m n).symm a, (toPSph m' n').symm b), (toPSph (m + m') (n + n')).injective ?_⟩
  rw [toPSph_smash, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hab,
    Homeomorph.apply_symm_apply]

/-- The smash map `S^{m+nσ} × S^{m'+n'σ} → S^{(m+m')+(n+n')σ}` is `C₂`-equivariant. -/
theorem smash_smul (u : C₂) (x : RepSphere m n) (y : RepSphere m' n') :
    smash m n m' n' (u • x, u • y) = u • smash m n m' n' (x, y) := by
  apply (toPSph (m + m') (n + n')).injective
  rw [toPSph_smash, toPSph_smul, toPSph_smul, toPSph_smul, toPSph_smash, PSph.smash_sgn]
  exact PSph.reindex_sgn _ (repSign_smashIndex m n m' n' u) _

/-! ### The smash product `S^{m+nσ} ∧ S^{m'+n'σ}` -/

variable (m n m' n') in
/-- The pair `(S^{m+nσ} × S^{m'+n'σ}, S^{m+nσ} ∨ S^{m'+n'σ})`. -/
abbrev smashPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (RepSphere m n × RepSphere m' n'))
    {p | p.1 = pt m n ∨ p.2 = pt m' n'}

variable (m n m' n') in
/-- **`S^{m+nσ} ∧ S^{m'+n'σ} ≅ S^{(m+m')+(n+n')σ}`**: the smash product, TauCeti's pointed quotient
by the wedge, is homeomorphic to the representation sphere by the map the smash map induces. -/
noncomputable def smashHomeomorph :
    (smashPair m n m' n').ordinaryPairQuotient ≃ₜ RepSphere (m + m') (n + n') :=
  TopPair.ordinaryPairQuotientHomeomorph (smashPair m n m' n')
    (Y := TopCat.of (RepSphere (m + m') (n + n')))
    (TopCat.ofHom (smash m n m' n')) (pt (m + m') (n + n'))
    (fun p => by
      rw [TopPair.range_ofSubset_map]
      exact smash_eq_pt_iff p.1 p.2)
    (fun p p' hp h => by
      rw [TopPair.range_ofSubset_map] at hp
      have hne : smash m n m' n' p ≠ pt (m + m') (n + n') := fun h' =>
        hp ((smash_eq_pt_iff _ _).1 h')
      obtain ⟨h1, h2⟩ := smash_injOn (x := p.1) (y := p.2) h hne
      exact Prod.ext h1 h2)
    (fun z _ => smash_surjective z)

end RepSphere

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

/-- `toOnePoint` followed by `OnePointSphere.toLSph` is `toPSph` followed by `PSph.toLSph`. -/
theorem toLSph_toOnePoint (x : RepSphere m n) :
    OnePointSphere.toLSph _ (toOnePoint m n x) = PSph.toLSph _ (toPSph m n x) :=
  rfl

/-- `toOnePoint` sends the base point to the base point of `S^V`. -/
theorem toOnePoint_pt : toOnePoint m n (pt m n) = OnePointSphere.pt (signRepV m n) := by
  apply (OnePointSphere.toLSph (signRepV m n)).injective
  rw [toLSph_toOnePoint, toPSph_pt, PSph.toLSph_pole]
  rfl

/-- `toOnePoint` is `C₂`-equivariant. -/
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

namespace RepSphere

variable {m n m' n' : ℕ}

/-- **`S^{m+nσ} × S^{m'+n'σ} → S^{(m+m')+(n+n')σ}` is a smash map of `C₂`-spaces.** -/
theorem isSmash (m n m' n' : ℕ) :
    IsSmash C₂ (pt m n) (pt m' n') (pt (m + m') (n + n')) (smash m n m' n') where
  surjective := smash_surjective
  eq_basepoint_iff := smash_eq_pt_iff
  injOn a b hab hne := by
    obtain ⟨h1, h2⟩ := smash_injOn (x := a.1) (y := a.2) hab hne
    exact Prod.ext h1 h2
  map_smul := smash_smul

/-- `S^{m+nσ} = S^{m'+n'σ}` for `m = m'`, `n = n'`, as `C₂`-spaces with base point. -/
noncomputable def congr (h₁ : m = m') (h₂ : n = n') : RepSphere m n ≃ₜ RepSphere m' n' := by
  subst h₁ h₂
  exact Homeomorph.refl _

/-- `congr` sends the base point to the base point. -/
theorem congr_pt (h₁ : m = m') (h₂ : n = n') : congr h₁ h₂ (pt m n) = pt m' n' := by
  subst h₁ h₂
  rfl

/-- `congr` is `C₂`-equivariant. -/
theorem congr_smul (h₁ : m = m') (h₂ : n = n') (u : C₂) (x : RepSphere m n) :
    congr h₁ h₂ (u • x) = u • congr h₁ h₂ x := by
  subst h₁ h₂
  rfl

/-- `C₂` acts trivially on `Sᵐ = S^{m + 0σ}`. -/
theorem smul_eq_self (u : C₂) (z : RepSphere m 0) : u • z = z :=
  ((mem_fixedPoints_iff z).2 fun j => j.elim0) u

end RepSphere

/-- The spheres `Sⁿ` and `Sⁿ'` for `n = n'`. -/
noncomputable def sphereCongr {n n' : ℕ} (h : n = n') : Sphere n ≃ₜ Sphere n' :=
  h ▸ Homeomorph.refl _

/-- `sphereCongr` sends the base point of `Sⁿ` to that of `Sⁿ'`. -/
theorem sphereCongr_pt {n n' : ℕ} (h : n = n') : sphereCongr h (Sphere.pt n) = Sphere.pt n' := by
  subst h
  rfl

end AtlasOfSpheres
