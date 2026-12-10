import AtlasOfSpheres.EquivariantHomotopy

/-!
# `S^V ∧ S^W ≅ S^{V ⊕ W}` and equivariant suspension

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

## Smash products of pointed spheres

`PSph J` is the unit sphere of `ℝ^J ⊕ ℝ`, pointed at the pole `e_none` (`PSph.pole`). For two of
them the smash map `PSph J × PSph J' → PSph (J ⊕ J')` is `(x, y) ↦ s⁻¹ (s x, s y)` in the
stereographic coordinates `s` from the poles: with `A = 1 - x_none`, `B = 1 - y_none` and
`D = 2A + 2B - AB`,

`(x, y) ↦ (1 - 2AB/D, 2B xⱼ / D, 2A yⱼ' / D)`  (`PSph.smash`).

It sends exactly the wedge to the pole, is injective off it and onto (`PSph.smash_eq_pole_iff`,
`PSph.smash_injOn`, `PSph.smash_surjective`), and commutes with sign changes of coordinates
(`PSph.smash_sgn`), so with every action of `C₂` by signs. The representation sphere `S^{m + nσ}`
is `PSph (Fin n ⊕ Fin m)` with `-1` changing the signs of the `n` coordinates (`RepSphere.toPSph`),
and the smash map, reindexed, is a `C₂`-map

`S^{m + nσ} × S^{m' + n'σ} → S^{(m + m') + (n + n')σ}`  (`RepSphere.smash`)

that induces a homeomorphism from the smash product `S^{m+nσ} ∧ S^{m'+n'σ}`, TauCeti's pointed
quotient by the wedge (`RepSphere.smashHomeomorph`).

## Smash maps of `G`-spaces and smashing with the identity

`IsSmash G y₀ z₀ w₀ sm` says that `sm : Y × Z → W` presents `W` as `Y ∧ Z`: onto, sending exactly
the wedge to `w₀`, injective off it, equivariant for the diagonal action. `RepSphere.isSmash` is the
case above. For compact `Y`, `Z` and Hausdorff `W`, `id × sm` is a quotient map, so for two smash
maps `sY : Y × Z → W` and `sX : X × Z → X'` the based `G`-map `f : Y → X` gives `f ∧ id_Z : W → X'`,
`sY (y, z) ↦ sX (f y, z)`, continuously in `f` (`smashRight`, `smashRight_apply`). For `Z` with the
trivial action, `(z, f) ↦ (y ↦ sX (f y, z))` are the meridians `Z × Map_*(Y, X)^G → Map_*(Y, X')^G`
(`meridian`).

## Equivariant suspension

Both suspensions are maps on `C2Pi p q a b = π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂})`, so homomorphisms
for `a > b` with the group law of `π_{a-b}`:

* the **trivial suspension** `c2Suspension : π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q})` (for
  `q ≤ p`, `b ≤ a`) sends a generalized loop `γ` to `(t, s) ↦ (y ↦ [γ t y, κ s])` on `I^{a-b+1}`, with
  `κ : I → S¹` TauCeti's cube map and `[x, z]` the smash map `S^{p,q} × S¹ → S^{p+1,q}`, which puts the
  new trivial coordinate after the old ones (`extLoop_meridian_apply`); the suspension coordinate
  is the last cube coordinate;
* the **sign suspension** `c2SignSuspension : π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1})`
  applies `f ↦ f ∧ id_{S^σ}` to every point of a generalized loop, through
  `S^{bσ} ∧ S^σ = S^{(b+1)σ}` and `S^{p,q} ∧ S^σ = S^{p+1,q+1}`.

Not formalized here: that the trivial suspension under the underlying map is TauCeti's suspension
(up to the sign of the identification of cube and sphere), the equivariant Freudenthal theorem, and
the stable groups as the colimits.
-/

open Metric MulAction Topology Filter ContinuousMap
open scoped unitInterval

namespace AtlasOfSpheres

theorem sum_sq_of_mem_sphere {ι : Type*} [Fintype ι] (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∑ i, (x : EuclideanSpace ℝ ι) i ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ ι)
  rw [norm_eq_of_mem_sphere x] at this
  linarith

theorem sq_units_int (u : ℤˣ) : ((u : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Unit spheres of Euclidean spaces with equivalent index types are homeomorphic. -/
noncomputable def sphereCongrIndex {α β : Type*} [Fintype α] [Fintype β] (r : α ≃ β) :
    sphere (0 : EuclideanSpace ℝ α) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ β) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ r).toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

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

@[simp]
theorem pole_none : (pole J : 𝔼 J) none = 1 :=
  rfl

@[simp]
theorem pole_some (j : J) : (pole J : 𝔼 J) (some j) = 0 :=
  rfl

/-- `1 - height`: zero exactly at the pole. -/
noncomputable def dep (x : PSph J) : ℝ := 1 - (x : 𝔼 J) none

theorem sum_sq (x : PSph J) : ∑ j, (x : 𝔼 J) (some j) ^ 2 = dep x * (2 - dep x) := by
  have := sum_sq_of_mem_sphere x
  rw [Fintype.sum_option] at this
  unfold dep
  linarith

theorem abs_coord_le (x : PSph J) (o : Option J) : |(x : 𝔼 J) o| ≤ 1 := by
  have := PiLp.norm_apply_le (p := 2) (x : 𝔼 J) o
  rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this

theorem dep_nonneg (x : PSph J) : 0 ≤ dep x := by
  unfold dep
  linarith [(abs_le.1 (abs_coord_le x none)).2]

theorem dep_le_two (x : PSph J) : dep x ≤ 2 := by
  unfold dep
  linarith [(abs_le.1 (abs_coord_le x none)).1]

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

theorem continuous_coord (o : Option J) : Continuous fun x : PSph J => (x : 𝔼 J) o :=
  (PiLp.continuous_apply 2 _ o).comp continuous_subtypeVal

theorem continuous_dep : Continuous fun x : PSph J => dep x :=
  continuous_const.sub (continuous_coord none)

theorem continuous_bound : Continuous fun x : PSph J => √(dep x * (2 - dep x)) :=
  Real.continuous_sqrt.comp (continuous_dep.mul (continuous_const.sub continuous_dep))

theorem abs_coord_le_sqrt (x : PSph J) (j : J) :
    |(x : 𝔼 J) (some j)| ≤ √(dep x * (2 - dep x)) := by
  rw [← sum_sq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (x : 𝔼 J) (some j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- The denominator `2A + 2B - AB` of the smash map. -/
noncomputable def den (x : PSph J) (y : PSph J') : ℝ :=
  2 * dep x + 2 * dep y - dep x * dep y

theorem two_dep_left_le_den (x : PSph J) (y : PSph J') : 2 * dep x ≤ den x y := by
  unfold den
  nlinarith [dep_nonneg y, dep_le_two x]

theorem two_dep_right_le_den (x : PSph J) (y : PSph J') : 2 * dep y ≤ den x y := by
  unfold den
  nlinarith [dep_nonneg x, dep_le_two y]

theorem den_eq_zero {x : PSph J} {y : PSph J'} (h : den x y = 0) : dep x = 0 ∧ dep y = 0 :=
  ⟨le_antisymm (by linarith [two_dep_left_le_den x y]) (dep_nonneg x),
    le_antisymm (by linarith [two_dep_right_le_den x y]) (dep_nonneg y)⟩

/-- The smash map in coordinates: `(1 - 2AB/D, 2B xⱼ / D, 2A yⱼ' / D)`. -/
noncomputable def vec (x : PSph J) (y : PSph J') : 𝔼 (J ⊕ J') :=
  WithLp.toLp 2 fun o => Option.elim o (1 - 2 * dep x * dep y / den x y)
    (Sum.elim (fun j => 2 * dep y * (x : 𝔼 J) (some j) / den x y)
      (fun j => 2 * dep x * (y : 𝔼 J') (some j) / den x y))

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

/-- `|c X / D| ≤ |X|` when `0 ≤ c ≤ D`. -/
theorem abs_mul_div_le {c x d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) : |c * x / d| ≤ |x| := by
  rcases eq_or_lt_of_le (hc.trans hcd) with hd | hd
  · simp [← hd]
  · rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hd, div_le_iff₀ hd]
    nlinarith [abs_nonneg x]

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
    show |2 * dep p.1 * dep p.2 / den p.1 p.2| ≤ dep p.2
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

theorem smash_apply (x : PSph J) (y : PSph J') : (smash J J' (x, y) : 𝔼 (J ⊕ J')) = vec x y :=
  rfl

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

/-- The smash map is injective off the wedge. -/
theorem smash_injOn {x x' : PSph J} {y y' : PSph J'} (h : smash J J' (x, y) = smash J J' (x', y'))
    (hne : smash J J' (x, y) ≠ pole (J ⊕ J')) : x = x' ∧ y = y' := by
  have hw : vec x y = vec x' y' := congrArg Subtype.val h
  have hc : 2 * dep x * dep y / den x y = 2 * dep x' * dep y' / den x' y' := by
    rw [← dep_smash, ← dep_smash, h]
  have hc0 : 2 * dep x * dep y / den x y ≠ 0 := by
    rw [← dep_smash]
    exact fun h0 => hne ((dep_eq_zero_iff _).1 h0)
  have hc0' : 2 * dep x' * dep y' / den x' y' ≠ 0 := hc ▸ hc0
  have nz : ∀ {x : PSph J} {y : PSph J'}, 2 * dep x * dep y / den x y ≠ 0 →
      dep x ≠ 0 ∧ dep y ≠ 0 ∧ den x y ≠ 0 := fun h0 =>
    ⟨fun h => h0 (by simp [h]), fun h => h0 (by simp [h]), fun h => h0 (by simp [h])⟩
  obtain ⟨hA, hB, hD⟩ := nz hc0
  obtain ⟨hA', hB', hD'⟩ := nz hc0'
  have pA := lt_of_le_of_ne (dep_nonneg x) (Ne.symm hA)
  have pA' := lt_of_le_of_ne (dep_nonneg x') (Ne.symm hA')
  have pB := lt_of_le_of_ne (dep_nonneg y) (Ne.symm hB)
  have pB' := lt_of_le_of_ne (dep_nonneg y') (Ne.symm hB')
  -- the stereographic coordinates of `x` and of `y` are read off the image
  have hx : ∀ j, (x : 𝔼 J) (some j) / dep x = (x' : 𝔼 J) (some j) / dep x' := fun j => by
    have := congrArg (fun z : 𝔼 (J ⊕ J') => z (some (Sum.inl j))) hw
    simp only [vec, PiLp.toLp_apply, Option.elim_some, Sum.elim_inl] at this
    have e : ∀ {x : PSph J} {y : PSph J'}, dep x ≠ 0 → dep y ≠ 0 → den x y ≠ 0 →
        (x : 𝔼 J) (some j) / dep x =
          (2 * dep y * (x : 𝔼 J) (some j) / den x y) / (2 * dep x * dep y / den x y) :=
      fun hA hB hD => by field_simp
    rw [e hA hB hD, e hA' hB' hD', this, hc]
  have hy : ∀ j, (y : 𝔼 J') (some j) / dep y = (y' : 𝔼 J') (some j) / dep y' := fun j => by
    have := congrArg (fun z : 𝔼 (J ⊕ J') => z (some (Sum.inr j))) hw
    simp only [vec, PiLp.toLp_apply, Option.elim_some, Sum.elim_inr] at this
    have e : ∀ {x : PSph J} {y : PSph J'}, dep x ≠ 0 → dep y ≠ 0 → den x y ≠ 0 →
        (y : 𝔼 J') (some j) / dep y =
          (2 * dep x * (y : 𝔼 J') (some j) / den x y) / (2 * dep x * dep y / den x y) :=
      fun hA hB hD => by field_simp
    rw [e hA hB hD, e hA' hB' hD', this, hc]
  obtain ⟨eA, ex⟩ := Smash.stereo_inj (sum_sq x) (sum_sq x') pA pA' hx
  obtain ⟨eB, ey⟩ := Smash.stereo_inj (sum_sq y) (sum_sq y') pB pB' hy
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · ext o
    rcases o with _ | j
    · unfold dep at eA
      linarith
    · exact ex j
  · ext o
    rcases o with _ | j
    · unfold dep at eB
      linarith
    · exact ey j

/-- The point of `PSph J` with stereographic coordinates `X`. -/
noncomputable def ofStereo (X : J → ℝ) : PSph J :=
  ⟨WithLp.toLp 2 fun o => Option.elim o (Smash.stereoInv X).2 (Smash.stereoInv X).1,
    mem_sphere_of_sum_sq _ (by
      rw [Fintype.sum_option]
      simpa [add_comm] using Smash.stereoInv_sum X)⟩

theorem dep_ofStereo (X : J → ℝ) : dep (ofStereo X) = 1 - (Smash.stereoInv X).2 := by
  simp [dep, ofStereo]

theorem ofStereo_some (X : J → ℝ) (j : J) :
    (ofStereo X : 𝔼 J) (some j) = dep (ofStereo X) * X j := by
  rw [dep_ofStereo, ← Smash.stereoInv_fst]
  simp [ofStereo]

theorem dep_ofStereo_pos (X : J → ℝ) : 0 < dep (ofStereo X) := by
  rw [dep_ofStereo, Smash.one_sub_stereoInv_snd]
  positivity

theorem dep_ofStereo_mul (X : J → ℝ) : dep (ofStereo X) * (∑ k, X k ^ 2 + 1) = 2 := by
  rw [dep_ofStereo, Smash.one_sub_stereoInv_snd]
  field_simp

/-- The smash map is onto. -/
theorem smash_surjective : Function.Surjective (smash J J') := by
  intro w
  by_cases hw : w = pole (J ⊕ J')
  · exact ⟨(pole J, pole J'), by rw [hw, smash_eq_pole_iff]; exact Or.inl rfl⟩
  set c := dep w with hc_def
  have hc : 0 < c := lt_of_le_of_ne (dep_nonneg w) fun h => hw ((dep_eq_zero_iff w).1 h.symm)
  let X : J → ℝ := fun j => (w : 𝔼 (J ⊕ J')) (some (Sum.inl j)) / c
  let Y : J' → ℝ := fun j => (w : 𝔼 (J ⊕ J')) (some (Sum.inr j)) / c
  refine ⟨(ofStereo X, ofStereo Y), ?_⟩
  set A := dep (ofStereo X) with hA_def
  set B := dep (ofStereo Y) with hB_def
  have hA : A * (∑ k, X k ^ 2 + 1) = 2 := dep_ofStereo_mul X
  have hB : B * (∑ k, Y k ^ 2 + 1) = 2 := dep_ofStereo_mul Y
  have hS : (∑ k, X k ^ 2 + ∑ k, Y k ^ 2) * c = 2 - c := by
    have := sum_sq w
    rw [Fintype.sum_sum_type, ← hc_def] at this
    simp only [X, Y, div_pow, ← Finset.sum_div]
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
  ext o
  rcases o with _ | j | j
  · simp only [vec, PiLp.toLp_apply, Option.elim_none, ← hA_def, ← hB_def]
    rw [hkey, hc_def]
    unfold dep
    ring
  · simp only [vec, PiLp.toLp_apply, Option.elim_some, Sum.elim_inl, ← hA_def, ← hB_def]
    rw [ofStereo_some, ← hA_def, show 2 * B * (A * X j) / den (ofStereo X) (ofStereo Y) =
      2 * A * B / den (ofStereo X) (ofStereo Y) * X j by ring, hkey]
    simp only [X]
    field_simp
  · simp only [vec, PiLp.toLp_apply, Option.elim_some, Sum.elim_inr, ← hA_def, ← hB_def]
    rw [ofStereo_some, ← hB_def, show 2 * A * (B * Y j) / den (ofStereo X) (ofStereo Y) =
      2 * A * B / den (ofStereo X) (ofStereo Y) * Y j by ring, hkey]
    simp only [Y]
    field_simp

/-! ### Signs and reindexing -/

/-- Changing the signs of the coordinates `j` by `ε j ∈ {±1}`, the pole fixed. -/
noncomputable def sgn (ε : J → ℤˣ) (x : PSph J) : PSph J :=
  ⟨WithLp.toLp 2 fun o => Option.elim o ((x : 𝔼 J) none)
      fun j => ((ε j : ℤ) : ℝ) * (x : 𝔼 J) (some j),
    mem_sphere_of_sum_sq _ (by
      have := sum_sq_of_mem_sphere x
      rw [Fintype.sum_option] at this ⊢
      simpa [mul_pow, sq_units_int] using this)⟩

@[simp]
theorem sgn_none (ε : J → ℤˣ) (x : PSph J) : (sgn ε x : 𝔼 J) none = (x : 𝔼 J) none :=
  rfl

@[simp]
theorem sgn_some (ε : J → ℤˣ) (x : PSph J) (j : J) :
    (sgn ε x : 𝔼 J) (some j) = ((ε j : ℤ) : ℝ) * (x : 𝔼 J) (some j) :=
  rfl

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

theorem reindex_apply (r : J ≃ J') (x : PSph J) (o : Option J') :
    (reindex r x : 𝔼 J') o = (x : 𝔼 J) (o.map r.symm) := by
  rw [reindex, sphereCongrIndex_apply]
  rfl

theorem reindex_pole (r : J ≃ J') : reindex r (pole J) = pole J' := by
  apply Subtype.ext
  ext o
  rw [reindex_apply]
  rcases o with _ | j <;> simp [pole]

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

theorem toPSph_apply (x : RepSphere m n) (o : Option (Fin n ⊕ Fin m)) :
    (toPSph m n x : 𝔼 (Fin n ⊕ Fin m)) o = (toSphere x : RepSpace m n) ((repIndex m n).symm o) := by
  rw [toPSph, Homeomorph.trans_apply, sphereCongrIndex_apply]
  rfl

theorem toPSph_pt : toPSph m n (pt m n) = PSph.pole (Fin n ⊕ Fin m) := by
  apply Subtype.ext
  ext o
  rw [toPSph_apply]
  rcases o with _ | j | i <;> simp [pt, repIndex, PSph.pole, Fin.castSucc_ne_last]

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

theorem toPSph_smash (x : RepSphere m n) (y : RepSphere m' n') :
    toPSph (m + m') (n + n') (smash m n m' n' (x, y)) =
      PSph.reindex (smashIndex m n m' n') (PSph.smash _ _ (toPSph m n x, toPSph m' n' y)) :=
  (toPSph (m + m') (n + n')).apply_symm_apply _

theorem smash_eq_pt_iff (x : RepSphere m n) (y : RepSphere m' n') :
    smash m n m' n' (x, y) = pt (m + m') (n + n') ↔ x = pt m n ∨ y = pt m' n' := by
  rw [← (toPSph (m + m') (n + n')).injective.eq_iff, toPSph_smash, toPSph_pt,
    ← PSph.reindex_pole (smashIndex m n m' n'), (PSph.reindex _).injective.eq_iff,
    PSph.smash_eq_pole_iff, ← toPSph_pt, ← toPSph_pt, (toPSph m n).injective.eq_iff,
    (toPSph m' n').injective.eq_iff]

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

theorem smash_surjective : Function.Surjective (smash m n m' n') := by
  intro z
  obtain ⟨⟨a, b⟩, hab⟩ := PSph.smash_surjective
    ((PSph.reindex (smashIndex m n m' n')).symm (toPSph (m + m') (n + n') z))
  refine ⟨((toPSph m n).symm a, (toPSph m' n').symm b), (toPSph (m + m') (n + n')).injective ?_⟩
  rw [toPSph_smash, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hab,
    Homeomorph.apply_symm_apply]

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

/-! ## Smash maps of `G`-spaces -/

section IsSmash

variable {G : Type*} [Group G]
  {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  [MulAction G Y] [MulAction G Z] [MulAction G W] {y₀ : Y} {z₀ : Z} {w₀ : W}

variable (G) in
/-- A smash map `Y × Z → W` presenting `W` as `Y ∧ Z`, equivariantly for the diagonal action: onto,
collapsing exactly the wedge to `w₀`, injective off it. -/
structure IsSmash (y₀ : Y) (z₀ : Z) (w₀ : W) (sm : C(Y × Z, W)) : Prop where
  surjective : Function.Surjective sm
  eq_basepoint_iff : ∀ y z, sm (y, z) = w₀ ↔ y = y₀ ∨ z = z₀
  injOn : ∀ a b, sm a = sm b → sm a ≠ w₀ → a = b
  map_smul : ∀ (g : G) y z, sm (g • y, g • z) = g • sm (y, z)

namespace IsSmash

variable {sm : C(Y × Z, W)} (h : IsSmash G y₀ z₀ w₀ sm)
include h

theorem apply_left (z : Z) : sm (y₀, z) = w₀ :=
  (h.eq_basepoint_iff _ _).2 (Or.inl rfl)

theorem apply_right (y : Y) : sm (y, z₀) = w₀ :=
  (h.eq_basepoint_iff _ _).2 (Or.inr rfl)

/-- A smash map followed by an equivariant homeomorphism that keeps the base point. -/
theorem trans {W' : Type*} [TopologicalSpace W'] [MulAction G W'] {w₀' : W'} (e : W ≃ₜ W')
    (he : e w₀ = w₀') (hes : ∀ (g : G) w, e (g • w) = g • e w) :
    IsSmash G y₀ z₀ w₀' (e.toContinuousMap.comp sm) where
  surjective := e.surjective.comp h.surjective
  eq_basepoint_iff y z := by
    rw [← he, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, e.injective.eq_iff,
      h.eq_basepoint_iff]
  injOn a b hab hne := by
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap] at hab hne
    exact h.injOn a b (e.injective hab) fun h' => hne (by rw [h', he])
  map_smul g y z := by
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, h.map_smul, hes]

omit h in
theorem isQuotientMap_prodMap [CompactSpace Y] [CompactSpace Z] [T2Space W] (A : Type*)
    [TopologicalSpace A] (h : IsSmash G y₀ z₀ w₀ sm) :
    IsQuotientMap ((ContinuousMap.id A).prodMap sm) :=
  ((isProperMap_id.prodMap (sm.continuous.isProperMap)).isClosedMap).isQuotientMap
    (continuous_id.prodMap sm.continuous) (Function.surjective_id.prodMap h.surjective)

end IsSmash

end IsSmash

namespace RepSphere

variable {m n m' n' : ℕ}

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

theorem congr_pt (h₁ : m = m') (h₂ : n = n') : congr h₁ h₂ (pt m n) = pt m' n' := by
  subst h₁ h₂
  rfl

theorem congr_smul (h₁ : m = m') (h₂ : n = n') (u : C₂) (x : RepSphere m n) :
    congr h₁ h₂ (u • x) = u • congr h₁ h₂ x := by
  subst h₁ h₂
  rfl

/-- `C₂` acts trivially on `Sᵐ = S^{m + 0σ}`. -/
theorem smul_eq_self (u : C₂) (z : RepSphere m 0) : u • z = z :=
  ((mem_fixedPoints_iff z).2 fun j => j.elim0) u

end RepSphere

/-! ## Equivariant suspension -/

section Suspension

variable {G : Type*} [Group G]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] {y₀ : Y}
  {Z : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : x₀ ∈ fixedPoints G X)
  {X' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} (hx₀' : x₀' ∈ fixedPoints G X')
  {sX : C(X × Z, X')} (hX : IsSmash G x₀ z₀ x₀' sX)

/-! ### Smashing with `Z` on both sides: `f ↦ f ∧ id_Z` -/

section SmashRight

variable {W : Type*} [TopologicalSpace W] [MulAction G W] {w₀ : W}
  {sY : C(Y × Z, W)} (hY : IsSmash G y₀ z₀ w₀ sY)

variable (sX) in
/-- `(f, y, z) ↦ sX (f y, z)`, before descending along `sY`. -/
def smashRightPre : C(BasedEquivariantMaps G Y y₀ X x₀ × (Y × Z), X') :=
  sX.comp ⟨fun p => (p.1.1 p.2.1, p.2.2),
    (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩

include hX hY

theorem smashRightPre_factors :
    Function.FactorsThrough (smashRightPre sX)
      ((ContinuousMap.id (BasedEquivariantMaps G Y y₀ X x₀)).prodMap sY) := by
  rintro ⟨f, y, z⟩ ⟨f', y', z'⟩ hab
  simp only [ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map, Prod.mk.injEq] at hab
  obtain ⟨rfl, hab⟩ := hab
  have key : ∀ y z, sY (y, z) = w₀ → sX (f.1 y, z) = x₀' := fun y z hw => by
    rcases (hY.eq_basepoint_iff y z).1 hw with rfl | rfl
    · rw [f.2.1]
      exact hX.apply_left z
    · exact hX.apply_right _
  change sX (f.1 y, z) = sX (f.1 y', z')
  by_cases hw : sY (y, z) = w₀
  · rw [key y z hw, key y' z' (hab ▸ hw)]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hY.injOn _ _ hab hw)
    rfl

variable [CompactSpace Z] [T2Space W]

/-- The uncurried smash with `id_Z`: `(f, sY (y, z)) ↦ sX (f y, z)`. -/
noncomputable def smashRightUncurried : C(BasedEquivariantMaps G Y y₀ X x₀ × W, X') :=
  (hY.isQuotientMap_prodMap _).lift (smashRightPre sX) (smashRightPre_factors hX hY)

theorem smashRightUncurried_apply (f : BasedEquivariantMaps G Y y₀ X x₀) (y : Y) (z : Z) :
    smashRightUncurried hX hY (f, sY (y, z)) = sX (f.1 y, z) :=
  DFunLike.congr_fun ((hY.isQuotientMap_prodMap _).lift_comp (smashRightPre sX)
    (smashRightPre_factors hX hY)) (f, (y, z))

theorem smashRight_mem (f : BasedEquivariantMaps G Y y₀ X x₀) :
    (smashRightUncurried hX hY).curry f ∈ BasedEquivariantMaps G W w₀ X' x₀' := by
  refine ⟨?_, fun g w => ?_⟩
  · change smashRightUncurried hX hY (f, w₀) = x₀'
    have h := smashRightUncurried_apply hX hY f y₀ z₀
    rw [hY.apply_left] at h
    rw [h, f.2.1]
    exact hX.apply_left z₀
  · obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
    change smashRightUncurried hX hY (f, g • sY (y, z)) = g • smashRightUncurried hX hY (f, sY (y, z))
    rw [← hY.map_smul, smashRightUncurried_apply, smashRightUncurried_apply, f.2.2, hX.map_smul]

/-- **Smashing with `id_Z`**: the based `G`-map `f : Y → X` goes to `f ∧ id_Z : Y ∧ Z → X ∧ Z`,
read through the smash maps `sY` and `sX` (`smashRight_apply`); continuous in `f`. -/
noncomputable def smashRight :
    C(BasedEquivariantMaps G Y y₀ X x₀, BasedEquivariantMaps G W w₀ X' x₀') :=
  (smashRightUncurried hX hY).curry.codRestrict _ (smashRight_mem hX hY)

theorem smashRight_apply (f : BasedEquivariantMaps G Y y₀ X x₀) (y : Y) (z : Z) :
    (smashRight hX hY f).1 (sY (y, z)) = sX (f.1 y, z) :=
  smashRightUncurried_apply hX hY f y z

theorem smashRight_const :
    smashRight hX hY (BasedEquivariantMaps.const hx₀) = BasedEquivariantMaps.const hx₀' := by
  apply Subtype.ext
  ext w
  obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
  rw [smashRight_apply]
  exact hX.apply_left z

end SmashRight

/-! ### Suspending by a sphere with trivial action: `(t, s) ↦ [γ t, s]` -/

section Meridian

variable (hZ : ∀ (g : G) (z : Z), g • z = z)

include hX hZ

omit [CompactSpace Y] [T2Space Y] in
theorem meridian_mem (p : Z × BasedEquivariantMaps G Y y₀ X x₀) :
    (sX.comp ⟨fun y => (p.2.1 y, p.1), by fun_prop⟩) ∈ BasedEquivariantMaps G Y y₀ X' x₀' := by
  refine ⟨?_, fun g y => ?_⟩
  · change sX (p.2.1 y₀, p.1) = x₀'
    rw [p.2.2.1]
    exact hX.apply_left _
  · change sX (p.2.1 (g • y), p.1) = g • sX (p.2.1 y, p.1)
    rw [p.2.2.2, ← hX.map_smul, hZ]

/-- **The meridians** `Z × Map_*(Y, X)^G → Map_*(Y, X')^G`, `(z, f) ↦ (y ↦ sX (f y, z))`, for `Z`
with the trivial action; with `Z = S¹` they suspend generalized loops, `(t, s) ↦ [γ t, s]`. -/
noncomputable def meridian :
    C(Z × BasedEquivariantMaps G Y y₀ X x₀, BasedEquivariantMaps G Y y₀ X' x₀') :=
  ((sX.comp ⟨fun q : (Z × BasedEquivariantMaps G Y y₀ X x₀) × Y => (q.1.2.1 q.2, q.1.1),
      (continuous_eval.comp ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)).prodMk (continuous_fst.comp continuous_fst)⟩).curry).codRestrict _
    fun p => meridian_mem hX hZ p

theorem meridian_apply (z : Z) (f : BasedEquivariantMaps G Y y₀ X x₀) (y : Y) :
    (meridian hX hZ (z, f)).1 y = sX (f.1 y, z) :=
  rfl

theorem meridian_basepoint (f : BasedEquivariantMaps G Y y₀ X x₀) :
    meridian hX hZ (z₀, f) = BasedEquivariantMaps.const hx₀' :=
  Subtype.ext <| ContinuousMap.ext fun _ => hX.apply_right _

theorem meridian_const (z : Z) :
    meridian hX hZ (z, (BasedEquivariantMaps.const hx₀ : BasedEquivariantMaps G Y y₀ X x₀)) =
      BasedEquivariantMaps.const hx₀' :=
  Subtype.ext <| ContinuousMap.ext fun _ => hX.apply_left _

/-- The suspension of a generalized loop `γ` of based `G`-maps by `κ : Iᴷ → Z`: at `t`, the map
`y ↦ sX (γ t y, κ s)`. -/
theorem extLoop_meridian_apply {N K : Type*} (κ : C(I^K, Z)) (hκ : ∀ s ∈ Cube.boundary K, κ s = z₀)
    (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^(N ⊕ K)) (y : Y) :
    (extLoop (meridian hX hZ) (meridian_basepoint hx₀' hX hZ) (meridian_const hx₀ hx₀' hX hZ) κ hκ γ
      t).1 y = sX ((γ fun i => t (Sum.inl i)).1 y, κ fun j => t (Sum.inr j)) :=
  rfl

end Meridian

end Suspension

/-! ## Suspension of `π^{C₂}_{a,b}(S^{p,q})` -/

/-- TauCeti's cube map `I¹ → S¹`, read in `S^{1 + 0σ}`. -/
noncomputable def circleCube : C(I^(Fin 1), RepSphere 1 0) :=
  (RepSphere.underlyingHomeomorph 1 0).symm.toContinuousMap.comp (TauCeti.cubeToSphere 1)

theorem circleCube_boundary (s : I^(Fin 1)) (hs : s ∈ Cube.boundary (Fin 1)) :
    circleCube s = RepSphere.pt 1 0 := by
  change (RepSphere.underlyingHomeomorph 1 0).symm (TauCeti.cubeToSphere 1 s) = _
  rw [Homeomorph.symm_apply_eq, RepSphere.underlyingHomeomorph_pt,
    TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 hs]

/-- The smash map `S^{p,q} × S¹ → S^{p+1,q}` (for `q ≤ p`). -/
noncomputable def trivSmash (p q : ℕ) (hq : q ≤ p) :
    C(RepSphere (p - q) q × RepSphere 1 0, RepSphere (p + 1 - q) q) :=
  (RepSphere.congr (by omega : p - q + 1 = p + 1 - q) (rfl : q + 0 = q)).toContinuousMap.comp
    (RepSphere.smash (p - q) q 1 0)

theorem isSmash_trivSmash (p q : ℕ) (hq : q ≤ p) :
    IsSmash C₂ (RepSphere.pt (p - q) q) (RepSphere.pt 1 0) (RepSphere.pt (p + 1 - q) q)
      (trivSmash p q hq) :=
  (RepSphere.isSmash (p - q) q 1 0).trans _ (RepSphere.congr_pt _ _) (RepSphere.congr_smul _ _)

/-- The smash map `S^{p,q} × S^σ → S^{p+1,q+1}`. -/
noncomputable def signSmash (p q : ℕ) :
    C(RepSphere (p - q) q × RepSphere 0 1, RepSphere (p + 1 - (q + 1)) (q + 1)) :=
  (RepSphere.congr (by omega : p - q + 0 = p + 1 - (q + 1)) (rfl : q + 1 = q + 1)).toContinuousMap.comp
    (RepSphere.smash (p - q) q 0 1)

theorem isSmash_signSmash (p q : ℕ) :
    IsSmash C₂ (RepSphere.pt (p - q) q) (RepSphere.pt 0 1) (RepSphere.pt (p + 1 - (q + 1)) (q + 1))
      (signSmash p q) :=
  (RepSphere.isSmash (p - q) q 0 1).trans _ (RepSphere.congr_pt _ _) (RepSphere.congr_smul _ _)

/-- **The trivial suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q})` (for `q ≤ p`,
`b ≤ a`): a generalized loop `γ` goes to `(t, s) ↦ [γ t, s]`, its exterior product with TauCeti's cube
map `I → S¹` along the meridians of `S^{p,q} ∧ S¹ = S^{p+1,q}`, the suspension coordinate last. -/
noncomputable def c2Suspension (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) :
    C2Pi p q a b → C2Pi (p + 1) q (a + 1) b :=
  HomotopyGroup.congrEquiv (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b))) ∘
    extProd (meridian (isSmash_trivSmash p q hq) fun u z => RepSphere.smul_eq_self u z)
      (meridian_basepoint RepSphere.pt_mem_fixedPoints (isSmash_trivSmash p q hq) _)
      (meridian_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_trivSmash p q hq) _)
      circleCube circleCube_boundary

/-- For `a > b` the trivial suspension is a group homomorphism. -/
noncomputable def c2SuspensionHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero (a + 1 - b)] : C2Pi p q a b →* C2Pi (p + 1) q (a + 1) b :=
  (HomotopyGroup.congrMulEquiv
      (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b)))).toMonoidHom.comp
    (extProdHom (meridian (isSmash_trivSmash p q hq) fun u z => RepSphere.smul_eq_self u z)
      (meridian_basepoint RepSphere.pt_mem_fixedPoints (isSmash_trivSmash p q hq) _)
      (meridian_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_trivSmash p q hq) _)
      circleCube circleCube_boundary)

theorem coe_c2SuspensionHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero (a + 1 - b)] : ⇑(c2SuspensionHom p q a b hq hb) = c2Suspension p q a b hq hb :=
  rfl

/-- **The sign suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1})`: smashing with
`id_{S^σ}`, `f ↦ f ∧ id : S^{bσ} ∧ S^σ → S^{p,q} ∧ S^σ`, on the mapping spaces (`smashRight_apply`),
with `S^{bσ} ∧ S^σ = S^{(b+1)σ}` and `S^{p,q} ∧ S^σ = S^{p+1,q+1}`. -/
noncomputable def c2SignSuspension (p q a b : ℕ) :
    C2Pi p q a b → C2Pi (p + 1) (q + 1) (a + 1) (b + 1) :=
  HomotopyGroup.congrEquiv (finCongr (by omega : a - b = a + 1 - (b + 1))) ∘
    HomotopyGroup.map (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))
      (smashRight_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))

/-- For `a > b` the sign suspension is a group homomorphism. -/
noncomputable def c2SignSuspensionHom (p q a b : ℕ) [NeZero (a - b)] [NeZero (a + 1 - (b + 1))] :
    C2Pi p q a b →* C2Pi (p + 1) (q + 1) (a + 1) (b + 1) :=
  (HomotopyGroup.congrMulEquiv (finCongr (by omega : a - b = a + 1 - (b + 1)))).toMonoidHom.comp
    (HomotopyGroup.mapHom (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))
      (smashRight_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1)))

theorem coe_c2SignSuspensionHom (p q a b : ℕ) [NeZero (a - b)] [NeZero (a + 1 - (b + 1))] :
    ⇑(c2SignSuspensionHom p q a b) = c2SignSuspension p q a b :=
  rfl

end AtlasOfSpheres
