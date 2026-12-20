import AtlasOfSpheres.Theory.Groups.ClassicalGroups
import AtlasOfSpheres.TauCeti
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.IteratedLoopSpace.Basic

/-!
# The J-homomorphism

`J : πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ)` (G. W. Whitehead). A rotation `A` of `ℝⁿ` acts on `Sⁿ = ℝⁿ ∪ {∞}` and
fixes `∞`, so `A ↦ A ∘ q` is a map `SO(n) → Ωⁿ Sⁿ` into the component of the collapse
`q : Iⁿ → Iⁿ/∂Iⁿ = Sⁿ`. Multiplying by the inverse loop of `q` and moving the base point `q · q⁻¹`
to the constant loop gives `πᵢ(SO(n)) → πᵢ(Ωⁿ Sⁿ) = πᵢ₊ₙ(Sⁿ)`.

The collapse is explicit: `s ↦ v / b` with `v = 2s - 1` and `b = ∏ⱼ 4 sⱼ (1 - sⱼ)`, which is `0`
exactly on the boundary, followed by the inverse of the stereographic projection from `∞`.
`cubeCollapse_eq_pt_iff` and `cubeCollapse_injOn` say that `q` is this quotient map.
Another choice of it or the other order of multiplication changes `J` at most by its sign.

## Main definitions

* `cubeCollapse n`: the collapse `q`, as an `n`-fold loop of `Sⁿ`;
* `rotateLoop n`: the map `SO(n) → Ωⁿ Sⁿ`, `A ↦ A ∘ q`;
* `jHom n i d`: the map of the atlas map `j_homomorphism`.

## Main results

* `cubeCollapse_eq_pt_iff`: `q` sends exactly the boundary of the cube to the base point;
* `cubeCollapse_injOn`: `q` is one-to-one on the interior of the cube.

## Generality

The collapse and the map `A ↦ A ∘ q` are defined for every `n`, and `jHom` for `n > 0` and
`d = i + n`.

## References

* G. W. Whitehead, *On the homotopy groups of spheres and rotation groups*, Ann. of Math. 43
  (1942): not read; the construction above is the standard one.
-/

namespace AtlasOfSpheres

open scoped unitInterval Topology Topology.Homotopy
open Metric Matrix

variable {n : ℕ}

/-- The point of `Sⁿ = ℝⁿ ∪ {∞}` with homogeneous coordinates `(v : b)`: the inverse stereographic
projection of `v / b`, and `∞`, the base point, for `b = 0`. -/
noncomputable def finitePoint (v : Fin n → ℝ) (b : ℝ) (h : 0 < v ⬝ᵥ v + b ^ 2) : Sphere n :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun j ↦ 2 * b * v j / (v ⬝ᵥ v + b ^ 2))
      ((v ⬝ᵥ v - b ^ 2) / (v ⬝ᵥ v + b ^ 2)) : Fin (n + 1) → ℝ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
    have h0 := h.ne'
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, div_pow, mul_pow]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have : ∑ j, v j ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
    rw [this, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h0)]
    ring⟩

/-- The centred coordinates `2s - 1` of a point of the cube. -/
def centred (s : Fin n → I) (j : Fin n) : ℝ := 2 * (s j : ℝ) - 1

/-- `∏ⱼ 4 sⱼ (1 - sⱼ)`: `1` at the centre of the cube and `0` exactly on its boundary. -/
def bump (s : Fin n → I) : ℝ := ∏ j, 4 * (s j : ℝ) * (1 - s j)

/-- `∏ⱼ 4 sⱼ (1 − sⱼ)` vanishes on the boundary of the cube. -/
theorem bump_eq_zero {s : Fin n → I} (h : s ∈ Cube.boundary (Fin n)) : bump s = 0 := by
  obtain ⟨j, hj⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hj with hj | hj <;> simp [hj]

/-- `|v|² + b²` is positive for the centred coordinates `v` and the bump `b` of a point of the cube.
-/
theorem dotProduct_self_add_bump_pos (s : Fin n → I) :
    0 < centred s ⬝ᵥ centred s + bump s ^ 2 := by
  have h0 : 0 ≤ centred s ⬝ᵥ centred s := by
    simpa [dotProduct] using Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (centred s j)
  rcases h0.lt_or_eq with h | h
  · positivity
  · have hv : centred s = 0 := dotProduct_self_eq_zero.1 h.symm
    have hb : bump s = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have := congrFun hv j
      simp only [centred, Pi.zero_apply] at this
      have hs : (s j : ℝ) = 1 / 2 := by linarith
      rw [hs]; norm_num
    rw [← h, hb]; norm_num

/-- A rotation preserves the squared norm: `|A v|² = |v|²`. -/
theorem dotProduct_rotate (A : SO n) (v : Fin n → ℝ) :
    (A.val *ᵥ v) ⬝ᵥ (A.val *ᵥ v) = v ⬝ᵥ v := by
  have h : A.valᵀ * A.val = 1 :=
    (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 A.property).1
  rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

/-- `|A v|² + b²` is positive for the rotated centred coordinates of a point of the cube. -/
theorem rotate_pos (A : SO n) (s : Fin n → I) :
    0 < (A.val *ᵥ centred s) ⬝ᵥ (A.val *ᵥ centred s) + bump s ^ 2 := by
  rw [dotProduct_rotate]; exact dotProduct_self_add_bump_pos s

/-- The point with homogeneous coordinates `(v : 0)` is the base point `∞`. -/
theorem finitePoint_zero {v : Fin n → ℝ} {b : ℝ} (h : 0 < v ⬝ᵥ v + b ^ 2) (hb : b = 0) :
    finitePoint v b h = Sphere.pt n := by
  subst hb
  have h' : v ⬝ᵥ v ≠ 0 := by simpa using h.ne'
  apply Subtype.ext
  ext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [finitePoint, Sphere.pt, TauCeti.sphereNorthPole, h']
  · simp [finitePoint, Sphere.pt, TauCeti.sphereNorthPole]

/-- `(A, s) ↦ A · q(s)`. -/
noncomputable def rotateCollapse (n : ℕ) : C(SO n × (Fin n → I), Sphere n) where
  toFun x := finitePoint (x.1.val *ᵥ centred x.2) (bump x.2) (rotate_pos x.1 x.2)
  continuous_toFun := by
    have hc : Continuous fun x : SO n × (Fin n → I) ↦ centred x.2 :=
      continuous_pi fun j ↦ by unfold centred; fun_prop
    have hv : Continuous fun x : SO n × (Fin n → I) ↦ x.1.val *ᵥ centred x.2 :=
      (continuous_subtypeVal.comp continuous_fst).matrix_mulVec hc
    have hb : Continuous fun x : SO n × (Fin n → I) ↦ bump x.2 := by unfold bump; fun_prop
    have hd := (hv.dotProduct hv).add (hb.pow 2)
    have hd0 (x : SO n × (Fin n → I)) := (rotate_pos x.1 x.2).ne'
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)) _
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact ((hv.dotProduct hv).sub (hb.pow 2)).div hd hd0
    · simp only [Fin.snoc_castSucc]
      exact ((continuous_const.mul hb).mul ((continuous_apply j).comp hv)).div hd hd0

/-- The map `SO(n) → Ωⁿ Sⁿ`, `A ↦ A ∘ q`. -/
noncomputable def rotateLoop (n : ℕ) : C(SO n, GenLoop (Fin n) (Sphere n) (Sphere.pt n)) where
  toFun A := ⟨(rotateCollapse n).curry A, fun s hs ↦
    finitePoint_zero (rotate_pos A s) (bump_eq_zero hs)⟩
  continuous_toFun := Continuous.subtype_mk (rotateCollapse n).curry.continuous _

/-- The collapse `q : Iⁿ → Iⁿ/∂Iⁿ = Sⁿ`. -/
noncomputable def cubeCollapse (n : ℕ) : GenLoop (Fin n) (Sphere n) (Sphere.pt n) := rotateLoop n 1

/-! ### The collapse is one-to-one inside the cube -/

/-- `∏ⱼ 4 sⱼ (1 − sⱼ)` is positive off the boundary of the cube. -/
theorem bump_pos {s : Fin n → I} (h : s ∉ Cube.boundary (Fin n)) : 0 < bump s := by
  refine Finset.prod_pos fun j _ ↦ ?_
  have h' : s j ≠ 0 ∧ s j ≠ 1 := not_or.1 fun hj ↦ h ⟨j, hj⟩
  have h0 : 0 < (s j : ℝ) := unitInterval.pos_iff_ne_zero.2 h'.1
  have h1 : (s j : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h'.2
  have : 0 < 1 - (s j : ℝ) := by linarith
  positivity

/-- The collapse `q` sends `s` to the point with homogeneous coordinates `(2s − 1 : b(s))`. -/
theorem cubeCollapse_apply (s : Fin n → I) : cubeCollapse n s =
    finitePoint (centred s) (bump s) (dotProduct_self_add_bump_pos s) := by
  have e : (1 : SO n).val *ᵥ centred s = centred s := one_mulVec _
  apply Subtype.ext
  change (finitePoint ((1 : SO n).val *ᵥ centred s) (bump s) (rotate_pos 1 s)).val = _
  simp only [finitePoint, e]

/-- The first `n` coordinates of `q s` are `2 b v / (|v|² + b²)`, with `v = 2s − 1`. -/
theorem cubeCollapse_coord (s : Fin n → I) (j : Fin n) : (cubeCollapse n s).val j.castSucc =
    2 * bump s * centred s j / (centred s ⬝ᵥ centred s + bump s ^ 2) := by
  rw [cubeCollapse_apply]
  simp [finitePoint]

/-- The last coordinate of `q s` is `(|v|² − b²) / (|v|² + b²)`, with `v = 2s − 1`. -/
theorem cubeCollapse_last (s : Fin n → I) : (cubeCollapse n s).val (Fin.last n) =
    (centred s ⬝ᵥ centred s - bump s ^ 2) / (centred s ⬝ᵥ centred s + bump s ^ 2) := by
  rw [cubeCollapse_apply]
  simp [finitePoint]

/-- `q` goes to the base point exactly on the boundary of the cube. -/
theorem cubeCollapse_eq_pt_iff {s : Fin n → I} :
    cubeCollapse n s = Sphere.pt n ↔ s ∈ Cube.boundary (Fin n) := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun h ↦ GenLoop.boundary (cubeCollapse n) s h⟩
  have hl : (cubeCollapse n s).val (Fin.last n) = 1 := by
    rw [h]; simp [Sphere.pt, TauCeti.sphereNorthPole]
  rw [cubeCollapse_last, div_eq_one_iff_eq (dotProduct_self_add_bump_pos s).ne'] at hl
  nlinarith [bump_pos hs]

/-- If `v(s') = c v(s)` with `c ≥ 1`, then `b(s') ≤ b(s)`. -/
theorem bump_le_of_centred {s s' : Fin n → I} {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ j, centred s' j = c * centred s j) : bump s' ≤ bump s := by
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · have := (s' j).property.1
    have : 0 ≤ 1 - (s' j : ℝ) := sub_nonneg.2 (s' j).property.2
    positivity
  · have e (t : Fin n → I) : 4 * (t j : ℝ) * (1 - t j) = 1 - centred t j ^ 2 := by
      unfold centred; ring
    rw [e, e, h j, mul_pow]
    nlinarith [sq_nonneg (centred s j), one_le_pow₀ (n := 2) hc]

/-- `q` is one-to-one on the interior of the cube. -/
theorem cubeCollapse_injOn : Set.InjOn (cubeCollapse n) (Cube.boundary (Fin n))ᶜ := by
  -- the homogeneous coordinates are proportional, `b(s) v(s') = b(s') v(s)`
  have prop {s s' : Fin n → I} (hs : s ∉ Cube.boundary (Fin n))
      (hs' : s' ∉ Cube.boundary (Fin n)) (h : cubeCollapse n s = cubeCollapse n s') (j : Fin n) :
      centred s' j = bump s' / bump s * centred s j := by
    have hl := congrArg (fun x : Sphere n ↦ x.val (Fin.last n)) h
    have hj := congrArg (fun x : Sphere n ↦ x.val j.castSucc) h
    simp only [cubeCollapse_last, cubeCollapse_coord] at hl hj
    have hb := bump_pos hs
    have hb' := bump_pos hs'
    have hd := dotProduct_self_add_bump_pos s
    have hd' := dotProduct_self_add_bump_pos s'
    set d := centred s ⬝ᵥ centred s + bump s ^ 2
    set d' := centred s' ⬝ᵥ centred s' + bump s' ^ 2
    have h1 : bump s ^ 2 * d' = bump s' ^ 2 * d := by
      rw [div_eq_div_iff hd.ne' hd'.ne'] at hl
      simp only [d, d'] at hl ⊢
      linarith
    rw [div_eq_div_iff hd.ne' hd'.ne'] at hj
    rw [div_mul_eq_mul_div, eq_div_iff hb.ne']
    have h2 : bump s * d' * (centred s j * bump s' - centred s' j * bump s) = 0 := by
      linear_combination (bump s' / 2) * hj - centred s' j * h1
    have := (mul_eq_zero.1 h2).resolve_left (mul_pos hb hd').ne'
    linarith
  have key {s s' : Fin n → I} (hs : s ∉ Cube.boundary (Fin n))
      (hs' : s' ∉ Cube.boundary (Fin n)) (h : cubeCollapse n s = cubeCollapse n s')
      (hle : bump s ≤ bump s') : s = s' := by
    have hb := bump_pos hs
    have hc : 1 ≤ bump s' / bump s := (one_le_div hb).2 hle
    have he : bump s' = bump s := (bump_le_of_centred hc (prop hs hs' h)).antisymm hle
    funext j
    have := prop hs hs' h j
    rw [he, div_self hb.ne', one_mul] at this
    unfold centred at this
    exact Subtype.ext (by linarith)
  intro s hs s' hs' h
  rcases le_total (bump s) (bump s') with hle | hle
  · exact key hs hs' h hle
  · exact (key hs' hs h.symm hle).symm

section Translate

variable {N X : Type*} [TopologicalSpace X] [DecidableEq N] {x : X}

/-- Multiplication `f ↦ f · q⁻¹` in a loop space, in the direction `j`. -/
noncomputable def translateLoop (j : N) (q : GenLoop N X x) : C(GenLoop N X x, GenLoop N X x) where
  toFun f := GenLoop.fromLoop j ((GenLoop.toLoop j f).trans (GenLoop.toLoop j q).symm)
  continuous_toFun := (GenLoop.continuous_fromLoop j).comp
    (Path.continuous_trans.comp ((GenLoop.continuous_toLoop j).prodMk continuous_const))

/-- The path from `q · q⁻¹` to the constant loop. -/
noncomputable def translatePath (j : N) (q : GenLoop N X x) :
    Path (translateLoop j q q) GenLoop.const :=
  let p := GenLoop.toLoop j q
  let H := (Path.Homotopy.reflTransSymm p).symm
  { toFun := fun t ↦ GenLoop.fromLoop j (H.eval t)
    continuous_toFun := (GenLoop.continuous_fromLoop j).comp
      (Path.continuous_uncurry_iff.1 H.continuous)
    source' := by rw [Path.Homotopy.eval_zero]; rfl
    target' := by
      rw [Path.Homotopy.eval_one]
      exact GenLoop.ext _ _ fun _ ↦ rfl }

end Translate

/-- `πₘ₊₁(Ωⁿ X) ≅ πₘ₊₁₊ₙ(X)` for the loop space of maps of the cube (TauCeti). -/
noncomputable def piGenLoopMulEquiv (X : TauCeti.BasedTopologicalSpace.{0}) (n m : ℕ) :
    HomotopyGroup.Pi (m + 1) (GenLoop (Fin n) X.carrier X.basepoint) GenLoop.const ≃*
      HomotopyGroup.Pi (m + 1 + n) X.carrier X.basepoint :=
  (HomotopyGroup.homeomorphMulEquivOfEq
    (TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph n X).symm
    (TauCeti.BasedTopologicalSpace.iteratedLoopSpaceHomeomorph_symm_const n X)).trans
    (X.piIteratedLoopSpaceMulEquiv n m)

/-- `J` in degree `m + 1`. -/
noncomputable def jHomSucc (n m : ℕ) (hn : 0 < n) : SOPi n (m + 1) →* SpherePi n (m + 1 + n) :=
  let j : Fin n := ⟨0, hn⟩
  let q := cubeCollapse n
  ((piGenLoopMulEquiv ⟨Sphere n, Sphere.pt n⟩ n m).toMonoidHom.comp
    (TauCeti.homotopyGroupMulEquivOfPath (N := Fin (m + 1)) (translatePath j q)).toMonoidHom).comp
    (HomotopyGroup.mapHom (N := Fin (m + 1)) ((translateLoop j q).comp (rotateLoop n)) rfl)

/-- `J : πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ)`, the map of the atlas map `j_homomorphism`. -/
noncomputable def jHom (n i d : ℕ) [NeZero i] [NeZero d] (hn : 0 < n) (h : d = i + n) :
    Additive (SOPi n i) →+ Additive (SpherePi n d) :=
  have hi : i = i - 1 + 1 := (Nat.succ_pred_eq_of_ne_zero (NeZero.ne i)).symm
  (SpherePi.castHom (by omega)).comp ((jHomSucc n (i - 1) hn).toAdditive.comp
    (HomotopyGroup.congrMulEquiv (finCongr hi)).toAdditive.toAddMonoidHom)

end AtlasOfSpheres
