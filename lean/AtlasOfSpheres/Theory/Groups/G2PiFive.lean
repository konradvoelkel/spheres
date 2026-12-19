import AtlasOfSpheres.Theory.Groups.G2LowHomotopy
import AtlasOfSpheres.Theory.Groups.CharacteristicMapSix

/-!
# `π₅(G₂) = 0`

G₂ acts on the imaginary octonions `Im 𝕆 ≅ ℝ⁷` by isometries of determinant `1`, so it maps to
`SO(7)`; the stabilizer `SU(3)` of `ℓ = (0, 1)` goes to the stabilizer `SO(6)` of `e₀`. This is a
map of fibre sequences

```
SU(3) → G₂  → S⁶
  ↓      ↓     ↓ ≅
SO(6) → SO(7) → S⁶
```

The boundary `π₆(S⁶) → π₅(SO(6))` of the lower row is onto, since `π₅(SO(7)) = 0`
(`subsingleton_soPi_seven_five`). By naturality it factors through `π₅(SU(3))`, so
`π₅(SU(3)) → π₅(SO(6))` is onto; both groups are `ℤ`, so it is bijective, and the boundary
`π₆(S⁶) → π₅(SU(3))` of the upper row is onto. Hence `π₅(SU(3)) → π₅(G₂)` is zero; it is also
onto (`isNConnected_SU3_toG2`), so `π₅(G₂) = 0`.

## Main results

* `G2.toSO7`: `G₂ → SO(7)`, continuous, with `G2.toSO7_mulVec`.
* `surjective_boundaryOf_SU3_G2`: the boundary `π₆(S⁶) → π₅(SU(3))` is onto.
* `subsingleton_g2Pi_five`, `g2Pi_five`: `π₅(G₂) = 0`.

## Generality

The matrix of `G₂` on `Im 𝕆` and the comparison of the two fibre sequences hold in every degree;
only the last step is special to degree `5`, where `π₅(SO(7)) = 0` and
`π₅(SU(3)) ≅ π₅(SO(6)) ≅ ℤ`. That the determinant is `1` is shown by connectedness of `G₂`, which
follows from that of `SU(3)` and `S⁶`, not by the invariance of the orientation under the
automorphisms.

## References

* M. Mimura, *The homotopy groups of Lie groups of low rank*, J. Math. Kyoto Univ. 6 (1967),
  131–176: `π₅(G₂) = 0` is in its table (not read for this file; the atlas cites it). The proof
  here, through the comparison with `SO(6) → SO(7) → S⁶`, was written for this file.
-/

noncomputable section

open TauCeti TauCeti.CayleyDickson Metric Matrix
open scoped Quaternion

namespace AtlasOfSpheres

/-! ## Coordinates on `Im 𝕆` -/

/-- The coordinates of an imaginary octonion `(a, b)`: first `b₀`, the coordinate of the base
point `ℓ = (0, 1)`, then `a₁, a₂, a₃, b₁, b₂, b₃`. A linear isometry onto `ℝ⁷`. -/
def imOctCoords : imaginary ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7) where
  toFun x := WithLp.toLp 2 ![x.val.snd.re, x.val.fst.imI, x.val.fst.imJ, x.val.fst.imK,
    x.val.snd.imI, x.val.snd.imJ, x.val.snd.imK]
  map_add' x y := by
    rw [← WithLp.toLp_add]
    congr 1
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext i
    fin_cases i <;> simp
  invFun v := ⟨⟨⟨0, v.ofLp 1, v.ofLp 2, v.ofLp 3⟩, ⟨v.ofLp 0, v.ofLp 4, v.ofLp 5, v.ofLp 6⟩⟩,
    mem_imaginary_iff_re.2 rfl⟩
  left_inv x := by
    have h := mem_imaginary_iff_re.1 x.property
    exact Subtype.ext (CayleyDickson.ext (Quaternion.ext _ _ h.symm rfl rfl rfl)
      (Quaternion.ext _ _ rfl rfl rfl rfl))
  right_inv v := by
    refine WithLp.ofLp_injective 2 ?_
    ext i
    fin_cases i <;> rfl
  norm_map' x := by
    have hx := CayleyDickson.norm_sq_eq x.val
    rw [quaternion_norm_sq, quaternion_norm_sq, mem_imaginary_iff_re.1 x.property] at hx
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      ← Submodule.norm_coe, hx]
    simp [Fin.sum_univ_seven]
    ring

/-- The coordinates of `ℓ` are `e₀`. -/
lemma imOctCoords_base :
    imOctCoords imOctonionSphereBase.val = WithLp.toLp 2 (Pi.single 0 1) := by
  refine WithLp.ofLp_injective 2 ?_
  ext i
  fin_cases i <;> rfl

/-! ## `G₂ → SO(7)` -/

/-- An element of `G₂` as a linear automorphism of `𝕆` and of its inverse. -/
lemma G2.inv_apply_apply (g : G2) (x : DivisionOctonionReal) :
    (g⁻¹).toLinearEquiv (g.toLinearEquiv x) = x :=
  congrArg (fun k : G2 ↦ k.toLinearEquiv x) (inv_mul_cancel g)

/-- An element of `G₂` applied after its inverse. -/
lemma G2.apply_inv_apply (g : G2) (x : DivisionOctonionReal) :
    g.toLinearEquiv ((g⁻¹).toLinearEquiv x) = x :=
  congrArg (fun k : G2 ↦ k.toLinearEquiv x) (mul_inv_cancel g)

/-- An element of `G₂` restricted to `Im 𝕆`, a linear isometry. -/
def G2.imIso (g : G2) : imaginary ℝ ≃ₗᵢ[ℝ] imaginary ℝ where
  toFun x := ⟨g.toLinearEquiv x.val,
    map_mem_imaginary_of_mem_automorphismGroup g.toLinearEquiv_mem x.property⟩
  map_add' x y := Subtype.ext (map_add g.toLinearEquiv x.val y.val)
  map_smul' r x := Subtype.ext (map_smul g.toLinearEquiv r x.val)
  invFun x := ⟨(g⁻¹).toLinearEquiv x.val,
    map_mem_imaginary_of_mem_automorphismGroup (g⁻¹).toLinearEquiv_mem x.property⟩
  left_inv x := Subtype.ext (G2.inv_apply_apply g x.val)
  right_inv x := Subtype.ext (G2.apply_inv_apply g x.val)
  norm_map' x := norm_map_of_mem_automorphismGroup g.toLinearEquiv_mem x.val

/-- An element of `G₂` acting on `ℝ⁷` through the coordinates. -/
def G2.toO7 (g : G2) : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 7) :=
  (imOctCoords.symm.trans g.imIso).trans imOctCoords

/-- The matrix of an element of `G₂` on `ℝ⁷`. -/
def G2.toMatrix7 (g : G2) : Matrix (Fin 7) (Fin 7) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ)).symm
    (g.toO7 : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))

/-- The matrix acts as the element of `G₂`. -/
lemma G2.toMatrix7_mulVec (g : G2) (v : Fin 7 → ℝ) :
    g.toMatrix7 *ᵥ v = (g.toO7 (WithLp.toLp 2 v)).ofLp := by
  rw [← ofLp_toEuclideanCLM (𝕜 := ℝ), G2.toMatrix7, StarAlgEquiv.apply_symm_apply]
  rfl

/-- The matrix is orthogonal. -/
lemma G2.toMatrix7_mem_unitaryGroup (g : G2) : g.toMatrix7 ∈ unitaryGroup (Fin 7) ℝ :=
  Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ)).symm
    (Unitary.linearIsometryEquiv.symm g.toO7).property

/-- The matrix of a product. -/
lemma G2.toMatrix7_mul (g h : G2) : (g * h).toMatrix7 = g.toMatrix7 * h.toMatrix7 := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [← Matrix.mulVec_mulVec, G2.toMatrix7_mulVec, G2.toMatrix7_mulVec, G2.toMatrix7_mulVec]
  simp only [G2.toO7, LinearIsometryEquiv.trans_apply, WithLp.toLp_ofLp,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The matrix of `1`. -/
lemma G2.toMatrix7_one : (1 : G2).toMatrix7 = 1 := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  rw [G2.toMatrix7_mulVec, Matrix.one_mulVec]
  exact congrArg WithLp.ofLp (imOctCoords.apply_symm_apply (WithLp.toLp 2 _))

/-- The entries of the matrix depend continuously on the element of `G₂`. -/
lemma continuous_G2_toMatrix7 : Continuous G2.toMatrix7 := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have h (g : G2) : g.toMatrix7 i j = (g.toMatrix7 *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec_single]
  simp_rw [h, G2.toMatrix7_mulVec]
  have hx : Continuous fun g : G2 ↦
      (g.toLinearEquiv (imOctCoords.symm (WithLp.toLp 2 (Pi.single j 1))).val :
        DivisionOctonionReal) :=
    continuous_toContinuousLinearMap_G2.clm_apply continuous_const
  have hc : Continuous fun g : G2 ↦
      imOctCoords (g.imIso (imOctCoords.symm (WithLp.toLp 2 (Pi.single j 1)))) :=
    imOctCoords.continuous.comp (hx.subtype_mk _)
  exact (PiLp.continuous_apply 2 _ i).comp hc

/-! ## Connectedness and the determinant -/

/-- Every element of `SU(n)` is joined to `1` by a path.

Proof: by induction, through the block embeddings `SU(n) → SU(n + 1)`, which reach every path
component (`isNConnected_suBlock`); `SU(0)` is a point. -/
theorem joined_one_SU (n : ℕ) (A : SU n) : Joined A 1 := by
  induction n with
  | zero => exact Subsingleton.elim A 1 ▸ Joined.refl _
  | succ n ih =>
    obtain ⟨B, hB⟩ := (isNConnected_suBlock n 0 (Nat.zero_le _)).exists_joined A
    exact hB.symm.trans (suBlock_one n ▸ (ih B).map (suBlock n).continuous)

/-- Every element of `G₂` is joined to `1` by a path: it is joined to an element of `SU(3)`
(`isNConnected_SU3_toG2`), and `SU(3)` is path connected. -/
theorem joined_one_G2 (g : G2) : Joined g 1 := by
  obtain ⟨U, hU⟩ := isNConnected_SU3_toG2.exists_joined g
  exact hU.symm.trans (SU3.toG2Map_one ▸ (joined_one_SU 3 U).map SU3.toG2Map.continuous)

/-- $G_2$ is path-connected: each element is joined to $1$ (`joined_one_G2`). -/
instance : PathConnectedSpace G2 :=
  ⟨⟨1⟩, fun g h ↦ (joined_one_G2 g).trans (joined_one_G2 h).symm⟩

/-- **The matrix of an element of `G₂` has determinant `1`.**

Proof: the determinant of an orthogonal matrix is `±1`, so the set where it is `1` is open and
closed; it contains `1`, and `G₂` is connected. -/
theorem G2.det_toMatrix7 (g : G2) : g.toMatrix7.det = 1 := by
  have hsq (k : G2) : k.toMatrix7.det * k.toMatrix7.det = 1 := by
    have h := congrArg Matrix.det (mem_unitaryGroup_iff'.1 (G2.toMatrix7_mem_unitaryGroup k))
    rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_one, star_trivial] at h
  have hc : Continuous fun k : G2 ↦ k.toMatrix7.det := continuous_G2_toMatrix7.matrix_det
  have h1 : (1 : G2).toMatrix7.det = 1 := by rw [G2.toMatrix7_one, Matrix.det_one]
  rcases mul_self_eq_one_iff.1 (hsq g) with h | h
  · exact h
  · obtain ⟨k, hk⟩ := intermediate_value_univ g 1 hc (show (0 : ℝ) ∈ Set.Icc _ _ by
      rw [h, h1]
      norm_num)
    have := hsq k
    rw [show k.toMatrix7.det = 0 from hk, mul_zero] at this
    exact absurd this zero_ne_one

/-- **`G₂ → SO(7)`**: an element of `G₂` acting on `Im 𝕆 ≅ ℝ⁷`. -/
def G2.toSO7 (g : G2) : SO 7 :=
  ⟨g.toMatrix7, mem_specialUnitaryGroup_iff.2 ⟨g.toMatrix7_mem_unitaryGroup, g.det_toMatrix7⟩⟩

/-- `G₂ → SO(7)` as a continuous map. -/
def G2.toSO7Map : C(G2, SO 7) :=
  ⟨G2.toSO7, continuous_G2_toMatrix7.subtype_mk _⟩

/-- `G₂ → SO(7)` sends `1` to `1`. -/
lemma G2.toSO7_one : G2.toSO7 1 = 1 := Subtype.ext G2.toMatrix7_one

/-- The matrix of `g` sends `e₀` to the coordinates of `g ℓ`. -/
lemma G2.toMatrix7_mulVec_single (g : G2) :
    g.toMatrix7 *ᵥ Pi.single 0 1 = (imOctCoords (g • imOctonionSphereBase).val).ofLp := by
  rw [G2.toMatrix7_mulVec, ← imOctCoords_base]
  change (imOctCoords (g.imIso (imOctCoords.symm (imOctCoords imOctonionSphereBase.val)))).ofLp = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-! ## The map of fibre sequences -/

/-- The coordinates of a point of `S⁶` lie on the unit sphere of `ℝ⁷`. -/
lemma imOctCoords_mem_sphere (x : ImOctonionSphere) :
    imOctCoords x.val ∈ sphere (0 : PiLp 2 fun _ : Fin (6 + 1) ↦ ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.1 x.property

/-- The coordinates on `S⁶`, onto the unit sphere of `ℝ⁷`. -/
def imOctSphereCoords : C(ImOctonionSphere, sphere (0 : PiLp 2 fun _ : Fin (6 + 1) ↦ ℝ) 1) :=
  ⟨fun x ↦ ⟨imOctCoords x.val, imOctCoords_mem_sphere x⟩,
    (imOctCoords.continuous.comp continuous_subtypeVal).subtype_mk imOctCoords_mem_sphere⟩

/-- The coordinates on `S⁶` are bijective. -/
lemma bijective_imOctSphereCoords : Function.Bijective imOctSphereCoords := by
  refine ⟨fun x y h ↦ Subtype.ext (imOctCoords.injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
  refine ⟨⟨imOctCoords.symm y.val, ?_⟩, Subtype.ext (imOctCoords.apply_symm_apply y.val)⟩
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.1 y.property

/-- An element of `G₂` fixing `ℓ` fixes `e₀` in `SO(7)`. -/
lemma SU3.toSO7_mem_range (U : SU 3) :
    G2.toSO7 (SU3.toG2Map U) ∈ (Matrix.specialUnitaryOneBlockSucc ℝ 6).range := by
  rw [Matrix.mem_range_specialUnitaryOneBlockSucc_iff]
  change (SU3.toG2 U).toMatrix7 *ᵥ Pi.single 0 1 = Pi.single 0 1
  rw [G2.toMatrix7_mulVec_single,
    show SU3.toG2 U • imOctonionSphereBase = imOctonionSphereBase from SU3.toG2_mem_stabilizer U,
    imOctCoords_base]

/-- **`SU(3) → SO(6)`**: the restriction of `G₂ → SO(7)` to the stabilizers. -/
def SU3.toSO6 : C(SU 3, SO 6) :=
  ⟨fun U ↦ (Matrix.specialUnitaryOneBlockSuccEquivRange ℝ 6).symm
      ⟨G2.toSO7 (SU3.toG2Map U), SU3.toSO7_mem_range U⟩,
    (Matrix.specialUnitaryOneBlockSuccEquivRange ℝ 6).symm.continuous.comp
      ((G2.toSO7Map.continuous.comp SU3.toG2Map.continuous).subtype_mk _)⟩

/-- `SU(3) → SO(6)` followed by the block embedding is `SU(3) → G₂ → SO(7)`. -/
lemma SU3.block_toSO6 (U : SU 3) :
    Matrix.specialUnitaryOneBlockSucc ℝ 6 (SU3.toSO6 U) = G2.toSO7 (SU3.toG2Map U) := by
  rw [← Matrix.coe_specialUnitaryOneBlockSuccEquivRange_apply]
  change ((Matrix.specialUnitaryOneBlockSuccEquivRange ℝ 6)
    ((Matrix.specialUnitaryOneBlockSuccEquivRange ℝ 6).symm _) : SO 7) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

/-- `SU(3) → SO(6)` sends `1` to `1`. -/
lemma SU3.toSO6_one : SU3.toSO6 1 = 1 :=
  Matrix.specialUnitaryOneBlockSucc_injective
    ((SU3.block_toSO6 1).trans ((congrArg G2.toSO7 SU3.toG2Map_one).trans
      (G2.toSO7_one.trans (map_one _).symm)))

/-! ## The boundary -/

/-- **The boundary `π₆(S⁶) → π₅(SU(3))` of `SU(3) → G₂ → S⁶` is onto.**

Proof: naturality for the map of fibre sequences to `SO(6) → SO(7) → S⁶`: the boundary of the
lower row is onto (`π₅(SO(7)) = 0`), the map of the bases is bijective, so `π₅(SU(3)) → π₅(SO(6))`
is onto; between two groups isomorphic to `ℤ` it is then injective. -/
theorem surjective_boundaryOf_SU3_G2 :
    Function.Surjective (isFiberSequence_SU3_G2_imOctonionSphere.boundaryOf
      (Equiv.refl (Option (Fin 5))) (1 : SU 3)) := by
  set S := isFiberSequence_SU3_G2_imOctonionSphere
  set S' := isFiberSequence_specialUnitaryFirstColumn ℝ (n := 6) (by norm_num)
  have hi : G2.toSO7Map.comp SU3.toG2Map =
      (⟨Matrix.specialUnitaryOneBlockSucc ℝ 6, Matrix.continuous_specialUnitaryOneBlockSucc⟩ :
        C(SO 6, SO 7)).comp SU3.toSO6 :=
    ContinuousMap.ext fun U ↦ (SU3.block_toSO6 U).symm
  have hp : (⟨specialUnitaryFirstColumn ℝ 6, continuous_specialUnitaryFirstColumn ℝ 6⟩ :
        C(SO 7, sphere (0 : PiLp 2 fun _ : Fin (6 + 1) ↦ ℝ) 1)).comp G2.toSO7Map =
      imOctSphereCoords.comp ⟨fun g : G2 ↦ g • imOctonionSphereBase, by fun_prop⟩ :=
    ContinuousMap.ext fun g ↦ Subtype.ext (congrArg (WithLp.toLp 2) (G2.toMatrix7_mulVec_single g))
  have hb : imOctSphereCoords imOctonionSphereBase = specialUnitaryFirstColumn ℝ 6 1 := by
    rw [specialUnitaryFirstColumn_one]
    exact Subtype.ext imOctCoords_base
  have nat := fun a ↦ S.boundaryOf_map (Equiv.refl (Option (Fin 5))) S' SU3.toSO6 G2.toSO7Map
    imOctSphereCoords hi hp hb SU3.toSO6_one a
  -- the boundary of the lower row is onto
  have h7 : Subsingleton (HomotopyGroup (Fin 5) (SO 7) 1) := subsingleton_soPi_seven_five
  have hS' : Function.Surjective (S'.boundaryOf (Equiv.refl (Option (Fin 5))) (1 : SO 6)) :=
    fun _ ↦ (S'.mem_range_boundaryOf_iff (map_one (Matrix.specialUnitaryOneBlockSucc ℝ 6))).2
      (Subsingleton.elim _ _)
  have hbase := bijective_homotopyGroupMap (N := Option (Fin 5)) imOctSphereCoords
    bijective_imOctSphereCoords hb
  -- so `π₅(SU(3)) → π₅(SO(6))` is onto, hence bijective
  set ψ := HomotopyGroup.mapHom (N := Fin 5) SU3.toSO6 SU3.toSO6_one
  have hψs : Function.Surjective ψ := fun y ↦ by
    obtain ⟨a', rfl⟩ := hS' y
    obtain ⟨a, rfl⟩ := hbase.2 a'
    exact ⟨_, (nat a).symm⟩
  have hψi : Function.Injective ψ := by
    obtain ⟨e₁⟩ := suPi_five (n := 3) le_rfl
    obtain ⟨e₂⟩ := RealSix.nonempty_soPi_six_five
    let f : ℤ →ₗ[ℤ] ℤ := (e₂.toAddMonoidHom.comp
      (ψ.toAdditive.comp e₁.symm.toAddMonoidHom)).toIntLinearMap
    have hf : Function.Surjective f :=
      e₂.surjective.comp (hψs.comp e₁.symm.surjective)
    have hfi := IsNoetherian.injective_of_surjective_endomorphism f hf
    intro x y hxy
    have := @hfi (e₁ (Additive.ofMul x)) (e₁ (Additive.ofMul y)) (by
      change e₂ (Additive.ofMul (ψ (e₁.symm (e₁ _)))) = e₂ (Additive.ofMul (ψ (e₁.symm (e₁ _))))
      simp only [AddEquiv.symm_apply_apply]
      exact congrArg _ (congrArg Additive.ofMul hxy))
    exact Additive.ofMul.injective (e₁.injective this)
  intro x
  obtain ⟨a', ha'⟩ := hS' (ψ x)
  obtain ⟨a, rfl⟩ := hbase.2 a'
  exact ⟨a, hψi ((nat a).symm.trans ha')⟩

/-- **`π₅(G₂) = 0`.**

Proof: `π₅(SU(3)) → π₅(G₂)` is onto (`isNConnected_SU3_toG2`), and it is zero because every
class of `π₅(SU(3))` is a boundary (`surjective_boundaryOf_SU3_G2`). -/
theorem subsingleton_g2Pi_five : Subsingleton (G2Pi 5) := by
  suffices h : ∀ a : G2Pi 5, a = 1 from ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro a
  have key : ∀ y (h : SU3.toG2Map 1 = y),
      Function.Surjective (HomotopyGroup.mapHom (N := Fin 5) SU3.toG2Map h) := by
    intro y h
    subst h
    exact isNConnected_SU3_toG2.surjective 5 le_rfl 1
  obtain ⟨x, rfl⟩ := key 1 SU3.toG2Map_one a
  obtain ⟨b, rfl⟩ := surjective_boundaryOf_SU3_G2 x
  rw [HomotopyGroup.mapHom_apply, HomotopyGroup.one_def]
  exact isFiberSequence_SU3_G2_imOctonionSphere.map_incl_boundaryOf _ SU3.toG2Map_one b

/-- `π₅(G₂) = 0`, as the atlas states it. -/
theorem g2Pi_five : Nonempty (Additive (G2Pi 5) ≃+ Unit) := by
  have : Subsingleton (Additive (G2Pi 5)) := subsingleton_g2Pi_five
  exact ⟨addEquivUnitOfSubsingleton _⟩

end AtlasOfSpheres
