module

public import AtlasOfSpheres.TauCeti

/-!
# The sphere of an orthogonal representation

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

For a group `G`, a real inner product space `W` and an orthogonal representation
`ρ : G →* (W ≃ₗᵢ[ℝ] W)`, the unit sphere of `W` is a `G`-space, `RepSph ρ`. For `W = V ⊕ ℝ` with
`G` acting trivially on the last line it is the representation sphere `S^V`, the one-point
compactification of `V`; the base point is a `G`-fixed unit vector `e`, the point at infinity.

* `RepSph ρ`, with the action of `G` by `ρ` (`RepSph.toSphere_smul`) and the base point
  `RepSph.pt ρ e`, fixed when `e` is (`RepSph.pt_mem_fixedPoints`), as is its antipode;
* its fixed points are the unit sphere of the fixed subspace `W^G` (`RepSph.fixedSubspace`,
  `RepSph.fixedPointsHomeomorph`), with the base points matching;
* forgetting the action, it is TauCeti's `Sᵏ` for `dim W = k + 1`, with `e` going to the north
  pole (`RepSph.underlyingHomeomorph`), along a reflection that moves `e` to the last vector of an
  orthonormal basis;
* an equivariant linear isometry gives an equivariant homeomorphism (`RepSph.congr`).

The representation spheres `S^{m + nσ}` of `C₂` in `Equivariant.lean` (`RepSphere m n`) are
definitionally `RepSph (signRep m n)`, with the same action and base point (`RepSphere.eq_repSph`,
`RepSphere.toRepSph`).

## References

* T. tom Dieck, _Transformation groups_, de Gruyter, 1987, Chapter II.
* J. P. May et al., _Equivariant homotopy and cohomology theory_, CBMS 91, 1996, Chapter IX.
-/

@[expose] public section

namespace AtlasOfSpheres

open Metric MulAction Module

variable {G : Type*} [Group G] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The sphere of the orthogonal representation `ρ`: the unit sphere of `W`, with `G` acting through
`ρ`. For `W = V ⊕ ℝ` it is the representation sphere `S^V`. -/
@[nolint unusedArguments]
def RepSph (_ρ : G →* (W ≃ₗᵢ[ℝ] W)) : Type _ :=
  sphere (0 : W) 1

namespace RepSph

variable (ρ : G →* (W ≃ₗᵢ[ℝ] W))

/-- A point of `RepSph ρ` as a point of the unit sphere. -/
def toSphere : RepSph ρ ≃ sphere (0 : W) 1 :=
  Equiv.refl _

/-- `RepSph ρ` carries the topology of the unit sphere. -/
instance : TopologicalSpace (RepSph ρ) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : W) 1))

/-- `RepSph ρ` is the unit sphere, as a space. -/
def homeomorphSphere : RepSph ρ ≃ₜ sphere (0 : W) 1 :=
  Homeomorph.refl (sphere (0 : W) 1)

variable {ρ}

/-- `toSphere` after its inverse is the identity of the unit sphere. -/
@[simp]
theorem toSphere_symm_apply (y : sphere (0 : W) 1) : toSphere ρ ((toSphere ρ).symm y) = y :=
  rfl

/-- `homeomorphSphere` and `toSphere` agree as maps. -/
@[simp]
theorem homeomorphSphere_apply (x : RepSph ρ) : homeomorphSphere ρ x = toSphere ρ x :=
  rfl

/-- Two points of `RepSph ρ` are equal when they are equal as vectors of `W`. -/
@[ext]
theorem ext {x y : RepSph ρ} (h : (toSphere ρ x : W) = toSphere ρ y) : x = y :=
  (toSphere ρ).injective (Subtype.ext h)

/-- `G` acts on `RepSph ρ` by `x ↦ ρ g x`. -/
noncomputable instance : SMul G (RepSph ρ) where
  smul g x := (toSphere ρ).symm ⟨ρ g (toSphere ρ x : W), by simp⟩

/-- The vector of `g • x` is `ρ g` applied to the vector of `x`. -/
theorem toSphere_smul (g : G) (x : RepSph ρ) :
    (toSphere ρ (g • x) : W) = ρ g (toSphere ρ x) :=
  rfl

/-- The action of `G` on `RepSph ρ` through `ρ` is a group action. -/
noncomputable instance : MulAction G (RepSph ρ) where
  one_smul x := by ext1; simp [toSphere_smul]
  mul_smul g h x := by ext1; simp [toSphere_smul, LinearIsometryEquiv.coe_mul]

/-- Each `g ∈ G` acts on `RepSph ρ` by a continuous map. -/
instance : ContinuousConstSMul G (RepSph ρ) where
  continuous_const_smul g := by
    have : Continuous fun x : RepSph ρ => (toSphere ρ (g • x) : W) :=
      (ρ g).continuous.comp (continuous_subtypeVal.comp (homeomorphSphere ρ).continuous)
    exact (homeomorphSphere ρ).symm.continuous.comp (continuous_induced_rng.2 this)

/-! ### The base point and its antipode -/

variable (ρ) in
/-- The base point of `RepSph ρ` at a unit vector `e`; for `S^V` it is the point at infinity. -/
def pt (e : sphere (0 : W) 1) : RepSph ρ :=
  (toSphere ρ).symm e

variable (ρ) in
/-- The antipode of the base point; for `S^V` it is the origin of `V`. -/
def antipode (e : sphere (0 : W) 1) : RepSph ρ :=
  (toSphere ρ).symm ⟨-(e : W), by simp⟩

/-- The base point at `e` is the unit vector `e`. -/
@[simp]
theorem coe_toSphere_pt (e : sphere (0 : W) 1) : (toSphere ρ (pt ρ e) : W) = e :=
  rfl

/-- The antipode of the base point at `e` is the unit vector `-e`. -/
@[simp]
theorem coe_toSphere_antipode (e : sphere (0 : W) 1) : (toSphere ρ (antipode ρ e) : W) = -e :=
  rfl

/-- The base point and its antipode are different points. -/
theorem pt_ne_antipode (e : sphere (0 : W) 1) : pt ρ e ≠ antipode ρ e := by
  intro h
  have h' := congrArg (fun x : RepSph ρ => (toSphere ρ x : W)) h
  simp only [coe_toSphere_pt, coe_toSphere_antipode] at h'
  have : (e : W) = 0 := by
    have h2 : (2 : ℝ) • (e : W) = 0 := by rw [two_smul]; nth_rewrite 1 [h']; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  simpa [this] using norm_eq_of_mem_sphere e

/-! ### The fixed points -/

variable (ρ) in
/-- The fixed subspace `W^G` of the representation. -/
def fixedSubspace : Submodule ℝ W where
  carrier := {v | ∀ g, ρ g v = v}
  add_mem' hv hw g := by simp [hv g, hw g]
  zero_mem' g := by simp
  smul_mem' c v hv g := by simp [hv g]

/-- A vector lies in the fixed subspace `W^G` exactly when every `ρ g` fixes it. -/
@[simp]
theorem mem_fixedSubspace {v : W} : v ∈ fixedSubspace ρ ↔ ∀ g, ρ g v = v :=
  Iff.rfl

/-- A point is fixed exactly when it lies in the fixed subspace. -/
theorem mem_fixedPoints_iff (x : RepSph ρ) :
    x ∈ fixedPoints G (RepSph ρ) ↔ (toSphere ρ x : W) ∈ fixedSubspace ρ := by
  refine ⟨fun h g => ?_, fun h g => ?_⟩
  · simpa [toSphere_smul] using congrArg (fun y : RepSph ρ => (toSphere ρ y : W)) (h g)
  · ext1; simp [toSphere_smul, h g]

/-- The base point at a `G`-fixed unit vector `e` is a fixed point of `RepSph ρ`. -/
theorem pt_mem_fixedPoints {e : sphere (0 : W) 1} (he : (e : W) ∈ fixedSubspace ρ) :
    pt ρ e ∈ fixedPoints G (RepSph ρ) :=
  (mem_fixedPoints_iff _).2 he

/-- The antipode of the base point at a `G`-fixed unit vector `e` is a fixed point of `RepSph ρ`. -/
theorem antipode_mem_fixedPoints {e : sphere (0 : W) 1} (he : (e : W) ∈ fixedSubspace ρ) :
    antipode ρ e ∈ fixedPoints G (RepSph ρ) :=
  (mem_fixedPoints_iff _).2 (neg_mem he)

variable (ρ) in
/-- The fixed points of `RepSph ρ` are the unit sphere of the fixed subspace `W^G`. -/
noncomputable def fixedPointsHomeomorph :
    fixedPoints G (RepSph ρ) ≃ₜ sphere (0 : fixedSubspace ρ) 1 where
  toFun x := ⟨⟨toSphere ρ x.1, (mem_fixedPoints_iff x.1).1 x.2⟩,
    mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere (toSphere ρ x.1))⟩
  invFun y := ⟨(toSphere ρ).symm ⟨(y : fixedSubspace ρ),
      mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere y)⟩,
    (mem_fixedPoints_iff _).2 (y : fixedSubspace ρ).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun x : fixedPoints G (RepSph ρ) => (toSphere ρ x.1 : W) :=
      continuous_subtypeVal.comp ((homeomorphSphere ρ).continuous.comp continuous_subtypeVal)
    exact (h.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun y : sphere (0 : fixedSubspace ρ) 1 => ((y : fixedSubspace ρ) : W) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact ((homeomorphSphere ρ).symm.continuous.comp (h.subtype_mk _)).subtype_mk _

/-- The fixed-points homeomorphism is the identity on the underlying vectors. -/
@[simp]
theorem coe_fixedPointsHomeomorph (x : fixedPoints G (RepSph ρ)) :
    ((fixedPointsHomeomorph ρ x : fixedSubspace ρ) : W) = toSphere ρ x.1 :=
  rfl

/-- The fixed-points homeomorphism sends the base point at a fixed `e` to `e`. -/
theorem fixedPointsHomeomorph_pt {e : sphere (0 : W) 1} (he : (e : W) ∈ fixedSubspace ρ) :
    fixedPointsHomeomorph ρ ⟨pt ρ e, pt_mem_fixedPoints he⟩ =
      ⟨⟨e, he⟩, mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere e)⟩ :=
  rfl

/-! ### Equivariant isometries -/

variable {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  {ρ' : G →* (W' ≃ₗᵢ[ℝ] W')}

variable (ρ ρ') in

/-- An equivariant linear isometry `W ≃ W'` gives a homeomorphism `RepSph ρ ≃ₜ RepSph ρ'`,
equivariant by `RepSph.congr_smul`. -/
noncomputable def congr (φ : W ≃ₗᵢ[ℝ] W') : RepSph ρ ≃ₜ RepSph ρ' :=
  (homeomorphSphere ρ).trans ((φ.toHomeomorph.subtype fun x => by simp).trans
    (homeomorphSphere ρ').symm)

/-- The homeomorphism `congr φ` acts on vectors as `φ`. -/
@[simp]
theorem coe_toSphere_congr (φ : W ≃ₗᵢ[ℝ] W') (x : RepSph ρ) :
    (toSphere ρ' (congr ρ ρ' φ x) : W') = φ (toSphere ρ x) :=
  rfl

/-- `congr φ` is `G`-equivariant when `φ` intertwines `ρ` and `ρ'`. -/
theorem congr_smul (φ : W ≃ₗᵢ[ℝ] W') (hφ : ∀ g v, φ (ρ g v) = ρ' g (φ v)) (g : G)
    (x : RepSph ρ) : congr ρ ρ' φ (g • x) = g • congr ρ ρ' φ x := by
  ext1; simp [toSphere_smul, hφ]

/-- `congr φ` sends the base point at `e` to the base point at `e'` when `φ e = e'`. -/
theorem congr_pt (φ : W ≃ₗᵢ[ℝ] W') {e : sphere (0 : W) 1} {e' : sphere (0 : W') 1}
    (he : φ e = e') : congr ρ ρ' φ (pt ρ e) = pt ρ' e' := by
  ext1; simp [he]

/-! ### The underlying sphere -/

variable [FiniteDimensional ℝ W]

/-- A linear isometry of `W` with `ℝ^{k+1}` that sends the unit vector `e` to the last basis vector:
an orthonormal basis followed by the reflection that moves the image of `e` there. -/
noncomputable def isometryEuclidean {k : ℕ} (hk : finrank ℝ W = k + 1) (e : sphere (0 : W) 1) :
    W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  let b := ((stdOrthonormalBasis ℝ W).reindex (finCongr hk)).repr
  b.trans (ℝ ∙ (b e - EuclideanSpace.single (Fin.last k) 1))ᗮ.reflection

/-- `isometryEuclidean hk e` sends `e` to the last standard basis vector. -/
theorem isometryEuclidean_apply_self {k : ℕ} (hk : finrank ℝ W = k + 1) (e : sphere (0 : W) 1) :
    isometryEuclidean hk e e = EuclideanSpace.single (Fin.last k) 1 := by
  simp only [isometryEuclidean, LinearIsometryEquiv.trans_apply]
  apply Submodule.reflection_sub
  simp

variable (ρ) in
/-- Forgetting the action, `RepSph ρ` is TauCeti's `Sᵏ` for `dim W = k + 1`, with the unit vector
`e` going to the north pole. -/
noncomputable def underlyingHomeomorph {k : ℕ} (hk : finrank ℝ W = k + 1) (e : sphere (0 : W) 1) :
    RepSph ρ ≃ₜ Sphere k :=
  (homeomorphSphere ρ).trans ((isometryEuclidean hk e).toHomeomorph.subtype fun x => by simp)

/-- The underlying homeomorphism sends the base point at `e` to the north pole of `Sᵏ`. -/
theorem underlyingHomeomorph_pt {k : ℕ} (hk : finrank ℝ W = k + 1) (e : sphere (0 : W) 1) :
    underlyingHomeomorph ρ hk e (pt ρ e) = Sphere.pt k :=
  Subtype.ext ((isometryEuclidean_apply_self hk e).trans (TauCeti.coe_sphereNorthPole k).symm)

end RepSph

end AtlasOfSpheres
