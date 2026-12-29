module

public import AtlasOfSpheres.Theory.Equivariant.RepresentationSphere
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Unstable `C₂`-equivariant homotopy groups of representation spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. The real
definitions behind the `c2_unstable` atlas (`lean/DEFINITIONS.md` §2), on mathlib and TauCeti only.

## Equivariant homotopy groups, for any group `G`

For based `G`-spaces `(Y, y₀)` and `(X, x₀)`, `x₀` fixed, the based `G`-maps `Y → X` form a subspace
`BasedEquivariantMaps G Y y₀ X x₀` of `C(Y, X)` (compact-open topology): the `G`-fixed points of the
based mapping space `Map_*(Y, X)`, on which `G` acts by conjugation. Its homotopy group at the
constant map,

`EquivariantHomotopyGroup G Y y₀ X x₀ N = π_N (Map_*(Y, X)^G)`,

is, by the exponential law, the set of `G`-homotopy classes of based `G`-maps `S^N ∧ Y → X`, where
`S^N = I^N / ∂I^N` carries the trivial action. So for a representation sphere `Y = S^W`,
`π_N (Map_*(S^W, X)^G) = [S^{N + W}, X]^G_* = π^G_{N + W}(X)`. The definition is mathlib's
`HomotopyGroup` of a space, as for the classical `πᵢ(Sⁿ)` (`SpherePi`), so the group structure
(`N` nonempty: concatenation along a cube coordinate with trivial action), its commutativity (`N`
with two elements) and functoriality (TauCeti's `HomotopyGroup.map`, `mapHom`) come for free. The
sign coordinates of `S^W` carry no such structure: `[S^{bσ}, X]^{C₂}_*` is only a pointed set.

Evaluation at a `G`-fixed point `y₁` of `Y` sends a based `G`-map to a point of `X^G`
(`BasedEquivariantMaps.evalFixed`); on homotopy groups it is the fixed-point map whenever
`Y^G = {y₀, y₁}`, as for `S^{bσ}`.

## `C₂` and its representation spheres

`C₂` is the group `ℤˣ = {±1}`; `σ = -1` acts on the sign representation by `-1`. The representation
sphere `S^{m + nσ}` is the unit sphere of `ℝ^{nσ} ⊕ ℝ^{m+1}` (`RepSphere m n`), the sign coordinates
first and the trivial ones last; it is the one-point compactification of `ℝ^m ⊕ ℝ^{nσ}` by
stereographic projection from its base point, the last basis vector (`RepSphere.pt`), as in
TauCeti's spheres. Hence:

* its fixed points are the unit sphere of the trivial summand, TauCeti's `Sᵐ`, with the base points
  matching (`RepSphere.fixedPointsHomeomorph`);
* forgetting the action, it is TauCeti's `Sⁿ⁺ᵐ`, with the base points matching
  (`RepSphere.underlyingHomeomorph`).

The atlas indexes like motivic spheres: `S^{p,q} = S^{(p-q) + qσ}` (`RepSphere (p - q) q`, `q ≤ p`)
and

`C2Pi p q a b = π^{C₂}_{a,b}(S^{p,q}) = [S^{a,b}, S^{p,q}]^{C₂}_* = π_{a-b}(Map_*(S^{bσ},
S^{p,q})^{C₂})`,

a group for `a - b ≥ 1` and abelian for `a - b ≥ 2`. The fixed-point map
`c2FixedPoints p q a b : C2Pi p q a b → π_{a-b}(S^{p-q})` restricts a map to fixed points:
`(S^{bσ})^{C₂}` is `S⁰ = {pt, southPole}`, so it is evaluation at the south pole, followed by
`(S^{p,q})^{C₂} ≅ S^{p-q}`; for `a - b ≥ 1` it is a homomorphism (`c2FixedPointsHom`).

`RepSphere m n` is definitionally `RepSph (signRep m n)` (`RepresentationSphere.lean`), the sphere of an
orthogonal representation of any group, with the same topology, action and base point
(`RepSphere.eq_repSph`, `RepSphere.toRepSph`, `RepSphere.pt_eq_repSph_pt`); the coordinates of
`ℝ^{nσ} ⊕ ℝ^{m+1}` are what this file adds.

`RepSphereSmash.lean` proves `S^V ∧ S^W ≅ S^{V ⊕ W}` for representation spheres;
`EquivariantSmash.lean` the exponential law, and with the case `S^N ∧ S^{bσ} ≅ S^{N + bσ}`
`C2Pi p q a b ≃ [S^{a,b}, S^{p,q}]^{C₂}_*` (`c2PiEquiv`); `EquivariantHomotopy.lean` adds that these
are the `C₂`-homotopy classes, that the group law is the pinch, and the underlying map to `πₐ(Sᵖ)`;
`EquivariantSuspension.lean` the trivial and sign suspensions.
`EquivariantStable.lean` defines the stable stems `C2StablePi s w` as the colimit under the
`ρ`-suspension.

## References

* J. P. May et al., _Equivariant homotopy and cohomology theory_, CBMS 91, 1996, Chapters I and IX.
* T. tom Dieck, _Transformation groups_, de Gruyter, 1987, Chapter II.
* S. Araki and K. Iriye, _Equivariant stable homotopy groups of spheres with involutions. I_,
  Osaka J. Math. 19 (1982), §1.
-/

@[expose] public section

namespace AtlasOfSpheres

open Metric MulAction

/-! ## Based equivariant maps and their homotopy groups -/

section General

variable (G : Type*) [Group G]
  (Y : Type*) [TopologicalSpace Y] [MulAction G Y] (y₀ : Y)
  (X : Type*) [TopologicalSpace X] [MulAction G X] (x₀ : X)

/-- The based `G`-maps `(Y, y₀) → (X, x₀)`, a subspace of `C(Y, X)` with the compact-open topology:
the `G`-fixed points of the based mapping space `Map_*(Y, X)`. -/
def BasedEquivariantMaps : Set C(Y, X) :=
  {f | f y₀ = x₀ ∧ ∀ (g : G) (y : Y), f (g • y) = g • f y}

variable {G Y y₀ X x₀}

/-- The constant map at a `G`-fixed base point: the base point of the space of based `G`-maps. -/
def BasedEquivariantMaps.const (hx₀ : x₀ ∈ fixedPoints G X) : BasedEquivariantMaps G Y y₀ X x₀ :=
  ⟨ContinuousMap.const Y x₀, rfl, fun g _ => (hx₀ g).symm⟩

variable (G Y y₀ X x₀) in
/-- `π_N (Map_*(Y, X)^G)`, the homotopy group of the space of based `G`-maps at the constant map:
the `G`-homotopy classes of based `G`-maps `S^N ∧ Y → X`, `S^N = I^N / ∂I^N` with trivial action.
For a representation sphere `Y = S^W` it is `π^G_{N + W}(X)`. -/
abbrev EquivariantHomotopyGroup (N : Type*) (hx₀ : x₀ ∈ fixedPoints G X) : Type _ :=
  HomotopyGroup N (BasedEquivariantMaps G Y y₀ X x₀) (BasedEquivariantMaps.const hx₀)

/-- Evaluation at a `G`-fixed point `y₁` of `Y`: a based `G`-map sends it to a `G`-fixed point of
`X`. -/
def BasedEquivariantMaps.evalFixed (y₁ : Y) (hy₁ : y₁ ∈ fixedPoints G Y) :
    C(BasedEquivariantMaps G Y y₀ X x₀, fixedPoints G X) where
  toFun f := ⟨f.1 y₁, fun g => by rw [← f.2.2 g y₁, hy₁ g]⟩
  continuous_toFun :=
    ((continuous_eval_const y₁).comp continuous_subtypeVal).subtype_mk _

/-- Evaluation at a fixed point sends the constant map to the base point `x₀` of `X^G`. -/
@[simp]
theorem BasedEquivariantMaps.evalFixed_const (hx₀ : x₀ ∈ fixedPoints G X) (y₁ : Y)
    (hy₁ : y₁ ∈ fixedPoints G Y) :
    evalFixed (y₀ := y₀) y₁ hy₁ (const hx₀) = ⟨x₀, hx₀⟩ :=
  rfl

end General

/-! ## The group `C₂` and its representations `ℝ^{nσ} ⊕ ℝ^{m+1}` -/

/-- The group of order two, as the units `{±1}` of `ℤ`. -/
abbrev C₂ : Type := ℤˣ

/-- `ℝ^{nσ} ⊕ ℝ^{m+1}`: `n` sign coordinates first, then `m + 1` trivial ones. -/
abbrev RepSpace (m n : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin (m + 1))

/-- The action of `σ = -1` on `ℝ^{nσ} ⊕ ℝ^{m+1}`: `-1` on the sign coordinates. -/
noncomputable def signInvolution (m n : ℕ) : RepSpace m n ≃ₗᵢ[ℝ] RepSpace m n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    Sum.elim (fun _ => LinearIsometryEquiv.neg ℝ) (fun _ => LinearIsometryEquiv.refl ℝ ℝ) i

/-- The involution `σ` negates the sign coordinates. -/
@[simp]
theorem signInvolution_inl (m n : ℕ) (x : RepSpace m n) (j : Fin n) :
    signInvolution m n x (Sum.inl j) = -x (Sum.inl j) :=
  rfl

/-- The involution `σ` fixes the trivial coordinates. -/
@[simp]
theorem signInvolution_inr (m n : ℕ) (x : RepSpace m n) (i : Fin (m + 1)) :
    signInvolution m n x (Sum.inr i) = x (Sum.inr i) :=
  rfl

/-- The sign involution squares to the identity: `σ² = 1`. -/
theorem signInvolution_mul_self (m n : ℕ) : signInvolution m n * signInvolution m n = 1 := by
  ext x i
  rcases i with j | i <;> simp

/-- The orthogonal representation `m + nσ` of `C₂` on `ℝ^{nσ} ⊕ ℝ^{m+1}` (`m` plus the trivial line
of the unit-sphere model). -/
noncomputable def signRep (m n : ℕ) : C₂ →* (RepSpace m n ≃ₗᵢ[ℝ] RepSpace m n) where
  toFun u := if u = 1 then 1 else signInvolution m n
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [signInvolution_mul_self]

/-- Every `u ∈ C₂` fixes a vector supported on one trivial coordinate. -/
theorem signRep_single_inr (m n : ℕ) (u : C₂) (i : Fin (m + 1)) (c : ℝ) :
    signRep m n u (EuclideanSpace.single (Sum.inr i) c) = EuclideanSpace.single (Sum.inr i) c := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [signRep]
  · ext s
    rcases s with j | i' <;> simp [signRep]

/-! ## Representation spheres -/

/-- The representation sphere `S^{m + nσ}`: the unit sphere of `ℝ^{nσ} ⊕ ℝ^{m+1}`, with `C₂` acting
through `signRep m n`. It is definitionally the sphere `RepSph (signRep m n)` of the representation
(`RepSphere.eq_repSph`); the body names the unit sphere directly, because the detour through `RepSph`
makes some unifications in the files that use `RepSphere` time out. In the atlas's indexing
`S^{p,q}` is `RepSphere (p - q) q`. -/
def RepSphere (m n : ℕ) : Type :=
  sphere (0 : RepSpace m n) 1

namespace RepSphere

variable {m n : ℕ}

/-- A point of `S^{m + nσ}` as a point of the unit sphere. -/
def toSphere : RepSphere m n ≃ sphere (0 : RepSpace m n) 1 :=
  Equiv.refl _

/-- `S^{m + nσ}` carries the topology of the unit sphere. -/
instance : TopologicalSpace (RepSphere m n) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : RepSpace m n) 1))

/-- `S^{m + nσ}` is the unit sphere, as a space. -/
def homeomorphSphere : RepSphere m n ≃ₜ sphere (0 : RepSpace m n) 1 :=
  Homeomorph.refl (sphere (0 : RepSpace m n) 1)

/-- `toSphere` after its inverse is the identity of the unit sphere. -/
@[simp]
theorem toSphere_symm_apply (y : sphere (0 : RepSpace m n) 1) : toSphere (toSphere.symm y) = y :=
  rfl

/-- `homeomorphSphere` and `toSphere` agree as maps. -/
@[simp]
theorem homeomorphSphere_apply (x : RepSphere m n) : homeomorphSphere x = toSphere x :=
  rfl

/-- Two points of `S^{m + nσ}` are equal when they are equal as vectors. -/
@[ext]
theorem ext {x y : RepSphere m n} (h : (toSphere x : RepSpace m n) = toSphere y) : x = y :=
  toSphere.injective (Subtype.ext h)

/-- The action of `C₂`, that of `RepSph (signRep m n)` (`smul_eq_repSph_smul`). -/
noncomputable instance : SMul C₂ (RepSphere m n) where
  smul u x := toSphere.symm ⟨signRep m n u (toSphere x : RepSpace m n), by simp⟩

/-- The vector of `u • x` is `signRep m n u` applied to the vector of `x`. -/
theorem toSphere_smul (u : C₂) (x : RepSphere m n) :
    (toSphere (u • x) : RepSpace m n) = signRep m n u (toSphere x) :=
  rfl

/-- The action is that of the representation sphere `RepSph (signRep m n)`. -/
theorem smul_eq_repSph_smul (u : C₂) (x : RepSphere m n) :
    u • x = (u • (x : RepSph (signRep m n)) : RepSph (signRep m n)) :=
  rfl

variable (m n) in
/-- `S^{m + nσ}` is the sphere `RepSph (signRep m n)` of the representation `m + nσ`. -/
theorem eq_repSph : RepSphere m n = RepSph (signRep m n) :=
  rfl

/-- The action of `C₂` on `S^{m + nσ}` is a group action. -/
noncomputable instance : MulAction C₂ (RepSphere m n) where
  one_smul x := by ext1; simp [toSphere_smul]
  mul_smul u v x := by ext1; simp [toSphere_smul, LinearIsometryEquiv.coe_mul]

/-- Each `u ∈ C₂` acts on `S^{m + nσ}` by a continuous map. -/
instance : ContinuousConstSMul C₂ (RepSphere m n) where
  continuous_const_smul u := by
    have : Continuous fun x : RepSphere m n => (toSphere (u • x) : RepSpace m n) :=
      (signRep m n u).continuous.comp (continuous_subtypeVal.comp homeomorphSphere.continuous)
    exact homeomorphSphere.symm.continuous.comp (continuous_induced_rng.2 this)

variable (m n) in
/-- The base point of `S^{m + nσ}`: the last basis vector, the point at infinity of
`ℝ^m ⊕ ℝ^{nσ}`. -/
noncomputable def pt : RepSphere m n :=
  toSphere.symm ⟨EuclideanSpace.single (Sum.inr (Fin.last m)) 1, by simp⟩

variable (m n) in
/-- The antipode of the base point, the origin of `ℝ^m ⊕ ℝ^{nσ}`: with `pt` it spans the fixed
points `S⁰` of `S^{nσ}`. -/
noncomputable def southPole : RepSphere m n :=
  toSphere.symm ⟨-EuclideanSpace.single (Sum.inr (Fin.last m)) 1, by simp⟩

variable (m n) in
/-- The base point is that of `RepSph (signRep m n)` at the last basis vector. -/
theorem pt_eq_repSph_pt :
    pt m n = RepSph.pt (signRep m n) ⟨EuclideanSpace.single (Sum.inr (Fin.last m)) 1, by simp⟩ :=
  rfl

variable (m n) in
/-- The south pole is the antipode of the base point of `RepSph (signRep m n)`. -/
theorem southPole_eq_repSph_antipode :
    southPole m n =
      RepSph.antipode (signRep m n) ⟨EuclideanSpace.single (Sum.inr (Fin.last m)) 1, by simp⟩ :=
  rfl

variable (m n) in
/-- `S^{m + nσ}` as the sphere of the representation: the identity, a based `C₂`-homeomorphism
(`toRepSph_smul`, `toRepSph_pt`). -/
def toRepSph : RepSphere m n ≃ₜ RepSph (signRep m n) :=
  Homeomorph.refl (RepSphere m n)

/-- `toRepSph` is `C₂`-equivariant. -/
theorem toRepSph_smul (u : C₂) (x : RepSphere m n) : toRepSph m n (u • x) = u • toRepSph m n x :=
  rfl

/-- `toRepSph` sends the base point to the base point of `RepSph (signRep m n)`. -/
theorem toRepSph_pt :
    toRepSph m n (pt m n) =
      RepSph.pt (signRep m n) ⟨EuclideanSpace.single (Sum.inr (Fin.last m)) 1, by simp⟩ :=
  rfl

/-- The base point of `S^{m + nσ}` is a `C₂`-fixed point. -/
theorem pt_mem_fixedPoints : pt m n ∈ fixedPoints C₂ (RepSphere m n) := fun u => by
  ext1; simp [toSphere_smul, pt, signRep_single_inr]

/-- The south pole of `S^{m + nσ}` is a `C₂`-fixed point. -/
theorem southPole_mem_fixedPoints : southPole m n ∈ fixedPoints C₂ (RepSphere m n) := fun u => by
  ext1; simp [toSphere_smul, southPole, signRep_single_inr]

/-- A point is fixed exactly when its sign coordinates vanish. -/
theorem mem_fixedPoints_iff (x : RepSphere m n) :
    x ∈ fixedPoints C₂ (RepSphere m n) ↔ ∀ j, (toSphere x : RepSpace m n) (Sum.inl j) = 0 := by
  constructor
  · intro h j
    have := congrArg (fun y : RepSphere m n => (toSphere y : RepSpace m n) (Sum.inl j)) (h (-1))
    simp [toSphere_smul, signRep] at this
    linarith
  · intro h u
    ext1
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · ext s
      rcases s with j | i <;> simp [toSphere_smul, signRep, h]

/-- The squares of the coordinates of a point of `S^{m + nσ}` sum to `1`. -/
theorem sum_sq_eq_one (x : RepSphere m n) : ∑ s, (toSphere x : RepSpace m n) s ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  simp

/-- The fixed points of `S^{m + nσ}` are the unit sphere of the trivial summand, TauCeti's `Sᵐ`. -/
noncomputable def fixedPointsHomeomorph (m n : ℕ) : fixedPoints C₂ (RepSphere m n) ≃ₜ Sphere m where
  toFun x := ⟨WithLp.toLp 2 fun i => (toSphere x.1 : RepSpace m n) (Sum.inr i), by
    have h := sum_sq_eq_one x.1
    rw [Fintype.sum_sum_type] at h
    simp only [(mem_fixedPoints_iff x.1).1 x.2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_add] at h
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      EuclideanSpace.real_norm_sq_eq]
    simpa using h⟩
  invFun y := ⟨toSphere.symm ⟨WithLp.toLp 2
      (Sum.elim 0 fun i => (y : EuclideanSpace ℝ (Fin (m + 1))) i), by
      rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      have := EuclideanSpace.real_norm_sq_eq (y : EuclideanSpace ℝ (Fin (m + 1)))
      simp only [norm_eq_of_mem_sphere y, one_pow] at this
      simpa using this.symm⟩,
    (mem_fixedPoints_iff _).2 fun j => by simp⟩
  left_inv x := by
    apply Subtype.ext; ext1; ext s
    rcases s with j | i
    · simp [(mem_fixedPoints_iff x.1).1 x.2 j]
    · simp
  right_inv y := by
    apply Subtype.ext; ext i; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (PiLp.continuous_apply 2 _ (Sum.inr i)).comp
      (continuous_subtypeVal.comp (homeomorphSphere.continuous.comp continuous_subtypeVal))
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine homeomorphSphere.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
    rcases s with j | i
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal

/-- The fixed-points homeomorphism sends the base point of `S^{m + nσ}` to that of `Sᵐ`. -/
theorem fixedPointsHomeomorph_pt :
    fixedPointsHomeomorph m n ⟨pt m n, pt_mem_fixedPoints⟩ = Sphere.pt m := by
  apply Subtype.ext; ext i
  simp [fixedPointsHomeomorph, pt, Sphere.pt, TauCeti.coe_sphereNorthPole]

/-- Forgetting the action, `S^{m + nσ}` is TauCeti's `Sⁿ⁺ᵐ`: the coordinates `Fin n ⊕ Fin (m + 1)`
in order. -/
noncomputable def underlyingHomeomorph (m n : ℕ) : RepSphere m n ≃ₜ Sphere (n + m) :=
  homeomorphSphere.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv (m := n) (n := m + 1))).toHomeomorph.subtype
      fun x => by simp)

/-- The underlying homeomorphism sends the base point of `S^{m + nσ}` to that of `Sⁿ⁺ᵐ`. -/
theorem underlyingHomeomorph_pt : underlyingHomeomorph m n (pt m n) = Sphere.pt (n + m) := by
  apply Subtype.ext
  simp [underlyingHomeomorph, pt, Sphere.pt, TauCeti.coe_sphereNorthPole, Homeomorph.subtype]

end RepSphere

/-! ## The groups `π^{C₂}_{a,b}(S^{p,q})` and the fixed-point map -/

/-- `π^{C₂}_{a,b}(S^{p,q}) = [S^{a,b}, S^{p,q}]^{C₂}_*`, as `π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂})`,
for `b ≤ a` and `q ≤ p`: a group for `a - b ≥ 1` (`[NeZero (a - b)]`), abelian for `a - b ≥ 2`, and
only a pointed set for `a = b`. -/
abbrev C2Pi (p q a b : ℕ) : Type :=
  EquivariantHomotopyGroup C₂ (RepSphere 0 b) (RepSphere.pt 0 b) (RepSphere (p - q) q)
    (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints

/-- The fixed-point map `π^{C₂}_{a,b}(S^{p,q}) → π_{a-b}(S^{p-q})`: a map restricted to the fixed
points `S^{a-b} = S^{a-b} ∧ (S^{bσ})^{C₂}` (evaluation at the south pole of `S^{bσ}`), read in
`(S^{p,q})^{C₂} ≅ S^{p-q}`. The map of the atlas map `fixed_points_c2_unstable`. -/
noncomputable def c2FixedPoints (p q a b : ℕ) : C2Pi p q a b → SpherePi (p - q) (a - b) :=
  HomotopyGroup.homeomorphEquivOfEq (RepSphere.fixedPointsHomeomorph (p - q) q)
      RepSphere.fixedPointsHomeomorph_pt ∘
    HomotopyGroup.map (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 b)
      RepSphere.southPole_mem_fixedPoints) rfl

/-- The fixed-point map is a homomorphism for `a - b ≥ 1`. -/
noncomputable def c2FixedPointsHom (p q a b : ℕ) [NeZero (a - b)] :
    C2Pi p q a b →* SpherePi (p - q) (a - b) :=
  (HomotopyGroup.homeomorphMulEquivOfEq (RepSphere.fixedPointsHomeomorph (p - q) q)
      RepSphere.fixedPointsHomeomorph_pt).toMonoidHom.comp
    (HomotopyGroup.mapHom (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 b)
      RepSphere.southPole_mem_fixedPoints) rfl)

/-- The homomorphism `c2FixedPointsHom` has the underlying map `c2FixedPoints`. -/
@[simp]
theorem coe_c2FixedPointsHom (p q a b : ℕ) [NeZero (a - b)] :
    ⇑(c2FixedPointsHom p q a b) = c2FixedPoints p q a b :=
  rfl

end AtlasOfSpheres
