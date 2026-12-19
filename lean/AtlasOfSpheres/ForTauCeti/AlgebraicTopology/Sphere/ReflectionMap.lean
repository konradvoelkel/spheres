/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.TangentCircle
public import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt

/-!
# The map `x ↦ r_x(u)` of a sphere has degree `1 + (-1)ᵐ` up to sign

Let $S^{m-1}$ be the unit sphere of a real inner product space $V$ of dimension $m$ and $u$ a
unit vector. The map
$$g : S^{m-1} \to S^{m-1}, \qquad g(x) = r_x(u) = u - 2 \langle x, u \rangle x,$$
sends $x$ to the image of $u$ under the reflection in the hyperplane orthogonal to $x$. It is the
first column of the characteristic map $x \mapsto r_x r_w$ of the bundle $SO(m+1) \to S^m$ (for
$w$ orthogonal to $u = e_0$). Classically its degree is therefore the boundary map
$\pi_m(S^m) \to \pi_{m-1}(SO(m))$ followed by $\pi_{m-1}(SO(m)) \to \pi_{m-1}(S^{m-1})$, on
generators; that step, the boundary of a generator, is
`TauCeti.exists_generators_boundary_eq_map_characteristicMap`, in the file on the characteristic
map of $SO(m)$. This file
shows that the degree of $g$ is $1 + (-1)^m$ up to the choice of generators: $\pm 2$ for even $m$
and $0$ for odd $m$.

The proof cuts the sphere along the equator orthogonal to $u$. The map $g$ sends the equator to
$u$ and each open hemisphere bijectively onto the complement of $u$, and it is even. TauCeti's
generalized loop of circles $\Gamma$ (`TauCeti.tangentCircleGenLoop`) sweeps the sphere once, the
half $y_0 \le 1/2$ of its cube sweeping the hemisphere around $u$ and the other half its mirror
image. So $g \circ \Gamma$ is the concatenation of two generalized loops: the collapsed upper half
$\delta$, and $\sigma \circ \bar\delta$, where $\bar\delta$ is $\delta$ run backwards and $\sigma$
is the reflection in the line of $u$. Both $\Gamma$ and $\delta$ collapse the boundary of the
cube and are injective inside, so their classes generate. And $\sigma$ is a linear isometry of
determinant $(-1)^{m-1}$ that fixes $u$, so it acts on $\pi_{m-1}(S^{m-1}, u)$ by that sign. Hence
$g_*[\Gamma] = [\delta] \cdot \sigma_*([\delta]^{-1}) = [\delta]^{1 + (-1)^m}$.

## Main definitions

* `TauCeti.sphereReflectionMap`: the map $g(x) = r_x(u)$.
* `TauCeti.reflectionHalfGenLoop`: the collapsed upper half $\delta$ of the generalized loop of
  circles.

## Main results

* `TauCeti.exists_eq_zpow_of_isIso_hurewicz`: a generalized loop with an invertible Hurewicz class
  generates the first non-vanishing homotopy group.
* `TauCeti.homotopyGroupMap_unitSphereMap`: a linear isometry that fixes a point of the sphere
  acts on the top homotopy group at that point by the sign of its determinant.
* `TauCeti.map_sphereReflectionMap_tangentCircleGenLoop`: $g \circ \Gamma$ is the concatenation of
  $\delta$ and $\sigma \circ \bar\delta$.
* `TauCeti.exists_generators_map_sphereReflectionMap`: there are generators $a$ of
  $\pi_{m-1}(S^{m-1}, p_0)$ and $b$ of $\pi_{m-1}(S^{m-1}, u)$ with $g_*(a) = b^{1 + (-1)^m}$.
* `TauCeti.exists_map_sphereReflectionMap_eq_mul_self`: for even $m$ every square is in the image
  of $g_*$.
* `TauCeti.map_sphereReflectionMap_eq_one`: for odd $m$ the map $g_*$ is trivial.

## Generality

Every real inner product space of finite dimension $m \ge 3$, written $m = n + 3$ so that the
sphere has dimension $n + 2 \ge 2$ (the range of the Hurewicz theorem in TauCeti's form
`HomotopyGroup.hurewiczAddEquiv`). The case $m = 2$, the map $z \mapsto -z^2$ of the circle, is not
covered. The spaces live in `Type`, as TauCeti's Hurewicz homomorphism does.

The degree is stated with generators at the two base points $p_0$ and $u$, not as an integer: the
sign that compares the two generators is not proved. In homology the missing statement is that the
Hurewicz class of $\delta$ is $(-1)^m$ times that of $\Gamma$ (the map $g$ on the upper hemisphere
is the antipode after the doubling of the angle from $u$), which would give the degree
$1 + (-1)^m$ itself. For even $m$ the sign does not change the image of $g_*$; for odd $m$ the
degree is $0$ in any case.

## References

No source was read for this file. The fact is classical; a textbook that treats the
characteristic map of $SO(m+1) \to S^m$ is N. Steenrod, *The Topology of Fibre Bundles*,
Princeton University Press, 1951 (not read).
-/

@[expose] public section

noncomputable section

open CategoryTheory Metric Module Real Set
open scoped RealInnerProductSpace Topology unitInterval Topology.Homotopy

namespace TauCeti

/-! ### Two facts about the top homotopy group -/

section Hurewicz

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

/-- **A generalized loop with an invertible Hurewicz class generates the homotopy group**, in the
first degree in which the homotopy groups of the space do not vanish: if $\pi_k(X, x)$ is trivial
for $k < n + 2$ and the Hurewicz class of $p$ is an isomorphism $\mathbb{Z} \cong H_{n+2}(X)$,
every class of $\pi_{n+2}(X, x)$ is a power of $b = [p]$. This is the Hurewicz theorem
(`HomotopyGroup.hurewiczAddEquiv`, TauCeti) read backwards. -/
theorem exists_eq_zpow_of_isIso_hurewicz
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) (p : Ω^ (Fin (n + 2)) X x)
    [IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p)] {b : HomotopyGroup (Fin (n + 2)) X x}
    (hb : b = ⟦p⟧) (a : HomotopyGroup (Fin (n + 2)) X x) : ∃ m : ℤ, a = b ^ m := by
  have hp : HomotopyGroup.hurewiczAddEquiv hX (Additive.ofMul b) =
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
    rw [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply, toMul_ofMul, hb]
    exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ 1)
      (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) (n + 1) p)
  have h : HomotopyGroup.hurewiczAddEquiv hX (Additive.ofMul a) ∈
      AddSubgroup.zmultiples ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1) := by
    rw [GenLoop.zmultiples_hurewicz_of_isIso p]
    exact AddSubgroup.mem_top _
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  refine ⟨m, Additive.ofMul.injective ((HomotopyGroup.hurewiczAddEquiv hX).injective ?_)⟩
  rw [← hm, ← hp, ofMul_zpow, map_zsmul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A linear isometry acts on the top homotopy group of a sphere by the sign of its
determinant.** Let $S$ be the unit sphere of a real inner product space of dimension $n + 3$ and
$f$ a linear isometry that fixes the point $x$ of $S$. Then $f_* a = a^{\operatorname{sign} \det f}$
for $a \in \pi_{n+2}(S, x)$.

Proof: the Hurewicz map $\pi_{n+2}(S, x) \to H_{n+2}(S)$ is an isomorphism and natural, and $f$
acts on $H_{n+2}(S)$ by the sign of its determinant
(`singularHomologyFunctor_map_unitSphereMap`, TauCeti). -/
theorem homotopyGroupMap_unitSphereMap (hE : finrank ℝ E = n + 3) (f : E →ₗᵢ[ℝ] E)
    {x : sphere (0 : E) 1} (hx : f.unitSphereMap x = x)
    (a : HomotopyGroup (Fin (n + 2)) (sphere (0 : E) 1) x) :
    HomotopyGroup.map ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩ hx a =
      a ^ (SignType.sign (LinearMap.det f.toLinearMap) : ℤ) := by
  have hS (k : ℕ) (hk : k < n + 2) : Subsingleton (HomotopyGroup (Fin k) (sphere (0 : E) 1) x) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by omega) (by simpa using hk) x
  refine Additive.ofMul.injective ((HomotopyGroup.hurewiczAddEquiv hS).injective ?_)
  rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom, HomotopyGroup.hurewiczIntHom_map,
    singularHomologyFunctor_map_unitSphereMap (ModuleCat.of ℤ ℤ) (n := n + 1) hE f, ofMul_zpow,
    map_zsmul, HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom]
  rfl

end Hurewicz

/-! ### The map `x ↦ r_x(u)` -/

section ReflectionMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V}

/-- The reflection of the unit vector $u$ in the hyperplane orthogonal to the unit vector $x$ is a
unit vector. -/
lemma norm_sub_two_inner_smul {x : V} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ‖u - (2 * ⟪x, u⟫) • x‖ = 1 := by
  have h : ‖u - (2 * ⟪x, u⟫) • x‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x u, norm_smul, mul_pow, hx, hu,
      Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- **The map $x \mapsto r_x(u) = u - 2 \langle x, u \rangle x$ of the unit sphere**: the image of
the unit vector $u$ under the reflection in the hyperplane orthogonal to $x$. It is even, sends the
equator orthogonal to $u$ to $u$, and each open hemisphere bijectively onto the complement
of $u$. -/
def sphereReflectionMap (hu : ‖u‖ = 1) : C(sphere (0 : V) 1, sphere (0 : V) 1) where
  toFun x := ⟨u - (2 * ⟪(x : V), u⟫) • (x : V), mem_sphere_zero_iff_norm.2
    (norm_sub_two_inner_smul (mem_sphere_zero_iff_norm.1 x.property) hu)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

variable (hu : ‖u‖ = 1)

/-- The defining formula of `TauCeti.sphereReflectionMap`. -/
lemma coe_sphereReflectionMap_apply (x : sphere (0 : V) 1) :
    (sphereReflectionMap hu x : V) = u - (2 * ⟪(x : V), u⟫) • (x : V) :=
  rfl

/-- The height of $r_x(u)$ over the equator: $1 - 2 \langle x, u \rangle^2$. -/
lemma inner_sphereReflectionMap (x : sphere (0 : V) 1) :
    ⟪(sphereReflectionMap hu x : V), u⟫ = 1 - 2 * ⟪(x : V), u⟫ ^ 2 := by
  rw [coe_sphereReflectionMap_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu]
  ring

/-- The map $x \mapsto r_x(u)$ takes the value $u$ exactly on the equator orthogonal to $u$. -/
lemma coe_sphereReflectionMap_eq_iff (x : sphere (0 : V) 1) :
    (sphereReflectionMap hu x : V) = u ↔ ⟪(x : V), u⟫ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := inner_sphereReflectionMap hu x
    rw [h, real_inner_self_eq_norm_sq, hu] at h'
    exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  · rw [coe_sphereReflectionMap_apply, h, mul_zero, zero_smul, sub_zero]

/-- **The map $x \mapsto r_x(u)$ is injective on the open hemisphere around $u$.** The height
$1 - 2 \langle x, u \rangle^2$ of the image determines $\langle x, u \rangle > 0$, and then
$x = (u - r_x(u)) / (2 \langle x, u \rangle)$. -/
theorem sphereReflectionMap_injOn {x y : sphere (0 : V) 1} (hx : 0 < ⟪(x : V), u⟫)
    (hy : 0 < ⟪(y : V), u⟫) (h : sphereReflectionMap hu x = sphereReflectionMap hu y) : x = y := by
  have h1 := inner_sphereReflectionMap hu x
  rw [h, inner_sphereReflectionMap] at h1
  have ha : ⟪(x : V), u⟫ = ⟪(y : V), u⟫ := (sq_eq_sq₀ hx.le hy.le).1 (by linarith)
  have h2 := congrArg Subtype.val h
  rw [coe_sphereReflectionMap_apply, coe_sphereReflectionMap_apply, ha, sub_right_inj] at h2
  exact Subtype.ext (smul_right_injective V (by positivity) h2)

/-- **The map $x \mapsto r_x(u)$ sends the open hemisphere around $u$ onto the complement of
$u$**: a unit vector $q \ne u$ is $r_x(u)$ for $x = (u - q) / \|u - q\|$. -/
theorem exists_sphereReflectionMap_eq {q : sphere (0 : V) 1} (hq : (q : V) ≠ u) :
    ∃ x : sphere (0 : V) 1, 0 < ⟪(x : V), u⟫ ∧ sphereReflectionMap hu x = q := by
  have hqn : ‖(q : V)‖ = 1 := mem_sphere_zero_iff_norm.1 q.property
  have hb : ⟪(q : V), u⟫ < 1 := by
    refine lt_of_le_of_ne ?_ fun h ↦ hq ((inner_eq_one_iff_of_norm_eq_one hqn hu).1 h)
    calc ⟪(q : V), u⟫ ≤ ‖(q : V)‖ * ‖u‖ := real_inner_le_norm _ _
      _ = 1 := by rw [hqn, hu, mul_one]
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ 2 * a ^ 2 = 1 - ⟪(q : V), u⟫ :=
    ⟨√((1 - ⟪(q : V), u⟫) / 2), Real.sqrt_pos.2 (by linarith), by
      rw [Real.sq_sqrt (by linarith)]
      ring⟩
  have hn : ‖u - (q : V)‖ = 2 * a := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sub_sq_real, hu, hqn, real_inner_comm (q : V) u, mul_pow]
    linarith
  have hxn : ‖(2 * a)⁻¹ • (u - (q : V))‖ = 1 := by
    rw [norm_smul, hn, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hxu : ⟪(2 * a)⁻¹ • (u - (q : V)), u⟫ = a := by
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow, ← ha2]
    field_simp
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hxn⟩, lt_of_lt_of_eq ha0 hxu.symm, Subtype.ext ?_⟩
  rw [coe_sphereReflectionMap_apply, hxu, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    sub_sub_cancel]

/-- **The map $x \mapsto r_x(u)$ and the reflection in the equator.** Reflecting $x$ in the
hyperplane orthogonal to $u$ changes $r_x(u)$ by the reflection in the line of $u$, the isometry
that fixes $u$ and is $-1$ on the hyperplane orthogonal to $u$. -/
lemma sub_two_inner_smul_reflect (hu : ‖u‖ = 1) (x : V) :
    u - (2 * ⟪x - (2 * ⟪x, u⟫) • u, u⟫) • (x - (2 * ⟪x, u⟫) • u) =
      (ℝ ∙ u).reflection (u - (2 * ⟪x, u⟫) • x) := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [Submodule.reflection_singleton_apply, hu]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, huu,
    real_inner_comm x u, RCLike.ofReal_real_eq_id, id, one_pow, div_one]
  module

end ReflectionMap

/-! ### The two halves of the sphere -/

section Halves

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V} {k : ℕ}
  {p₀ : sphereEquator u}

/-- Reflecting a point of the circle through $p$ tangent to $u$ in the hyperplane orthogonal to
$u$ is running the circle backwards. -/
lemma tangentCircle_two_pi_sub {p q : V} (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) (hqu : ⟪q, u⟫ = 0)
    (θ : ℝ) :
    tangentCircle p u q (2 * π - θ) =
      tangentCircle p u q θ - (2 * ⟪tangentCircle p u q θ, u⟫) • u := by
  rw [inner_tangentCircle hu hpu hqu, tangentCircle_def, tangentCircle_def, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub]
  module

variable (hu : ‖u‖ = 1) (c : Ω^ (Fin k) (sphereEquator u) p₀)

/-- Halving the first coordinate of the cube does not change the others. -/
lemma tail_cubeLeftHalf_zero (y : I^(Fin (k + 1))) :
    Fin.tail (cubeLeftHalf 0 y) = Fin.tail y :=
  funext fun j ↦ cubeLeftHalf_apply_of_ne (Fin.succ_ne_zero j) y

/-- The height over the equator of the generalized loop of circles: the radius of the circle
times the sine of the angle. -/
lemma inner_tangentCircleGenLoop (y : I^(Fin (k + 1))) :
    ⟪(tangentCircleGenLoop hu c y : V), u⟫ =
      ‖((c (Fin.tail y) : sphere (0 : V) 1) : V) - ((p₀ : sphere (0 : V) 1) : V)‖ / 2 *
        sin (2 * π * y 0) := by
  rw [coe_tangentCircleGenLoop_apply, inner_tangentCircle hu (mem_sphereEquator.1 p₀.property)
    (mem_sphereEquator.1 (c _).property)]

/-- On the half $y_0 \le 1/2$ of the cube the generalized loop of circles lies in the closed
hemisphere around $u$. -/
lemma inner_tangentCircleGenLoop_cubeLeftHalf_nonneg (y : I^(Fin (k + 1))) :
    0 ≤ ⟪(tangentCircleGenLoop hu c (cubeLeftHalf 0 y) : V), u⟫ := by
  rw [inner_tangentCircleGenLoop, coe_cubeLeftHalf_apply_self]
  refine mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · have := (y 0).property.1
    positivity
  · have := (y 0).property.2
    nlinarith [Real.pi_pos]

/-- The generalized loop of circles is at $p_0$ only on the boundary of the cube, if the
generalized loop $c$ of the equator identifies only points of the boundary. -/
lemma mem_boundary_of_tangentCircleGenLoop_eq
    (hsurj : ∀ q, q ≠ p₀ → ∃ y, c y = q)
    (hinj : ∀ y z, c y = c z → y = z ∨ y ∈ Cube.boundary (Fin k) ∧ z ∈ Cube.boundary (Fin k))
    {y : I^(Fin (k + 1))}
    (hy : tangentCircleGenLoop hu c y = (p₀ : sphere (0 : V) 1)) :
    y ∈ Cube.boundary (Fin (k + 1)) := by
  have h0 : (0 : I^(Fin (k + 1))) ∈ Cube.boundary (Fin (k + 1)) := ⟨0, Or.inl rfl⟩
  rcases eq_or_of_tangentCircleGenLoop_eq hu c hsurj hinj
    (hy.trans (GenLoop.boundary _ 0 h0).symm) with h | h
  · exact h ▸ h0
  · exact h.1

/-- **The upper half of the sphere, collapsed along the equator.** For a generalized loop $c$ of
the equator at $p_0$, the generalized loop $y \mapsto r_{\Gamma(y_0/2, y')}(u)$ of the sphere at
$u$, where $\Gamma$ is the generalized loop of circles through the points of $c$
(`TauCeti.tangentCircleGenLoop`): the half $y_0 \le 1/2$ of $\Gamma$ sweeps the closed hemisphere
around $u$, and $x \mapsto r_x(u)$ sends its boundary, the equator, to $u$. -/
def reflectionHalfGenLoop : Ω^ (Fin (k + 1)) (sphere (0 : V) 1)
    (⟨u, mem_sphere_zero_iff_norm.2 hu⟩ : sphere (0 : V) 1) :=
  ⟨(sphereReflectionMap hu).comp ((tangentCircleGenLoop hu c).val.comp (cubeLeftHalf 0)),
    fun y hy ↦ Subtype.ext <| (coe_sphereReflectionMap_eq_iff hu _).2 <| by
      change ⟪(tangentCircleGenLoop hu c (cubeLeftHalf 0 y) : V), u⟫ = 0
      rw [inner_tangentCircleGenLoop, coe_cubeLeftHalf_apply_self, tail_cubeLeftHalf_zero]
      obtain ⟨i, hi⟩ := hy
      induction i using Fin.cases with
      | zero =>
        rcases hi with hi | hi
        · rw [hi, Set.Icc.coe_zero, zero_div, mul_zero, Real.sin_zero, mul_zero]
        · rw [hi, Set.Icc.coe_one, show 2 * π * (1 / 2) = π by ring, Real.sin_pi, mul_zero]
      | succ j =>
        rw [GenLoop.boundary c (Fin.tail y) ⟨j, hi⟩, sub_self, norm_zero, zero_div, zero_mul]⟩

/-- The upper half of the sphere, collapsed along the equator, is $x \mapsto r_x(u)$ after the
half $y_0 \le 1/2$ of the generalized loop of circles. -/
lemma reflectionHalfGenLoop_apply (y : I^(Fin (k + 1))) :
    reflectionHalfGenLoop hu c y =
      sphereReflectionMap hu (tangentCircleGenLoop hu c (cubeLeftHalf 0 y)) :=
  rfl

/-- The value of $x \mapsto r_x(u)$ on the equator, as a point of the sphere. -/
lemma sphereReflectionMap_of_inner_eq_zero {x : sphere (0 : V) 1} (hx : ⟪(x : V), u⟫ = 0) :
    sphereReflectionMap hu x = ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ :=
  Subtype.ext ((coe_sphereReflectionMap_eq_iff hu x).2 hx)

/-- Halving the `i`-th coordinate undoes doubling it. -/
lemma cubeLeftHalf_update {N : Type*} [DecidableEq N] (i : N) (t : I^N) {a : I}
    (ha : (a : ℝ) = 2 * t i) : cubeLeftHalf i (Function.update t i a) = t := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · exact Subtype.ext (by rw [coe_cubeLeftHalf_apply_self, Function.update_self, ha]; ring)
  · rw [cubeLeftHalf_apply_of_ne hj, Function.update_of_ne hj]

/-- Halving the `i`-th coordinate of the cube is injective. -/
lemma cubeLeftHalf_injective {N : Type*} [DecidableEq N] (i : N) :
    Function.Injective (cubeLeftHalf (N := N) i) := fun y z h ↦ by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · have h' := congrArg (fun w : I^N ↦ (w j : ℝ)) h
    simp only [coe_cubeLeftHalf_apply_self] at h'
    exact Subtype.ext (by linarith)
  · have h' := congrFun h j
    rwa [cubeLeftHalf_apply_of_ne hj, cubeLeftHalf_apply_of_ne hj] at h'

/-- Where the half $y_0 \le 1/2$ of the generalized loop of circles meets the equator, the point
of the cube is on the boundary. -/
lemma mem_boundary_of_inner_tangentCircleGenLoop_cubeLeftHalf_eq_zero
    (hsurj : ∀ q, q ≠ p₀ → ∃ y, c y = q)
    (hinj : ∀ y z, c y = c z → y = z ∨ y ∈ Cube.boundary (Fin k) ∧ z ∈ Cube.boundary (Fin k))
    {y : I^(Fin (k + 1))}
    (hy : ⟪(tangentCircleGenLoop hu c (cubeLeftHalf 0 y) : V), u⟫ = 0) :
    y ∈ Cube.boundary (Fin (k + 1)) := by
  rw [inner_tangentCircleGenLoop, coe_cubeLeftHalf_apply_self, tail_cubeLeftHalf_zero] at hy
  rcases mul_eq_zero.1 hy with h | h
  · refine mem_boundary_of_tangentCircleGenLoop_eq hu c hsurj hinj (Subtype.ext ?_)
    have hc : ((c (Fin.tail y) : sphere (0 : V) 1) : V) = ((p₀ : sphere (0 : V) 1) : V) :=
      sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
    rw [coe_tangentCircleGenLoop_apply, hc, tangentCircle_self]
  · by_contra hb
    have h0 : (y 0 : ℝ) ≠ 0 := fun h0 ↦ hb ⟨0, Or.inl (Subtype.ext h0)⟩
    have h1 : (y 0 : ℝ) ≠ 1 := fun h1 ↦ hb ⟨0, Or.inr (Subtype.ext h1)⟩
    have hpos : 0 < (y 0 : ℝ) := lt_of_le_of_ne (y 0).property.1 (Ne.symm h0)
    have hlt : (y 0 : ℝ) < 1 := lt_of_le_of_ne (y 0).property.2 h1
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne' h

/-- **The collapsed upper half covers the sphere off $u$**, when $c$ covers the equator off
$p_0$: a point $q \ne u$ is $r_x(u)$ for a point $x$ of the open hemisphere around $u$
(`exists_sphereReflectionMap_eq`), and the circles sweep that hemisphere in the half
$y_0 < 1/2$ of the cube. -/
theorem exists_reflectionHalfGenLoop_eq (hsurj : ∀ q, q ≠ p₀ → ∃ y, c y = q)
    {q : sphere (0 : V) 1} (hq : q ≠ ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) :
    ∃ y, reflectionHalfGenLoop hu c y = q := by
  obtain ⟨x, hx, rfl⟩ := exists_sphereReflectionMap_eq hu (q := q) fun h ↦ hq (Subtype.ext h)
  obtain ⟨t, rfl⟩ := surjective_tangentCircleGenLoop hu c hsurj x
  have ht : (t 0 : ℝ) < 1 / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    rw [inner_tangentCircleGenLoop] at hx
    have hsin : sin (2 * π * t 0) ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * t 0 - π)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, (t 0).property.2])
      rw [Real.sin_sub_pi] at h
      linarith
    exact absurd hx (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin))
  refine ⟨Function.update t 0 ⟨2 * t 0, ⟨by linarith [(t 0).property.1], by linarith⟩⟩, ?_⟩
  rw [reflectionHalfGenLoop_apply, cubeLeftHalf_update 0 t rfl]

/-- **The collapsed upper half identifies only points of the boundary**, when $c$ covers the
equator off $p_0$ and identifies only points of the boundary: the points over the equator are on
the boundary of the cube, and off the equator $x \mapsto r_x(u)$ is injective on the hemisphere
(`sphereReflectionMap_injOn`) and so are the circles (`eq_or_of_tangentCircleGenLoop_eq`). -/
theorem eq_or_of_reflectionHalfGenLoop_eq (hsurj : ∀ q, q ≠ p₀ → ∃ y, c y = q)
    (hinj : ∀ y z, c y = c z → y = z ∨ y ∈ Cube.boundary (Fin k) ∧ z ∈ Cube.boundary (Fin k))
    {y z : I^(Fin (k + 1))} (h : reflectionHalfGenLoop hu c y = reflectionHalfGenLoop hu c z) :
    y = z ∨ y ∈ Cube.boundary (Fin (k + 1)) ∧ z ∈ Cube.boundary (Fin (k + 1)) := by
  have hval : (sphereReflectionMap hu (tangentCircleGenLoop hu c (cubeLeftHalf 0 y)) : V) =
      sphereReflectionMap hu (tangentCircleGenLoop hu c (cubeLeftHalf 0 z)) :=
    congrArg Subtype.val h
  rcases (inner_tangentCircleGenLoop_cubeLeftHalf_nonneg hu c y).eq_or_lt with hy | hy
  · have hz := (coe_sphereReflectionMap_eq_iff hu _).1
      (hval.symm.trans ((coe_sphereReflectionMap_eq_iff hu _).2 hy.symm))
    exact Or.inr ⟨mem_boundary_of_inner_tangentCircleGenLoop_cubeLeftHalf_eq_zero hu c hsurj hinj
      hy.symm, mem_boundary_of_inner_tangentCircleGenLoop_cubeLeftHalf_eq_zero hu c hsurj hinj hz⟩
  · have hz : 0 < ⟪(tangentCircleGenLoop hu c (cubeLeftHalf 0 z) : V), u⟫ :=
      (inner_tangentCircleGenLoop_cubeLeftHalf_nonneg hu c z).lt_of_ne' fun hz0 ↦ hy.ne'
        ((coe_sphereReflectionMap_eq_iff hu _).1
          (hval.trans ((coe_sphereReflectionMap_eq_iff hu _).2 hz0)))
    rcases eq_or_of_tangentCircleGenLoop_eq hu c hsurj hinj
      (sphereReflectionMap_injOn hu hy hz h) with h' | h'
    · exact Or.inl (cubeLeftHalf_injective 0 h')
    · rw [GenLoop.boundary _ _ h'.1, mem_sphereEquator.1 p₀.property] at hy
      exact absurd hy (lt_irrefl _)

/-- Running the generalized loop of circles backwards in the first coordinate is reflecting it in
the hyperplane orthogonal to $u$. -/
lemma coe_tangentCircleGenLoop_of_symm {t z : I^(Fin (k + 1))} (h0 : (z 0 : ℝ) = 1 - t 0)
    (ht : Fin.tail z = Fin.tail t) :
    (tangentCircleGenLoop hu c z : V) = (tangentCircleGenLoop hu c t : V) -
      (2 * ⟪(tangentCircleGenLoop hu c t : V), u⟫) • u := by
  rw [coe_tangentCircleGenLoop_apply, coe_tangentCircleGenLoop_apply, ht, h0,
    show 2 * π * (1 - (t 0 : ℝ)) = 2 * π - 2 * π * t 0 by ring,
    tangentCircle_two_pi_sub hu (mem_sphereEquator.1 p₀.property)
      (mem_sphereEquator.1 (c _).property)]

/-- The reflection in the line of $u$ fixes $u$. -/
lemma unitSphereMap_reflection_self :
    (ℝ ∙ u).reflection.toLinearIsometry.unitSphereMap ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ =
      ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ :=
  Subtype.ext <| (LinearIsometry.coe_unitSphereMap_apply _ _).trans
    (Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u))

/-- **The map $x \mapsto r_x(u)$ on the generalized loop of circles is two copies of the collapsed
upper half**, the second one run backwards and reflected in the line of $u$:
$$g \circ \Gamma = \delta \ast (\sigma \circ \bar\delta), \qquad g(x) = r_x(u),$$
with $\Gamma$ the generalized loop of circles, $\delta$ its collapsed upper half
(`reflectionHalfGenLoop`) and $\sigma$ the reflection in the line of $u$. The lower half of
$\Gamma$ is the upper half reflected in the hyperplane orthogonal to $u$, and $g$ turns that
reflection into $\sigma$ (`sub_two_inner_smul_reflect`). -/
theorem map_sphereReflectionMap_tangentCircleGenLoop
    (hg : sphereReflectionMap hu (p₀ : sphere (0 : V) 1) = ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) :
    GenLoop.map (sphereReflectionMap hu) hg (tangentCircleGenLoop hu c) =
      GenLoop.transAt 0 (reflectionHalfGenLoop hu c)
        (GenLoop.map ⟨(ℝ ∙ u).reflection.toLinearIsometry.unitSphereMap,
            (ℝ ∙ u).reflection.toLinearIsometry.continuous_unitSphereMap⟩
          (unitSphereMap_reflection_self hu) (GenLoop.symmAt 0 (reflectionHalfGenLoop hu c))) := by
  refine GenLoop.ext _ _ fun t ↦ ?_
  rcases le_or_gt (t 0 : ℝ) (1 / 2) with h | h
  · rw [GenLoop.transAt_apply_of_le 0 _ _ h
        (a := ⟨2 * t 0, ⟨by linarith [(t 0).property.1], by linarith⟩⟩) rfl,
      GenLoop.map_apply, reflectionHalfGenLoop_apply, cubeLeftHalf_update 0 t rfl]
  · rw [GenLoop.transAt_apply_of_lt 0 _ _ h
        (a := ⟨2 * t 0 - 1, ⟨by linarith, by linarith [(t 0).property.2]⟩⟩) rfl,
      GenLoop.map_apply, GenLoop.map_apply, GenLoop.symmAt_apply, reflectionHalfGenLoop_apply]
    refine Subtype.ext ?_
    have hz := coe_tangentCircleGenLoop_of_symm hu c (t := t)
      (z := cubeLeftHalf 0 (Function.update (Function.update t 0
        (⟨2 * t 0 - 1, ⟨by linarith, by linarith [(t 0).property.2]⟩⟩ : I)) 0
        (σ (Function.update t 0
          (⟨2 * t 0 - 1, ⟨by linarith, by linarith [(t 0).property.2]⟩⟩ : I) 0))))
      (by
        rw [coe_cubeLeftHalf_apply_self, Function.update_self, Function.update_self,
          unitInterval.coe_symm_eq]
        ring)
      (by
        rw [tail_cubeLeftHalf_zero]
        funext j
        simp [Fin.tail])
    refine Eq.trans ?_
      (LinearIsometry.coe_unitSphereMap_apply (ℝ ∙ u).reflection.toLinearIsometry _).symm
    rw [LinearIsometryEquiv.coe_toLinearIsometry, coe_sphereReflectionMap_apply,
      coe_sphereReflectionMap_apply, hz, sub_two_inner_smul_reflect hu,
      Submodule.reflection_reflection]

end Halves

/-! ### The degree -/

section Degree

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V} {n : ℕ}
  {p₀ : sphereEquator u}

/-- The reflection in the line of $u$ has determinant $(-1)^{m-1}$ on a space of dimension
$m = n + 3$: it is $-1$ on the hyperplane orthogonal to $u$. -/
lemma det_reflection_span_singleton (hV : finrank ℝ V = n + 3) (hu : ‖u‖ = 1) :
    LinearMap.det (ℝ ∙ u).reflection.toLinearIsometry.toLinearMap = (-1) ^ (n + 2) := by
  have : Fact (finrank ℝ V = n + 2 + 1) := ⟨hV⟩
  have hr : (ℝ ∙ u).reflection.toLinearIsometry.toLinearMap = (ℝ ∙ u).reflection.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hr, Submodule.det_reflection, Submodule.finrank_orthogonal_span_singleton (n := n + 2)
    (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero))]

/-- **The map $x \mapsto r_x(u)$ sends the class of the circles to the $(1 + (-1)^m)$-th power of
the class of the collapsed upper half**, on the unit sphere of a space of dimension $m = n + 3$:
$$g_*[\Gamma] = [\delta]^{1 + (-1)^m} \in \pi_{m-1}(S^{m-1}, u).$$

Proof: $g \circ \Gamma$ is the concatenation of $\delta$ and of $\sigma \circ \bar\delta$
(`map_sphereReflectionMap_tangentCircleGenLoop`), so its class is
$[\delta] \cdot \sigma_*([\delta]^{-1})$. The reflection $\sigma$ in the line of $u$ is a linear
isometry of determinant $(-1)^{m-1}$ that fixes $u$, so it acts on $\pi_{m-1}(S^{m-1}, u)$ by that
sign (`homotopyGroupMap_unitSphereMap`). -/
theorem map_sphereReflectionMap_mk_tangentCircleGenLoop (hV : finrank ℝ V = n + 3)
    (hu : ‖u‖ = 1) (c : Ω^ (Fin (n + 1)) (sphereEquator u) p₀)
    (hg : sphereReflectionMap hu (p₀ : sphere (0 : V) 1) = ⟨u, mem_sphere_zero_iff_norm.2 hu⟩)
    {a : HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) (p₀ : sphere (0 : V) 1)}
    (ha : a = ⟦tangentCircleGenLoop hu c⟧)
    {b : HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) ⟨u, mem_sphere_zero_iff_norm.2 hu⟩}
    (hb : b = ⟦reflectionHalfGenLoop hu c⟧) :
    HomotopyGroup.map (sphereReflectionMap hu) hg a = b ^ (1 + (-1) ^ (n + 3) : ℤ) := by
  have h1 : (⟦GenLoop.symmAt 0 (reflectionHalfGenLoop hu c)⟧ : HomotopyGroup (Fin (n + 2))
      (sphere (0 : V) 1) ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) = b⁻¹ := by
    rw [hb]
    exact HomotopyGroup.inv_spec.symm
  have h2 : HomotopyGroup.map ⟨(ℝ ∙ u).reflection.toLinearIsometry.unitSphereMap,
        (ℝ ∙ u).reflection.toLinearIsometry.continuous_unitSphereMap⟩
      (unitSphereMap_reflection_self hu) ⟦GenLoop.symmAt 0 (reflectionHalfGenLoop hu c)⟧ =
      b⁻¹ ^ (SignType.sign ((-1 : ℝ) ^ (n + 2)) : ℤ) := by
    rw [h1, homotopyGroupMap_unitSphereMap hV, det_reflection_span_singleton hV hu]
  have h3 : HomotopyGroup.map (sphereReflectionMap hu) hg a =
      b⁻¹ ^ (SignType.sign ((-1 : ℝ) ^ (n + 2)) : ℤ) * b := by
    rw [ha, HomotopyGroup.map_mk, map_sphereReflectionMap_tangentCircleGenLoop hu c hg, ← h2, hb,
      HomotopyGroup.map_mk]
    exact HomotopyGroup.mul_spec.symm
  rw [h3]
  rcases Nat.even_or_odd n with hn | hn
  · rw [(Even.add hn even_two).neg_one_pow, (Even.add_odd hn (by decide)).neg_one_pow]
    simp
  · rw [(Odd.add_even hn even_two).neg_one_pow, (Odd.add_odd hn (by decide)).neg_one_pow]
    simp [pow_two]

/-- **The degree of $x \mapsto r_x(u)$ is $1 + (-1)^m$, up to the choice of generators.** On the
unit sphere $S^{m-1}$ of a real inner product space of dimension $m = n + 3$, with $u$ a unit
vector and $p_0$ a point of the equator orthogonal to $u$, there are generators $a$ of
$\pi_{m-1}(S^{m-1}, p_0)$ and $b$ of $\pi_{m-1}(S^{m-1}, u)$ such that
$$g_*(a) = b^{1 + (-1)^m}, \qquad g(x) = r_x(u) = u - 2 \langle x, u \rangle x.$$

Proof: $a$ is the class of the generalized loop of circles through the points of a generalized
loop of the equator that collapses the boundary of its cube and is injective inside
(`exists_genLoop_sphereEquator`, TauCeti), and $b$ the class of its collapsed upper half. Both
cover the sphere off the base point and identify only points of the boundary
(`eq_or_of_reflectionHalfGenLoop_eq`), so their Hurewicz classes are isomorphisms and they
generate (`exists_eq_zpow_of_isIso_hurewicz`). The relation is
`map_sphereReflectionMap_mk_tangentCircleGenLoop`. -/
theorem exists_generators_map_sphereReflectionMap (hV : finrank ℝ V = n + 3) (hu : ‖u‖ = 1)
    (p₀ : sphereEquator u)
    (hg : sphereReflectionMap hu (p₀ : sphere (0 : V) 1) = ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) :
    ∃ (a : HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) (p₀ : sphere (0 : V) 1))
      (b : HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) ⟨u, mem_sphere_zero_iff_norm.2 hu⟩),
      (∀ z, ∃ m : ℤ, z = a ^ m) ∧ (∀ y, ∃ m : ℤ, y = b ^ m) ∧
        HomotopyGroup.map (sphereReflectionMap hu) hg a = b ^ (1 + (-1) ^ (n + 3) : ℤ) := by
  obtain ⟨c, hsurj, hinj⟩ := exists_genLoop_sphereEquator (k := n + 1)
    (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)) hV p₀
  have hS (x : sphere (0 : V) 1) (k : ℕ) (hk : k < n + 2) :
      Subsingleton (HomotopyGroup (Fin k) (sphere (0 : V) 1) x) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by omega) (by simpa using hk) x
  have := isIso_hurewicz_tangentCircleGenLoop (ModuleCat.of ℤ ℤ) hu c hsurj hinj
  have := GenLoop.isIso_hurewicz_of_forall_ne (ModuleCat.of ℤ ℤ)
    (p := reflectionHalfGenLoop hu c) (fun q hq ↦ exists_reflectionHalfGenLoop_eq hu c hsurj hq)
    (fun y z h ↦ eq_or_of_reflectionHalfGenLoop_eq hu c hsurj hinj h)
  exact ⟨⟦tangentCircleGenLoop hu c⟧, ⟦reflectionHalfGenLoop hu c⟧,
    exists_eq_zpow_of_isIso_hurewicz (hS _) (tangentCircleGenLoop hu c) rfl,
    exists_eq_zpow_of_isIso_hurewicz (hS _) (reflectionHalfGenLoop hu c) rfl,
    map_sphereReflectionMap_mk_tangentCircleGenLoop hV hu c hg rfl rfl⟩

/-- **In even dimension $m$ every square is in the image of $x \mapsto r_x(u)$**: on the sphere
$S^{m-1}$ of a space of even dimension $m = n + 3$, for every $y \in \pi_{m-1}(S^{m-1}, u)$ there
is $z \in \pi_{m-1}(S^{m-1}, p_0)$ with $g_*(z) = y^2$. This is degree $\pm 2$
(`exists_generators_map_sphereReflectionMap`). -/
theorem exists_map_sphereReflectionMap_eq_mul_self (hV : finrank ℝ V = n + 3) (hn : Odd n)
    (hu : ‖u‖ = 1) (p₀ : sphereEquator u)
    (hg : sphereReflectionMap hu (p₀ : sphere (0 : V) 1) = ⟨u, mem_sphere_zero_iff_norm.2 hu⟩)
    (y : HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) ⟨u, mem_sphere_zero_iff_norm.2 hu⟩) :
    ∃ z, HomotopyGroup.map (sphereReflectionMap hu) hg z = y * y := by
  obtain ⟨a, b, -, hb, hab⟩ := exists_generators_map_sphereReflectionMap hV hu p₀ hg
  obtain ⟨m, rfl⟩ := hb y
  refine ⟨a ^ m, ?_⟩
  have h := map_zpow (HomotopyGroup.mapHom (N := Fin (n + 2)) (sphereReflectionMap hu) hg) a m
  rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply] at h
  rw [h, hab, (Odd.add_odd hn (by decide)).neg_one_pow, ← zpow_mul, ← zpow_add]
  congr 1
  ring

/-- **In odd dimension $m$ the map $x \mapsto r_x(u)$ is trivial on the top homotopy group**: on
the sphere $S^{m-1}$ of a space of odd dimension $m = n + 3$, $g_*(z) = 1$ for every
$z \in \pi_{m-1}(S^{m-1}, p_0)$. This is degree $0$
(`exists_generators_map_sphereReflectionMap`). -/
theorem map_sphereReflectionMap_eq_one (hV : finrank ℝ V = n + 3) (hn : Even n)
    (hu : ‖u‖ = 1) (p₀ : sphereEquator u)
    (hg : sphereReflectionMap hu (p₀ : sphere (0 : V) 1) = ⟨u, mem_sphere_zero_iff_norm.2 hu⟩)
    (z : HomotopyGroup (Fin (n + 2)) (sphere (0 : V) 1) (p₀ : sphere (0 : V) 1)) :
    HomotopyGroup.map (sphereReflectionMap hu) hg z = 1 := by
  obtain ⟨a, b, ha, -, hab⟩ := exists_generators_map_sphereReflectionMap hV hu p₀ hg
  obtain ⟨m, rfl⟩ := ha z
  have h := map_zpow (HomotopyGroup.mapHom (N := Fin (n + 2)) (sphereReflectionMap hu) hg) a m
  rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply] at h
  rw [h, hab, (Even.add_odd hn (by decide)).neg_one_pow]
  simp

end Degree

end TauCeti
