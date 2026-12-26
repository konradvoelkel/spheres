/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Algebra.Algebra.AutomorphismGroup
public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Analysis.CayleyDickson.Quaternion

import Mathlib.Tactic.Module

/-!
# Automorphisms of the octonions preserve the trace, the norm and the imaginary part

Let `𝕆 = CayleyDickson ℍ[R]` be the Cayley–Dickson double of the quaternions over a field `R`, and
let $`g` be an automorphism of `𝕆` (`TauCeti.automorphismGroup R 𝕆`: a linear equivalence fixing
$`1` and preserving the product). Every octonion satisfies its rank-two equation
$`x^2 = T(x)\, x - N(x)\, 1` (`TauCeti.CayleyDickson.mul_self`). Applying $`g` and comparing with
the rank-two equation of $`g x` gives
$$`(T(x) - T(g x))\, g x = (N(x) - N(g x))\, 1.`
If $`T(g x) \ne T(x)`, then $`g x` is a multiple $`c \cdot 1`, hence so is $`x = g^{-1}(c \cdot 1)`,
and both traces are $`2c`: a contradiction. So $`g` preserves the trace, then the norm form, and
maps the imaginary octonions, the kernel of the trace, onto themselves. Over `ℝ` it preserves the
Euclidean norm, whose square is the norm form.

In the other direction, the automorphisms of `𝕆` fixing the quaternions `ℍ × 0` include the maps
$`(a, b) \mapsto (a, p b)` for $`\bar p p = 1`: in
$`(a, b)(c, d) = (a c - \bar d b, d a + b \bar c)` the factor $`p` cancels in
$`\overline{p d}\, p b` and comes out of the second coordinate.

## Main results

* `TauCeti.CayleyDickson.trace_map_of_mem_automorphismGroup`: $`T(g x) = T(x)`.
* `TauCeti.CayleyDickson.normSq_map_of_mem_automorphismGroup`: $`N(g x) = N(x)`.
* `TauCeti.CayleyDickson.map_mem_imaginary_of_mem_automorphismGroup`: $`g` maps the imaginary
  octonions to themselves.
* `TauCeti.CayleyDickson.norm_map_of_mem_automorphismGroup`: over `ℝ`, $`\lVert g x \rVert =
  \lVert x \rVert`.
* `TauCeti.CayleyDickson.mulSndLinearEquiv_mem`: for a quaternion `p` with $`\bar p p = 1`, the map
  $`(a, b) \mapsto (a, p b)` is an automorphism of `𝕆`.

## Generality

The trace and the norm form are treated over any field `R`; only the step from $`(T(x) - T(g x))\,
g x \in R \cdot 1` to $`g x \in R \cdot 1` divides. TauCeti proves the same invariance for the split
octonions over every commutative ring (`TauCeti.Octonion.trace_map_of_mem_automorphismGroup`),
with a lemma on linear functionals in place of the division; the division octonions are the
Cayley–Dickson double `CayleyDickson ℍ[R]` and are not covered there. The atlas uses `R = ℝ`, for
the action of $`G_2` on the unit sphere of the imaginary octonions
(`AtlasOfSpheres.Theory.Groups.G2Sphere`).

## References

* T. A. Springer and F. D. Veldkamp, _Octonions, Jordan Algebras and Exceptional Groups_,
  Springer 2000, Chapter 1 (automorphisms of a composition algebra preserve its norm); not read
  for this file, the argument is the one of TauCeti's file on the split octonions.
-/

@[expose] public section

open scoped Quaternion

namespace TauCeti

namespace CayleyDickson

section Field

variable {R : Type*} [Field R] {g : CayleyDickson ℍ[R] ≃ₗ[R] CayleyDickson ℍ[R]}

/-- *The rank-two equation under an automorphism*:
$`(T(x) - T(g x))\, g x = (N(x) - N(g x))\, 1`.

Proof: apply $`g` to $`x^2 = T(x)\, x - N(x)\, 1` (`mul_self`) and subtract the rank-two equation
of $`g x`. -/
theorem trace_sub_smul_map_eq_of_mem_automorphismGroup
    (hg : g ∈ automorphismGroup R (CayleyDickson ℍ[R])) (x : CayleyDickson ℍ[R]) :
    (trace x - trace (g x)) • g x = (normSq x - normSq (g x)) • (1 : CayleyDickson ℍ[R]) := by
  have h := congrArg g (mul_self x)
  rw [map_mul_of_mem_automorphismGroup hg, mul_self, map_sub, map_smul, map_smul,
    map_one_of_mem_automorphismGroup hg] at h
  linear_combination (norm := module) -h

/-- *An automorphism of the octonions preserves the trace.*

Proof: by `trace_sub_smul_map_eq_of_mem_automorphismGroup`, if $`T(g x) \ne T(x)` then $`g x = c
\cdot 1` for a scalar $`c`; then $`x = c \cdot 1`, since $`g` is injective and fixes $`1`, and both
traces are $`T(c \cdot 1)`. -/
theorem trace_map_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (CayleyDickson ℍ[R]))
    (x : CayleyDickson ℍ[R]) : trace (g x) = trace x := by
  by_contra hne
  have hsub : trace x - trace (g x) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨c, hgx⟩ : ∃ c : R, g x = c • (1 : CayleyDickson ℍ[R]) :=
    ⟨(trace x - trace (g x))⁻¹ * (normSq x - normSq (g x)), by
      rw [← smul_smul, ← trace_sub_smul_map_eq_of_mem_automorphismGroup hg x,
        inv_smul_smul₀ hsub]⟩
  have hx : x = c • (1 : CayleyDickson ℍ[R]) :=
    g.injective (by rw [hgx, map_smul, map_one_of_mem_automorphismGroup hg])
  exact hne (by rw [hgx, hx])

/-- *An automorphism of the octonions preserves the norm form.*

Proof: with equal traces (`trace_map_of_mem_automorphismGroup`), the rank-two equation under $`g`
(`trace_sub_smul_map_eq_of_mem_automorphismGroup`) says $`(N(x) - N(g x))\, 1 = 0`. -/
theorem normSq_map_of_mem_automorphismGroup (hg : g ∈ automorphismGroup R (CayleyDickson ℍ[R]))
    (x : CayleyDickson ℍ[R]) : normSq (g x) = normSq x := by
  have h := trace_sub_smul_map_eq_of_mem_automorphismGroup hg x
  rw [trace_map_of_mem_automorphismGroup hg, sub_self, zero_smul, eq_comm, smul_eq_zero] at h
  have h1 : (1 : CayleyDickson ℍ[R]) ≠ 0 := fun h1 ↦
    one_ne_zero (congrArg (fun y : CayleyDickson ℍ[R] ↦ y.fst.re) h1)
  exact (sub_eq_zero.1 (h.resolve_right h1)).symm

/-- An automorphism of the octonions maps the imaginary octonions to themselves. -/
theorem map_mem_imaginary_of_mem_automorphismGroup
    (hg : g ∈ automorphismGroup R (CayleyDickson ℍ[R])) {x : CayleyDickson ℍ[R]}
    (hx : x ∈ imaginary R) : g x ∈ imaginary R := by
  rw [mem_imaginary] at hx ⊢
  rw [trace_map_of_mem_automorphismGroup hg, hx]

/-- For a quaternion `p` of norm form `1`, left multiplication of the second coordinate by `p`,
$`(a, b) \mapsto (a, p b)`, as a linear automorphism of `𝕆`; its inverse multiplies by `star p`. -/
def mulSndLinearEquiv (p : ℍ[R]) (hp : star p * p = 1) :
    CayleyDickson ℍ[R] ≃ₗ[R] CayleyDickson ℍ[R] where
  toFun x := ⟨x.fst, p * x.snd⟩
  invFun x := ⟨x.fst, star p * x.snd⟩
  map_add' x y := CayleyDickson.ext rfl (mul_add p x.snd y.snd)
  map_smul' r x := CayleyDickson.ext rfl (mul_smul_comm r p x.snd)
  left_inv x := CayleyDickson.ext rfl (show star p * (p * x.snd) = x.snd by
    rw [← mul_assoc, hp, one_mul])
  right_inv x := CayleyDickson.ext rfl (show p * (star p * x.snd) = x.snd by
    rw [← mul_assoc, Quaternion.self_mul_star, ← Quaternion.star_mul_self, hp, one_mul])

/-- `mulSndLinearEquiv p` sends `(a, b)` to `(a, p b)`. -/
@[simp]
theorem mulSndLinearEquiv_apply (p : ℍ[R]) (hp : star p * p = 1) (x : CayleyDickson ℍ[R]) :
    mulSndLinearEquiv p hp x = ⟨x.fst, p * x.snd⟩ :=
  rfl

/-- *Left multiplication of the second coordinate by a unit quaternion is an automorphism.*

Proof: in $`(a, b)(c, d) = (a c - \bar d b, d a + b \bar c)`, replacing $`b, d` by $`p b, p d`
changes the first coordinate by $`\overline{p d}\, p b = \bar d\, \bar p p\, b = \bar d b` and
multiplies the second by $`p` on the left. -/
theorem mulSndLinearEquiv_mem (p : ℍ[R]) (hp : star p * p = 1) :
    mulSndLinearEquiv p hp ∈ automorphismGroup R (CayleyDickson ℍ[R]) := by
  refine mem_automorphismGroup_iff_map_mul.2 fun x y ↦ CayleyDickson.ext ?_ ?_
  · simp [mul_assoc, ← mul_assoc (star p), hp]
  · simp [mul_add, mul_assoc]

end Field

/-- *An automorphism of the real octonions is an isometry.*

Proof: the square of the norm is the norm form (`norm_eq_sqrt_normSq`), which is preserved
(`normSq_map_of_mem_automorphismGroup`). -/
theorem norm_map_of_mem_automorphismGroup
    {g : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal}
    (hg : g ∈ automorphismGroup ℝ DivisionOctonionReal) (x : DivisionOctonionReal) :
    ‖g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_normSq, norm_eq_sqrt_normSq, normSq_map_of_mem_automorphismGroup hg]

end CayleyDickson

end TauCeti
