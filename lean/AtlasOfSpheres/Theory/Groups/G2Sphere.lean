import AtlasOfSpheres.Theory.Groups.ExceptionalGroups
import AtlasOfSpheres.ForTauCeti.Algebra.CayleyDickson.Automorphism
import AtlasOfSpheres.ForTauCeti.Topology.Algebra.GroupAction.OrbitFiberSequence
import Mathlib.Analysis.Normed.Module.Connected

/-!
# `G₂` acting on `S⁶`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`G₂` is the group of automorphisms of the real division octonions `𝕆` (`G2`, in
`ExceptionalGroups.lean`). An automorphism preserves the trace and the norm of `𝕆`
(`TauCeti.CayleyDickson.trace_map_of_mem_automorphismGroup`,
`TauCeti.CayleyDickson.norm_map_of_mem_automorphismGroup`), so it maps the unit sphere `S⁶` of the
imaginary octonions `Im 𝕆 = ker T` to itself: `G₂` acts on `S⁶` (`ImOctonionSphere`), continuously
(`continuous_toContinuousLinearMap_G2`). The orbit map of the imaginary unit `ℓ = (0, 1)` of the
Cayley–Dickson double (`imOctonionSphereBase`) has the stabilizer as its fibre, and
`isFiberSequence_G2_imOctonionSphere` is the fibre sequence `Stab → G₂ → S⁶`.

It needs two facts, both proved here with explicit automorphisms rather than with basic triples:

* *A local section.* Two kinds of automorphisms suffice: for a unit quaternion `p`, the map
  $`\lambda_p : (a, b) \mapsto (a, p b)` (`G2.ofSndMul`, by
  `TauCeti.CayleyDickson.mulSndLinearEquiv_mem`), and one rotation `σ` with rational coefficients
  that fixes `ℓ` and turns the quaternions `ℍ = 𝕆 × 0` away from themselves (`g2Rot`; it is
  multiplicative by a computation in coordinates). For `u = (a, b) ∈ S⁶` with `‖a‖ < 4/5` there is
  a unit quaternion `r`, depending continuously on `a`, with `σ (0, r) = (a, b')` and `‖b'‖ = ‖b‖`;
  then $`\lambda_p \sigma \lambda_r` maps `ℓ` to `u` for $`p = b b'^{-1}` (`g2Section`,
  `g2Section_smul`, `continuousOn_g2Section`).
* *Transitivity.* The orbit of `ℓ` contains the domain of the section, so it is open; it is also
  closed, since `G₂` acts by isometries and the domain contains the ball of radius `4/5` around `ℓ`
  (a point near the orbit is moved into the domain); and `S⁶` is connected
  (`surjective_G2_smul_imOctonionSphereBase`).

The stabilizer is `SU(3)`: `AtlasOfSpheres.Theory.Groups.G2Stabilizer`.

## Main definitions

* `G2.toLinearEquiv`: an element of `G₂` as a linear automorphism of `𝕆`.
* `ImOctonionSphere`: the unit sphere of the imaginary octonions, with the action of `G₂`.
* `imOctonionSphereBase`: the imaginary unit `(0, 1)`.
* `G2Stab`: the stabilizer of `imOctonionSphereBase` in `G₂`.
* `G2.ofSndMul`, `G2.rot`: the automorphisms $`\lambda_p` and `σ`.
* `g2Section`: a local section of the orbit map on `g2SectionDomain`.

## Main results

* `surjective_G2_smul_imOctonionSphereBase`: `G₂` acts transitively on `S⁶`.
* `isFiberSequence_G2_imOctonionSphere`: `Stab → G₂ → S⁶` is a fibre sequence.

## Generality

The action is special to the octonions: it uses that automorphisms preserve the trace and the norm,
which is proved in `ForTauCeti/Algebra/CayleyDickson/Automorphism.lean` for the Cayley–Dickson
double of the quaternions over any field. The fibre sequence is `TauCeti.isFiberSequence_orbitMap`
for this action, with the stabilizer and its inclusion as the fibre; any group acting continuously
on a space would do. `F₄` on the Cayley plane is in `F4LowHomotopy.lean`; `Spin(7)` on `S⁷` is not
written.

The section and the transitivity are special to `ℝ`: they use square roots, the norm and the
connectedness of `S⁶`. The automorphisms $`\lambda_p` exist over any field
(`TauCeti.CayleyDickson.mulSndLinearEquiv_mem`); `σ` has rational coefficients and would be an
automorphism over any field in which `5` is invertible, but is stated over `ℝ` only.

## References

* M. Mimura, H. Toda, _Topology of Lie groups, I and II_, AMS 1991: `G₂ / SU(3) ≅ S⁶`; not read for
  this file. The proof here does not follow a source: the section and the clopen argument were
  written for this file.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson Metric
open scoped Quaternion Pointwise

/-! ## `G₂` as linear automorphisms -/

/-- An element of `G₂` as a linear automorphism of the octonions. -/
def G2.toLinearEquiv (g : G2) : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal :=
  (g : automorphismGroup ℝ DivisionOctonionReal).val

/-- An element of `G₂` is an automorphism of the octonions. -/
lemma G2.toLinearEquiv_mem (g : G2) :
    g.toLinearEquiv ∈ automorphismGroup ℝ DivisionOctonionReal :=
  (g : automorphismGroup ℝ DivisionOctonionReal).property

/-- `G₂ → GL(𝕆)` is continuous, with the operator norm on the continuous linear maps: the topology
of `G₂` is induced from the units of the continuous linear maps. -/
lemma continuous_toContinuousLinearMap_G2 :
    Continuous fun g : G2 ↦
      ((linearEquivToUnits g.toLinearEquiv : (DivisionOctonionReal →L[ℝ] DivisionOctonionReal)ˣ) :
        DivisionOctonionReal →L[ℝ] DivisionOctonionReal) :=
  Units.continuous_val.comp continuous_induced_dom

/-! ## The sphere of the imaginary octonions -/

/-- The unit sphere `S⁶` of the imaginary octonions `Im 𝕆 = ker T`. -/
abbrev ImOctonionSphere : Type := sphere (0 : imaginary ℝ) 1

/-- A point of `S⁶`, as an octonion, has norm `1`. -/
lemma norm_imOctonionSphere (x : ImOctonionSphere) : ‖(x.val : DivisionOctonionReal)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.property

/-- `G₂` maps `S⁶` to itself. -/
lemma mem_imOctonionSphere_G2_apply (g : G2) (x : ImOctonionSphere) :
    (⟨g.toLinearEquiv x.val.val,
        map_mem_imaginary_of_mem_automorphismGroup g.toLinearEquiv_mem x.val.property⟩ :
      imaginary ℝ) ∈ sphere (0 : imaginary ℝ) 1 :=
  mem_sphere_zero_iff_norm.2
    ((norm_map_of_mem_automorphismGroup g.toLinearEquiv_mem _).trans (norm_imOctonionSphere x))

/-- `G₂` acts on `S⁶`. -/
noncomputable instance : MulAction G2 ImOctonionSphere where
  smul g x := ⟨⟨g.toLinearEquiv x.val.val,
    map_mem_imaginary_of_mem_automorphismGroup g.toLinearEquiv_mem x.val.property⟩,
    mem_imOctonionSphere_G2_apply g x⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The scalar action of `G₂` on `S⁶`, found first: without it, the search for `g • x` can try
the actions of other groups on spheres first and time out in files that import more of the atlas
(`ClassicalGroups.lean`). -/
noncomputable instance (priority := high) instSMulG2ImOctonionSphere : SMul G2 ImOctonionSphere :=
  inferInstance

/-- The action is the linear automorphism of `𝕆`. -/
lemma coe_smul_imOctonionSphere (g : G2) (x : ImOctonionSphere) :
    ((g • x).val.val : DivisionOctonionReal) = g.toLinearEquiv x.val.val :=
  rfl

/-- The action of `G₂` on `S⁶` is continuous. -/
instance : ContinuousSMul G2 ImOctonionSphere where
  continuous_smul := by
    have h : Continuous fun p : G2 × ImOctonionSphere ↦
        (p.1.toLinearEquiv p.2.val.val : DivisionOctonionReal) :=
      (continuous_toContinuousLinearMap_G2.comp continuous_fst).clm_apply
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
    exact (h.subtype_mk _).subtype_mk _

/-- The base point of `S⁶`: the imaginary unit `(0, 1)` of the Cayley–Dickson double. -/
noncomputable def imOctonionSphereBase : ImOctonionSphere :=
  ⟨⟨⟨0, 1⟩, by simp [trace_apply]⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖(⟨0, 1⟩ : DivisionOctonionReal)‖ = 1
    simp [CayleyDickson.norm_eq_sqrt]⟩

/-! ## Two kinds of automorphisms -/

/-- A map into the octonions is continuous if its two quaternion coordinates are. -/
lemma continuous_octonion_mk {X : Type*} [TopologicalSpace X] {f g : X → ℍ[ℝ]}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (⟨f x, g x⟩ : DivisionOctonionReal) :=
  (linearIsometryEquivWithLp ℝ ℍ[ℝ]).symm.continuous.comp
    ((WithLp.prod_continuous_toLp _ _ _).comp (hf.prodMk hg))

/-- A quaternion of norm `1` has norm form `1`. -/
lemma star_mul_self_of_mem_sphere (p : sphere (0 : ℍ[ℝ]) 1) : star p.val * p.val = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere p]
  simp

/-- A quaternion `p` of norm `1` as the element $`(a, b) \mapsto (a, p b)` of `G₂`
(`TauCeti.CayleyDickson.mulSndLinearEquiv_mem`). -/
noncomputable def G2.ofSndMul (p : sphere (0 : ℍ[ℝ]) 1) : G2 :=
  (⟨mulSndLinearEquiv p.val (star_mul_self_of_mem_sphere p), mulSndLinearEquiv_mem _ _⟩ :
    automorphismGroup ℝ DivisionOctonionReal)

/-- $`\lambda_p` maps $`(a, b)` to $`(a, p b)`. -/
lemma G2.ofSndMul_apply (p : sphere (0 : ℍ[ℝ]) 1) (x : DivisionOctonionReal) :
    (G2.ofSndMul p).toLinearEquiv x = ⟨x.fst, p.val * x.snd⟩ :=
  rfl

/-- The unit quaternions map continuously to `G₂`.

Proof: the topology of `G₂` is induced from the units of the continuous linear maps of `𝕆`; on
a finite-dimensional space a map into the continuous linear maps is continuous if it is so at
every vector, and the map and its inverse are $`(a, b) \mapsto (a, p b)` and $`(a, \bar p b)`. -/
lemma continuous_G2_ofSndMul : Continuous G2.ofSndMul := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact continuous_clm_apply.2 fun x ↦
      continuous_octonion_mk continuous_const (continuous_subtypeVal.mul continuous_const)
  · exact continuous_clm_apply.2 fun x ↦ continuous_octonion_mk continuous_const
      ((continuous_star.comp continuous_subtypeVal).mul continuous_const)

/-- An automorphism `σ` of `𝕆` fixing the base point `(0, 1)`: with $`\ell = (0, 1)` it rotates
each of the planes spanned by $`e` and $`\ell e`, for $`e = i, j, k`, by angles
$`\theta_1 = \theta_2` with $`\cos \theta_1 = 3/5` and $`\theta_3 = -2 \theta_1`, an element of the
diagonal torus of the stabilizer `SU(3)`; the angles sum to zero, which makes it multiplicative
(`g2Rot_mem`). Its coefficients are rational. -/
noncomputable def g2Rot : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal where
  toFun x := ⟨⟨x.fst.re, 3 / 5 * x.fst.imI + 4 / 5 * x.snd.imI,
      3 / 5 * x.fst.imJ + 4 / 5 * x.snd.imJ, -(7 / 25) * x.fst.imK - 24 / 25 * x.snd.imK⟩,
    ⟨x.snd.re, -(4 / 5) * x.fst.imI + 3 / 5 * x.snd.imI,
      -(4 / 5) * x.fst.imJ + 3 / 5 * x.snd.imJ, 24 / 25 * x.fst.imK - 7 / 25 * x.snd.imK⟩⟩
  invFun x := ⟨⟨x.fst.re, 3 / 5 * x.fst.imI - 4 / 5 * x.snd.imI,
      3 / 5 * x.fst.imJ - 4 / 5 * x.snd.imJ, -(7 / 25) * x.fst.imK + 24 / 25 * x.snd.imK⟩,
    ⟨x.snd.re, 4 / 5 * x.fst.imI + 3 / 5 * x.snd.imI,
      4 / 5 * x.fst.imJ + 3 / 5 * x.snd.imJ, -(24 / 25) * x.fst.imK - 7 / 25 * x.snd.imK⟩⟩
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring
  left_inv x := by ext <;> simp <;> ring
  right_inv x := by ext <;> simp <;> ring

/-- `σ` is an automorphism of the octonions.

Proof: both sides of $`\sigma(x y) = \sigma(x) \sigma(y)` are quadratic in the sixteen real
coordinates of `x` and `y`; the eight coordinates agree by `ring`. -/
lemma g2Rot_mem : g2Rot ∈ automorphismGroup ℝ DivisionOctonionReal :=
  mem_automorphismGroup_iff_map_mul.2 fun x y ↦ by ext <;> simp [g2Rot] <;> ring

/-- `σ` as an element of `G₂`. -/
noncomputable def G2.rot : G2 :=
  (⟨g2Rot, g2Rot_mem⟩ : automorphismGroup ℝ DivisionOctonionReal)

/-- `σ` maps `(0, r)` to `((0, 4/5 r₁, 4/5 r₂, -24/25 r₃), (r₀, 3/5 r₁, 3/5 r₂, -7/25 r₃))`. -/
lemma g2Rot_zero_mk (r : ℍ[ℝ]) :
    g2Rot ⟨0, r⟩ = ⟨⟨0, 4 / 5 * r.imI, 4 / 5 * r.imJ, -(24 / 25) * r.imK⟩,
      ⟨r.re, 3 / 5 * r.imI, 3 / 5 * r.imJ, -(7 / 25) * r.imK⟩⟩ := by
  ext <;> simp [g2Rot]

/-! ## A local section of the orbit map -/

/-- The square of the norm of a quaternion is the sum of the squares of its coordinates. -/
lemma quaternion_norm_sq (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

open Classical in
/-- A nonzero quaternion scaled to norm `1`; `1` for `0`. -/
noncomputable def toUnitQuaternion (q : ℍ[ℝ]) : sphere (0 : ℍ[ℝ]) 1 :=
  if h : q = 0 then ⟨1, by simp⟩ else ⟨‖q‖⁻¹ • q, by simp [norm_smul, h]⟩

/-- Scaling to norm $`1` does not change a unit quaternion. -/
lemma toUnitQuaternion_of_norm_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    (toUnitQuaternion q).val = q := by
  have h : q ≠ 0 := by rintro rfl; simp at hq
  simp [toUnitQuaternion, h, hq]

/-- Scaling to norm $`1` is continuous away from $`0`. -/
lemma continuousOn_toUnitQuaternion : ContinuousOn toUnitQuaternion {q | q ≠ 0} := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun q : ℍ[ℝ] ↦ ‖q‖⁻¹ • q)
    ((continuous_norm.continuousOn.inv₀ fun q hq ↦ norm_ne_zero_iff.2 hq).smul continuousOn_id)
    fun q hq ↦ ?_
  simp [toUnitQuaternion, show q ≠ 0 from hq]

/-- The quaternion `r` with `σ (0, r) = (a, b')` for the imaginary part `a` of `x.fst`:
$`r = (\sqrt{1 - |r'|^2}, r')` with $`r' = (5/4\, a_1, 5/4\, a_2, -25/24\, a_3)`. -/
noncomputable def sectionQuat (x : DivisionOctonionReal) : ℍ[ℝ] :=
  ⟨√(1 - ((5 / 4 * x.fst.imI) ^ 2 + (5 / 4 * x.fst.imJ) ^ 2 + (25 / 24 * x.fst.imK) ^ 2)),
    5 / 4 * x.fst.imI, 5 / 4 * x.fst.imJ, -(25 / 24) * x.fst.imK⟩

/-- The domain of the section: the points of `S⁶` whose first coordinate has norm less than
`4/5`. -/
def g2SectionDomain : Set ImOctonionSphere :=
  {u | ‖(u.val.val : DivisionOctonionReal).fst‖ < 4 / 5}

/-- The domain of the section is open in $`S^6`. -/
lemma isOpen_g2SectionDomain : IsOpen g2SectionDomain :=
  isOpen_lt (continuous_norm.comp (CayleyDickson.continuous_fst.comp
    (continuous_subtypeVal.comp continuous_subtypeVal))) continuous_const

/-- The base point of $`S^6` lies in the domain of the section. -/
lemma imOctonionSphereBase_mem_g2SectionDomain : imOctonionSphereBase ∈ g2SectionDomain := by
  change ‖(0 : ℍ[ℝ])‖ < 4 / 5
  norm_num

/-- The computation behind the section: for an imaginary octonion `x = (a, b)` of norm `1` with
`‖a‖ < 4/5`, `r = sectionQuat x` has norm `1`, and `σ (0, r) = (a, b')` with `‖b'‖ = ‖b‖ ≠ 0`.

Proof: with $`a = (0, a_1, a_2, a_3)` and $`S = 1 - |r'|^2 > 0` (since
$`|r'|^2 \le 25/16\, |a|^2 < 1`), $`|r|^2 = S + |r'|^2 = 1` and
$`|b'|^2 = S + 9/16 (a_1^2 + a_2^2) + 49/576\, a_3^2 = 1 - |a|^2 = |b|^2`; the real part of `b'`
is $`\sqrt S > 0`. -/
lemma sectionQuat_spec {x : DivisionOctonionReal} (hre : x.fst.re = 0) (hx : ‖x‖ = 1)
    (ha : ‖x.fst‖ < 4 / 5) :
    ‖sectionQuat x‖ = 1 ∧ (g2Rot ⟨0, sectionQuat x⟩).fst = x.fst ∧
      ‖(g2Rot ⟨0, sectionQuat x⟩).snd‖ = ‖x.snd‖ ∧ (g2Rot ⟨0, sectionQuat x⟩).snd ≠ 0 := by
  have hx2 := CayleyDickson.norm_sq_eq x
  rw [hx, quaternion_norm_sq x.fst, quaternion_norm_sq x.snd, hre] at hx2
  have ha2 : ‖x.fst‖ ^ 2 < (4 / 5) ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg _) two_ne_zero
  rw [quaternion_norm_sq x.fst, hre] at ha2
  set S := 1 - ((5 / 4 * x.fst.imI) ^ 2 + (5 / 4 * x.fst.imJ) ^ 2 + (25 / 24 * x.fst.imK) ^ 2)
  have hS : 0 < S := by
    simp only [S]
    nlinarith [sq_nonneg x.fst.imK]
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS.le
  have hS' : 0 < √S := Real.sqrt_pos.2 hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [quaternion_norm_sq]
    simp only [sectionQuat]
    rw [hsq]
    ring
  · rw [g2Rot_zero_mk]
    ext <;> simp [sectionQuat, hre] <;> ring
  · rw [g2Rot_zero_mk, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), quaternion_norm_sq,
      quaternion_norm_sq]
    simp only [sectionQuat]
    rw [hsq]
    linear_combination hx2
  · rw [g2Rot_zero_mk]
    intro h
    exact hS'.ne' (congrArg QuaternionAlgebra.re h)

/-- *A local section of the orbit map* $`G_2 \to S^6`, $`g \mapsto g (0, 1)`: on the points
`(a, b)` with `‖a‖ < 4/5`,
$$`s(a, b) = \lambda_p\, \sigma\, \lambda_r, \qquad r = \texttt{sectionQuat}(a, b),\quad
p = b\, b'^{-1},`
where $`\lambda_q` is $`(a, b) \mapsto (a, q b)` (`G2.ofSndMul`) and $`\sigma(0, r) = (a, b')`.
Outside that domain `s` has no meaning. -/
noncomputable def g2Section (u : ImOctonionSphere) : G2 :=
  G2.ofSndMul (toUnitQuaternion ((u.val.val : DivisionOctonionReal).snd *
      (g2Rot ⟨0, sectionQuat u.val.val⟩).snd⁻¹)) * G2.rot *
    G2.ofSndMul (toUnitQuaternion (sectionQuat u.val.val))

/-- The facts about a point `u = (a, b)` of the domain of the section that the section needs:
`sectionQuat_spec`, and `p = b b'^{-1}` has norm `1`. -/
lemma g2SectionDomain_spec {u : ImOctonionSphere} (hu : u ∈ g2SectionDomain) :
    ‖sectionQuat u.val.val‖ = 1 ∧
      (g2Rot ⟨0, sectionQuat u.val.val⟩).fst = (u.val.val : DivisionOctonionReal).fst ∧
      (g2Rot ⟨0, sectionQuat u.val.val⟩).snd ≠ 0 ∧
      ‖(u.val.val : DivisionOctonionReal).snd * (g2Rot ⟨0, sectionQuat u.val.val⟩).snd⁻¹‖ = 1 := by
  have hre : (u.val.val : DivisionOctonionReal).fst.re = 0 := by
    have := mem_imaginary.1 u.val.property
    rw [trace_apply] at this
    linarith
  obtain ⟨hr, hfst, hnorm, hne⟩ := sectionQuat_spec hre (norm_imOctonionSphere u) hu
  refine ⟨hr, hfst, hne, ?_⟩
  rw [norm_mul, _root_.norm_inv, hnorm, _root_.mul_inv_cancel₀]
  rwa [← hnorm, norm_ne_zero_iff]

/-- The section is a section: $`s(u) (0, 1) = u` on its domain.

Proof: $`\lambda_r (0, 1) = (0, r)`, $`\sigma (0, r) = (a, b')` and $`\lambda_p (a, b') = (a, b)`,
by `sectionQuat_spec`; the normalizations do nothing, since `r` and `p` have norm `1`. -/
lemma g2Section_smul {u : ImOctonionSphere} (hu : u ∈ g2SectionDomain) :
    g2Section u • imOctonionSphereBase = u := by
  obtain ⟨hr, hfst, hne, hp⟩ := g2SectionDomain_spec hu
  refine Subtype.ext (Subtype.ext ?_)
  change (G2.ofSndMul _).toLinearEquiv (g2Rot ((G2.ofSndMul _).toLinearEquiv ⟨0, 1⟩)) =
    (u.val.val : DivisionOctonionReal)
  rw [G2.ofSndMul_apply, G2.ofSndMul_apply, toUnitQuaternion_of_norm_eq_one hr, mul_one,
    toUnitQuaternion_of_norm_eq_one hp, hfst, inv_mul_cancel_right₀ hne]

/-- A map into the quaternions is continuous if its four coordinates are. -/
lemma continuous_quaternion_mk {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ f₃ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ]) := by
  have h : (fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : ℍ[ℝ])) = fun x ↦
      (f₀ x : ℍ[ℝ]) + f₁ x • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + f₂ x • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
        f₃ x • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
    funext x
    ext <;> simp
  rw [h]
  exact (((Quaternion.continuous_coe.comp h₀).add (h₁.smul continuous_const)).add
    (h₂.smul continuous_const)).add (h₃.smul continuous_const)

/-- The section is continuous on its domain.

Proof: `r` and `b'` are continuous in `u` (`σ` is linear), `b'` does not vanish there, so
`p = b b'^{-1}` is continuous; normalization is continuous away from `0`, and `G2.ofSndMul` and the
product of `G₂` are continuous. -/
lemma continuousOn_g2Section : ContinuousOn g2Section g2SectionDomain := by
  have hx : Continuous fun u : ImOctonionSphere ↦ (u.val.val : DivisionOctonionReal) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have ha := CayleyDickson.continuous_fst.comp hx
  have hb := CayleyDickson.continuous_snd.comp hx
  have hr : Continuous fun u : ImOctonionSphere ↦ sectionQuat u.val.val := by
    have hI := Quaternion.continuous_imI.comp ha
    have hJ := Quaternion.continuous_imJ.comp ha
    have hK := Quaternion.continuous_imK.comp ha
    refine continuous_quaternion_mk ?_ (continuous_const.mul hI) (continuous_const.mul hJ)
      (continuous_const.mul hK)
    exact (continuous_const.sub ((((continuous_const.mul hI).pow 2).add
      ((continuous_const.mul hJ).pow 2)).add ((continuous_const.mul hK).pow 2))).sqrt
  have hb' : Continuous fun u : ImOctonionSphere ↦ (g2Rot ⟨0, sectionQuat u.val.val⟩).snd :=
    CayleyDickson.continuous_snd.comp ((LinearMap.continuous_of_finiteDimensional
      g2Rot.toLinearMap).comp (continuous_octonion_mk continuous_const hr))
  have hR : ContinuousOn (fun u : ImOctonionSphere ↦ toUnitQuaternion (sectionQuat u.val.val))
      g2SectionDomain := by
    refine continuousOn_toUnitQuaternion.comp hr.continuousOn fun u hu ↦ norm_ne_zero_iff.1 ?_
    rw [(g2SectionDomain_spec hu).1]
    exact one_ne_zero
  have hP : ContinuousOn (fun u : ImOctonionSphere ↦ toUnitQuaternion
      ((u.val.val : DivisionOctonionReal).snd * (g2Rot ⟨0, sectionQuat u.val.val⟩).snd⁻¹))
      g2SectionDomain := by
    refine continuousOn_toUnitQuaternion.comp (hb.continuousOn.mul
      (hb'.continuousOn.inv₀ fun u hu ↦ (g2SectionDomain_spec hu).2.2.1))
      fun u hu ↦ norm_ne_zero_iff.1 ?_
    rw [(g2SectionDomain_spec hu).2.2.2]
    exact one_ne_zero
  exact ((continuous_G2_ofSndMul.comp_continuousOn hP).mul continuousOn_const).mul
    (continuous_G2_ofSndMul.comp_continuousOn hR)

/-! ## Transitivity -/

/-- *`G₂` acts transitively on `S⁶`.*

Proof: the orbit `O` of the base point is open, the union of the translates `g U` of the domain
`U` of the section, which lies in `O`. It is closed: if `u` is within `4/5` of a point `g (0, 1)`
of `O`, then `g⁻¹ u` is within `4/5` of `(0, 1)`, since `G₂` acts by isometries
(`TauCeti.CayleyDickson.norm_map_of_mem_automorphismGroup`), so its first coordinate has norm less
than `4/5`, `g⁻¹ u ∈ U ⊆ O` and `u ∈ O`. The sphere `S⁶` is connected. -/
theorem surjective_G2_smul_imOctonionSphereBase :
    Function.Surjective fun g : G2 ↦ g • imOctonionSphereBase := by
  set O := Set.range fun g : G2 ↦ g • imOctonionSphereBase
  have hU : ∀ u ∈ g2SectionDomain, u ∈ O := fun u hu ↦ ⟨_, g2Section_smul hu⟩
  have hopen : IsOpen O := by
    have hO : O = ⋃ g : G2, g • g2SectionDomain := by
      ext u
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨g, rfl⟩
        exact Set.mem_iUnion.2 ⟨g, Set.smul_mem_smul_set imOctonionSphereBase_mem_g2SectionDomain⟩
      · obtain ⟨g, v, hv, rfl⟩ := Set.mem_iUnion.1 h
        obtain ⟨k, rfl⟩ := hU v hv
        exact ⟨g * k, mul_smul g k _⟩
    rw [hO]
    exact isOpen_iUnion fun g ↦ isOpen_g2SectionDomain.smul g
  have hclosed : IsClosed O := by
    refine isClosed_of_closure_subset fun u hu ↦ ?_
    obtain ⟨_, ⟨g, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hu (4 / 5) (by norm_num)
    have hmem : g⁻¹ • u ∈ g2SectionDomain := by
      have hsub : ((g⁻¹ • u).val.val : DivisionOctonionReal) - imOctonionSphereBase.val.val =
          (g⁻¹).toLinearEquiv
            ((u.val.val : DivisionOctonionReal) - (g • imOctonionSphereBase).val.val) := by
        rw [map_sub, ← coe_smul_imOctonionSphere, ← coe_smul_imOctonionSphere, inv_smul_smul]
      have h0 : (imOctonionSphereBase.val.val : DivisionOctonionReal).fst = 0 := rfl
      calc ‖((g⁻¹ • u).val.val : DivisionOctonionReal).fst‖
          = ‖(((g⁻¹ • u).val.val : DivisionOctonionReal) - imOctonionSphereBase.val.val).fst‖ := by
            simp [h0]
        _ ≤ ‖((g⁻¹ • u).val.val : DivisionOctonionReal) - imOctonionSphereBase.val.val‖ :=
            CayleyDickson.norm_fst_le _
        _ = dist u (g • imOctonionSphereBase) := by
            rw [hsub, norm_map_of_mem_automorphismGroup (g⁻¹).toLinearEquiv_mem, ← dist_eq_norm]
            rfl
        _ < 4 / 5 := hd
    obtain ⟨h, hh⟩ := hU _ hmem
    exact ⟨g * h, by simp only [mul_smul, hh, smul_inv_smul]⟩
  have hrank : 1 < Module.rank ℝ (imaginary ℝ) := by
    rw [← Module.finrank_eq_rank, finrank_imaginary]
    norm_num
  have : PreconnectedSpace ImOctonionSphere :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  intro u
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, ⟨1, rfl⟩⟩
  have hu : u ∈ O := hall ▸ Set.mem_univ u
  exact hu

/-! ## The fibre sequence -/

/-- The stabilizer of the base point of `S⁶` in `G₂` (classically `SU(3)`). -/
abbrev G2Stab : Type := MulAction.stabilizer G2 imOctonionSphereBase

/-- *The fibre sequence `Stab → G₂ → S⁶`*: the orbit map of the base point of `S⁶`, with the
stabilizer as its fibre.

Proof: `TauCeti.isFiberSequence_orbitMap` for the action, with the inclusion of the stabilizer, an
embedding whose image is the stabilizer; the action is transitive
(`surjective_G2_smul_imOctonionSphereBase`) and the orbit map has the local section `g2Section`. -/
theorem isFiberSequence_G2_imOctonionSphere :
    IsFiberSequence (⟨Subtype.val, continuous_subtypeVal⟩ : C(G2Stab, G2))
      ⟨fun g : G2 ↦ g • imOctonionSphereBase, by fun_prop⟩ imOctonionSphereBase :=
  isFiberSequence_orbitMap _ Topology.IsEmbedding.subtypeVal
    (fun g ↦ by simp [MulAction.mem_stabilizer_iff]) surjective_G2_smul_imOctonionSphereBase
    ⟨g2SectionDomain, isOpen_g2SectionDomain, imOctonionSphereBase_mem_g2SectionDomain,
      g2Section, continuousOn_g2Section, fun _ ↦ g2Section_smul⟩

end AtlasOfSpheres
