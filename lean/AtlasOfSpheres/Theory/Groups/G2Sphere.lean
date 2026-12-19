import AtlasOfSpheres.Theory.Groups.ExceptionalGroups
import AtlasOfSpheres.ForTauCeti.Algebra.CayleyDickson.Automorphism
import AtlasOfSpheres.ForTauCeti.Topology.Algebra.GroupAction.OrbitFiberSequence

/-!
# `G₂` acting on `S⁶`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`G₂` is the group of automorphisms of the real division octonions `𝕆` (`G2`, in
`ExceptionalGroups.lean`). An automorphism preserves the trace and the norm of `𝕆`
(`TauCeti.CayleyDickson.trace_map_of_mem_automorphismGroup`,
`TauCeti.CayleyDickson.norm_map_of_mem_automorphismGroup`), so it maps the unit sphere `S⁶` of the
imaginary octonions `Im 𝕆 = ker T` to itself: `G₂` acts on `S⁶` (`ImOctonionSphere`), continuously
(`continuous_toContinuousLinearMap_G2`). The orbit map of the imaginary unit `(0, 1)` of the
Cayley–Dickson double (`imOctonionSphereBase`) has the stabilizer as its fibre, and
`isFiberSequence_G2_imOctonionSphere` states the fibre sequence `Stab → G₂ → S⁶` under two
hypotheses:

* the action is transitive (`hsurj`), and
* the orbit map has a continuous section near the base point (`hsec`).

Both are classical (É. Cartan; the stabilizer is `SU(3)`, so `G₂ / SU(3) ≅ S⁶`) and are **not
proved here**: they are the hypotheses of the statement, not hidden in a definition. Both follow
from the classical description of automorphisms by basic triples (an automorphism is determined by
the images of three imaginary units `i, j, l` with `l ⊥ i, j, ij`, and every such triple of unit
vectors is reached), which is not formalized in TauCeti or here.

## Main definitions

* `G2.toLinearEquiv`: an element of `G₂` as a linear automorphism of `𝕆`.
* `ImOctonionSphere`: the unit sphere of the imaginary octonions, with the action of `G₂`.
* `imOctonionSphereBase`: the imaginary unit `(0, 1)`.
* `G2Stab`: the stabilizer of `imOctonionSphereBase` in `G₂`.

## Main results

* `isFiberSequence_G2_imOctonionSphere`: if the action is transitive and its orbit map has a local
  section at the base point, then `Stab → G₂ → S⁶` is a fibre sequence.

## Generality

The action is special to the octonions: it uses that automorphisms preserve the trace and the norm,
which is proved in `ForTauCeti/Algebra/CayleyDickson/Automorphism.lean` for the Cayley–Dickson
double of the quaternions over any field. The fibre sequence is `TauCeti.isFiberSequence_orbitMap`
for this action, with the stabilizer and its inclusion as the fibre; any group acting continuously
on a space would do. The next instance would be `Spin(7)` on `S⁷` or `F₄` on the Cayley plane,
neither of which is written.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991: `G₂ / SU(3) ≅ S⁶`; not read for
  this file.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson Metric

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

/-! ## The fibre sequence -/

/-- The stabilizer of the base point of `S⁶` in `G₂` (classically `SU(3)`). -/
abbrev G2Stab : Type := MulAction.stabilizer G2 imOctonionSphereBase

/-- **The fibre sequence `Stab → G₂ → S⁶`**, under two hypotheses that are classical and not
proved here: the action of `G₂` on `S⁶` is transitive (`hsurj`), and its orbit map has a continuous
section near the base point (`hsec`).

Proof: `TauCeti.isFiberSequence_orbitMap` for the action, with the inclusion of the stabilizer,
an embedding whose image is the stabilizer. -/
theorem isFiberSequence_G2_imOctonionSphere
    (hsurj : Function.Surjective fun g : G2 ↦ g • imOctonionSphereBase)
    (hsec : ∃ U : Set ImOctonionSphere, IsOpen U ∧ imOctonionSphereBase ∈ U ∧
      ∃ s : ImOctonionSphere → G2, ContinuousOn s U ∧ ∀ z ∈ U, s z • imOctonionSphereBase = z) :
    IsFiberSequence (⟨Subtype.val, continuous_subtypeVal⟩ : C(G2Stab, G2))
      ⟨fun g : G2 ↦ g • imOctonionSphereBase, by fun_prop⟩ imOctonionSphereBase :=
  isFiberSequence_orbitMap _ Topology.IsEmbedding.subtypeVal
    (fun g ↦ by simp [MulAction.mem_stabilizer_iff]) hsurj hsec

end AtlasOfSpheres
