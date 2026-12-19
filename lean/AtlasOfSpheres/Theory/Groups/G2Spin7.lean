import AtlasOfSpheres.Theory.Groups.G2PiFive

/-!
# `G₂ → SO(7)` on homotopy groups: the atlas map `g2_in_spin7`

The atlas map `g2_in_spin7` is the inclusion `G₂ ⊂ Spin(7)` followed by the covering
`Spin(7) → SO(7)`, read on `πᵢ` for `i ≥ 2`, where the covering is an isomorphism. The composite
`G₂ → SO(7)` is the action of `G₂` on the imaginary octonions `Im 𝕆 ≅ ℝ⁷` (`G2.toSO7`), so the map
of homotopy groups is defined here without `Spin(7)`: `g2InSpin7 i : πᵢ(G₂) → πᵢ(SO(7))`.

## Main results

* `G2.toSO7Hom`: `G₂ → SO(7)` as a monoid homomorphism.
* `G2.toSO7_injective`: it is injective, so `G₂` is a subgroup of `SO(7)`.
* `g2InSpin7`: the map of `πᵢ`, a homomorphism of the additive groups.

## Generality

The homomorphism is the one of the coordinates `imOctCoords` (`G2PiFive.lean`); another choice of
orthonormal coordinates of `Im 𝕆` conjugates it in `O(7)`, which changes the map of `πᵢ` by an
automorphism of `πᵢ(SO(7))` and none of the properties a map rule states. The rule of the atlas
about this map, that it is injective after completion at `2` (`g2_spin7_injective_at_2`), is not
proved here: it needs the bundle `G₂ → Spin(7) → S⁷` and that its boundary map vanishes at `2`,
which rests on `π₆(G₂) ≅ ℤ/3`.

## References

* M. Mimura, *The homotopy groups of Lie groups of low rank*, J. Math. Kyoto Univ. 6 (1967), §3
  and §9: `Spin(7) / G₂ = S⁷` (not read for this file; the atlas cites it).
-/

noncomputable section

open TauCeti TauCeti.CayleyDickson Matrix

namespace AtlasOfSpheres

/-- `G₂ → SO(7)` as a monoid homomorphism. -/
def G2.toSO7Hom : G2 →* SO 7 where
  toFun := G2.toSO7
  map_one' := G2.toSO7_one
  map_mul' g h := Subtype.ext (G2.toMatrix7_mul g h)

/-- An element of `G₂` is determined by its action on the imaginary octonions.

Proof: every octonion is `r • 1 + y` with `y` imaginary (`r` half its trace), and both elements
fix `1`. -/
lemma G2.ext_of_imIso {g h : G2} (he : ∀ x : imaginary ℝ, g.imIso x = h.imIso x) : g = h := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  have hx : x - x.fst.re • (1 : DivisionOctonionReal) ∈ imaginary ℝ := by
    rw [mem_imaginary_iff_re]
    simp
  have hy := congrArg Subtype.val (he ⟨_, hx⟩)
  have h1 (k : G2) : k.toLinearEquiv 1 = 1 := (G2.toLinearEquiv_mem k).1
  change g.toLinearEquiv (x - _) = h.toLinearEquiv (x - _) at hy
  rw [map_sub, map_sub, map_smul, map_smul, h1, h1, sub_left_inj] at hy
  exact hy

/-- **`G₂ → SO(7)` is injective.** -/
theorem G2.toSO7_injective : Function.Injective G2.toSO7 := fun g h hgh ↦ by
  refine G2.ext_of_imIso fun x ↦ imOctCoords.injective ?_
  have hm := congrArg (fun A : SO 7 ↦ A.val *ᵥ (imOctCoords x).ofLp) hgh
  simp only [G2.toSO7, G2.toMatrix7_mulVec, WithLp.toLp_ofLp] at hm
  have hm' := WithLp.ofLp_injective 2 hm
  simpa only [G2.toO7, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    using hm'

/-- **The atlas map `g2_in_spin7` on `πᵢ`**: `πᵢ(G₂) → πᵢ(SO(7))`, induced by `G₂ → SO(7)`, a
homomorphism of the additive groups. For `i ≥ 2` it is the map through `Spin(7)`. -/
def g2InSpin7 (i : ℕ) [NeZero i] : Additive (G2Pi i) →+ Additive (SOPi 7 i) :=
  (HomotopyGroup.mapHom (N := Fin i) G2.toSO7Map G2.toSO7_one).toAdditive

end AtlasOfSpheres
