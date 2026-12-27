import AtlasOfSpheres.Theory.Motivic.CircleModel
import AtlasOfSpheres.Theory.Motivic.SphereContraction

/-!
# The motivic homotopy sheaves of the simplicial circle

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `nonempty_motivicPiAb_circle`: over a field, `π_{n+2+w, w}(S¹) = 0` for all `n, w`.

`S¹ ⟶ Bℤ` is anodyne (`CircleClassifying.lean`), so the homotopy groups of the fibrant replacement
of `S¹` embed into those of the locally constant functions with values in `Bℤ`
(`SPsh.exists_constant_map`), which vanish above `π₁` (`CircleModel.lean`). That the contractions of
`π₁` vanish too is `nonempty_motivicPiGrp_sphere` in `SphereContraction.lean`.

## References

None was read for this file; the argument is ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet

noncomputable section

namespace AtlasOfSpheres

open MotSpaceFtOn

variable (k : Type u) [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

/-- The simplicial circle as a constant presheaf. -/
def motSphereCircleIso : (MotSpaceFtOn.forget 𝒮).obj (motSphereFt 𝒮 1 0) ≅
    (SPsh.const 𝒮).obj PtSSet.circle.right :=
  motSphereConstIso k 1 ≪≫
    (SPsh.const 𝒮).mapIso ((Under.forget _).mapIso (ρ_ PtSSet.circle.{u}))

variable {k}

/-- The homotopy groups of degree at least `2` of the fibrant replacement of the circle vanish. -/
theorem piGrp_circle_eq_one (n : ℕ) (V : (SmFtSite 𝒮)ᵒᵖ)
    (a : ((motSphereFt 𝒮 1 0).fibrantReplacement.piGrp (n + 1)).obj V) : a = 1 := by
  obtain ⟨l, hl, -⟩ := SPsh.exists_constant_map circleToIntB anodyneExtensions_circleToIntB
    (motSphereCircleIso k) (isMotivicFibrant_fibrantReplacement (motSphereFt 𝒮 1 0)) _
    (SPsh.toFibrantReplacement_mem _)
  have := subsingleton_pi_constantSPsh_intB V
  exact hl V (n + 1) _ _ rfl (Subsingleton.elim _ _)

variable (k)

/-- *`π_{n+2+w, w}(S¹) = 0`*: the simplicial circle has no higher motivic homotopy sheaves. -/
theorem nonempty_motivicPiAb_circle (n w : ℕ) : AbSheaf.Iso
    (motivicPiAb (motSphereFt 𝒮 1 0) (n + 1) w) (ZeroSheaf k) :=
  ⟨(isZero_abSheafify (gmLoops_iterate_eq_one w (piGrp_circle_eq_one n))).iso (isZero_zero _)⟩

end AtlasOfSpheres

end
