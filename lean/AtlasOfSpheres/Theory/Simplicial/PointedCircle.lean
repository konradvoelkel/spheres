import AtlasOfSpheres.Theory.Simplicial.PointedZero
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The simplicial circle and the simplicial spheres, in every universe

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `PtSSet.interval`, `PtSSet.boundaryInterval`: `Δ[1]` and `∂Δ[1]`, pointed at the vertex `1`.
* `PtSSet.circle = Δ[1]/∂Δ[1]`, the pushout of `Δ[0] ⟵ ∂Δ[1] ⟶ Δ[1]`, pointed by the image of the
  boundary, with the quotient map `PtSSet.circleQuotient`, which is zero on the boundary
  (`PtSSet.boundaryIntervalι_circleQuotient`).
* `PtSSet.sphere n = S¹ ∧ ⋯ ∧ S¹`: the smash powers of the circle, `S⁰` the unit and
  `S^{n+1} = S¹ ∧ S^n`.

TauCeti's `PointedSSet.circle` and `PointedSSet.sphere` are the same objects in the universe `0`
(its circle is `Δ[1]/∂Δ[1]`, its spheres are the smash powers); the motivic spaces over a scheme
in `Scheme.{u}` need them in the universe `u`. The comparison in the universe `0` is not
formalized.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

namespace PtSSet

/-! ### The interval, its boundary, the circle -/

/-- The interval `Δ[1]`, pointed at the vertex `1`. -/
def interval : PointedSSet.{u} := Under.mk (SSet.stdSimplex.δ 0 : Δ[0] ⟶ Δ[1])

/-- The boundary `∂Δ[1]` of the interval, pointed at the vertex `1`: a `0`-sphere. -/
def boundaryInterval : PointedSSet.{u} := Under.mk (SSet.boundary.ι (n := 0) 0)

/-- The inclusion of the boundary of the interval. -/
def boundaryIntervalι : boundaryInterval.{u} ⟶ interval.{u} :=
  Under.homMk (SSet.boundary 1).ι (SSet.boundary.ι_ι 0)

/-- The inclusion of the boundary of the interval is a monomorphism. -/
instance : Mono (boundaryIntervalι.{u}).right :=
  inferInstanceAs (Mono (SSet.boundary 1).ι)

/-- The simplicial circle `Δ[1]/∂Δ[1]`, pointed by the image of the boundary. -/
def circle : PointedSSet.{u} :=
  Under.mk (pushout.inr (SSet.boundary 1).ι
    (SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary.{u} 1 : SSet.{u})))

/-- The quotient map `Δ[1] ⟶ Δ[1]/∂Δ[1]`. -/
def circleQuotient : interval.{u} ⟶ circle.{u} :=
  Under.homMk (pushout.inl _ _) (by
    change SSet.stdSimplex.δ 0 ≫ pushout.inl _ _ = pushout.inr _ _
    rw [← SSet.boundary.ι_ι 0, Category.assoc, pushout.condition, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.boundary.ι 0 ≫ _) (𝟙 _), Category.id_comp])

/-- The quotient map of the circle is zero on the boundary. -/
lemma boundaryIntervalι_circleQuotient : boundaryIntervalι.{u} ≫ circleQuotient = 0 := by
  ext : 1
  change (SSet.boundary 1).ι ≫ pushout.inl _ _ = _
  rw [pushout.condition, zero_right]
  exact (congrArg (_ ≫ ·) (PointedSSet.hom_eq_const circle)).trans (SSet.comp_const _ _)

/-- The simplicial spheres: the smash powers of the circle, `S^{n+1} = S¹ ∧ S^n`. -/
def sphere : ℕ → PointedSSet.{u}
  | 0 => 𝟙_ PointedSSet.{u}
  | n + 1 => circle ⊗ sphere n

end PtSSet
end AtlasOfSpheres
