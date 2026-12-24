import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Theory.Motivic.MotivicGroups

/-!
# The notions of the atlases of the split groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. The motivic
spaces in which the statements of the atlases `motivic_sl`, `motivic_sp` and `motivic_exceptional`
are written (SPEC §13.54). Their homotopy sheaves are those of every motivic space, `UnstablePiSet`,
`UnstablePiGrp` and `UnstablePi` (`Interface/Motivic.lean`).

* `MotSL k n`, `MotSp k n`: the space of `SLₙ`, and of the symplectic group of matrices of size `n`.
* `MotG2 k`: the space of the split `G₂`. The groups `F₄`, `E₆`, `E₇`, `E₈` have no space here yet.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

/-- The pointed motivic space of `SLₙ` over `k`. -/
abbrev MotSL (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (slFunctor (Fin n))

/-- The pointed motivic space over `k` of the symplectic group of matrices of size `n`, for `n` even
(for `n` odd it is the one of size `n - 1`; the atlas has no such row). -/
abbrev MotSp (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (spFunctor (Fin (n / 2)))

/-- The pointed motivic space over `k` of the split group `G₂`, the automorphisms of the split octonions. -/
abbrev MotG2 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) g2Functor

end AtlasOfSpheres
