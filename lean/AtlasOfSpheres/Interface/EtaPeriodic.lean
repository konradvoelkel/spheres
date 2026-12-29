import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Theory.MilnorWitt.SymmetricBilinearWitt

/-!
# The Witt sheaf in characteristic 2, for the statements of the atlas

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `BilinearWittSheaf k`: the sheaf of Witt groups of symmetric bilinear forms, with no assumption on
  `k`. The atlas uses it over a field of characteristic `2`, where `WittSheafSm k` needs a perfect
  field and `WittSheafSmOverRing k` needs `2` to be invertible.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

/-- *The Witt sheaf `𝐖` of symmetric bilinear forms* on the smooth `k`-schemes with all morphisms:
the Nisnevich sheaf associated to `U ↦ W(Γ(U))`, by forms on free modules (`bilinearWittSheaf`,
`Theory/MilnorWitt/SymmetricBilinearWitt.lean`, which says what is not proved about it). -/
def BilinearWittSheaf (k : Type u) [CommRing k] : AbSheaf k :=
  bilinearWittSheaf (Spec (.of k))

end AtlasOfSpheres
