import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Theory.Motivic.GraysonComplex

/-!
# Motivic cohomology, for the statements of the atlas

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `HSheaf k s w`, `HModSheaf k ℓ s w`: the sheaves of motivic cohomology, with coefficients `ℤ` and
  `ℤ/ℓ`, by Grayson's complexes; `MotivicCohomologyGroup k s w`: the group `H^{s,w}(k)`.

The sources define motivic cohomology by finite correspondences; that Grayson's complexes give the
same is a theorem of Suslin, not proved here (`Theory/Motivic/GraysonComplex.lean`).
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

/-- *The Nisnevich sheaf `𝐇^{s,w}` of motivic cohomology `H^s(-; ℤ(w))`* over `k`, by Grayson's
complex (`Theory/Motivic/GraysonComplex.lean`). That this is the sheaf of Suslin–Voevodsky's motivic
cohomology is a theorem of Suslin, not proved here. -/
def HSheaf (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k :=
  motivicCohomologySheaf (Spec (.of k)) s w

/-- *The Nisnevich sheaf `𝐇^{s,w}_{ℤ/ℓ}` of motivic cohomology `H^s(-; ℤ/ℓ(w))`* over `k`, by the
cone of `ℓ` on Grayson's complex. -/
def HModSheaf (k : Type u) [CommRing k] (ℓ : ℕ) (s w : ℤ) : AbSheaf k :=
  motivicCohomologyModSheaf (Spec (.of k)) ℓ s w

/-- *The motivic cohomology group `H^{s,w}(k)`* of a field, by Grayson's complex of `k`. -/
def MotivicCohomologyGroup (k : Type u) [Field k] (s w : ℤ) : Type u :=
  (motivicCohomologyFunctor s w).obj (.of k)

instance (k : Type u) [Field k] (s w : ℤ) : AddCommGroup (MotivicCohomologyGroup k s w) :=
  inferInstanceAs (AddCommGroup ((motivicCohomologyFunctor s w).obj (.of k)))

end AtlasOfSpheres
