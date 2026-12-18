import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

/-!
# A finite five lemma for maps of Serre fibrations

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

For a commutative square `f ≫ p' = p ≫ g` of Serre fibrations in which the map `g` of bases is a
weak homotopy equivalence (in the application: the identity), if for every `b` the map of fibres
`p⁻¹(b) → p'⁻¹(g b)` is `m`-connected, then `f` is `m`-connected
(`AtlasOfSpheres.isNConnected_of_commSq`).

## Generality

This is the case of a weak homotopy equivalence `g` of TauCeti's
`TauCeti.TopCat.isNConnected_of_commSq`, which asks only that `g` be `m`-connected, and is proved
from it in one line. No file of the library uses this form; a new use should cite TauCeti's
theorem.
-/

open CategoryTheory

universe u

namespace AtlasOfSpheres

open TauCeti TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {f : E ⟶ E'} {g : B ⟶ B'}

/-- **A finite five lemma for Serre fibrations.** For a commutative square `f ≫ p' = p ≫ g` of
Serre fibrations with `g` a weak homotopy equivalence of the bases, if the map of fibres
`p⁻¹(b) → p'⁻¹(g b)` is `m`-connected for every `b : B`, then `f` is `m`-connected. -/
theorem isNConnected_of_commSq {m : ℕ} (hp : serreFibrations p) (hp' : serreFibrations p')
    (sq : CommSq f p p' g) (hg : g.hom.IsWeakHomotopyEquivalence)
    (hfib : ∀ b, (sq.fiberMap b).hom.IsNConnected m) : f.hom.IsNConnected m :=
  TauCeti.TopCat.isNConnected_of_commSq hp hp' sq (hg.isNConnected m) hfib

end AtlasOfSpheres
