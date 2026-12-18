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
`TauCeti.TopCat.isNConnected_of_commSq`, which asks only that `g` be `m`-connected; TauCeti has
it since its version `main-2026-12-17`. Until then this file carried the diagram chase in the two
long exact sequences. New uses should cite TauCeti's theorem; this one is kept for the plan of the
theorem of Blakers and Massey, which names it.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4.41 (the exact
  sequences) and the five lemma.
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
