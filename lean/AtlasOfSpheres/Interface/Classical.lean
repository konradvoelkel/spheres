import AtlasOfSpheres.Interface.Values
import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Classical.AdamsFiltration
import AtlasOfSpheres.Theory.Classical.AdamsOrders
import AtlasOfSpheres.Theory.Classical.Freudenthal
import AtlasOfSpheres.Theory.Classical.HopfSplitting
import AtlasOfSpheres.Theory.Classical.FirstStem
import AtlasOfSpheres.Theory.Classical.FreudenthalEven
import AtlasOfSpheres.Theory.Classical.SecondStemValue
import AtlasOfSpheres.Theory.Classical.RationalSpheres
import AtlasOfSpheres.Theory.Simplicial.BousfieldKan

/-!
# The notions of the classical atlases and of the étale atlas

The groups of the classical atlases are real definitions, in `AtlasOfSpheres/TauCeti.lean`: mathlib's
homotopy groups of the unit sphere (`SpherePi`), TauCeti's stable stems (`StableStem`) and the
stabilization between them (`stabClassical`). The Adams filtration of an element of a stable stem, for the
statement about $`\theta_6`, is in `AtlasOfSpheres/Theory/Classical/AdamsFiltration.lean`. This file
adds the étale atlas (`EtalePi`, `etaleCompletion`) and imports the theorems that the proofs in the
generated files of these atlases cite (Freudenthal's theorem, the splitting by the Hopf fibrations,
the first stem, Serre's theorem on the rational homotopy groups).
-/

namespace AtlasOfSpheres

/-! ## Classical, `C₂`-equivariant and étale -/

/-! `Sphere`, `SpherePi`, `StableStem` and the stabilization `stabClassical` are real definitions,
in `AtlasOfSpheres/TauCeti.lean` (mathlib and TauCeti). -/

/-! The unstable groups `C2Pi p q a b = π^{C₂}_{a,b}(S^{p,q})` and the fixed-point map
`c2FixedPoints` are real definitions, in `AtlasOfSpheres/Theory/Equivariant/Equivariant.lean` (mathlib and TauCeti); so
is the stable stem `C2StablePi s w = π^{C₂}_{s,w}`, the colimit under the `ρ`-suspension, in
`AtlasOfSpheres/Theory/Equivariant/EquivariantStable.lean`, and its fixed-point map `c2StableFixedPoints` to the
classical stable stems, in `AtlasOfSpheres/Theory/Equivariant/EquivariantFixedPoints.lean`. -/

/-- The homotopy group `πᵢ((Sⁿ)^∧_ℓ)` of the étale atlas, written additively: of the completion of
Bousfield and Kan (LNM 304, Ch. I, 4.2, p. 21) of the classical sphere `Sⁿ` for the ring `ℤ/ℓ`,
`CompletedSpherePi` (`AtlasOfSpheres/Theory/Simplicial/BousfieldKan.lean`). A group for `i ≥ 1`, commutative for
`i ≥ 2`. A real definition since 2026-12-15. That it is the homotopy group of the étale homotopy
type of a sphere over a separably closed field is not formalized. -/
abbrev EtalePi (ℓ n i : ℕ) : Type := Additive (CompletedSpherePi ℓ n i)

/-- The map of the atlas map `completion`, `πᵢ(Sⁿ) ⟶ πᵢ((Sⁿ)^∧_ℓ)`, induced by the natural map of
`Sⁿ` to its completion (`completionHom`, `AtlasOfSpheres/Theory/Simplicial/BousfieldKan.lean`). A real definition
since 2026-12-15. -/
noncomputable def etaleCompletion (ℓ n i : ℕ) [NeZero i] :
    Additive (SpherePi n i) →+ EtalePi ℓ n i :=
  (completionHom ℓ n i).toAdditive

end AtlasOfSpheres
