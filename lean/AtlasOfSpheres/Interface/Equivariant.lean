import AtlasOfSpheres.Interface.Classical
import AtlasOfSpheres.Theory.Equivariant.EquivariantStable
import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedPoints
import AtlasOfSpheres.Theory.Equivariant.EquivariantRange
import AtlasOfSpheres.Theory.Equivariant.EquivariantFreudenthal
import AtlasOfSpheres.Theory.Equivariant.EquivariantStableRange
import AtlasOfSpheres.Theory.Equivariant.EquivariantTrivialTarget
import AtlasOfSpheres.Theory.Equivariant.EquivariantSignRow
import AtlasOfSpheres.Theory.Equivariant.EquivariantDegreeRow
import AtlasOfSpheres.Theory.Equivariant.EquivariantStableZero
import AtlasOfSpheres.Theory.Equivariant.EquivariantStableThree
import AtlasOfSpheres.Theory.Equivariant.EquivariantStableFour
import AtlasOfSpheres.Theory.Equivariant.EquivariantSignDegree
import AtlasOfSpheres.Theory.Equivariant.EquivariantStemOne
import AtlasOfSpheres.Theory.Equivariant.EquivariantRational
import AtlasOfSpheres.Theory.Equivariant.EquivariantForget
import AtlasOfSpheres.Theory.Equivariant.EquivariantHopf
import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedSection
import AtlasOfSpheres.Theory.Equivariant.EquivariantSquare
import AtlasOfSpheres.Theory.Equivariant.EquivariantEvenHopf
import AtlasOfSpheres.Theory.Equivariant.EquivariantHopfShift
import AtlasOfSpheres.Theory.Equivariant.EquivariantNegOne

/-!
# The notions of the `C₂`-equivariant atlases

The unstable groups `C2Pi p q a b = π^{C₂}_{a,b}(S^{p,q})` and the fixed-point map `c2FixedPoints`
(`Theory/Equivariant/Equivariant.lean`), the stable stems `C2StablePi s w`, the colimit under the
`ρ`-suspension (`EquivariantStable.lean`), and their fixed-point map to the classical stable stems
(`EquivariantFixedPoints.lean`) are real definitions; this file collects them, with the theorems
that the proofs in the generated files of these atlases cite.
-/
