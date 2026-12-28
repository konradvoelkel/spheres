import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.Groups
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroups
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsMaps
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsValues
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsStable

/-!
# The notions of the atlases of the groups with an involution

The groups `C2SUPi n a b = π^{C₂}_{a,b}(SU(n))` and `C2SpPi n a b = π^{C₂}_{a,b}(Sp(n))`
(`Theory/Equivariant/EquivariantGroups.lean`), with their first values (`EquivariantGroupsValues`
there) and the maps `c2SUFixed`, `c2SpFixed`, `c2EvalSU`, `c2EvalSp` out of them
(`EquivariantGroupsMaps`), and the stable groups `C2SUStablePi`, `C2SpStablePi` with `stabC2SU`,
`stabC2Sp` into them (`EquivariantGroupsStable`), for the atlases `c2_su` and `c2_sp` (SPEC §13.57).
`Spin(n)` and the exceptional groups with their involution have no Lean definition yet.
-/
