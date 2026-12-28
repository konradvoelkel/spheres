import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.Groups
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroups
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsMaps
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsValues
import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsStable
import AtlasOfSpheres.Theory.Equivariant.EquivariantSpin
import AtlasOfSpheres.Theory.Equivariant.EquivariantExceptional

/-!
# The notions of the atlases of the groups with an involution

The groups `C2SUPi n a b = π^{C₂}_{a,b}(SU(n))` and `C2SpPi n a b = π^{C₂}_{a,b}(Sp(n))`
(`Theory/Equivariant/EquivariantGroups.lean`), with their first values (`EquivariantGroupsValues`
there) and the maps `c2SUFixed`, `c2SpFixed`, `c2EvalSU`, `c2EvalSp` out of them
(`EquivariantGroupsMaps`), and the stable groups `C2SUStablePi`, `C2SpStablePi` with `stabC2SU`,
`stabC2Sp` into them (`EquivariantGroupsStable`), for the atlases `c2_su` and `c2_sp` (SPEC §13.57).
`C2SpinPi n a b` is the same for the compact group `Spin(n)`, with the stable group `C2SpinStablePi`,
the map `stabC2Spin` and the isomorphisms of groups with involution `C2GroupIso`
(`EquivariantSpin`), for `c2_spin`; `C2ExcPi n a b` for the exceptional group of rank `n`
(`EquivariantExceptional`), for `c2_exceptional`.
-/
