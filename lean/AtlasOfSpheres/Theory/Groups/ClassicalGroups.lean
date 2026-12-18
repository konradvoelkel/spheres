import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Topology.Algebra.Quaternion.Symplectic.FirstColumn
import TauCeti.Topology.Grassmannian.SphereBundle.SpecialUnitary

/-!
# The homotopy groups of the classical groups

`SU(n)`, `SO(n)` and the compact symplectic group `Sp(n)`, as mathlib's matrix groups with the
topology of matrices, and their homotopy groups at the identity (SPEC §13.34): groups for `i ≥ 1`
by mathlib's instance.
-/

namespace AtlasOfSpheres

open scoped Quaternion

/-- The special unitary group `SU(n)`. -/
abbrev SU (n : ℕ) : Type := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- The rotation group `SO(n)`. -/
abbrev SO (n : ℕ) : Type := Matrix.specialOrthogonalGroup (Fin n) ℝ

/-- The compact symplectic group `Sp(n)`: the unitary `n × n` matrices over the quaternions. -/
abbrev CompactSp (n : ℕ) : Type := unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])

/-- `πᵢ(SU(n))` at the identity. -/
abbrev SUPi (n i : ℕ) : Type := HomotopyGroup.Pi i (SU n) 1

/-- `πᵢ(SO(n))` at the identity. -/
abbrev SOPi (n i : ℕ) : Type := HomotopyGroup.Pi i (SO n) 1

/-- `πᵢ(Sp(n))` at the identity. -/
abbrev CompactSpPi (n i : ℕ) : Type := HomotopyGroup.Pi i (CompactSp n) 1

end AtlasOfSpheres
