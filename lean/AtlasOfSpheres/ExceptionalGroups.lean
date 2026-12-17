import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Algebra.AutomorphismGroup
import TauCeti.Analysis.AlbertAlgebra.Compact

/-!
# The exceptional groups `G₂` and `F₄`

The compact exceptional groups of the atlas `exceptional` (SPEC §13.37), as groups of automorphisms:

* `G2` is the group of automorphisms of the real division octonions `𝕆` (the Cayley–Dickson double of
  Hamilton's quaternions, `TauCeti.DivisionOctonionReal`);
* `F4` is the group of automorphisms of the compact Albert algebra `H₃(𝕆)`, the Jordan algebra of
  Hermitian `3 × 3` matrices over `𝕆` (`TauCeti.CompactAlbertAlgebra ℝ`).

Both are subgroups of the linear automorphisms of a finite-dimensional real vector space `E`, and carry the
topology of the units of the normed algebra `E →L[ℝ] E` (`linearEquivToUnits`). In finite dimension this is
the topology of pointwise convergence. They are topological groups.

That these two groups are the compact, connected, simply connected Lie groups of type `G₂` and `F₄` is
classical (É. Cartan for `G₂`, Chevalley–Schafer for `F₄`) and is not proved here; nothing below uses it.
The groups `E₆`, `E₇`, `E₈` have no definition here.

## Main definitions

* `linearEquivToUnits`: a linear automorphism of a finite-dimensional real normed space, as a unit of its
  continuous linear maps.
* `G2`, `F4`, with their group structure and topology, and `G2Pi i`, `F4Pi i`, their homotopy groups at
  the identity.
-/

namespace AtlasOfSpheres

open TauCeti

section Units

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear automorphism of a finite-dimensional real normed space, as a unit of the normed algebra of
its continuous linear maps. -/
noncomputable def linearEquivToUnits : (E ≃ₗ[ℝ] E) →* (E →L[ℝ] E)ˣ where
  toFun g := ContinuousLinearEquiv.toUnit g.toContinuousLinearEquiv
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

@[simp]
theorem linearEquivToUnits_apply (g : E ≃ₗ[ℝ] E) (x : E) :
    (linearEquivToUnits g : E →L[ℝ] E) x = g x :=
  rfl

theorem linearEquivToUnits_injective :
    Function.Injective (linearEquivToUnits : (E ≃ₗ[ℝ] E) →* (E →L[ℝ] E)ˣ) := fun g h hgh =>
  LinearEquiv.ext fun x => by
    simpa using congrArg (fun u : (E →L[ℝ] E)ˣ => (u : E →L[ℝ] E) x) hgh

variable (H : Subgroup (E ≃ₗ[ℝ] E))

/-- The topology of a group of linear automorphisms of a finite-dimensional real normed space: the one
induced from the units of the continuous linear maps. -/
@[reducible]
noncomputable def linearAutTopology : TopologicalSpace H :=
  .induced (linearEquivToUnits.comp H.subtype) inferInstance

theorem isTopologicalGroup_linearAut : @IsTopologicalGroup H (linearAutTopology H) _ :=
  letI := linearAutTopology H
  isTopologicalGroup_induced (linearEquivToUnits.comp H.subtype)

theorem t2Space_linearAut : @T2Space H (linearAutTopology H) :=
  letI := linearAutTopology H
  Topology.IsEmbedding.t2Space (f := linearEquivToUnits.comp H.subtype)
    ⟨⟨rfl⟩, linearEquivToUnits_injective.comp Subtype.val_injective⟩

end Units

/-- The compact group `G₂`: the automorphisms of the real division octonions. -/
def G2 : Type := automorphismGroup ℝ DivisionOctonionReal

/-- The compact group `F₄`: the automorphisms of the compact Albert algebra `H₃(𝕆)`. -/
def F4 : Type := automorphismGroup ℝ (CompactAlbertAlgebra ℝ)

noncomputable instance : Group G2 :=
  inferInstanceAs (Group (automorphismGroup ℝ DivisionOctonionReal))

noncomputable instance : TopologicalSpace G2 :=
  linearAutTopology (E := DivisionOctonionReal) (automorphismGroup ℝ DivisionOctonionReal)

instance : IsTopologicalGroup G2 :=
  isTopologicalGroup_linearAut (E := DivisionOctonionReal) (automorphismGroup ℝ DivisionOctonionReal)

instance : T2Space G2 :=
  t2Space_linearAut (E := DivisionOctonionReal) (automorphismGroup ℝ DivisionOctonionReal)

noncomputable instance : Group F4 :=
  inferInstanceAs (Group (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)))

noncomputable instance : TopologicalSpace F4 :=
  linearAutTopology (E := CompactAlbertAlgebra ℝ) (automorphismGroup ℝ (CompactAlbertAlgebra ℝ))

instance : IsTopologicalGroup F4 :=
  isTopologicalGroup_linearAut (E := CompactAlbertAlgebra ℝ) (automorphismGroup ℝ (CompactAlbertAlgebra ℝ))

instance : T2Space F4 :=
  t2Space_linearAut (E := CompactAlbertAlgebra ℝ) (automorphismGroup ℝ (CompactAlbertAlgebra ℝ))

/-- `πᵢ(G₂)` at the identity. -/
abbrev G2Pi (i : ℕ) : Type := HomotopyGroup.Pi i G2 1

/-- `πᵢ(F₄)` at the identity. -/
abbrev F4Pi (i : ℕ) : Type := HomotopyGroup.Pi i F4 1

end AtlasOfSpheres
