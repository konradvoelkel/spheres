import AtlasOfSpheres.Interface.Classical
import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.Groups

/-!
# Derived values: claims that a group is zero

The claim of a cell with value $`0` whose group the statements compare with the group `Unit`: stable stems over
$`C_2`, classical stable stems and the groups of $`\operatorname{SO}(n)`.

The lemmas about single cells are in `AtlasOfSpheres/Derived/ZeroGroups.lean`, generated from what the engine of the
atlas derived.

## Generality

Any stem, weight, group and degree; nothing is proved to vanish here.
-/

namespace AtlasOfSpheres.Derivation

/-- The stable stem $`\pi^{C_2}_{s,w}` is zero. -/
def C2StableZero (s w : ℤ) : Prop :=
  Nonempty (C2StablePi s w ≃+ Unit)

/-- The classical stable stem $`\pi_k` is zero. -/
def StableZero (k : ℤ) : Prop :=
  Nonempty (StableStem k ≃+ Unit)

/-- $`\pi_i(\operatorname{SO}(n))` is zero. -/
def SOZero (n i : ℕ) : Prop :=
  ∃ _ : NeZero i, Nonempty (Additive (SOPi n i) ≃+ Unit)

end AtlasOfSpheres.Derivation
