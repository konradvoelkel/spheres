import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.EquivariantGroups
import AtlasOfSpheres.Interface.Groups
import AtlasOfSpheres.Theory.Derivations.IsomorphismRule

/-!
# Derived values: claims of a nonzero group over $`C_2` and of $`\operatorname{SO}(2)`

The claim of a cell whose value is not $`0`: the group is isomorphic to a finitely generated group as the atlas writes
it (`Value`), or to a homotopy group of a sphere. The statements truncate $`p - q` and $`a - b`, so the claims state
$`q \leq p` and $`b \leq a`, and that the degree is at least $`1`, without which there is no group.

The lemmas about single cells are in `AtlasOfSpheres/Derived/NonzeroValues.lean`, generated from what the engine of the
atlas derived.

## Generality

Any dimensions, degrees and groups; no isomorphism is proved here.
-/

namespace AtlasOfSpheres.Derivation

/-- $`\pi^{C_2}_{a,b}(S^{p,q})` is the group `v`. -/
def C2HasValue (p q a b : ℕ) (v : Value) : Prop :=
  q ≤ p ∧ b ≤ a ∧ ∃ _ : NeZero (a - b), Nonempty (Additive (C2Pi p q a b) ≃+ v.Group)

/-- $`\pi^{C_2}_{a,b}(\operatorname{SU}(n))` is the group `v`. -/
def SUHasValue (n a b : ℕ) (v : Value) : Prop :=
  b ≤ a ∧ ∃ _ : NeZero (a - b), Nonempty (Additive (C2SUPi n a b) ≃+ v.Group)

/-- $`\pi^{C_2}_{a,b}(\operatorname{Sp}(n))` is the group `v`. -/
def SpHasValue (n a b : ℕ) (v : Value) : Prop :=
  b ≤ a ∧ ∃ _ : NeZero (a - b), Nonempty (Additive (C2SpPi n a b) ≃+ v.Group)

/-- $`\pi^{C_2}_{a,2}(S^{p,0}) \cong \pi_a(S^p)`: two sign coordinates in the source, none in the target. -/
def C2IsSphereGroup (p a : ℕ) : Prop :=
  2 ≤ a ∧ ∃ _ : NeZero (a - 2), ∃ _ : NeZero a, Nonempty (Additive (C2Pi p 0 a 2) ≃+ Additive (SpherePi p a))

/-- $`\pi_i(\operatorname{SO}(n))` is the group `v`. -/
def SOHasValue (n i : ℕ) (v : Value) : Prop :=
  ∃ _ : NeZero i, Nonempty (Additive (SOPi n i) ≃+ v.Group)

end AtlasOfSpheres.Derivation
