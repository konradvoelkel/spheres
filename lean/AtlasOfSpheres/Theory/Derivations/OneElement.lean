import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.EquivariantGroups

/-!
# Derived values: the claim that a $`C_2`-equivariant homotopy set has one element

A value $`0` of the atlas over $`C_2` says that a set of equivariant homotopy classes has one element; in degree
$`a - b \geq 1` that set is a group, and it is trivial. `C2Pi` and the groups of $`\operatorname{SU}(n)` and
$`\operatorname{Sp}(n)` truncate $`p - q` and $`a - b`, so the claims state $`q \leq p` and $`b \leq a`.

The lemmas about single cells are in `AtlasOfSpheres/Derived/OneElement.lean`, generated from what the engine of the
atlas derived.

## Generality

Any dimensions and degrees; nothing is proved to vanish here. The sets are never empty, as they hold the class of the
constant map, so at most one element is one element.
-/

namespace AtlasOfSpheres.Derivation

/-- $`\pi^{C_2}_{a,b}(S^{p,q})` has one element. -/
def C2OneElement (p q a b : ℕ) : Prop :=
  q ≤ p ∧ b ≤ a ∧ Subsingleton (C2Pi p q a b)

/-- $`\pi^{C_2}_{a,b}(\operatorname{SU}(n))` has one element. -/
def SUOneElement (n a b : ℕ) : Prop :=
  b ≤ a ∧ Subsingleton (C2SUPi n a b)

/-- $`\pi^{C_2}_{a,b}(\operatorname{Sp}(n))` has one element. -/
def SpOneElement (n a b : ℕ) : Prop :=
  b ≤ a ∧ Subsingleton (C2SpPi n a b)

end AtlasOfSpheres.Derivation
