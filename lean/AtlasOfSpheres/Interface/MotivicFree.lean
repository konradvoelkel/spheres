import AtlasOfSpheres.Interface.MotivicCohomology
import AtlasOfSpheres.Theory.Motivic.GmSmashFree

/-!
# Free strongly `𝔸¹`-invariant sheaves of groups, for the statements of the atlas

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `FA1GmSmash k n`: the free strongly `𝔸¹`-invariant sheaves of groups on `𝔾ₘ^{∧ n}` over `k`.
* `GrpSheaf.HasClass F c`, `GrpSheaf.HasAbelianization F A`: the nilpotence class of a sheaf of
  groups, and its abelianization.
-/

noncomputable section

namespace AtlasOfSpheres

universe u

variable {k : Type u} [CommRing k]

/-- *The free strongly `𝔸¹`-invariant sheaves of groups on `𝔾ₘ^{∧ n}`* over `k`, by the universal
property (`Theory/Motivic/GmSmashFree.lean`); Morel's `𝐅^{𝔸¹}(n)`, and Du's `𝐏ₙ`. -/
abbrev FA1GmSmash (k : Type u) [CommRing k] (n : ℕ) : Type (u + 1) :=
  FreeOnGmSmash (AlgebraicGeometry.Spec (CommRingCat.of k)) n

/-- *The sheaf of groups `F` is nilpotent of class `c`*: of class at most `c`, and not at most
`c - 1`. -/
def GrpSheaf.HasClass (F : GrpSheaf k) (c : ℕ) : Prop :=
  GrpSheafOn.ClassLE F c ∧ ¬ GrpSheafOn.ClassLE F (c - 1)

/-- *The abelian sheaf `A` is the abelianization of the sheaf of groups `F`*: some homomorphism
from `F` to `A` is universal among those to abelian sheaves. -/
def GrpSheaf.HasAbelianization (F : GrpSheaf k) (A : AbSheaf k) : Prop :=
  ∃ g : F ⟶ (abToGrpSheaf _).obj A, IsAbelianization g

end AtlasOfSpheres
