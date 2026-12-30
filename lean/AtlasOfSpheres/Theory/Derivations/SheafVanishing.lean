import AtlasOfSpheres.Interface.MotivicFree

/-!
# Derived values: the claim that a motivic homotopy sheaf vanishes

A value $`0` of the atlas for a motivic sphere says that a homotopy sheaf is trivial over every
perfect field. Lean has three statements of that: for the sheaf of sets (simplicial degree $`d =
0`), for the sheaf of groups ($`d \geq 1`) and for the sheaf of abelian groups ($`d \geq 2`).
`SheafClaim` is the value of one cell, and it records which of the three it makes: the one that the
family behind the value makes. The library has no lemma here that turns a trivial sheaf of groups
into the trivial sheaf of abelian groups of the same cell.

The lemmas about single cells are in `AtlasOfSpheres/Derived/MotivicVanishing.lean`, generated from
what the engine of the atlas derived.

## Generality

Any perfect field, any sphere $`S^{p,q}` and any degree and weight; no vanishing is proved here. -/

universe u

namespace AtlasOfSpheres.Derivation

/-- Which homotopy sheaf a statement speaks of. -/
inductive SheafForm
  /-- The sheaf of pointed sets, in simplicial degree $`0`. -/
  | set
  /-- The sheaf of groups, in simplicial degree at least $`1`. -/
  | group
  /-- The sheaf of abelian groups, in simplicial degree at least $`2`. -/
  | abelian

/-- The homotopy sheaf $`\boldsymbol{\pi}_{b+d,b}(S^{p,q})` over $`k`, in the given form, is
trivial. A form that does not exist in the degree $`d` gives `False`. -/
def SheafVanishes (k : Type u) [Field k] (p q b : ℕ) : SheafForm → ℕ → Prop
  | .set, 0 => SetSheaf.Iso (UnstablePiSet k (MotSphere k p q) b b) (AbSheaf.toSet (ZeroSheaf k))
  | .group, n + 1 =>
    GrpSheaf.Iso (UnstablePiGrp k (MotSphere k p q) (b + n + 1) b) (AbSheaf.toGrp (ZeroSheaf k))
  | .abelian, n + 2 => AbSheaf.Iso (UnstablePi k (MotSphere k p q) (b + n + 2) b) (ZeroSheaf k)
  | _, _ => False

/-- The value $`0` of a cell: the sphere $`S^{p,q}`, the simplicial degree $`d` and the weight $`b`.
-/
structure SheafClaim where
  /-- The dimension of the sphere. -/
  p : ℕ
  /-- The weight of the sphere. -/
  q : ℕ
  /-- The simplicial degree: the degree of the homotopy sheaf minus its weight. -/
  d : ℕ
  /-- The weight of the homotopy sheaf. -/
  b : ℕ
  /-- Which of the three statements is claimed. -/
  form : SheafForm

/-- The claim is true: $`q \leq p`, so that $`S^{p,q}` is a sphere (`MotSphere` truncates $`p - q`),
and over every perfect field the sheaf is trivial. -/
def SheafClaim.Holds (c : SheafClaim) : Prop :=
  c.q ≤ c.p ∧ ∀ (k : Type u) [Field k] [PerfectField k], SheafVanishes k c.p c.q c.b c.form c.d

end AtlasOfSpheres.Derivation
