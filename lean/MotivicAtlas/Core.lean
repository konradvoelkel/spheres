import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.ZMod.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Placeholders for the Unstable Motivic Homotopy Atlas

mathlib has no `𝔸¹`-homotopy theory. Nothing in this file defines it: every declaration below is an
`axiom` that only gives the atlas's statements a type, so that each entry of `data/atlas.yaml` can be
stated and kept in sync (SPEC §5). A statement that depends on these placeholders is at best
"proved modulo placeholders"; `scripts/sync_lean_stubs.py --status-from-lean` never reports it as
proved. Replacing a placeholder by a real mathlib definition is exactly the formalization roadmap
listed on the site's `/lean/` page.
-/

namespace MotivicAtlas

universe u

/-- Placeholder: pointed motivic spaces over the field `k`. -/
axiom MotSpace (k : Type u) [Field k] : Type (u + 1)

/-- Placeholder: the motivic sphere `S^{p,q} = S^{p-q}_s ∧ 𝔾ₘ^{∧q}`. -/
axiom MotSphere (k : Type u) [Field k] (p q : ℕ) : MotSpace k

/-- Placeholder: Nisnevich sheaves of abelian groups on smooth `k`-schemes. -/
axiom AbSheaf (k : Type u) [Field k] : Type (u + 1)

/-- Placeholder: isomorphism of such sheaves. -/
axiom AbSheaf.Iso {k : Type u} [Field k] : AbSheaf k → AbSheaf k → Prop

/-- Placeholder: sections over `Spec k`. -/
axiom AbSheaf.sections {k : Type u} [Field k] : AbSheaf k → Type u

/-- Placeholder: the group structure on sections. -/
axiom AbSheaf.sectionsGroup {k : Type u} [Field k] (F : AbSheaf k) : AddCommGroup F.sections

noncomputable instance {k : Type u} [Field k] (F : AbSheaf k) : AddCommGroup F.sections :=
  AbSheaf.sectionsGroup F

/-- Placeholder: the homotopy sheaf `π_{a,b}(X)`. -/
axiom UnstablePi (k : Type u) [Field k] (X : MotSpace k) (a b : ℕ) : AbSheaf k

/-- Placeholder: unramified Milnor–Witt K-theory `𝐊^{MW}_n`. -/
axiom KMW (k : Type u) [Field k] (n : ℤ) : AbSheaf k

/-- Placeholder: unramified Milnor K-theory `𝐊^{M}_n`. -/
axiom KM (k : Type u) [Field k] (n : ℤ) : AbSheaf k

/-- Placeholder: the Grothendieck–Witt sheaf `𝐆𝐖`. -/
axiom GW (k : Type u) [Field k] : AbSheaf k

/-- Placeholder: the Witt sheaf `𝐖`. -/
axiom WittSheaf (k : Type u) [Field k] : AbSheaf k

/-- Placeholder: the constant sheaf `ℤ`. -/
axiom ZSheaf (k : Type u) [Field k] : AbSheaf k

/-- Placeholder: the sheaf of units `𝔾ₘ`. -/
axiom GmSheaf (k : Type u) [Field k] : AbSheaf k

/-- Placeholder: the zero sheaf. -/
axiom ZeroSheaf (k : Type u) [Field k] : AbSheaf k

end MotivicAtlas
