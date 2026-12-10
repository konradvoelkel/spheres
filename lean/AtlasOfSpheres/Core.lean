import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.ZMod.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.Bernoulli
import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Equivariant

/-!
# Placeholders for the Atlas of Spheres

Neither mathlib nor TauCeti has `𝔸¹`-homotopy theory. Nothing in this file defines it: every declaration below is an
`axiom` that only gives the atlas's statements a type, so that each entry of `data/atlas.yaml` can be
stated and kept in sync (SPEC §5). A statement that depends on these placeholders is at best
"proved modulo placeholders"; `scripts/sync_lean_stubs.py --status-from-lean` never reports it as
proved. Replacing a placeholder by a real definition, in mathlib or TauCeti, is exactly the
formalization roadmap listed on the site's `/lean/` page ("what mathlib and TauCeti are missing").
Where they already have a part (the groups over a field, a site), the placeholder's doc names it.

The classical atlases need no placeholder. Their groups are real definitions, in
`AtlasOfSpheres/TauCeti.lean`: mathlib's homotopy groups of the unit sphere (`SpherePi`), TauCeti's
stable stems (`StableStem`, a colimit along TauCeti's suspension homomorphisms) and the
stabilization between them (`stabClassical`), so their statements can be proved outright, and
those that TauCeti already proves are (SPEC §5.4). The groups that values denote (SPEC §15.5) are
real definitions too: `ℤ`, `ZMod n`, products, `Unit`, `ModN` (`A ⊗ ℤ/n` as `A/nA`),
`IsExtension`, and for the étale atlas the `ℓ`-adic integers `ℤ_[ℓ]` and
`TensorProduct ℤ A ℤ_[ℓ]` (the completion `A^∧_ℓ` of a finitely generated `A`). A classical value
completed at `p` is a statement about `TensorProduct ℤ G ℤ_[p]`, a rationalized one about
`TensorProduct ℤ G ℚ` (the groups of spheres are finitely generated, so `G ⊗ ℤ_[p]` is the
`p`-completion).

Where a placeholder has a real counterpart outside mathlib, its docstring names it. Most are in
Google DeepMind's PaperLib (`formal-papers`, commit `91adefe`, on Lean and mathlib `v4.36.0`, this
project's pin until 2026-12-07), recorded as the `efforts` `paperlib_*` in `data/atlas.yaml` and compared in
`research/archive/lean-paperlib-comparison.md`. The atlas does not depend on PaperLib (Konrad, 2026-12-06): it
cites it, and may mirror a definition here once that definition has been read for fidelity, because
PaperLib is machine-generated.
-/

namespace AtlasOfSpheres

universe u

/-- `(r)` is a prime ideal of `ℤ` when `r` is a prime number. -/
instance intSpanPrime (r : ℕ) [Fact r.Prime] : (Ideal.span {(r : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : r.Prime).ne_zero)).2
    (Nat.prime_iff_prime_int.mp Fact.out)

/-! The primes at which classical values are completed (`localization: {kind: completion, at: p}`): their
statements tensor the cell with `ℤ_[p]`, which needs `Fact p.Prime`. mathlib has the instances for 2 and 3;
`scripts/atlas/lean.py` (`FACT_PRIMES`) lists the primes with an instance. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The integers localized at the prime `r`, `ℤ_(r)`: the ring of the base `Spec_Z_p`. A real definition. -/
abbrev IntLocalization (r : ℕ) [Fact r.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(r : ℤ)})

/-- Placeholder: pointed motivic spaces over `Spec k`, for a commutative ring `k`: a field for most
bases, `ℤ` for `Spec_Z`, `IntLocalization r` for `Spec_Z_p`. -/
axiom MotSpace (k : Type u) [CommRing k] : Type (u + 1)

/-- Placeholder: the motivic sphere `S^{p,q} = S^{p-q}_s ∧ 𝔾ₘ^{∧q}`. -/
axiom MotSphere (k : Type u) [CommRing k] (p q : ℕ) : MotSpace k

/-- Placeholder: Nisnevich sheaves of abelian groups on smooth `k`-schemes. TauCeti has the
Nisnevich topology (`TauCeti.AlgebraicGeometry.Scheme.nisnevichTopology` on all schemes,
`AlgebraicGeometry.Scheme.smallNisnevichTopology` on the small étale site), but not the site of smooth
`k`-schemes. -/
axiom AbSheaf (k : Type u) [CommRing k] : Type (u + 1)

/-- Placeholder: isomorphism of such sheaves. -/
axiom AbSheaf.Iso {k : Type u} [CommRing k] : AbSheaf k → AbSheaf k → Prop

/-- Placeholder: sections over `Spec k`. -/
axiom AbSheaf.sections {k : Type u} [CommRing k] : AbSheaf k → Type u

/-- Placeholder: the group structure on sections. -/
axiom AbSheaf.sectionsGroup {k : Type u} [CommRing k] (F : AbSheaf k) : AddCommGroup F.sections

noncomputable instance {k : Type u} [CommRing k] (F : AbSheaf k) : AddCommGroup F.sections :=
  AbSheaf.sectionsGroup F

/-- Placeholder: the homotopy sheaf `π_{a,b}(X)`. -/
axiom UnstablePi (k : Type u) [CommRing k] (X : MotSpace k) (a b : ℕ) : AbSheaf k

/-- Placeholder: unramified Milnor–Witt K-theory `𝐊^{MW}_n`. -/
axiom KMW (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k

/-- Placeholder: unramified Milnor K-theory `𝐊^{M}_n`. Its sections over a field: TauCeti's
`TauCeti.MilnorK.degree n` in the graded ring `TauCeti.MilnorK k` (`ℕ`-graded). -/
axiom KM (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k

/-- Placeholder: the Grothendieck–Witt sheaf `𝐆𝐖`. Its sections over a field: TauCeti's
`TauCeti.WittGrothendieckRing k`, with its rank and signature. -/
axiom GW (k : Type u) [CommRing k] : AbSheaf k

/-- Placeholder: the Witt sheaf `𝐖`. Its sections over a field with `2` invertible: TauCeti's
`TauCeti.WittRing k` (`≅ ℤ` for real closed fields, `≅ ℤ/2` for separably closed ones). -/
axiom WittSheaf (k : Type u) [CommRing k] : AbSheaf k

/-- Placeholder: the constant sheaf `ℤ`. -/
axiom ZSheaf (k : Type u) [CommRing k] : AbSheaf k

/-- Placeholder: the sheaf of units `𝔾ₘ`. Its sections over a field: mathlib's `Additive kˣ`. -/
axiom GmSheaf (k : Type u) [CommRing k] : AbSheaf k

/-- Placeholder: the zero sheaf. -/
axiom ZeroSheaf (k : Type u) [CommRing k] : AbSheaf k

/-- Placeholder: the motivic sphere spectrum's homotopy sheaf `π_{s,w}(𝟙)`. -/
axiom StablePi (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k

/-- `π_m(𝟙_k[η⁻¹])`, the `m`-th homotopy sheaf of the η-periodic motivic sphere: with `η` inverted,
`π_{s,w}` depends only on the Milnor–Witt stem `m = s - w` (SPEC §13.16). Placeholder. -/
axiom EtaPeriodicPi (k : Type u) [CommRing k] (m : ℤ) : AbSheaf k

/-- Placeholder: the direct sum of two sheaves. -/
axiom AbSheaf.sum {k : Type u} [CommRing k] : AbSheaf k → AbSheaf k → AbSheaf k

/-- Placeholder: `F ⊗ ℤ/n` for a sheaf `F`. -/
axiom AbSheaf.modN {k : Type u} [CommRing k] : AbSheaf k → ℕ → AbSheaf k

/-- Placeholder: the constant sheaf of an abelian group. -/
axiom AbSheaf.const (k : Type u) [CommRing k] (A : Type) [AddCommGroup A] : AbSheaf k

/-- Placeholder: `0 → F → G → H → 0` is exact. -/
axiom AbSheaf.IsExtension {k : Type u} [CommRing k] : AbSheaf k → AbSheaf k → AbSheaf k → Prop

/-- Placeholder: Asok–Fasel's sheaf `𝐓'_n`. -/
axiom TprimeSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k

/-- Placeholder: unramified symplectic K-theory `𝐊^{Sp}_n`. -/
axiom KSpSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k

/-- Placeholder: Asok–Fasel's sheaf `𝐅_n`. -/
axiom FSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k

/-- Placeholder: the sheafified Karoubi–Grothendieck–Witt groups `𝐆𝐖^j_n`. -/
axiom GWSheaf (k : Type u) [CommRing k] (j n : ℤ) : AbSheaf k

/-- Placeholder: the homotopy sheaves `π_{s,w} f₀𝐊𝐐` of the effective cover of hermitian K-theory. -/
axiom PiF0KQ (k : Type u) [CommRing k] (s w : ℤ) : AbSheaf k

/-- Placeholder: `k` has finite cohomological dimension and `-1` is a sum of four squares in `k`.
Neither mathlib nor TauCeti defines the level (`Stufe`) or the cohomological dimension of a field;
TauCeti has the cohomological dimension of profinite groups, from which `cd k` (of the absolute
Galois group) could be defined. -/
axiom FiniteCdLevelFour (k : Type u) [Field k] : Prop

/-- Placeholder: `k` contains a quadratically closed subfield. Definable in mathlib alone, as
`∃ K : Subfield k, ∀ x : K, IsSquare x`. -/
axiom ContainsQuadClosedSubfield (k : Type u) [Field k] : Prop

/-- Placeholder: `[ℙ¹, ℙ¹]_{𝔸¹,*}`, Cazanave's `GW~(k)`. -/
axiom GWtilde (k : Type u) [CommRing k] : Type

/-- Placeholder: its group structure. -/
axiom GWtilde.group (k : Type u) [CommRing k] : AddCommGroup (GWtilde k)

noncomputable instance (k : Type u) [CommRing k] : AddCommGroup (GWtilde k) := GWtilde.group k

/-! ## Classical, `C₂`-equivariant and étale -/

/-! `Sphere`, `SpherePi`, `StableStem` and the stabilization `stabClassical` are real definitions,
in `AtlasOfSpheres/TauCeti.lean` (mathlib and TauCeti). -/

/-! The unstable groups `C2Pi p q a b = π^{C₂}_{a,b}(S^{p,q})` and the fixed-point map `c2FixedPoints` are
real definitions, in `AtlasOfSpheres/Equivariant.lean` (mathlib and TauCeti). -/

/-- Placeholder: the `C₂`-equivariant stable stem `π^{C₂}_{s,w}`. -/
axiom C2StablePi (s w : ℤ) : Type

/-- Placeholder: its group structure. -/
axiom C2StablePi.group (s w : ℤ) : AddCommGroup (C2StablePi s w)

noncomputable instance (s w : ℤ) : AddCommGroup (C2StablePi s w) := C2StablePi.group s w

/-- Placeholder: the `ℓ`-adic étale homotopy group `πᵢ(Sⁿ)^∧_ℓ`. -/
axiom EtalePi (ℓ n i : ℕ) : Type

/-- Placeholder: its group structure. -/
axiom EtalePi.group (ℓ n i : ℕ) : AddCommGroup (EtalePi ℓ n i)

noncomputable instance (ℓ n i : ℕ) : AddCommGroup (EtalePi ℓ n i) := EtalePi.group ℓ n i

/-- Placeholder: the homomorphism that the atlas map `name` induces between two cells. -/
axiom AtlasMap.{v, w} (name : String) (A : Type v) (B : Type w) [AddGroup A] [AddGroup B] : A →+ B

/-- Placeholder: the map that the atlas map `name` induces between two cells, as a function, for a
source that need not be a group: an unstable `C₂` cell `π^{C₂}_{a,b}(S^{p,q})` with `a = b`, which is only a
pointed set (`C2Pi`). -/
axiom AtlasFun.{v, w} (name : String) (A : Type v) (B : Type w) : A → B

/-! ## Groups that values denote -/

/-- `A ⊗ ℤ/n`, as `A/nA`. -/
abbrev ModN (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ :=
  A ⧸ (zsmulAddGroupHom (α := A) (n : ℤ)).range

/-- `A . B`: `G` is an extension `0 → A → G → B → 0`. -/
def IsExtension (A G B : Type*) [AddCommGroup A] [AddCommGroup G] [AddCommGroup B] : Prop :=
  ∃ (f : A →+ G) (g : G →+ B), Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker

/-- `A . B` for a group that is only known to be a group (e.g. a low homotopy group). -/
def IsExtension' (A G B : Type*) [AddCommGroup A] [AddGroup G] [AddCommGroup B] : Prop :=
  ∃ (f : A →+ G) (g : G →+ B), Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker

/-! ## Functions that values use

The functions of the data's expression language (SPEC §2.4, `scripts/atlas/expr.py`) that a statement needs. -/

/-- Adams' `m(2s)` for the stem `k = 4s - 1`: the denominator of `B_{2s}/4s`, with mathlib's Bernoulli
numbers (Adams, J(X) IV, §2; `adams_m` in `scripts/atlas/expr.py`). It is the order of the image of `J` in
`π^s_k`: 24, 240, 504, 480 for `k = 3, 7, 11, 15`. The atlas uses it only for `k = 4s - 1` with `s ≥ 1`; for
other `k` the value means nothing. -/
def adamsM (k : ℤ) : ℕ :=
  let s := ((k + 1) / 4).toNat
  (bernoulli (2 * s) / (4 * s : ℚ)).den

end AtlasOfSpheres
