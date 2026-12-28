import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.ZMod.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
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
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The groups and functions that values denote

What every atlas uses to write a value (SPEC §15.5): `ℤ`, `ZMod n`, products and `Unit` are
mathlib's; here are `ModN` (`A ⊗ ℤ/n` as `A/nA`), `IsExtension`, `UniquelyDivisible`, the integers
localized at a prime (`IntLocalization`), the instances `Fact p.Prime` for the primes at which
values are completed, and the functions of the data's expression language (`adamsM`, `twoPart`,
`factorialZ`, `gcd24`). A value
completed at `p` is a statement about `TensorProduct ℤ G ℤ_[p]`, a rationalized one about
`TensorProduct ℤ G ℚ`, and `G[1/n]` is `TensorProduct ℤ G (Localization.Away (n : ℤ))`; this file
imports what these need.

The notions of each atlas are in the other files of `Interface/`; `Core.lean` says how they fit.
-/

namespace AtlasOfSpheres

/-- `(r)` is a prime ideal of `ℤ` when `r` is a prime number. -/
instance intSpanPrime (r : ℕ) [Fact r.Prime] : (Ideal.span {(r : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : r.Prime).ne_zero)).2
    (Nat.prime_iff_prime_int.mp Fact.out)

/-! The primes at which classical values are completed (`localization: {kind: completion, at: p}`):
their statements tensor the cell with `ℤ_[p]`, which needs `Fact p.Prime`. mathlib has the instances
for 2 and 3; `scripts/atlas/lean_terms.py` (`FACT_PRIMES`) lists the primes with an instance. -/
/-- `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- `7` is prime. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- `11` is prime. -/
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩
/-- `13` is prime. -/
instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
/-- `17` is prime. -/
instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩
/-- `19` is prime. -/
instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩
/-- `23` is prime. -/
instance fact_prime_twenty_three : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- The integers localized at the prime `r`, `ℤ_(r)`: the ring of the base `Spec_Z_p`. A real
definition. -/
abbrev IntLocalization (r : ℕ) [Fact r.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(r : ℤ)})

/-! ## Groups that values denote -/

/-- `A ⊗ ℤ/n`, as `A/nA`. -/
abbrev ModN (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ :=
  A ⧸ (zsmulAddGroupHom (α := A) (n : ℤ)).range

/-- `f ⊗ R : A ⊗ R → B ⊗ R` for a homomorphism `f` of abelian groups and a ring `R`: with `R = ℤ_[p]`
the map that `f` induces on the groups completed at `p`, for finitely generated `A` and `B`. -/
noncomputable def localizedHom (R : Type*) [CommRing R] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (f : A →+ B) : TensorProduct ℤ A R →ₗ[ℤ] TensorProduct ℤ B R :=
  LinearMap.rTensor R f.toIntLinearMap

/-- `A . B`: `G` is an extension `0 → A → G → B → 0`. -/
def IsExtension (A G B : Type*) [AddCommGroup A] [AddCommGroup G] [AddCommGroup B] : Prop :=
  ∃ (f : A →+ G) (g : G →+ B), Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker

/-- `A . B` for a group that is only known to be a group (e.g. a low homotopy group). -/
def IsExtension' (A G B : Type*) [AddCommGroup A] [AddGroup G] [AddCommGroup B] : Prop :=
  ∃ (f : A →+ G) (g : G →+ B), Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker

/-- `A` is *uniquely divisible*: multiplication by every `n ≥ 1` is a bijection of `A`. For an
abelian group this says that `A` is a vector space over `ℚ`. The definition asks for no
commutativity, so that it can be used for the kernel of a homomorphism of groups. -/
def UniquelyDivisible (A : Type*) [AddGroup A] : Prop :=
  ∀ n : ℕ, n ≠ 0 → Function.Bijective fun x : A ↦ n • x

/-- `ℚ` is uniquely divisible. -/
lemma uniquelyDivisible_rat : UniquelyDivisible ℚ := fun n hn ↦
  ⟨fun x y h ↦ by simpa [hn] using h, fun y ↦ ⟨y / n, by simp; field_simp⟩⟩

/-- `ℤ` is not uniquely divisible. -/
lemma not_uniquelyDivisible_int : ¬ UniquelyDivisible ℤ := fun h ↦ by
  obtain ⟨x, hx⟩ := (h 2 two_ne_zero).2 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hx
  omega

/-- A uniquely divisible group has no torsion. -/
lemma UniquelyDivisible.eq_zero {A : Type*} [AddGroup A] (h : UniquelyDivisible A) {n : ℕ}
    (hn : n ≠ 0) {x : A} (hx : n • x = 0) : x = 0 :=
  (h n hn).1 (by simpa using hx)

/-! ## Functions that values use

The functions of the data's expression language (SPEC §2.4, `scripts/atlas/expr.py`) that a
statement needs. -/

/-- Adams' `m(2s)` for the stem `k = 4s - 1`: the denominator of `B_{2s}/4s`, with mathlib's
Bernoulli numbers (Adams, J(X) IV, §2; `adams_m` in `scripts/atlas/expr.py`). It is the order of the
image of `J` in `π^s_k`: 24, 240, 504, 480 for `k = 3, 7, 11, 15`. The atlas uses it only for
`k = 4s - 1` with `s ≥ 1`; for other `k` the value means nothing. -/
def adamsM (k : ℤ) : ℕ :=
  let s := ((k + 1) / 4).toNat
  (bernoulli (2 * s) / (4 * s : ℚ)).den

/-- The largest power of `2` that divides `m` (`two_part` in `scripts/atlas/expr.py`): `8` for
`m = 24`. The atlas uses it only for `m ≥ 1`; for `m = 0` the value means nothing. -/
noncomputable def twoPart (m : ℤ) : ℕ := 2 ^ padicValInt 2 m

/-- `n!` for an integer `n` (`factorial` in `scripts/atlas/expr.py`), the order of `π₂ₙ(SU(n))`. The
atlas uses it only for `n ≥ 0`; for negative `n` the value means nothing. -/
def factorialZ (n : ℤ) : ℕ := n.toNat.factorial

/-- `gcd(n, 24)` (`gcd24` in `scripts/atlas/expr.py`), the order of `π₂ₙ₊₃(SU(n))` for even `n ≥ 4`.
-/
def gcd24 (n : ℤ) : ℕ := Int.gcd n 24

end AtlasOfSpheres
