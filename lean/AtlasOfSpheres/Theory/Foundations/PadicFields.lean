import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The order of the residue field of a `p`-adic field

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

For a finite extension $`k` of $`\mathbb{Q}_p` let $`\mathcal{O}` be the ring of the elements that
are integral over $`\mathbb{Z}_p` (`padicFieldIntegers`). It is a local ring, and
`residueOrder p k` is the number of elements of its residue field, the $`q` of the statements over
$`p`-adic fields.

## Main result

* `residueOrder_padic`: for $`k = \mathbb{Q}_p` the number is $`p`.

*Generality.* That $`\mathcal{O}` is local is not proved here, so the residue field is written as
the quotient by the Jacobson radical, which in a local ring is the maximal ideal. The definitions
make sense for every extension of $`\mathbb{Q}_p`; they are meant for the finite ones. If the quotient
were infinite, `Nat.card` would be 0. No source was read for this file.
-/

namespace AtlasOfSpheres

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra ℚ_[p] k]

/-- The ring of integers of an extension $`k` of $`\mathbb{Q}_p`: the elements that are integral over
$`\mathbb{Z}_p`. -/
def padicFieldIntegers : Subring k where
  carrier := {x | ((algebraMap ℚ_[p] k).comp PadicInt.Coe.ringHom).IsIntegralElem x}
  zero_mem' := RingHom.isIntegralElem_zero _
  one_mem' := RingHom.isIntegralElem_one _
  add_mem' hx hy := RingHom.IsIntegralElem.add _ hx hy
  mul_mem' hx hy := RingHom.IsIntegralElem.mul _ hx hy
  neg_mem' hx := RingHom.IsIntegralElem.neg _ hx

/-- The order $`q` of the residue field of a finite extension $`k` of $`\mathbb{Q}_p`: the number of
elements of the ring of integers modulo its Jacobson radical. -/
noncomputable def residueOrder : ℕ :=
  Nat.card (padicFieldIntegers p k ⧸ Ideal.jacobson (⊥ : Ideal (padicFieldIntegers p k)))

/-- The number of elements modulo the Jacobson radical is the same for isomorphic rings. -/
lemma card_quotient_jacobson_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Nat.card (R ⧸ Ideal.jacobson (⊥ : Ideal R)) = Nat.card (S ⧸ Ideal.jacobson (⊥ : Ideal S)) := by
  refine Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv
  have h := Ideal.map_jacobson_of_bijective (I := (⊥ : Ideal R)) (f := (e : R →+* S)) e.bijective
  rw [Ideal.map_bot] at h
  exact h.symm

/-- The integers of $`\mathbb{Q}_p` are $`\mathbb{Z}_p`. -/
lemma mem_padicFieldIntegers_padic {x : ℚ_[p]} :
    x ∈ padicFieldIntegers p ℚ_[p] ↔ x ∈ PadicInt.subring p := by
  constructor
  · intro hx
    have hx' : IsIntegral ℤ_[p] x := hx
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx'
    exact y.2
  · intro hx
    exact ((algebraMap ℚ_[p] ℚ_[p]).comp PadicInt.Coe.ringHom).isIntegralElem_map (x := ⟨x, hx⟩)

/-- *The residue field of $`\mathbb{Q}_p` has $`p` elements.* -/
theorem residueOrder_padic : residueOrder p ℚ_[p] = p := by
  have h : padicFieldIntegers p ℚ_[p] = PadicInt.subring p :=
    SetLike.ext fun _ ↦ mem_padicFieldIntegers_padic p
  have e : ℤ_[p] ≃+* padicFieldIntegers p ℚ_[p] := (RingEquiv.subringCongr h).symm
  rw [residueOrder, ← card_quotient_jacobson_congr e,
    IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact (Nat.card_congr (PadicInt.residueField (p := p)).toEquiv).trans (Nat.card_zmod p)

end AtlasOfSpheres
