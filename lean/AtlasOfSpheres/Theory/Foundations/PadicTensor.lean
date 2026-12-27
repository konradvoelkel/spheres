import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The order of `G ⊗ ℤ_[p]` for a finite abelian group `G`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

An open value of the atlas may say only what the order of the `p`-primary part of a homotopy group
is (SPEC §2.3.2). The statement is that the group `G ⊗ ℤ_[p]` has `p ^ e` elements. This file proves
that the statement means what it should.

## Main results

* `card_tensor_padicInt`: for a finite abelian group `G` the group `G ⊗ ℤ_[p]` has `p ^ v` elements,
  $`v` the exponent of `p` in the order of `G`. This is the order of the `p`-primary part of `G`.
* `finite_of_card_eq_prime_pow`: a type with `Nat.card` equal to `p ^ e` is finite. So the
  statements say that $`G \otimes \mathbb{Z}_p` is finite, though they do not name it.

## Generality

Every prime `p` and every finite abelian group. What is not proved: that the homotopy groups of the
statements are finite (Serre); no statement of this file is about them.

## References

The argument is standard (the structure theorem and $`\mathbb{Z}_p/n`); no source was used.
-/

open scoped TensorProduct DirectSum

namespace AtlasOfSpheres

variable (p : ℕ) [hp : Fact p.Prime]

/-- A number prime to `p` is a unit of `ℤ_[p]`. -/
lemma isUnit_natCast_padicInt {m : ℕ} (hm : ¬ p ∣ m) : IsUnit (m : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h ↦ hm ?_)
  have h' : ‖((m : ℤ) : ℤ_[p])‖ < 1 := by simpa using h
  exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd _).1 h'

/-- `ℤ/n ⊗ ℤ_[p]` has `p ^ v` elements, `v` the exponent of `p` in `n`. -/
theorem card_zmod_tensor_padicInt {n : ℕ} (hn : n ≠ 0) :
    Nat.card (ZMod n ⊗[ℤ] ℤ_[p]) = p ^ n.factorization p := by
  set a := n.factorization p with ha
  obtain ⟨m, hm, hnm⟩ : ∃ m : ℕ, ¬ p ∣ m ∧ n = p ^ a * m :=
    ⟨n / p ^ a, Nat.not_dvd_ordCompl hp.out hn, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩
  have hu := isUnit_natCast_padicInt p hm
  let I : Ideal ℤ := Ideal.span {(n : ℤ)}
  let e₁ : ZMod n ⊗[ℤ] ℤ_[p] ≃ₗ[ℤ] (ℤ ⧸ I) ⊗[ℤ] ℤ_[p] :=
    TensorProduct.congr (Int.quotientSpanEquivZMod n).symm.toAddEquiv.toIntLinearEquiv
      (LinearEquiv.refl _ _)
  let e₂ := TensorProduct.quotTensorEquivQuotSMul ℤ_[p] I
  let f : ℤ_[p] →ₗ[ℤ] ZMod (p ^ a) := (PadicInt.toZModPow a).toAddMonoidHom.toIntLinearMap
  have hf : Function.Surjective f := ZMod.ringHom_surjective (PadicInt.toZModPow a)
  have hker : (I • ⊤ : Submodule ℤ ℤ_[p]) = LinearMap.ker f := by
    ext x
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    have h : x ∈ LinearMap.ker f ↔ x ∈ RingHom.ker (PadicInt.toZModPow (p := p) a) := Iff.rfl
    rw [h, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, -, rfl⟩
      refine ⟨m * y, ?_⟩
      rw [zsmul_eq_mul, hnm]
      push_cast
      ring
    · rintro ⟨y, rfl⟩
      refine ⟨hu.unit⁻¹ * y, trivial, ?_⟩
      have h1 : (m : ℤ_[p]) * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
      rw [zsmul_eq_mul, hnm]
      push_cast
      linear_combination (p : ℤ_[p]) ^ a * y * h1
  rw [Nat.card_congr (e₁.trans e₂).toEquiv, hker,
    Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_zmod]

/-- *The order of `G ⊗ ℤ_[p]` is the `p`-part of the order of `G`*, for a finite abelian group. -/
theorem card_tensor_padicInt (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (G ⊗[ℤ] ℤ_[p]) = p ^ (Nat.card G).factorization p := by
  classical
  obtain ⟨ι, _, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  have h0 (i : ι) : q i ^ e i ≠ 0 := pow_ne_zero _ (hq i).ne_zero
  let ψ : G ⊗[ℤ] ℤ_[p] ≃ₗ[ℤ] ⨁ i, ZMod (q i ^ e i) ⊗[ℤ] ℤ_[p] :=
    (TensorProduct.congr φ.toIntLinearEquiv (LinearEquiv.refl _ _)).trans
      (TensorProduct.directSumLeft ℤ ℤ (fun i ↦ ZMod (q i ^ e i)) ℤ_[p])
  have hG : Nat.card G = ∏ i, q i ^ e i := by
    rw [Nat.card_congr (φ.trans (DirectSum.addEquivProd _)).toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod _
  rw [Nat.card_congr (ψ.toAddEquiv.trans (DirectSum.addEquivProd _)).toEquiv, Nat.card_pi, hG,
    Nat.factorization_prod fun i _ ↦ h0 i, sum_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ card_zmod_tensor_padicInt p (h0 i)

/-- A type with `p ^ e` elements, in the sense of `Nat.card`, is finite. -/
theorem finite_of_card_eq_prime_pow {α : Type*} {e : ℕ} (h : Nat.card α = p ^ e) : Finite α :=
  Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero _ hp.out.ne_zero)

end AtlasOfSpheres
