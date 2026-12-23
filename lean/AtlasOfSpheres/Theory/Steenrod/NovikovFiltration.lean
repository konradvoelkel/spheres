import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps

/-!
# The filtration by powers of `I = (p, v₁, v₂, …)` as divisibility by `p`

The programs `algnov` (`p = 2`) and `oddnov` (`p` odd) compute the algebraic Novikov spectral sequence
with integer matrices modulo `p ^ R`. Three elementary facts let them do so. Let
`A = R[v₁, v₂, …]` be `BP_*` (`R = ℤ₍ₚ₎`), and `L = R[q₁, q₂, …]` with `vᵢ = p qᵢ`, the ring of the
coefficients of the logarithm.

* `mem_pow_iff`: `Iᵏ = A ∩ pᵏ L`.
* `sub_mem_of_congr`: a differential known modulo `pᴿ` on `L` is known on `Iᵏ` modulo `Iᵏ⁺ᴿ`.
* `lTensor_comp_eq_zero_iff`: `D' D = 0` if and only if `d' d = 0`, for the maps `D = L ⊗ d` of cofree
  comodules over the trivial Hopf algebroid `L ⊗ L` and the maps `d` on primitives.

They hold for any commutative ring `R` in which `p` is not a zero divisor. Nothing here is about the
Rust programs, and `BP_*BP` is not defined here: that its Hopf algebroid becomes `L ⊗ L` over `L`
(Hazewinkel's generators and the right unit) is not proved.
-/

namespace AtlasOfSpheres.NovikovFiltration

open MvPolynomial

variable {R σ : Type*} [CommRing R]

/-- The ideal `I = (p, v₁, v₂, …)`. -/
noncomputable def idealI (p : R) : Ideal (MvPolynomial σ R) := Ideal.span ({C p} ∪ Set.range X)

/-- The inclusion `A → L`, `vᵢ ↦ p qᵢ`. -/
noncomputable def incl (p : R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R := aeval fun i ↦ C p * X i

theorem incl_monomial (p : R) (J : σ →₀ ℕ) (a : R) :
    incl p (monomial J a) = monomial J (p ^ J.degree * a) := by
  rw [incl, aeval_monomial, monomial_eq, algebraMap_eq, C_mul, C_pow]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]
  ring

/-- The coefficients of the image in `L`. -/
theorem coeff_incl (p : R) (J : σ →₀ ℕ) (x : MvPolynomial σ R) :
    (incl p x).coeff J = p ^ J.degree * x.coeff J := by
  classical
  induction x using MvPolynomial.induction_on' with
  | monomial K a =>
    rw [incl_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add x y hx hy => simp [hx, hy, mul_add]

/-- A monomial with `|J|` factors lies in `I ^ |J|`. -/
theorem monomial_mem (p : R) (J : σ →₀ ℕ) (a : R) : monomial J a ∈ idealI (σ := σ) p ^ J.degree := by
  rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ ↦
    Ideal.pow_mem_pow (Ideal.subset_span (Or.inr ⟨i, rfl⟩)) _)

/-- **`Iᵏ = A ∩ pᵏ L`.** -/
theorem mem_pow_iff {p : R} (hp : p ∈ nonZeroDivisors R) (k : ℕ) (x : MvPolynomial σ R) :
    x ∈ idealI p ^ k ↔ C (p ^ k) ∣ incl p x := by
  constructor
  · intro hx
    have h1 : Ideal.map (incl p).toRingHom (idealI (σ := σ) p) ≤ Ideal.span {C p} := by
      rw [idealI, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, rfl | ⟨i, rfl⟩, rfl⟩
      · exact Ideal.mem_span_singleton.2 (by simp [incl])
      · exact Ideal.mem_span_singleton.2 (by simp [incl])
    have h2 := Ideal.pow_right_mono h1 k (Ideal.map_pow (incl p).toRingHom (idealI (σ := σ) p) k ▸
      Ideal.mem_map_of_mem (incl p).toRingHom hx)
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← C_pow] at h2
  · intro hx
    rw [x.as_sum]
    refine sum_mem fun J _ ↦ ?_
    rcases le_total k J.degree with hk | hk
    · exact Ideal.pow_le_pow_right hk (monomial_mem p J _)
    · have h := (C_dvd_iff_dvd_coeff _ _).1 hx J
      rw [coeff_incl] at h
      obtain ⟨b, hb⟩ := h
      have h3 : x.coeff J = p ^ (k - J.degree) * b := by
        refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hp J.degree)).1 ?_
        rw [hb, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
      rw [h3, ← C_mul_monomial, C_pow, ← Nat.sub_add_cancel hk, pow_add, Nat.sub_add_cancel hk]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl)) _)
        (monomial_mem p J b)

/-- **`R` digits determine the differentials of length `≤ R`.** If two additive maps on `L` agree
modulo `pʳ`, and `y ∈ Iᵏ` has images in `A` under both, then these agree modulo `Iᵏ⁺ʳ`. -/
theorem sub_mem_of_congr {p : R} (hp : p ∈ nonZeroDivisors R) {r k : ℕ}
    (f g : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (h : ∀ z, C (p ^ r) ∣ f z - g z)
    {y a b : MvPolynomial σ R} (hy : y ∈ idealI p ^ k) (ha : incl p a = f (incl p y))
    (hb : incl p b = g (incl p y)) : a - b ∈ idealI p ^ (k + r) := by
  rw [mem_pow_iff hp, map_sub, ha, hb]
  obtain ⟨z, hz⟩ := (mem_pow_iff hp k y).1 hy
  rw [hz, C_mul', map_smul, map_smul, ← smul_sub, ← C_mul', pow_add, C_mul]
  exact mul_dvd_mul_left _ (h z)

/-- **`D' D = 0` if and only if `d' d = 0`**, for `D = L ⊗ d`. -/
theorem lTensor_comp_eq_zero_iff {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] (d : M →ₗ[R] N) (d' : N →ₗ[R] P) :
    (d'.lTensor (MvPolynomial σ R)) ∘ₗ (d.lTensor (MvPolynomial σ R)) = 0 ↔ d' ∘ₗ d = 0 := by
  rw [← LinearMap.lTensor_comp]
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, fun h ↦ by rw [h, LinearMap.lTensor_zero]⟩
  have h1 := LinearMap.congr_fun h (1 ⊗ₜ[R] x)
  have h2 := congrArg ((TensorProduct.lid R P).toLinearMap ∘ₗ
    (aeval (fun _ : σ ↦ (0 : R))).toLinearMap.rTensor P) h1
  simpa using h2

end AtlasOfSpheres.NovikovFiltration
