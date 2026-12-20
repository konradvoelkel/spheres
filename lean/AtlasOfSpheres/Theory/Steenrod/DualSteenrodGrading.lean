import AtlasOfSpheres.Theory.Steenrod.DualSteenrod
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The grading of the dual Steenrod algebra

`|ξₙ| = 2ⁿ - 1`. `gr d` is the subspace of degree `d`; the coproduct preserves the degree
(`comulAlg_mem`) and the counit vanishes in positive degrees (`counitAlg_eq_zero`).
-/

namespace AtlasOfSpheres.DualSteenrod

open scoped TensorProduct
open Finset MvPolynomial

/-- The degree of the variable `n`, that is of `ξₙ₊₁`. -/
def wt (n : ℕ) : ℕ := 2 ^ (n + 1) - 1

/-- The degrees `2ⁿ⁺¹ - 1` of the generators are nonzero. -/
theorem wt_ne_zero (n : ℕ) : wt n ≠ 0 := by
  have : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  unfold wt
  omega

/-- The subspace of degree `d`. -/
noncomputable def gr (d : ℕ) : Submodule (ZMod 2) DualSteenrod :=
  (weightedHomogeneousSubmodule (ZMod 2) wt d : Submodule (ZMod 2) (MvPolynomial ℕ (ZMod 2)))

/-- The monomial with exponents `m`. -/
noncomputable def mono (m : ℕ →₀ ℕ) : DualSteenrod := (monomial m 1 : MvPolynomial ℕ (ZMod 2))

/-- The monomials as a basis. -/
noncomputable def monoBasis : Module.Basis (ℕ →₀ ℕ) (ZMod 2) DualSteenrod :=
  (basisMonomials ℕ (ZMod 2) : Module.Basis (ℕ →₀ ℕ) (ZMod 2) (MvPolynomial ℕ (ZMod 2)))

/-- The basis vector of `ξ^m` is the monomial `ξ^m`. -/
theorem monoBasis_apply (m : ℕ →₀ ℕ) : monoBasis m = mono m :=
  congrFun (coe_basisMonomials ℕ (ZMod 2)) m

/-- Monomials multiply by adding exponents. -/
theorem mono_add (m n : ℕ →₀ ℕ) : mono (m + n) = mono m * mono n :=
  (by simp : monomial (m + n) (1 : ZMod 2) = monomial m 1 * monomial n 1)

/-- `ξ^0 = 1`. -/
theorem mono_zero : mono 0 = 1 := rfl

/-- `ξ^{k e_n}` is `ξₙ₊₁^k`. -/
theorem mono_single (n k : ℕ) : mono (Finsupp.single n k) = ξ (n + 1) ^ k :=
  (X_pow_eq_monomial (R := ZMod 2) (n := n) (e := k)).symm

/-- The monomial `ξ^m` has degree `∑ mₙ (2ⁿ⁺¹ - 1)`. -/
theorem mono_mem (m : ℕ →₀ ℕ) : mono m ∈ gr (Finsupp.weight wt m) :=
  isWeightedHomogeneous_monomial wt m 1 rfl

/-- `gr d` is spanned by its monomials. -/
theorem gr_eq_span (d : ℕ) :
    gr d = Submodule.span (ZMod 2) (mono '' {m | Finsupp.weight wt m = d}) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
  · let x' : MvPolynomial ℕ (ZMod 2) := x
    have hx' : IsWeightedHomogeneous wt x' d := hx
    have e : x = ∑ m ∈ x'.support, (x'.coeff m) • mono m := by
      refine (x'.as_sum).trans (sum_congr rfl fun m _ ↦ ?_)
      exact (by rw [smul_monomial, smul_eq_mul, mul_one] :
        monomial m (x'.coeff m) = (x'.coeff m) • monomial m (1 : ZMod 2))
    rw [e]
    exact sum_mem fun m hm ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, hx' (mem_support_iff.1 hm), rfl⟩)
  · rintro _ ⟨m, rfl, rfl⟩
    exact mono_mem m

/-- Two linear maps that agree on the monomials of degree `d` agree on `gr d`. -/
theorem eqOn_gr {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V] {d : ℕ}
    {f g : DualSteenrod →ₗ[ZMod 2] V} (h : ∀ m, Finsupp.weight wt m = d → f (mono m) = g (mono m))
    {x : DualSteenrod} (hx : x ∈ gr d) : f x = g x := by
  rw [gr_eq_span] at hx
  exact LinearMap.eqOn_span (by rintro _ ⟨m, hm, rfl⟩; exact h m hm) hx

/-- The part of `A_* ⊗ A_*` of degree `d`. -/
noncomputable def grTensor (d : ℕ) : Submodule (ZMod 2) (DualSteenrod ⊗[ZMod 2] DualSteenrod) :=
  Submodule.span (ZMod 2) {z | ∃ a b x y, a + b = d ∧ x ∈ gr a ∧ y ∈ gr b ∧ z = x ⊗ₜ y}

/-- The grading is multiplicative. -/
theorem gr_mul {a b : ℕ} {x y : DualSteenrod} (hx : x ∈ gr a) (hy : y ∈ gr b) :
    x * y ∈ gr (a + b) :=
  IsWeightedHomogeneous.mul (R := ZMod 2) (w := wt) (φ := x) (ψ := y) hx hy

/-- `1` has degree `0`. -/
theorem gr_one : (1 : DualSteenrod) ∈ gr 0 := isWeightedHomogeneous_one (ZMod 2) wt

/-- The `n`-th power of an element of degree `a` has degree `n a`. -/
theorem gr_pow {a : ℕ} {x : DualSteenrod} (hx : x ∈ gr a) (n : ℕ) : x ^ n ∈ gr (n * a) := by
  induction n with
  | zero => simpa using gr_one
  | succ n ih => rw [pow_succ, add_one_mul]; exact gr_mul ih hx

/-- `ξₙ` has degree `2ⁿ - 1`. -/
theorem ξ_mem (n : ℕ) : ξ n ∈ gr (2 ^ n - 1) := by
  cases n with
  | zero => exact gr_one
  | succ n => exact isWeightedHomogeneous_X (ZMod 2) wt n

/-- The grading of `A_* ⊗ A_*` is multiplicative. -/
theorem grTensor_mul {a b : ℕ} {u v : DualSteenrod ⊗[ZMod 2] DualSteenrod}
    (hu : u ∈ grTensor a) (hv : v ∈ grTensor b) : u * v ∈ grTensor (a + b) := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem u hu =>
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem v hv =>
      obtain ⟨a₁, a₂, x, y, rfl, hx, hy, rfl⟩ := hu
      obtain ⟨b₁, b₂, x', y', rfl, hx', hy', rfl⟩ := hv
      exact Submodule.subset_span ⟨a₁ + b₁, a₂ + b₂, x * x', y * y', by omega, gr_mul hx hx',
        gr_mul hy hy', Algebra.TensorProduct.tmul_mul_tmul ..⟩

/-- Milnor's formula for `Δ ξₙ` is homogeneous of degree `2ⁿ - 1`. -/
theorem comulξ_mem (n : ℕ) : comulξ n ∈ grTensor (2 ^ n - 1) := by
  refine sum_mem fun p hp ↦ Submodule.subset_span
    ⟨2 ^ p.2 * (2 ^ p.1 - 1), 2 ^ p.2 - 1, _, _, ?_, gr_pow (ξ_mem _) _, ξ_mem _, rfl⟩
  rw [← mem_antidiagonal.1 hp, pow_add, Nat.mul_sub, mul_one, mul_comm (2 ^ p.1)]
  have h1 : 1 ≤ 2 ^ p.2 := Nat.one_le_two_pow
  have h2 : 2 ^ p.2 ≤ 2 ^ p.2 * 2 ^ p.1 := Nat.le_mul_of_pos_right _ (by positivity)
  omega

/-- `1 ⊗ 1` has degree `0`. -/
theorem grTensor_one : (1 : DualSteenrod ⊗[ZMod 2] DualSteenrod) ∈ grTensor 0 :=
  Submodule.subset_span ⟨0, 0, 1, 1, rfl, gr_one, gr_one, rfl⟩

/-- The coproduct of a monomial is homogeneous of the degree of the monomial. -/
theorem comul_mono_mem (m : ℕ →₀ ℕ) : comulAlg (mono m) ∈ grTensor (Finsupp.weight wt m) := by
  induction m using Finsupp.induction_linear with
  | zero => simpa [mono_zero] using grTensor_one
  | add m n hm hn => rw [mono_add, map_mul, map_add]; exact grTensor_mul hm hn
  | single n k =>
    rw [mono_single, map_pow, comulAlg_ξ, Finsupp.weight_single, smul_eq_mul]
    induction k with
    | zero => simpa using grTensor_one
    | succ k ih => rw [pow_succ, add_one_mul]; exact grTensor_mul ih (comulξ_mem _)

/-- **The coproduct preserves the degree.** -/
theorem comulAlg_mem {d : ℕ} {x : DualSteenrod} (hx : x ∈ gr d) : comulAlg x ∈ grTensor d := by
  rw [gr_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨m, rfl, rfl⟩ := h; exact comul_mono_mem m
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The counit of a monomial is `1` for `ξ^0 = 1` and `0` otherwise. -/
theorem counitAlg_mono (m : ℕ →₀ ℕ) : counitAlg (mono m) = if m = 0 then 1 else 0 := by
  induction m using Finsupp.induction_linear with
  | zero => simp [mono_zero]
  | add m n hm hn => rw [mono_add, map_mul, hm, hn]; simp [← ite_and, and_comm]
  | single n k =>
    rw [mono_single, map_pow, counitAlg_ξ]
    cases k <;> simp

/-- Only the monomial `1` has degree `0`, as every generator has positive degree. -/
theorem weight_eq_zero {m : ℕ →₀ ℕ} : Finsupp.weight wt m = 0 ↔ m = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun n ↦ ?_, by rintro rfl; simp⟩
  have := Finsupp.le_weight wt (wt_ne_zero n) m
  simpa [h] using this

/-- The counit vanishes in positive degrees. -/
theorem counitAlg_eq_zero {d : ℕ} (hd : d ≠ 0) {x : DualSteenrod} (hx : x ∈ gr d) :
    counitAlg x = 0 :=
  eqOn_gr (f := counitAlg.toLinearMap) (g := 0) (fun m hm ↦ by
    have : m ≠ 0 := by rintro rfl; simp at hm; omega
    simp [counitAlg_mono, this]) hx

end AtlasOfSpheres.DualSteenrod
