import AtlasOfSpheres.Theory.Steenrod.DualSteenrodGrading

/-!
# The weight of the C-motivic Steenrod algebra, and the coproduct

Over `ℂ` the dual Steenrod algebra is the subring `𝔽₂[τ][ξᵢ, τ⁻¹ξᵢ²]` of `𝔽₂[τ, τ⁻¹][ξ₁, ξ₂, …]`
(Dugger–Isaksen, arXiv 0901.1632, §2). Give `ξᵢ^(2b+e)`, `e ∈ {0, 1}`, the weight
`b (2ⁱ - 1) + e (2ⁱ⁻¹ - 1)` (`mwt`). Its coproduct is the classical one, and the power of `τ` at a
term `a ⊗ c` of `Δ m` is `mwt a + mwt c - mwt m`. So `A^ℂ_*` exists as a Hopf algebra over `𝔽₂[τ]`
exactly when this power is never negative. This file proves that, for every monomial
(`comul_mono_mem_w`):

  every term `a ⊗ c` of `Δ m` has `mwt m ≤ mwt a + mwt c`.

The weight is not additive: `mwt (a + b) ≥ mwt a + mwt b` (`mwt_add_le`), with equality when no
variable occurs in both with an odd exponent; so the proof goes through the squares: `Δ (ξⁿ²)` is
the Frobenius image of `Δ ξⁿ`, and its terms have weight exactly `2ⁿ - 1`.
-/

namespace AtlasOfSpheres.DualSteenrod

open scoped TensorProduct
open Finset

/-- The weight of `ξ_{n+1}^k`: `⌊k/2⌋ (2ⁿ⁺¹ - 1) + (k mod 2) (2ⁿ - 1)`. -/
def mwtAt (n k : ℕ) : ℕ := (k / 2) * (2 ^ (n + 1) - 1) + (k % 2) * (2 ^ n - 1)

/-- The weight of a monomial. -/
def mwt (m : ℕ →₀ ℕ) : ℕ := m.sum mwtAt

/-- `ξ_{n+1}^0 = 1` has weight `0`. -/
@[simp] theorem mwtAt_zero (n : ℕ) : mwtAt n 0 = 0 := by simp [mwtAt]

/-- The weight of an even power: `ξ_{n+1}^{2x}` has weight `x (2ⁿ⁺¹ - 1)`. -/
theorem mwtAt_two_mul (n x : ℕ) : mwtAt n (2 * x) = x * (2 ^ (n + 1) - 1) := by
  have h1 : 2 * x / 2 = x := by omega
  have h2 : 2 * x % 2 = 0 := by omega
  simp [mwtAt, h1, h2]

/-- The weight of an odd power: `ξ_{n+1}^{2x+1}` has weight `x (2ⁿ⁺¹ - 1) + (2ⁿ - 1)`. -/
theorem mwtAt_two_mul_add_one (n x : ℕ) :
    mwtAt n (2 * x + 1) = x * (2 ^ (n + 1) - 1) + (2 ^ n - 1) := by
  have h1 : (2 * x + 1) / 2 = x := by omega
  have h2 : (2 * x + 1) % 2 = 1 := by omega
  simp [mwtAt, h1, h2]

/-- Multiplying by `ξ_{n+1}^2` adds the weight of `ξ_{n+1}^2`. -/
theorem mwtAt_add_two (n k : ℕ) : mwtAt n (k + 2) = mwtAt n k + mwtAt n 2 := by
  have h1 : (k + 2) / 2 = k / 2 + 1 := by omega
  have h2 : (k + 2) % 2 = k % 2 := by omega
  have h3 : (2 : ℕ) / 2 = 1 := rfl
  have h4 : (2 : ℕ) % 2 = 0 := rfl
  simp only [mwtAt, h1, h2, h3, h4]
  ring

/-- The weight of the powers of one variable is superadditive in the exponent. -/
theorem mwtAt_add_le (n a b : ℕ) : mwtAt n a + mwtAt n b ≤ mwtAt n (a + b) := by
  have hQ : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hPQ : 2 * (2 ^ n - 1) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; omega
  obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨y, rfl | rfl⟩ := Nat.even_or_odd' b
  · rw [mwtAt_two_mul, mwtAt_two_mul, ← mul_add, mwtAt_two_mul]
    exact le_of_eq (by ring)
  · rw [mwtAt_two_mul, mwtAt_two_mul_add_one, show 2 * x + (2 * y + 1) = 2 * (x + y) + 1 by ring,
      mwtAt_two_mul_add_one]
    exact le_of_eq (by ring)
  · rw [mwtAt_two_mul_add_one, mwtAt_two_mul, show 2 * x + 1 + 2 * y = 2 * (x + y) + 1 by ring,
      mwtAt_two_mul_add_one]
    exact le_of_eq (by ring)
  · rw [mwtAt_two_mul_add_one, mwtAt_two_mul_add_one,
      show 2 * x + 1 + (2 * y + 1) = 2 * (x + y + 1) by ring, mwtAt_two_mul]
    nlinarith [hPQ]

/-- The weight of a monomial as a sum over any finite set containing its support. -/
theorem mwt_eq_sum (m : ℕ →₀ ℕ) {s : Finset ℕ} (h : m.support ⊆ s) :
    mwt m = ∑ n ∈ s, mwtAt n (m n) :=
  Finsupp.sum_of_support_subset m h _ fun n _ ↦ mwtAt_zero n

/-- The monomial `1` has weight `0`. -/
@[simp] theorem mwt_zero : mwt 0 = 0 := by simp [mwt]

/-- The weight of `ξ_{n+1}^k` as a monomial is `mwtAt n k`. -/
theorem mwt_single (n k : ℕ) : mwt (Finsupp.single n k) = mwtAt n k :=
  Finsupp.sum_single_index (mwtAt_zero n)

/-- The weight is superadditive. -/
theorem mwt_add_le (a b : ℕ →₀ ℕ) : mwt a + mwt b ≤ mwt (a + b) := by
  have hs : a.support ∪ b.support ∪ (a + b).support ⊇ a.support ∪ b.support :=
    subset_union_left
  have ha : a.support ⊆ a.support ∪ b.support ∪ (a + b).support :=
    fun x hx ↦ mem_union_left _ (mem_union_left _ hx)
  have hb : b.support ⊆ a.support ∪ b.support ∪ (a + b).support :=
    fun x hx ↦ mem_union_left _ (mem_union_right _ hx)
  have hab : (a + b).support ⊆ a.support ∪ b.support ∪ (a + b).support :=
    fun x hx ↦ mem_union_right _ hx
  rw [mwt_eq_sum a ha, mwt_eq_sum b hb, mwt_eq_sum (a + b) hab, ← sum_add_distrib]
  exact sum_le_sum fun n _ ↦ by simpa using mwtAt_add_le n (a n) (b n)

/-- The weight of a monomial in which the variable `n` does not occur otherwise. -/
theorem mwt_single_add {n : ℕ} {f : ℕ →₀ ℕ} (hn : n ∉ f.support) (k : ℕ) :
    mwt (Finsupp.single n k + f) = mwtAt n k + mwt f := by
  have hf : f n = 0 := Finsupp.notMem_support_iff.1 hn
  have hsub : (Finsupp.single n k + f).support ⊆ insert n f.support :=
    (Finsupp.support_add).trans (union_subset
      ((Finsupp.support_single_subset).trans (by simp)) (subset_insert _ _))
  have hn' : n ∉ f.support := hn
  rw [mwt_eq_sum _ hsub, sum_insert hn', mwt_eq_sum f (subset_refl _)]
  simp only [add_apply, Finsupp.single_eq_same, hf, add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have : i ≠ n := fun h ↦ hn' (h ▸ hi)
  simp [Ne.symm this]

/-! ### The part of `A_* ⊗ A_*` of weight at least `w` -/

/-- The span of the terms `a ⊗ c` with `mwt a + mwt c ≥ w`. -/
noncomputable def wTensor (w : ℕ) : Submodule (ZMod 2) (DualSteenrod ⊗[ZMod 2] DualSteenrod) :=
  Submodule.span (ZMod 2) {z | ∃ a c : ℕ →₀ ℕ, w ≤ mwt a + mwt c ∧ z = mono a ⊗ₜ mono c}

/-- Raising the bound `w` shrinks `wTensor w`. -/
theorem wTensor_anti {w w' : ℕ} (h : w' ≤ w) : wTensor w ≤ wTensor w' :=
  Submodule.span_mono fun _ ⟨a, c, hac, hz⟩ ↦ ⟨a, c, h.trans hac, hz⟩

/-- A term `ξ^a ⊗ ξ^c` with `w ≤ mwt a + mwt c` lies in `wTensor w`. -/
theorem mem_wTensor {w : ℕ} {a c : ℕ →₀ ℕ} (h : w ≤ mwt a + mwt c) :
    mono a ⊗ₜ[ZMod 2] mono c ∈ wTensor w :=
  Submodule.subset_span ⟨a, c, h, rfl⟩

/-- `1 ⊗ 1` lies in `wTensor 0`. -/
theorem wTensor_one : (1 : DualSteenrod ⊗[ZMod 2] DualSteenrod) ∈ wTensor 0 := by
  have := mem_wTensor (w := 0) (a := 0) (c := 0) (by simp)
  simpa [mono_zero, Algebra.TensorProduct.one_def] using this

/-- The weights of tensors add under the product: `wTensor w * wTensor w' ⊆ wTensor (w + w')`. -/
theorem wTensor_mul {w w' : ℕ} {u v : DualSteenrod ⊗[ZMod 2] DualSteenrod}
    (hu : u ∈ wTensor w) (hv : v ∈ wTensor w') : u * v ∈ wTensor (w + w') := by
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
      obtain ⟨a, c, h, rfl⟩ := hu
      obtain ⟨a', c', h', rfl⟩ := hv
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← mono_add, ← mono_add]
      refine mem_wTensor ?_
      have := mwt_add_le a a'
      have := mwt_add_le c c'
      omega

/-! ### The variables -/

/-- `ξ_q ^ k` is a monomial, of weight `mwtξ q k`. -/
def mwtξ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => mwtAt n k

/-- `ξ_q ^ k` is the monomial of weight `mwtξ q k`. -/
theorem exists_mono_ξ_pow (q k : ℕ) : ∃ a, ξ q ^ k = mono a ∧ mwt a = mwtξ q k := by
  cases q with
  | zero => exact ⟨0, by simp [mono_zero], by simp [mwtξ]⟩
  | succ n => exact ⟨Finsupp.single n k, (mono_single n k).symm, by simp [mwtξ, mwt_single]⟩

/-- A term `ξ_q^k ⊗ ξ_r^l` whose weights add up to at least `w` lies in `wTensor w`. -/
theorem tmul_mem_wTensor {w : ℕ} (q r k l : ℕ) (h : w ≤ mwtξ q k + mwtξ r l) :
    (ξ q ^ k) ⊗ₜ[ZMod 2] (ξ r ^ l) ∈ wTensor w := by
  obtain ⟨a, ha, hwa⟩ := exists_mono_ξ_pow q k
  obtain ⟨c, hc, hwc⟩ := exists_mono_ξ_pow r l
  rw [ha, hc]
  exact mem_wTensor (by omega)

/-! ### The coproduct of the variables -/

/-- Every term `ξ_i^{2^j} ⊗ ξ_j` of `Δ ξ_{n+1}` has weight at least that of `ξ_{n+1}`. -/
theorem weight_one (i j n : ℕ) (h : i + j = n + 1) :
    mwtAt n 1 ≤ mwtξ i (2 ^ j) + mwtξ j 1 := by
  rcases i with _ | i
  · obtain rfl : j = n + 1 := by omega
    simp [mwtξ]
  rcases j with _ | j
  · obtain rfl : i = n := by omega
    simp [mwtξ]
  obtain rfl : n = i + j + 1 := by omega
  have e1 : mwtξ (i + 1) (2 ^ (j + 1)) = 2 ^ j * (2 ^ (i + 1) - 1) := by
    simp only [mwtξ]
    rw [pow_succ, mul_comm, mwtAt_two_mul]
  have e2 : mwtξ (j + 1) 1 = 2 ^ j - 1 := by
    have := mwtAt_two_mul_add_one j 0
    simp only [mwtξ]
    simpa using this
  have e3 : mwtAt (i + j + 1) 1 = 2 ^ (i + j + 1) - 1 := by
    have := mwtAt_two_mul_add_one (i + j + 1) 0
    simpa using this
  rw [e1, e2, e3]
  have hA : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have : 2 ^ (i + j + 1) = 2 ^ j * 2 ^ i * 2 := by ring
  have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := by ring
  rw [this, h2]
  have hC : 1 ≤ 2 ^ j * 2 ^ i * 2 := by nlinarith
  zify [hA, hB, hC, (by omega : 1 ≤ 2 ^ i * 2)]
  nlinarith

/-- Every term `ξ_i^{2^{j+1}} ⊗ ξ_j^2` of `Δ ξ_{n+1}^2` has weight at least that of `ξ_{n+1}^2`. -/
theorem weight_two (i j n : ℕ) (h : i + j = n + 1) :
    mwtAt n 2 ≤ mwtξ i (2 ^ j * 2 ^ 1) + mwtξ j (2 ^ 1) := by
  rcases i with _ | i
  · obtain rfl : j = n + 1 := by omega
    simp [mwtξ]
  rcases j with _ | j
  · obtain rfl : i = n := by omega
    simp [mwtξ]
  obtain rfl : n = i + j + 1 := by omega
  have e1 : mwtξ (i + 1) (2 ^ (j + 1) * 2 ^ 1) = 2 ^ (j + 1) * (2 ^ (i + 1) - 1) := by
    simp only [mwtξ]
    rw [pow_one, mul_comm, mwtAt_two_mul]
  have e2 : mwtξ (j + 1) (2 ^ 1) = 2 ^ (j + 1) - 1 := by
    have := mwtAt_two_mul j 1
    simp only [mwtξ]
    simpa using this
  have e3 : mwtAt (i + j + 1) 2 = 2 ^ (i + j + 2) - 1 := by
    have := mwtAt_two_mul (i + j + 1) 1
    simpa using this
  rw [e1, e2, e3]
  have hA : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have : 2 ^ (i + j + 2) = 2 ^ (j + 1) * 2 ^ i * 2 := by ring
  have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := by ring
  rw [this, h2]
  have hC : 1 ≤ 2 ^ (j + 1) * 2 ^ i * 2 := by nlinarith
  zify [hA, hB, (by omega : 1 ≤ 2 ^ i * 2), hC]
  nlinarith

/-- `Δ ξ_{n+1}` lies in `wTensor` of the weight of `ξ_{n+1}`. -/
theorem comulξ_mem_w (n : ℕ) : comulξ (n + 1) ∈ wTensor (mwtAt n 1) :=
  sum_mem fun p hp ↦ by
    have := tmul_mem_wTensor (w := mwtAt n 1) p.1 p.2 (2 ^ p.2) 1
      (weight_one p.1 p.2 n (mem_antidiagonal.1 hp))
    simpa using this

/-- `Δ ξ_{n+1}^2 = (Δ ξ_{n+1})^2` lies in `wTensor` of the weight of `ξ_{n+1}^2`. -/
theorem comulξ_sq_mem_w (n : ℕ) : comulξ (n + 1) ^ 2 ∈ wTensor (mwtAt n 2) := by
  have : comulξ (n + 1) ^ 2 ^ 1 = ∑ p ∈ antidiagonal (n + 1),
      (ξ p.1 ^ (2 ^ p.2 * 2 ^ 1)) ⊗ₜ[ZMod 2] (ξ p.2 ^ 2 ^ 1) := by
    unfold comulξ
    rw [sum_tmul_pow]
    simp only [← pow_mul]
  rw [pow_one] at this
  rw [this]
  exact sum_mem fun p hp ↦
    tmul_mem_wTensor p.1 p.2 _ _ (weight_two p.1 p.2 n (mem_antidiagonal.1 hp))

/-! ### The coproduct of a monomial -/

/-- A product of tensors of weights `≥ w` and `≥ w'` has weight `≥ v` for every `v ≤ w + w'`. -/
theorem wTensor_mul_eq {w w' v : ℕ} {a b : DualSteenrod ⊗[ZMod 2] DualSteenrod}
    (ha : a ∈ wTensor w) (hb : b ∈ wTensor w') (h : v ≤ w + w') : a * b ∈ wTensor v :=
  wTensor_anti h (wTensor_mul ha hb)

/-- The coproduct of a power `ξ_{n+1}^k` raises the weight, by induction on `k` in steps of `2`. -/
theorem comul_single_mem (n k : ℕ) :
    comulAlg (mono (Finsupp.single n k)) ∈ wTensor (mwtAt n k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [mono_zero] using wTensor_one
  | one =>
    rw [mono_single, map_pow, comulAlg_ξ, pow_one]
    exact comulξ_mem_w n
  | more k ih _ =>
    have e : mono (Finsupp.single n (k + 2)) = mono (Finsupp.single n k) * ξ (n + 1) ^ 2 := by
      rw [mono_single, mono_single, pow_add]
    rw [e, map_mul, map_pow, comulAlg_ξ]
    exact wTensor_mul_eq ih (comulξ_sq_mem_w n) (by rw [mwtAt_add_two])

/-- **The coproduct raises the weight.** Every term `a ⊗ c` of `Δ m` has `mwt m ≤ mwt a + mwt c`. -/
theorem comul_mono_mem_w (m : ℕ →₀ ℕ) : comulAlg (mono m) ∈ wTensor (mwt m) := by
  induction m using Finsupp.induction with
  | zero => simpa [mono_zero] using wTensor_one
  | single_add n k f hn _ ih =>
    rw [mono_add, map_mul, mwt_single_add hn]
    exact wTensor_mul (comul_single_mem n k) ih

end AtlasOfSpheres.DualSteenrod
