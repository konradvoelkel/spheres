import AtlasOfSpheres.Theory.Steenrod.SteenrodResolutionCheck

/-!
# The table of coproducts is correct

The monomials of `A_*` of degree `< 31` are written as numbers: `ξ₁ᵃ ξ₂ᵇ ξ₃ᶜ ξ₄ᵈ` is `2ᵃ 3ᵇ 5ᶜ 7ᵈ`
(`code`, with inverse `expo`). `ExtCheck.table 4 t` lists all monomials of degree `t`
(`exists_mem_table`) with their coproducts (`table_spec`).
-/

namespace AtlasOfSpheres.ExtCheck

open scoped TensorProduct
open DualSteenrod Finsupp

/-! ### Sums modulo 2 -/

/-- The sum of a function over a list of places. -/
def sumOn {B : Type*} [AddCommGroup B] (f : ℕ × ℕ → B) (l : Places) : B := (l.map f).sum

section sumOn

variable {B : Type*} [AddCommGroup B] (f : ℕ × ℕ → B)

/-- The sum over the empty list is `0`. -/
@[simp] theorem sumOn_nil : sumOn f [] = 0 := rfl

/-- The sum over `x :: l` is `f x` plus the sum over `l`. -/
@[simp] theorem sumOn_cons (x : ℕ × ℕ) (l : Places) : sumOn f (x :: l) = f x + sumOn f l := by
  simp [sumOn]

/-- The sum over a concatenation is the sum of the sums. -/
@[simp] theorem sumOn_append (l l' : Places) : sumOn f (l ++ l') = sumOn f l + sumOn f l' := by
  simp [sumOn]

/-- The sum over `l.flatMap g` is the sum over `l` of the sums over the lists `g x`. -/
theorem sumOn_flatMap {α : Type*} (l : List α) (g : α → Places) :
    sumOn f (l.flatMap g) = (l.map fun x ↦ sumOn f (g x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- `eqp` decides the equality of places. -/
theorem eqp_iff {p q : ℕ × ℕ} : eqp p q = true ↔ p = q := by
  simp [eqp, Prod.ext_iff]

/-- In characteristic `2`, `toggle x` adds `f x` to the sum: it removes `x` if it is present
(`f x + f x = 0`) and adds it otherwise. -/
theorem sumOn_toggle [Module (ZMod 2) B] (x : ℕ × ℕ) (l : Places) :
    sumOn f (toggle x l) = f x + sumOn f l := by
  have two (b : B) : b + b = 0 := by
    rw [← two_smul (ZMod 2) b, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  induction l with
  | nil => simp [toggle]
  | cons y l ih =>
    by_cases h : eqp x y = true
    · obtain rfl := eqp_iff.1 h
      simp [toggle, h, ← add_assoc, two]
    · simp only [toggle, h, Bool.cond_false, sumOn_cons, ih]
      exact add_left_comm _ _ _

/-- In characteristic `2`, cancelling equal terms does not change the sum. -/
theorem sumOn_reduce [Module (ZMod 2) B] (l : Places) : sumOn f (reduce l) = sumOn f l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [reduce, sumOn_toggle, ih, sumOn_cons]

/-- In characteristic `2`, a list that `reduce` empties sums to `0`. -/
theorem sumOn_eq_zero [Module (ZMod 2) B] {l : Places} (h : (reduce l).isEmpty = true) :
    sumOn f l = 0 := by
  rw [← sumOn_reduce, List.isEmpty_iff.1 h, sumOn_nil]

end sumOn

/-- An element of `toggle x l` is `x` or an element of `l`. -/
theorem mem_toggle {x y : ℕ × ℕ} {l : Places} (h : y ∈ toggle x l) : y = x ∨ y ∈ l := by
  induction l with
  | nil => simpa [toggle] using h
  | cons z l ih =>
    by_cases hz : eqp x z = true
    · simp only [toggle, hz, Bool.cond_true] at h
      exact .inr (List.mem_cons_of_mem _ h)
    · simp only [toggle, hz, Bool.cond_false, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inr (.inl h)
      · exact (ih h).imp_right .inr

/-! ### Monomials as numbers -/

/-- The number of a monomial in `ξ₁, …, ξ₄`. -/
def code (m : ℕ →₀ ℕ) : ℕ := 2 ^ m 0 * 3 ^ m 1 * 5 ^ m 2 * 7 ^ m 3

/-- The monomial of a number. -/
noncomputable def expo (n : ℕ) : ℕ →₀ ℕ :=
  single 0 (n.factorization 2) + single 1 (n.factorization 3) + single 2 (n.factorization 5) +
    single 3 (n.factorization 7)

/-- The number of a monomial is never `0`. -/
theorem code_ne_zero (m : ℕ →₀ ℕ) : code m ≠ 0 := by unfold code; positivity

/-- `code` turns the sum of exponents into the product of numbers. -/
theorem code_add (m n : ℕ →₀ ℕ) : code (m + n) = code m * code n := by
  simp only [code, add_apply, pow_add]
  ring

/-- `expo` turns products of nonzero numbers into sums of exponents. -/
theorem expo_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : expo (a * b) = expo a + expo b := by
  simp only [expo, Nat.factorization_mul ha hb, add_apply, single_add]
  abel

/-- The exponent of a prime in a product of powers of `2, 3, 5, 7`. -/
local macro "factor" : tactic => `(tactic|
  (unfold code
   rw [Nat.factorization_mul (by positivity) (by positivity),
     Nat.factorization_mul (by positivity) (by positivity),
     Nat.factorization_mul (by positivity) (by positivity)]
   simp [Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
     Nat.Prime.factorization_pow Nat.prime_five, Nat.Prime.factorization_pow Nat.prime_seven]))

/-- `expo` inverts `code` on the monomials in `ξ₁, …, ξ₄`. -/
theorem expo_code {m : ℕ →₀ ℕ} (hm : ∀ i, m i ≠ 0 → i < 4) : expo (code m) = m := by
  have f2 : (code m).factorization 2 = m 0 := by
    factor
  have f3 : (code m).factorization 3 = m 1 := by
    factor
  have f5 : (code m).factorization 5 = m 2 := by
    factor
  have f7 : (code m).factorization 7 = m 3 := by
    factor
  ext i
  simp only [expo, f2, f3, f5, f7, add_apply, single_apply]
  by_cases hi : i < 4
  · interval_cases i <;> simp
  · have : m i = 0 := by by_contra h; exact hi (hm i h)
    rw [this]
    have h0 : ¬ i = 0 := by omega
    have h1 : ¬ i = 1 := by omega
    have h2 : ¬ i = 2 := by omega
    have h3 : ¬ i = 3 := by omega
    simp [h0, h1, h2, h3]

/-- The numbers of monomials. -/
def Good (n : ℕ) : Prop := code (expo n) = n

/-- The number of a monomial is never `0`. -/
theorem Good.ne_zero {n : ℕ} (h : Good n) : n ≠ 0 := h ▸ code_ne_zero _

/-- The numbers of monomials are closed under products. -/
theorem Good.mul {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a * b) := by
  rw [Good, expo_mul ha.ne_zero hb.ne_zero, code_add, ha, hb]

/-- `1` is the number of the monomial `1`. -/
theorem good_one : Good 1 := by simp [Good, expo, code]

/-- The numbers of monomials are closed under powers. -/
theorem Good.pow {a : ℕ} (ha : Good a) (n : ℕ) : Good (a ^ n) := by
  induction n with
  | zero => exact good_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

/-- `1` stands for the monomial `1`. -/
theorem expo_one : expo 1 = 0 := by simp [expo]

/-- `expo` turns powers into multiples of exponents. -/
theorem expo_pow {a : ℕ} (ha : a ≠ 0) (n : ℕ) : expo (a ^ n) = n • expo a := by
  induction n with
  | zero => simp [expo_one]
  | succ n ih => rw [pow_succ, expo_mul (pow_ne_zero _ ha) ha, ih, succ_nsmul]

/-- The number of a monomial in `ξ₁, …, ξ₄` is the number of a monomial. -/
theorem good_code {m : ℕ →₀ ℕ} (hm : ∀ i, m i ≠ 0 → i < 4) : Good (code m) := by
  rw [Good, expo_code hm]

/-- The number of `ξ_{i+1}^r` is the `r`-th power of the number of `ξ_{i+1}`. -/
theorem code_single {i : ℕ} (hi : i < 4) (r : ℕ) : code (single i r) = var (i + 1) ^ r := by
  interval_cases i <;> simp [code, var]

/-- The number of `ξ_{i+1}` stands for `ξ_{i+1}`. -/
theorem expo_var {i : ℕ} (hi : i < 4) : expo (var (i + 1)) = single i 1 := by
  rw [← pow_one (var (i + 1)), ← code_single hi, expo_code]
  intro j hj
  by_contra h
  exact hj (by rw [single_apply, ite_eq_right (by omega)])

/-- The numbers of `ξ₀ = 1, ξ₁, …, ξ₄` are numbers of monomials. -/
theorem good_var {n : ℕ} (hn : n ≤ 4) : Good (var n) := by
  cases n with
  | zero => exact good_one
  | succ n =>
    rw [Good, expo_var (by omega), code_single (by omega), pow_one]

/-- The element of `A_*` that a number stands for. -/
noncomputable def φ (n : ℕ) : DualSteenrod := mono (expo n)

/-- `φ` is multiplicative on the numbers of monomials. -/
theorem φ_mul {a b : ℕ} (ha : Good a) (hb : Good b) : φ (a * b) = φ a * φ b := by
  rw [φ, expo_mul ha.ne_zero hb.ne_zero, mono_add]; rfl

/-- `φ 1 = 1`. -/
theorem φ_one : φ 1 = 1 := by rw [φ, expo_one, mono_zero]

/-- `φ` takes powers of numbers of monomials to powers. -/
theorem φ_pow {a : ℕ} (ha : Good a) (n : ℕ) : φ (a ^ n) = φ a ^ n := by
  induction n with
  | zero => exact φ_one
  | succ n ih => rw [pow_succ, pow_succ, φ_mul (ha.pow n) ha, ih]

/-- The number `var n` stands for `ξₙ`, for `n ≤ 4`. -/
theorem φ_var {n : ℕ} (hn : n ≤ 4) : φ (var n) = ξ n := by
  cases n with
  | zero => exact φ_one
  | succ n => rw [φ, expo_var (by omega), mono_single, pow_one]

/-! ### Coproducts -/

/-- A sum of tensors of monomials. -/
def GoodL (l : Places) : Prop := ∀ p ∈ l, Good p.1 ∧ Good p.2

/-- The tensor that a list stands for. -/
noncomputable def sem (l : Places) : DualSteenrod ⊗[ZMod 2] DualSteenrod :=
  sumOn (fun p ↦ φ p.1 ⊗ₜ φ p.2) l

/-- `addMul x y l acc` stands for `(φ x ⊗ φ y) * sem l + sem acc`, and is again a list of numbers of
monomials. -/
theorem addMul_spec {x y : ℕ} (hx : Good x) (hy : Good y) {l acc : Places} (hl : GoodL l)
    (ha : GoodL acc) : GoodL (addMul x y l acc) ∧
      sem (addMul x y l acc) = (φ x ⊗ₜ φ y) * sem l + sem acc := by
  induction l with
  | nil => exact ⟨ha, by simp [addMul, sem]⟩
  | cons p l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hl p List.mem_cons_self
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · rcases mem_toggle hq with rfl | hq
      · exact ⟨hx.mul h1, hy.mul h2⟩
      · exact ih1 q hq
    · rw [addMul, sem, sumOn_toggle]
      change _ + sem _ = _
      rw [ih2]
      change φ (x * p.1) ⊗ₜ φ (y * p.2) + _ = _ * sumOn _ (p :: l) + _
      rw [sumOn_cons, φ_mul hx h1, φ_mul hy h2, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        add_assoc]
      rfl

/-- `mulComul n l k` stands for the product of `sem l` with the first `k` terms of the coproduct of
`ξₙ`. -/
theorem mulComul_spec {n : ℕ} (hn : n ≤ 4) {l : Places} (hl : GoodL l) (k : ℕ) (hk : k ≤ n + 1) :
    GoodL (mulComul n l k) ∧ sem (mulComul n l k) =
      (∑ i ∈ Finset.range k, (ξ (n - i) ^ 2 ^ i) ⊗ₜ ξ i) * sem l := by
  induction k with
  | zero => exact ⟨by simp [mulComul, GoodL], by simp [mulComul, sem]⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨h1, h2⟩ := addMul_spec ((good_var (n := n - k) (by omega)).pow (2 ^ k))
      (good_var (n := k) (by omega)) hl ih1
    refine ⟨h1, ?_⟩
    rw [mulComul, h2, ih2, Finset.sum_range_succ, φ_pow (good_var (by omega)), φ_var (by omega),
      φ_var (by omega), add_mul, add_comm]

/-- Milnor's coproduct `Δ ξₙ = ∑ ξ_{n-i}^{2^i} ⊗ ξᵢ`, summed over `i ≤ n`. -/
theorem comulξ_eq (n : ℕ) :
    comulξ n = ∑ i ∈ Finset.range (n + 1), (ξ (n - i) ^ 2 ^ i) ⊗ₜ ξ i := by
  rw [comulξ, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p ↦ (ξ p.2 ^ 2 ^ p.1) ⊗ₜ[ZMod 2] ξ p.1) n

/-- `mulComulPow n l r` stands for `(Δ ξₙ)^r * sem l`. -/
theorem mulComulPow_spec {n : ℕ} (hn : n ≤ 4) {l : Places} (hl : GoodL l) (r : ℕ) :
    GoodL (mulComulPow n l r) ∧ sem (mulComulPow n l r) = comulAlg (ξ n) ^ r * sem l := by
  induction r with
  | zero => exact ⟨hl, by simp [mulComulPow]⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := mulComul_spec hn ih.1 (n + 1) le_rfl
    refine ⟨h1, ?_⟩
    rw [mulComulPow, h2, ih.2, ← mul_assoc, pow_succ', comulAlg_ξ, comulξ_eq]

/-- What an entry of the table means. -/
def Spec (k t : ℕ) (p : ℕ × Places) : Prop :=
  ∃ m : ℕ →₀ ℕ, (∀ i, m i ≠ 0 → 4 - k ≤ i ∧ i < 4) ∧ Finsupp.weight wt m = t ∧ p.1 = code m ∧
    GoodL p.2 ∧ sem p.2 = comulAlg (mono m)

/-- **The table is correct.** Every entry of `table k t` is a monomial of degree `t` in the last `k`
of the variables `ξ₁, …, ξ₄`, with a list that stands for its coproduct. -/
theorem table_spec (k : ℕ) (hk : k ≤ 4) : ∀ t, ∀ p ∈ table k t, Spec k t p := by
  induction k with
  | zero =>
    intro t p hp
    by_cases ht : t = 0
    · subst ht
      have : p = (1, [(1, 1)]) := by simpa [table] using hp
      subst this
      refine ⟨0, by simp, by simp, by simp [code], by simp [GoodL, good_one], ?_⟩
      simp [sem, φ_one, mono_zero, Algebra.TensorProduct.one_def]
    · simp [table, ht] at hp
  | succ k ih =>
    intro t p hp
    simp only [table, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨r, hr, q, hq, rfl⟩ := hp
    obtain ⟨m, hm, hw, hc, hg, hs⟩ := ih (by omega) _ q hq
    obtain ⟨g1, g2⟩ := mulComulPow_spec (n := 4 - k) (by omega) hg r
    have e : 4 - k = 3 - k + 1 := by omega
    have hwt : wt (3 - k) = 2 ^ (4 - k) - 1 := by rw [wt, e]
    have hle : r * (2 ^ (4 - k) - 1) ≤ t :=
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hr)).trans (Nat.div_mul_le_self _ _)
    refine ⟨single (3 - k) r + m, fun i hi ↦ ?_, ?_, ?_, g1, ?_⟩
    · by_cases h : m i = 0
      · have : 3 - k = i := by
          by_contra h'
          simp [h', h] at hi
        omega
      · have := hm i h
        omega
    · rw [map_add, hw, weight_single, hwt, smul_eq_mul]
      omega
    · rw [code_add, code_single (by omega), ← e, hc]
    · rw [g2, hs, mono_add, map_mul, mono_single, ← e, map_pow]

/-- **The table is complete.** Every monomial of degree `t` in the last `k` of the variables
`ξ₁, …, ξ₄` has an entry in `table k t`. -/
theorem exists_mem_table (k : ℕ) (hk : k ≤ 4) : ∀ t, ∀ m : ℕ →₀ ℕ,
    (∀ i, m i ≠ 0 → 4 - k ≤ i ∧ i < 4) → Finsupp.weight wt m = t →
      ∃ l, (code m, l) ∈ table k t := by
  induction k with
  | zero =>
    intro t m hm hw
    have : m = 0 := Finsupp.ext fun i ↦ by
      by_contra h
      have := hm i h
      omega
    subst this
    have ht : t = 0 := by simpa using hw.symm
    subst ht
    exact ⟨[(1, 1)], by simp [table, code]⟩
  | succ k ih =>
    intro t m hm hw
    have e : 4 - k = 3 - k + 1 := by omega
    have hwt : wt (3 - k) = 2 ^ (4 - k) - 1 := by rw [wt, e]
    have hsplit : single (3 - k) (m (3 - k)) + m.erase (3 - k) = m := single_add_erase _ _
    have hw' : m (3 - k) * (2 ^ (4 - k) - 1) + Finsupp.weight wt (m.erase (3 - k)) = t := by
      rw [← hw]
      conv_rhs => rw [← hsplit]
      rw [map_add, weight_single, hwt, smul_eq_mul]
    obtain ⟨l, hl⟩ := ih (by omega) (t - m (3 - k) * (2 ^ (4 - k) - 1)) (m.erase (3 - k))
      (fun i hi ↦ by
        have h1 : i ≠ 3 - k := by rintro rfl; simp at hi
        have := hm i (by rwa [erase_ne h1] at hi)
        omega) (by omega)
    refine ⟨mulComulPow (4 - k) l (m (3 - k)), ?_⟩
    simp only [table, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨m (3 - k), ?_, _, hl, ?_⟩
    · have : 0 < 2 ^ (4 - k) - 1 := hwt ▸ Nat.pos_of_ne_zero (wt_ne_zero _)
      exact Nat.lt_succ_iff.2 ((Nat.le_div_iff_mul_le this).2 (by omega))
    · refine Prod.ext ?_ rfl
      conv_rhs => rw [← hsplit]
      rw [code_add, code_single (by omega), ← e]

/-- In degrees `< 31` only `ξ₁, …, ξ₄` occur. -/
theorem lt_four {m : ℕ →₀ ℕ} (hm : Finsupp.weight wt m < 31) {i : ℕ} (hi : m i ≠ 0) : i < 4 := by
  by_contra h
  have h1 := Finsupp.le_weight_of_ne_zero' wt hi
  have h2 : 2 ^ 5 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have : 31 ≤ wt i := by unfold wt; omega
  omega

end AtlasOfSpheres.ExtCheck
