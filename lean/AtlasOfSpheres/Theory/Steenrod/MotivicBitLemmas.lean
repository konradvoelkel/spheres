import AtlasOfSpheres.Theory.Steenrod.MotivicBitCheck
import AtlasOfSpheres.Theory.Steenrod.MotivicResolution

/-!
# Numbers as sums modulo 2

A number stands for the sum of a function over the places of its bits (`bsum`). In characteristic 2
`xor` is addition, and the loops of `MotivicBitCheck.lean` add up what they should
(`bsum_combZero`, `bsum_slotsZero`). The shifts of `mulXi` multiply by Milnor's coproduct, so that
`cop e` stands for the coproduct of the monomial `e` (`cop_spec`).
-/

namespace AtlasOfSpheres.BitCheck

open ExtCheck DualSteenrod Finset
open scoped TensorProduct

theorem beq_false {m : ℕ} (h : m ≠ 0) : Nat.beq m 0 = false := by
  cases m with
  | zero => exact absurd rfl h
  | succ m => rfl

/-! ### Sums over bits -/

section bsum

variable {B : Type*} [AddCommGroup B]

/-- The sum of a function over the places of the bits of a number. -/
def bsum (g : ℕ → B) (m : ℕ) : B := ∑ b ∈ range m, if m.testBit b then g b else 0

theorem lt_of_testBit {m b : ℕ} (h : m.testBit b = true) : b < m :=
  b.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h)

theorem bsum_eq (g : ℕ → B) {m n : ℕ} (h : ∀ b, m.testBit b = true → b < n) :
    bsum g m = ∑ b ∈ range n, if m.testBit b then g b else 0 := by
  have key : ∀ N, (∀ b, m.testBit b = true → b < N) → N ≤ max m n →
      ∑ b ∈ range N, (if m.testBit b then g b else 0) =
        ∑ b ∈ range (max m n), if m.testBit b then g b else 0 := fun N hN hle ↦
    sum_subset (range_mono hle) fun b _ hb ↦ by
      by_cases hm : m.testBit b = true
      · exact absurd (mem_range.2 (hN b hm)) hb
      · simp [hm]
  rw [bsum, key m (fun _ ↦ lt_of_testBit) (le_max_left _ _), key n h (le_max_right _ _)]

theorem bsum_congr {g g' : ℕ → B} {m : ℕ} (h : ∀ b, m.testBit b = true → g b = g' b) :
    bsum g m = bsum g' m :=
  sum_congr rfl fun b _ ↦ by by_cases hb : m.testBit b = true <;> simp [hb, h]

@[simp] theorem bsum_zero (g : ℕ → B) : bsum g 0 = 0 := by simp [bsum]

theorem bsum_eq_zero {g : ℕ → B} {m : ℕ} (h : ∀ b, m.testBit b = true → g b = 0) : bsum g m = 0 :=
  sum_eq_zero fun b _ ↦ by by_cases hb : m.testBit b = true <;> simp [hb, h]

theorem bsum_shiftLeft (g : ℕ → B) (m c : ℕ) :
    bsum g (Nat.shiftLeft m c) = bsum (fun b ↦ g (b + c)) m := by
  change bsum g (m <<< c) = _
  rw [bsum_eq g (n := c + m) fun b hb ↦ ?_, sum_range_add, sum_eq_zero, zero_add, bsum]
  · refine sum_congr rfl fun b _ ↦ ?_
    simp [add_comm c b]
  · intro b hb
    have := mem_range.1 hb
    simp [Nat.testBit_shiftLeft, show ¬ c ≤ b by omega]
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    have := lt_of_testBit hb.2
    omega

theorem bsum_one (g : ℕ → B) : bsum g 1 = g 0 := by simp [bsum]

theorem bsum_bit (g : ℕ → B) (b : ℕ) : bsum g (Nat.shiftLeft 1 b) = g b := by
  rw [bsum_shiftLeft, bsum_one, zero_add]

theorem testBit_field {w X k b : ℕ} :
    (field w X k).testBit b = (decide (b < w) && X.testBit (w * k + b)) := by
  change ((X >>> (w * k)) % 2 ^ w).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lt_of_testBit_field {w X k b : ℕ} (h : (field w X k).testBit b = true) : b < w := by
  rw [testBit_field, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The bits of a group of bits. -/
theorem bsum_field (g : ℕ → B) (w X k : ℕ) :
    bsum g (field w X k) =
      bsum (fun b ↦ if w * k ≤ b ∧ b < w * k + w then g (b - w * k) else 0) X := by
  rw [bsum_eq g (n := w + X) fun b hb ↦ (lt_of_testBit_field hb).trans_le (Nat.le_add_right _ _),
    bsum_eq _ (m := X) (n := w * k + (w + X)) fun b hb ↦ by have := lt_of_testBit hb; omega,
    sum_range_add _ (w * k), sum_eq_zero (s := range (w * k)), zero_add]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [testBit_field]
    by_cases hb : b < w <;> simp [hb]
  · intro b hb
    have := mem_range.1 hb
    simp [show ¬ w * k ≤ b by omega]

theorem add_self_zero [Module (ZMod 2) B] (b : B) : b + b = 0 := by
  rw [← two_smul (ZMod 2) b, show (2 : ZMod 2) = 0 from rfl, zero_smul]

variable [Module (ZMod 2) B]

theorem bsum_xor (g : ℕ → B) (a b : ℕ) : bsum g (Nat.xor a b) = bsum g a + bsum g b := by
  change bsum g (a ^^^ b) = _
  rw [bsum_eq g (m := a ^^^ b) (n := a + b) fun x hx ↦ ?_,
    bsum_eq g (m := a) (n := a + b) fun x hx ↦ (lt_of_testBit hx).trans_le (Nat.le_add_right _ _),
    bsum_eq g (m := b) (n := a + b) fun x hx ↦ (lt_of_testBit hx).trans_le (Nat.le_add_left _ _),
    ← sum_add_distrib]
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [Nat.testBit_xor]
    cases a.testBit x <;> cases b.testBit x <;> simp [add_self_zero]
  · rw [Nat.testBit_xor] at hx
    rcases ha : a.testBit x with _ | _
    · rw [ha, Bool.false_xor] at hx
      have := lt_of_testBit hx
      omega
    · have := lt_of_testBit ha
      omega

/-- Take the highest bit away. -/
theorem bsum_pop (g : ℕ → B) (m : ℕ) :
    bsum g (Nat.xor m (Nat.shiftLeft 1 (Nat.log2 m))) = bsum g m + g (Nat.log2 m) := by
  rw [bsum_xor, bsum_bit]

/-- The loop `combZero`. -/
theorem bsum_combZero (g : ℕ → B) {w X : ℕ} (f m acc : ℕ) (h : combZero w X f m acc = true) :
    bsum g acc + bsum (fun b ↦ bsum g (field w X b)) m = 0 := by
  induction f generalizing m acc with
  | zero => simp [combZero] at h
  | succ f ih =>
    rw [combZero] at h
    by_cases hm : m = 0
    · subst hm
      obtain rfl : acc = 0 := by simpa using h
      simp
    · rw [beq_false hm, Bool.cond_false] at h
      have := ih _ _ h
      rw [bsum_pop, bsum_xor] at this
      rw [← this]
      have two := add_self_zero (bsum g (field w X (Nat.log2 m)))
      rw [show ∀ x y z : B, x + y + (z + y) = x + z + (y + y) by intros; abel, two, add_zero]

/-- The loop `comb`. -/
theorem bsum_comb (g : ℕ → B) {w X : ℕ} (f m acc r : ℕ) (h : comb w X f m acc = some r) :
    bsum g r = bsum g acc + bsum (fun b ↦ bsum g (field w X b)) m := by
  induction f generalizing m acc with
  | zero => simp [comb] at h
  | succ f ih =>
    rw [comb] at h
    by_cases hm : m = 0
    · subst hm
      obtain rfl : acc = r := by simpa using h
      simp
    · rw [beq_false hm, Bool.cond_false] at h
      rw [ih _ _ h, bsum_pop, bsum_xor]
      have two := add_self_zero (bsum g (field w X (Nat.log2 m)))
      rw [show ∀ x y z : B, x + y + (z + y) = x + z + (y + y) by intros; abel, two, add_zero]

/-- The loop `slotsZero`. -/
theorem bsum_slotsZero (g : ℕ → B) {X : ℕ} (f m acc : ℕ) (h : slotsZero X f m acc = true) :
    bsum g acc + bsum (fun b ↦ g (field 16 X b)) m = 0 := by
  induction f generalizing m acc with
  | zero => simp [slotsZero] at h
  | succ f ih =>
    rw [slotsZero] at h
    by_cases hm : m = 0
    · subst hm
      obtain rfl : acc = 0 := by simpa using h
      simp
    · rw [beq_false hm, Bool.cond_false] at h
      have := ih _ _ h
      rw [bsum_pop, bsum_xor, bsum_bit] at this
      rw [← this]
      have two := add_self_zero (g (field 16 X (Nat.log2 m)))
      rw [show ∀ x y z : B, x + y + (z + y) = x + z + (y + y) by intros; abel, two, add_zero]

end bsum

/-- The loop `weightsGe`. -/
theorem le_of_weightsGe {V v : ℕ} (f m : ℕ) (h : weightsGe V v f m = true) {b : ℕ}
    (hb : m.testBit b = true) : v ≤ field 8 V b := by
  induction f generalizing m with
  | zero => simp [weightsGe] at h
  | succ f ih =>
    rw [weightsGe] at h
    by_cases hm : m = 0
    · subst hm; simp at hb
    · rw [beq_false hm, Bool.cond_false, Bool.and_eq_true] at h
      by_cases hl : b = Nat.log2 m
      · subst hl; exact Nat.le_of_ble_eq_true h.1
      · refine ih _ h.2 ?_
        change (m ^^^ 1 <<< Nat.log2 m).testBit b = true
        rw [Nat.testBit_xor, hb, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm hl)]
        rfl

theorem allFrom_spec {α : Type} {f : ℕ → α → Bool} (l : List α) (k : ℕ) (h : allFrom f l k = true)
    (i : ℕ) (hi : i < l.length) : f (k + i) l[i] = true := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons a l ih =>
    rw [allFrom, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := ih _ h.2 i (by simpa using hi)
      rwa [Nat.succ_add, ← Nat.add_succ] at this

/-- The places of the bits, as a list. -/
def bits (m : ℕ) : List ℕ := (List.range m).filter fun b ↦ m.testBit b

theorem mem_bits {m b : ℕ} : b ∈ bits m ↔ m.testBit b = true := by
  simp only [bits, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  exact lt_of_testBit

theorem sum_bits {B : Type*} [AddCommGroup B] (g : ℕ → B) (m : ℕ) :
    ((bits m).map g).sum = bsum g m := by
  rw [bits, bsum, ← ExtCertificateC.sum_map_range']
  induction List.range m with
  | nil => rfl
  | cons a l ih => by_cases h : m.testBit a = true <;> simp [h, ih]

/-! ### Monomials -/

/-- The degree of a monomial. -/
def edeg : Exps → ℕ
  | (a, b, c, d) => a + 3 * b + 7 * c + 15 * d

/-- The monomial as a function. -/
noncomputable def efun : Exps → (ℕ →₀ ℕ)
  | (a, b, c, d) => .single 0 a + .single 1 b + .single 2 c + .single 3 d

theorem efun_ne {e : Exps} {i : ℕ} (h : efun e i ≠ 0) : i < 4 := by
  obtain ⟨a, b, c, d⟩ := e
  by_contra hi
  apply h
  simp only [efun, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem code_efun (e : Exps) : ExtCheck.code (efun e) = ecode e := by
  obtain ⟨a, b, c, d⟩ := e
  simp [ExtCheck.code, efun, ecode]

theorem good_ecode (e : Exps) : Good (ecode e) := code_efun e ▸ good_code fun _ ↦ efun_ne

theorem expo_ecode (e : Exps) : expo (ecode e) = efun e := by
  rw [← code_efun, expo_code fun _ ↦ efun_ne]

theorem ecode_injective : Function.Injective ecode := fun e e' h ↦ by
  have h1 : efun e = efun e' := by rw [← expo_ecode, h, expo_ecode]
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨a', b', c', d'⟩ := e'
  have h2 (i : ℕ) := DFunLike.congr_fun h1 i
  have i0 := h2 0
  have i1 := h2 1
  have i2 := h2 2
  have i3 := h2 3
  simp [efun] at i0 i1 i2 i3
  simp [i0, i1, i2, i3]

theorem weight_efun (e : Exps) : Finsupp.weight wt (efun e) = edeg e := by
  obtain ⟨a, b, c, d⟩ := e
  simp only [efun, map_add, Finsupp.weight_single, wt, edeg, smul_eq_mul]
  ring

theorem wcode_ecode (e : Exps) : wcode (ecode e) = eweight e := by
  rw [← code_efun, ExtCertificateC.wcode_code fun _ ↦ efun_ne,
    ExtCertificateC.mwt_eq_four fun _ ↦ efun_ne]
  obtain ⟨a, b, c, d⟩ := e
  simp [efun, eweight]

theorem φ_ecode (e : Exps) :
    φ (ecode e) = ξ 1 ^ e.1 * ξ 2 ^ e.2.1 * ξ 3 ^ e.2.2.1 * ξ 4 ^ e.2.2.2 := by
  obtain ⟨a, b, c, d⟩ := e
  have g (n : ℕ) (hn : n ≤ 4) (r : ℕ) : Good (var n ^ r) := (good_var hn).pow r
  change φ (var 1 ^ a * var 2 ^ b * var 3 ^ c * var 4 ^ d) = _
  rw [φ_mul (((g 1 (by omega) a).mul (g 2 (by omega) b)).mul (g 3 (by omega) c)) (g 4 le_rfl d),
    φ_mul ((g 1 (by omega) a).mul (g 2 (by omega) b)) (g 3 (by omega) c),
    φ_mul (g 1 (by omega) a) (g 2 (by omega) b), φ_pow (good_var (by omega)),
    φ_pow (good_var (by omega)), φ_pow (good_var (by omega)), φ_pow (good_var (by omega)),
    φ_var (by omega), φ_var (by omega), φ_var (by omega), φ_var (by omega)]

/-- A slot and a degree determine the monomial. -/
theorem exps_slot {e : Exps} (h : edeg e ≤ 30) : exps (edeg e) (slot e) = e := by
  obtain ⟨a, b, c, d⟩ := e
  simp only [exps, slot, edeg, sdeg, Nat.add_eq, Nat.mul_eq, Prod.mk.injEq] at h ⊢
  have h1 : (b + (11 * c + 55 * d)) % 11 = b := by omega
  have h2 : (b + (11 * c + 55 * d)) / 11 % 5 = c := by
    rw [show (b + (11 * c + 55 * d)) / 11 = c + 5 * d by omega]
    omega
  have h3 : (b + (11 * c + 55 * d)) / 55 = d := by omega
  rw [h1, h2, h3]
  omega

theorem slot_lt {e : Exps} (h : edeg e ≤ 30) : slot e < 165 := by
  obtain ⟨a, b, c, d⟩ := e
  simp only [slot, edeg, Nat.add_eq, Nat.mul_eq] at h ⊢
  omega

theorem edeg_exps {u p : ℕ} (h : sdeg p ≤ u) : edeg (exps u p) = u := by
  simp only [exps, edeg, sdeg] at h ⊢
  omega

theorem exps_inj {u p u' p' : ℕ} (h : sdeg p ≤ u) (h' : sdeg p' ≤ u')
    (e : exps u p = exps u' p') : u = u' ∧ p = p' := by
  refine ⟨by rw [← edeg_exps h, e, edeg_exps h'], ?_⟩
  simp only [exps, Prod.mk.injEq] at e
  omega

/-! ### Coproducts -/

/-- The degree of the second factor of a bit of a coproduct. -/
def vd (b : ℕ) : ℕ := b / 165 % 31

/-- The first factor of a bit of a coproduct in degree `n`. -/
def fac₁ (n b : ℕ) : Exps := exps (n - vd b) (b % 165)

/-- The second factor. -/
def fac₂ (b : ℕ) : Exps := exps (vd b) (b / 5115)

/-- The tensor of a bit. -/
noncomputable def tens (n b : ℕ) : DualSteenrod ⊗[ZMod 2] DualSteenrod :=
  φ (ecode (fac₁ n b)) ⊗ₜ φ (ecode (fac₂ b))

/-- The bit `b` stands for a tensor of degree `n`. -/
def OkBit (n b : ℕ) : Prop := vd b ≤ n ∧ sdeg (b % 165) ≤ n - vd b ∧ sdeg (b / 5115) ≤ vd b

/-- All bits stand for tensors of degree `n`. -/
def Ok (n X : ℕ) : Prop := ∀ b, X.testBit b = true → OkBit n b

/-- The shift that multiplies with `r ⊗ s`. -/
def shiftOf (x : Exps × Exps) : ℕ := slot x.1 + 165 * (edeg x.2 + 31 * slot x.2)

theorem digits {p u : ℕ} (h : sdeg p ≤ u) {b c d w : ℕ} (hw : 3 * b + 7 * c + 15 * d ≤ w)
    (hu : u + w ≤ 30) : p + (b + 11 * c + 55 * d) < 165 ∧
      (p + (b + 11 * c + 55 * d)) % 11 = p % 11 + b ∧
      (p + (b + 11 * c + 55 * d)) / 11 % 5 = p / 11 % 5 + c ∧
      (p + (b + 11 * c + 55 * d)) / 55 = p / 55 + d := by
  unfold sdeg at h
  have e1 : p / 11 = p / 11 % 5 + 5 * (p / 55) := by omega
  have e2 : (p + (b + 11 * c + 55 * d)) / 11 = p / 11 % 5 + c + 5 * (p / 55 + d) := by omega
  have e3 : p / 11 % 5 + c < 5 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [e2]
    omega
  · rw [show 55 = 11 * 5 from rfl, ← Nat.div_div_eq_div_mul, e2]
    omega

/-- The sum of exponents. -/
def eadd (e e' : Exps) : Exps :=
  (e.1 + e'.1, e.2.1 + e'.2.1, e.2.2.1 + e'.2.2.1, e.2.2.2 + e'.2.2.2)

theorem φ_eadd (e e' : Exps) : φ (ecode (eadd e e')) = φ (ecode e) * φ (ecode e') := by
  rw [φ_ecode, φ_ecode, φ_ecode]
  simp only [eadd, pow_add]
  ring

theorem exps_add {p u : ℕ} (h : sdeg p ≤ u) (r : Exps) (hu : u + edeg r ≤ 30) :
    p + slot r < 165 ∧ sdeg (p + slot r) ≤ u + edeg r ∧
      exps (u + edeg r) (p + slot r) = eadd (exps u p) r := by
  obtain ⟨a, b, c, d⟩ := r
  obtain ⟨h1, h2, h3, h4⟩ := digits h (b := b) (c := c) (d := d) (w := edeg (a, b, c, d))
    (by simp only [edeg]; omega) hu
  have e : slot (a, b, c, d) = b + 11 * c + 55 * d := by simp [slot, add_assoc]
  rw [e]
  refine ⟨h1, ?_, ?_⟩
  · unfold sdeg at h ⊢
    rw [h2, h3, h4]
    simp only [edeg]
    omega
  · simp only [exps, eadd, h2, h3, h4, sdeg] at h ⊢
    simp only [edeg, Prod.mk.injEq, and_true]
    omega

/-- **A shift multiplies with a tensor of monomials.** -/
theorem tens_shift {n b : ℕ} (hb : OkBit n b) (x : Exps × Exps)
    (hn : n + (edeg x.1 + edeg x.2) ≤ 30) : OkBit (n + (edeg x.1 + edeg x.2)) (b + shiftOf x) ∧
      tens (n + (edeg x.1 + edeg x.2)) (b + shiftOf x) =
        tens n b * (φ (ecode x.1) ⊗ₜ φ (ecode x.2)) := by
  obtain ⟨r, s⟩ := x
  obtain ⟨h0, h1, h2⟩ := hb
  simp only at hn ⊢
  obtain ⟨a1, a2, a3⟩ := exps_add h1 r (by omega)
  obtain ⟨b1, b2, b3⟩ := exps_add h2 s (by omega)
  have hv : vd b < 31 := Nat.mod_lt _ (by norm_num)
  have e1 : (b + shiftOf (r, s)) % 165 = b % 165 + slot r := by simp only [shiftOf]; omega
  have e2 : vd (b + shiftOf (r, s)) = vd b + edeg s := by
    simp only [shiftOf, vd] at hv h0 hn ⊢; omega
  have e3 : (b + shiftOf (r, s)) / 5115 = b / 5115 + slot s := by
    simp only [shiftOf, vd] at hv h0 hn ⊢; omega
  have e4 : n + (edeg r + edeg s) - (vd b + edeg s) = n - vd b + edeg r := by omega
  refine ⟨⟨by rw [e2]; omega, by rw [e1, e2, e4]; exact a2, by rw [e2, e3]; exact b2⟩, ?_⟩
  rw [tens, tens, fac₁, fac₂, fac₁, fac₂, e1, e2, e3, e4, a3, b3, φ_eadd, φ_eadd,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- Multiplication by a sum of tensors of degree `w`. -/
theorem mulXi_spec {n X w : ℕ} (hX : Ok n X) (l : List (Exps × Exps))
    (hl : ∀ x ∈ l, edeg x.1 + edeg x.2 = w) (hn : n + w ≤ 30) :
    Ok (n + w) (mulXi X (l.map shiftOf)) ∧ bsum (tens (n + w)) (mulXi X (l.map shiftOf)) =
      bsum (tens n) X * (l.map fun x ↦ φ (ecode x.1) ⊗ₜ[ZMod 2] φ (ecode x.2)).sum := by
  induction l with
  | nil => exact ⟨fun b hb ↦ by simp [mulXi] at hb, by simp [mulXi]⟩
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    obtain rfl := hl x List.mem_cons_self
    have key (b : ℕ) (hb : X.testBit b = true) := tens_shift (hX b hb) x hn
    rw [List.map_cons, mulXi]
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · change (X <<< shiftOf x ^^^ _).testBit b = true at hb
      rw [Nat.testBit_xor] at hb
      by_cases h : (mulXi X (l.map shiftOf)).testBit b = true
      · exact ih1 b h
      · rw [Bool.eq_false_iff.2 h, Bool.xor_false, Nat.testBit_shiftLeft, Bool.and_eq_true,
          decide_eq_true_eq] at hb
        have := (key _ hb.2).1
        rwa [Nat.sub_add_cancel hb.1] at this
    · rw [bsum_xor, ih2, bsum_shiftLeft, List.map_cons, List.sum_cons, mul_add]
      congr 1
      rw [bsum_congr fun b hb ↦ (key b hb).2, bsum, bsum, sum_mul]
      exact sum_congr rfl fun b _ ↦ by split_ifs <;> simp

/-- Multiplication by a power. -/
theorem mulPow_spec {w : ℕ} (l : List (Exps × Exps)) (hl : ∀ x ∈ l, edeg x.1 + edeg x.2 = w)
    {y : DualSteenrod ⊗[ZMod 2] DualSteenrod}
    (hy : (l.map fun x ↦ φ (ecode x.1) ⊗ₜ[ZMod 2] φ (ecode x.2)).sum = y) {n X : ℕ} (hX : Ok n X)
    (r : ℕ) (hn : n + w * r ≤ 30) : Ok (n + w * r) (mulPow (l.map shiftOf) X r) ∧
      bsum (tens (n + w * r)) (mulPow (l.map shiftOf) X r) = bsum (tens n) X * y ^ r := by
  induction r with
  | zero => exact ⟨hX, by simp [mulPow]⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (by rw [Nat.mul_succ] at hn; omega)
    obtain ⟨h3, h4⟩ := mulXi_spec h1 l hl (by rw [Nat.mul_succ] at hn; omega)
    rw [h2, hy, mul_assoc, ← pow_succ] at h4
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨h3, h4⟩

/-- **`cop e` is the coproduct of the monomial `e`.** -/
theorem cop_spec {e : Exps} (he : edeg e ≤ 30) : Ok (edeg e) (cop e) ∧
    bsum (tens (edeg e)) (cop e) = comulAlg (φ (ecode e)) := by
  obtain ⟨a, b, c, d⟩ := e
  have hc (n : ℕ) : comulAlg (ξ n) = comulξ n := comulAlg_ξ n
  have h0 : Ok 0 1 := fun b hb ↦ by
    have : b = 0 := by have := lt_of_testBit hb; omega
    subst this
    exact ⟨by decide, by decide, by decide⟩
  have t0 : bsum (tens 0) 1 = 1 := by
    rw [bsum_one, tens, φ_ecode, φ_ecode, Algebra.TensorProduct.one_def]
    simp [fac₁, fac₂, exps, vd, sdeg]
  have hz : ξ 0 = 1 := rfl
  simp only [edeg] at he
  obtain ⟨a1, a2⟩ := mulPow_spec (w := 15) (y := comulAlg (ξ 4))
    [((0, 0, 0, 1), (0, 0, 0, 0)), ((0, 0, 2, 0), (1, 0, 0, 0)), ((0, 4, 0, 0), (0, 1, 0, 0)),
      ((8, 0, 0, 0), (0, 0, 1, 0)), ((0, 0, 0, 0), (0, 0, 0, 1))] (by decide)
    (by simp [hc, comulξ_eq, sum_range_succ, φ_ecode, hz, add_assoc]) h0 d (by omega)
  obtain ⟨b1, b2⟩ := mulPow_spec (w := 7) (y := comulAlg (ξ 3))
    [((0, 0, 1, 0), (0, 0, 0, 0)), ((0, 2, 0, 0), (1, 0, 0, 0)), ((4, 0, 0, 0), (0, 1, 0, 0)),
      ((0, 0, 0, 0), (0, 0, 1, 0))] (by decide)
    (by simp [hc, comulξ_eq, sum_range_succ, φ_ecode, hz, add_assoc]) a1 c (by omega)
  obtain ⟨c1, c2⟩ := mulPow_spec (w := 3) (y := comulAlg (ξ 2))
    [((0, 1, 0, 0), (0, 0, 0, 0)), ((2, 0, 0, 0), (1, 0, 0, 0)), ((0, 0, 0, 0), (0, 1, 0, 0))]
    (by decide) (by simp [hc, comulξ_eq, sum_range_succ, φ_ecode, hz, add_assoc]) b1 b (by omega)
  obtain ⟨d1, d2⟩ := mulPow_spec (w := 1) (y := comulAlg (ξ 1))
    [((1, 0, 0, 0), (0, 0, 0, 0)), ((0, 0, 0, 0), (1, 0, 0, 0))]
    (by decide) (by simp [hc, comulξ_eq, sum_range_succ, φ_ecode, hz]) c1 a (by omega)
  have e : 0 + 15 * d + 7 * c + 3 * b + 1 * a = edeg (a, b, c, d) := by simp only [edeg]; ring
  rw [e] at d1 d2
  refine ⟨d1, d2.trans ?_⟩
  rw [c2, b2, a2, t0, φ_ecode]
  simp only [map_mul, map_pow]
  ring

end AtlasOfSpheres.BitCheck
