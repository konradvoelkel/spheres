import AtlasOfSpheres.Theory.Conditional.OneExtension
import AtlasOfSpheres.Theory.Conditional.TwoPrimary94

/-!
# Conditional: the stem 98 at 2 is one of two groups

*Conditional.* The 2-primary part of the stem $`98` is $`(\mathbb{Z}/2)^6` or
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`, if the hypotheses below hold. They are not proved in Lean,
so nothing here proves the stem. They do not decide between the two groups: `TwoPrimary98Model.lean`
has a model for each.

Six classes are left, in the filtrations $`6, 8, 11, 14, 14, 50`. All but $`h_2x_{95,7}`, in
filtration $`8`, detect an element of order $`2`. So the elements of order $`2` are at least
$`2^5`, and $`2\pi` has at most two elements.

* `Stem98Two.card_eq`: the order is $`2^6`.
* `Stem98Two.two_nsmul_of_14`: the elements of filtration $`14` have order $`2`.
* `Stem98Two.card_multiples_le`: $`|2\pi| \leq 2`.

## Generality

Only this stem.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The table -/

/-- The lines of the stem $`98`. -/
def rows98 : List Row :=
  [(6, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2), (9, .supports 3),
    (10, .hit 3), (10, .supports 3), (11, .permanent), (11, .supports 6), (12, .hit 3),
    (12, .supports 2), (13, .supports 2), (14, .permanent), (14, .permanent), (14, .supports 2),
    (15, .hit 8), (18, .supports 2), (19, .hit 7), (21, .supports 2), (22, .hit 2),
    (22, .supports 4), (24, .supports 2), (25, .hit 2), (25, .supports 2), (25, .supports 4),
    (26, .hit 2), (26, .supports 2), (27, .hit 3), (28, .hit 3), (31, .hit 4), (34, .supports 4),
    (37, .supports 2), (40, .hit 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .supports 2), (50, .permanent)]

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`98` at $`2`.* -/
structure Stem98Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`98`. -/
  S : ConvergingStem 98
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (98, s)) =
    2 ^ rows98.countP (·.1 = s)
  /-- The differentials out of the stem (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s,
    Nat.card (StemSpectralSequence.diff S.E r (98, s) (97, s + r)).range =
      2 ^ rows98.count (s, .supports r)
  /-- The differentials into the stem, but for the open one: a $`d_r` from $`(99, 7)` with
  $`r \geq 7` (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 7 ∧ 7 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (99, s - r) (98, s)).range =
      2 ^ rows98.count (s, .hit r)
  /-- *$`d_8(M_1h_2) = h_0^3h_3x_{91,11}`*, and no other $`d_r` with $`r \geq 7` leaves
  $`(99, 7)`. -/
  seven : ∀ r (hr : 2 ≤ r) s, s - r = 7 → 7 ≤ r →
    Nat.card (StemSpectralSequence.diff S.E r (99, s - r) (98, s)).range =
      2 ^ rows98.count (s, .hit r)
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`99`. -/
  M : ConvergingStem 99
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M S 0
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q.hom x = 0
  /-- *In the filtrations $`6`, $`11` and $`50` what is left comes from $`S/2`* (table: rows with
  jump $`0`). -/
  lines : ∀ s ∈ [(6 : ℤ), 11, 50], ∀ b ∈ permanentCycles S.E (98, s + 0),
    ∃ a ∈ permanentCycles M.E (99, s), b - q.page s a ∈ boundaries S.E (98, s + 0)
  /-- An element of $`S/2`. -/
  v : M.Group
  /-- The class $`x_{98,14}`. -/
  f : (S.E.page 2 le_rfl).X (98, 14)
  /-- It detects the image of `v` (table: a row with jump $`0`). -/
  detects_f : DetectsAt 14 f (q.hom v)
  /-- An element of $`S/2`. -/
  w : M.Group
  /-- The class $`e_0gA`. -/
  g : (S.E.page 2 le_rfl).X (98, 14)
  /-- It detects the image of `w` (table: a row with a jump of at most $`7`). -/
  detects_g : DetectsAt 14 g (q.hom w)
  /-- *What is left in filtration $`14`* is spanned by these two classes (table). -/
  span : ∀ b ∈ permanentCycles S.E (98, 14), ∃ k l : ℕ,
    b - (k • f + l • g) ∈ boundaries S.E (98, 14)

/-! ## The order -/

namespace Stem98Two

variable {G : Type*} [AddCommGroup G] (H : Stem98Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- *The table with the open differential filled in.* -/
theorem hasRows : HasRows H.S.E 98 rows98 where
  card_two := H.card_two
  card_out := H.card_out
  card_in r hr s := by
    by_cases h : s - r = 7 ∧ 7 ≤ r
    · exact H.seven r hr s h.1 h.2
    · exact H.card_in r hr s h

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows98.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.hasRows.finite) s

/-- Filtrations without a permanent line. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ rows98, x.2 = .permanent → x.1 < a ∨ b ≤ x.1) : H.F.stage a = H.F.stage b :=
  H.F.stage_eq hab fun s h1 h2 ↦ by
    rw [H.card_gr, List.count_eq_zero.2, pow_zero]
    intro hm
    have := h _ hm rfl
    simp only at this
    lia

/-- $`F^{51} = 0`. -/
lemma stage_51 : H.F.stage 51 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows98, x.2 = .permanent → x.1 < 51 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^6`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 6 := by
  rw [H.F.card_eq_prod (N := 51) H.stage_51]
  simp only [H.card_gr]
  decide +kernel

lemma finite : Finite H.S.Group :=
  Nat.finite_of_card_ne_zero (by rw [H.card_eq]; positivity)

/-! ## Elements of order 2 -/

/-- In three filtrations every element is an image from $`S/2`, up to the next filtration. -/
lemma exists_q {s : ℤ} (hs : s ∈ [(6 : ℤ), 11, 50]) {y : H.S.Group} (hy : y ∈ H.F.stage s) :
    ∃ w, y - H.q.hom w ∈ H.F.stage (s + 1) := by
  have hy' : y ∈ H.F.stage (s + 0) := by rwa [add_zero]
  obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy'
  obtain ⟨a, ha, hab⟩ := H.lines s hs b (mem_permanentCycles hb)
  obtain ⟨w, hw⟩ := Detects.exists_of_mem (X := H.M) (x := (99, s)) (Set.mem_singleton _) ha
  have h1 := (mem_stage_succ_iff H.finite_S (Detects.sub hb (H.q.detects hw))).2 hab
  rw [add_zero] at h1
  exact ⟨w, h1⟩

/-- *An element of filtration $`14` has order $`2`.* -/
lemma two_nsmul_of_14 {y : H.S.Group} (hy : y ∈ H.F.stage 14) : 2 • y = 0 := by
  have h50 : ∀ y ∈ H.F.stage 50, 2 • y = 0 := fun y hy ↦ by
    obtain ⟨w, hw⟩ := H.exists_q (by simp) hy
    rw [show (50 + 1 : ℤ) = 51 from rfl, H.stage_51, AddSubgroup.mem_bot, sub_eq_zero] at hw
    rw [hw, H.two_q]
  obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy
  obtain ⟨k, l, hab⟩ := H.span b (mem_permanentCycles hb)
  have h1 : DetectsAt (X := H.S) 14 (k • H.f + l • H.g) (k • H.q.hom H.v + l • H.q.hom H.w) :=
    Detects.add (detectsAt_nsmul H.detects_f k) (detectsAt_nsmul H.detects_g l)
  have h2 := (mem_stage_succ_iff H.finite_S (Detects.sub hb h1)).2 hab
  rw [H.stage_eq (by lia : (14 + 1 : ℤ) ≤ 50) (by decide +kernel)] at h2
  have h3 := h50 _ h2
  rwa [nsmul_sub, nsmul_add, nsmul_left_comm _ k 2, nsmul_left_comm _ l 2, H.two_q, H.two_q,
    nsmul_zero, nsmul_zero, add_zero, sub_zero] at h3

/-- *At most one element is divisible by $`2`.* -/
theorem card_multiples_le : Nat.card (multiples H.S.Group 2) ≤ 2 := by
  have hf := H.finite
  have h14 : Nat.card (killedBy H.S.Group 2 ⊓ H.F.stage 14 : AddSubgroup H.S.Group) = 2 ^ 3 := by
    rw [inf_eq_right.2 fun y hy ↦ H.two_nsmul_of_14 hy, H.F.card_step 14, H.card_gr,
      H.stage_eq (by lia : (14 + 1 : ℤ) ≤ 50) (by decide +kernel), H.F.card_step 50, H.card_gr,
      show (50 + 1 : ℤ) = 51 from rfl, H.stage_51, AddSubgroup.card_bot]
    decide +kernel
  have h := H.F.two_pow_mul_le_card (killedBy H.S.Group 2) (b := 14) (l := [6, 11]) (by decide)
    (m := 0) (fun s hs ↦ by
      have hs' : s ∈ [(6 : ℤ), 11, 50] ∧ rows98.count (s, .permanent) = 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨by simp, by decide +kernel⟩
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ H.F.stage s, y ∉ H.F.stage (s + 1) := by
        by_contra! h
        have h1 := H.F.card_step s
        rw [H.card_gr, hs'.2, le_antisymm h (H.F.antitone (by lia))] at h1
        have h2 : 0 < Nat.card (H.F.stage (s + 1)) := Nat.card_pos
        lia
      obtain ⟨w, hw⟩ := H.exists_q hs'.1 hy
      refine ⟨H.q.hom w, H.two_q w, ?_, fun h ↦ hy' ?_⟩
      · simpa using sub_mem hy (H.F.antitone (by lia : s ≤ s + 1) hw)
      · simpa using add_mem hw h) (by decide)
  rw [H.F.stage_zero, inf_top_eq, h14] at h
  have h3 := StemSpectralSequence.card_ker_mul_card_range (nsmulAddMonoidHom (α := H.S.Group) 2)
  have h4 : Nat.card (killedBy H.S.Group 2) * Nat.card (multiples H.S.Group 2) = 2 ^ 6 :=
    h3.trans H.card_eq
  simp only [List.length_cons, List.length_nil] at h
  by_contra! h5
  have h6 := Nat.mul_le_mul h (Nat.succ_le_of_lt h5)
  rw [h4] at h6
  revert h6
  decide

/-- *One of two groups*, if the hypotheses hold. -/
theorem nonempty_addEquiv_or :
    Nonempty (G ≃+ (Fin 6 → ZMod 2)) ∨ Nonempty (G ≃+ (Fin 4 → ZMod 2) × ZMod 4) :=
  (nonempty_or_of_card_multiples_le (n := 4) H.card_eq H.card_multiples_le).imp
    (·.map H.equiv.symm.trans) (·.map H.equiv.symm.trans)

end Stem98Two

/-- *Conditional: the 2-primary part of the stem $`98` is $`(\mathbb{Z}/2)^6` or
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`*, if the hypotheses `Stem98Two` hold. -/
theorem twoPrimary_stableStem_98 (H : Stem98Two (TwoPrimaryStem 98)) :
    Nonempty (TwoPrimaryStem 98 ≃+ (Fin 6 → ZMod 2)) ∨
      Nonempty (TwoPrimaryStem 98 ≃+ (Fin 4 → ZMod 2) × ZMod 4) :=
  H.nonempty_addEquiv_or

end AtlasOfSpheres.Conditional
