import AtlasOfSpheres.Theory.Conditional.TwoPrimary98
import AtlasOfSpheres.Theory.Conditional.TopCellModel

/-!
# Conditional: the stem 104 at 2 is one of five groups

*Conditional.* The 2-primary part of the stem $`104` is $`(\mathbb{Z}/2)^n \oplus (\mathbb{Z}/4)^j`
with $`n + 2j = 6` and $`j \leq 1`, or $`n + 2j = 7` and $`j \leq 2`, if the hypotheses below hold.
They are not proved in Lean, so nothing here proves the stem.

The table leaves one differential open, on a class in $`(104, 9)`. It can only be a $`d_6` onto the
class in $`(103, 15)`, since the image of $`J` survives. *The theorem holds in both cases.* The steps:

* All classes that are left but those in the filtrations $`9` and $`10` come from the top cell of
  $`S/2`, so they detect elements of order $`2` (`TopCellTable.card_multiples_le`). So $`2\pi` has
  at most two elements in the first case, and at most four in the second.
* `TopCellTable.Lifts.two_nsmul_of_mem`: *all of $`F^{11}` is killed by $`2`.*
* The class in $`(104, 10)` does not detect a double, since its image in $`S/2` is not hit. So
  $`2\pi \subseteq F^{11}`, and $`4\pi = 0` (`Stem104Two.four_nsmul`).

## Generality

The two lemmas on `TopCellTable.Lifts` hold for any stem; the rest is this stem only.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

/-! ## Two lemmas on the top cell -/

namespace TopCellTable.Lifts

variable {T : TopCellTable} {G : Type*} [AddCommGroup G] (H : T.Lifts G)

/-- A filtration without a permanent line. -/
lemma stage_succ (h : T.Sound) {s : ℤ} (hs : (s, Fate.permanent) ∉ T.rows) :
    (filtration H.finite_S).stage s = (filtration H.finite_S).stage (s + 1) :=
  (filtration H.finite_S).stage_eq (by lia) fun t h1 h2 ↦ by
    obtain rfl : t = s := by lia
    rw [card_gr h H, List.count_eq_zero.2 hs, pow_zero]

/-- *A part of the filtration that is killed by $`2`*: from $`a` on all permanent lines are in the
listed filtrations. -/
theorem two_nsmul_of_mem (h : T.Sound) {a : ℤ}
    (ha : ∀ x ∈ T.rows, x.2 = .permanent → a ≤ x.1 → x.1 ∈ T.lifts) :
    ∀ y ∈ (filtration H.finite_S).stage a, 2 • y = 0 := by
  have key : ∀ k : ℕ, ∀ s : ℤ, a ≤ s → 200 ≤ s + k →
      ∀ y ∈ (filtration H.finite_S).stage s, 2 • y = 0 := by
    intro k
    induction k with
    | zero =>
      intro s _ hs y hy
      have h1 := (filtration H.finite_S).antitone (by simpa using hs : (200 : ℤ) ≤ s) hy
      rw [stage_200 h H, AddSubgroup.mem_bot] at h1
      rw [h1, nsmul_zero]
    | succ k ih =>
      intro s has hs y hy
      by_cases h1 : (s, Fate.permanent) ∈ T.rows
      · obtain ⟨x, hx⟩ := H.lifts s (ha _ h1 rfl has) y hy
        have h2 := ih (s + 1) (by lia) (by push_cast at hs; lia) _ hx
        rwa [nsmul_sub, H.two_q, sub_zero] at h2
      · exact ih (s + 1) (by lia) (by push_cast at hs; lia) y (H.stage_succ h h1 ▸ hy)
  exact key (200 - a).toNat a le_rfl (by lia)

/-- *The double of an element is that of one in the filtration $`b`*, if below $`b` all permanent
lines are in the listed filtrations. -/
theorem exists_two_nsmul_eq (h : T.Sound) {b : ℕ}
    (hb : ∀ x ∈ T.rows, x.2 = .permanent → x.1 < b → x.1 ∈ T.lifts) (y : H.S.Group) :
    ∃ z ∈ (filtration H.finite_S).stage b, 2 • z = 2 • y := by
  have key : ∀ k : ℕ, k ≤ b → ∃ z ∈ (filtration H.finite_S).stage k, 2 • z = 2 • y := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨y, by rw [Nat.cast_zero, (filtration H.finite_S).stage_zero]; trivial, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz, hz'⟩ := ih (by lia)
      push_cast
      by_cases h1 : ((k : ℤ), Fate.permanent) ∈ T.rows
      · obtain ⟨x, hx⟩ := H.lifts k (hb _ h1 rfl (by simpa using hk)) z hz
        exact ⟨_, hx, by rw [nsmul_sub, H.two_q, sub_zero, hz']⟩
      · exact ⟨z, H.stage_succ h h1 ▸ hz, hz'⟩
  exact key b le_rfl

end TopCellTable.Lifts

/-! ## The lists -/

/-- *The first case*: the open class supports a $`d_6`. The line (9, supports 6) says this; all
others are lines of the table. That `doubles` is empty says nothing: `Lifts` does not use this
list. -/
def table104Six : TopCellTable where
  stem := 104
  rows := [(4, .supports 2), (5, .supports 2), (6, .permanent), (8, .supports 2), (9, .supports 6),
    (9, .supports 2), (10, .permanent), (11, .hit 2), (11, .hit 4), (12, .hit 2), (12, .hit 4),
    (12, .supports 2), (13, .hit 3), (13, .permanent), (14, .hit 3), (16, .permanent),
    (17, .hit 2), (17, .permanent), (18, .hit 2), (18, .hit 3), (18, .supports 2), (19, .hit 3),
    (19, .hit 6), (20, .hit 3), (21, .hit 2), (21, .supports 2), (22, .hit 2), (22, .supports 4),
    (24, .supports 2), (25, .hit 2), (25, .supports 2), (26, .supports 3), (26, .supports 3),
    (27, .hit 3), (28, .hit 2), (28, .supports 2), (29, .supports 2), (31, .hit 4),
    (34, .supports 4), (34, .supports 2), (35, .hit 2), (36, .hit 2), (37, .hit 2),
    (37, .supports 4), (40, .hit 4), (42, .hit 3), (43, .supports 2), (44, .supports 2),
    (45, .supports 4), (50, .hit 2), (51, .permanent)]
  lifts := [6, 13, 16, 17, 51]
  doubles := []

/-- *The second case*: the open class is permanent. -/
def table104Permanent : TopCellTable where
  stem := 104
  rows := [(4, .supports 2), (5, .supports 2), (6, .permanent), (8, .supports 2), (9, .permanent),
    (9, .supports 2), (10, .permanent), (11, .hit 2), (11, .hit 4), (12, .hit 2), (12, .hit 4),
    (12, .supports 2), (13, .hit 3), (13, .permanent), (14, .hit 3), (16, .permanent),
    (17, .hit 2), (17, .permanent), (18, .hit 2), (18, .hit 3), (18, .supports 2), (19, .hit 3),
    (19, .hit 6), (20, .hit 3), (21, .hit 2), (21, .supports 2), (22, .hit 2), (22, .supports 4),
    (24, .supports 2), (25, .hit 2), (25, .supports 2), (26, .supports 3), (26, .supports 3),
    (27, .hit 3), (28, .hit 2), (28, .supports 2), (29, .supports 2), (31, .hit 4),
    (34, .supports 4), (34, .supports 2), (35, .hit 2), (36, .hit 2), (37, .hit 2),
    (37, .supports 4), (40, .hit 4), (42, .hit 3), (43, .supports 2), (44, .supports 2),
    (45, .supports 4), (50, .hit 2), (51, .permanent)]
  lifts := [6, 13, 16, 17, 51]
  doubles := []

/-- *The hypotheses for the stem $`104` at $`2`.* -/
structure Stem104Two (G : Type*) [AddCommGroup G] where
  /-- The lists. -/
  T : TopCellTable
  /-- *They are those of one of the two cases* (table). -/
  cases : T = table104Six ∨ T = table104Permanent
  /-- *They are right* (standard; table). -/
  lifts : T.Lifts G
  /-- *The class in the filtration $`10` does not detect a double* (table): its image in $`S/2` is
  not hit. -/
  ten : ∀ y, 2 • y ∈ (filtration lifts.finite_S).stage 10 →
    2 • y ∈ (filtration lifts.finite_S).stage 11

namespace Stem104Two

variable {G : Type*} [AddCommGroup G] (H : Stem104Two G)

/-- What the two lists have in common. -/
lemma checks : H.T.Sound ∧
    (∀ x ∈ H.T.rows, x.2 = .permanent → 11 ≤ x.1 → x.1 ∈ H.T.lifts) ∧
    (∀ x ∈ H.T.rows, x.2 = .permanent → x.1 < (9 : ℕ) → x.1 ∈ H.T.lifts) ∧
    ((H.T.permanents = 6 ∧ H.T.permanents = H.T.lifted + 1) ∨
      (H.T.permanents = 7 ∧ H.T.permanents = H.T.lifted + 2)) := by
  rcases H.cases with h | h <;> rw [h] <;> decide +kernel

/-- *The stem is killed by $`4`.* -/
theorem four_nsmul (x : H.lifts.S.Group) : 2 ^ 2 • x = 0 := by
  obtain ⟨h, h1, h2, -⟩ := H.checks
  obtain ⟨z, hz, hz'⟩ := H.lifts.exists_two_nsmul_eq h h2 x
  have h3 := H.lifts.two_nsmul_of_mem h h1 _ (H.ten z (H.lifts.raises 9 z hz))
  rwa [hz', ← mul_nsmul'] at h3

include H in
/-- *The group*, if the hypotheses hold. -/
theorem exists_nonempty_addEquiv : ∃ n j : ℕ, (n + 2 * j = 6 ∧ j ≤ 1 ∨ n + 2 * j = 7 ∧ j ≤ 2) ∧
    Nonempty (G ≃+ (Fin n → ZMod 2) × (Fin j → ZMod 4)) := by
  obtain ⟨h, -, -, h3⟩ := H.checks
  have hc := TopCellTable.card_eq h H.lifts
  have : Finite H.lifts.S.Group := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (hc ▸ AddSubgroup.card_addSubgroup_dvd_card (multiples H.lifts.S.Group 2))
  have key : ∀ N m : ℕ, 2 * m ≤ N → H.T.permanents = N → H.T.permanents = H.T.lifted + m →
      j ≤ m ∧ Nonempty (G ≃+ (Fin (N - 2 * j) → ZMod 2) × (Fin j → ZMod 4)) := fun N m hN h4 h5 ↦ by
    have hjm : j ≤ m := (Nat.pow_le_pow_iff_right (by norm_num)).1
      (hj ▸ TopCellTable.card_multiples_le h h5 H.lifts)
    exact ⟨hjm, (nonempty_addEquiv_of_two_layers (p := 2) (n := N - 2 * j) (k := j)
      (by rw [hc, h4]; congr 1; lia) H.four_nsmul hj).map H.lifts.equiv.symm.trans⟩
  rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · obtain ⟨h6, h7⟩ := key 6 1 (by lia) h4 h5
    exact ⟨_, j, .inl ⟨by lia, h6⟩, h7⟩
  · obtain ⟨h6, h7⟩ := key 7 2 (by lia) h4 h5
    exact ⟨_, j, .inr ⟨by lia, h6⟩, h7⟩

end Stem104Two

/-- *Conditional: the 2-primary part of the stem $`104` is one of five groups*,
$`(\mathbb{Z}/2)^n \oplus (\mathbb{Z}/4)^j` with $`n + 2j = 6` and $`j \leq 1`, or $`n + 2j = 7` and
$`j \leq 2`, if the hypotheses `Stem104Two` hold. -/
theorem twoPrimary_stableStem_104 (H : Stem104Two (TwoPrimaryStem 104)) :
    ∃ n j : ℕ, (n + 2 * j = 6 ∧ j ≤ 1 ∨ n + 2 * j = 7 ∧ j ≤ 2) ∧
      Nonempty (TwoPrimaryStem 104 ≃+ (Fin n → ZMod 2) × (Fin j → ZMod 4)) :=
  H.exists_nonempty_addEquiv

/-! ## The models -/

/-- *A model for the stem $`104`* from chains that fit one of the lists. -/
lemma nonempty_stem104Two {T : TopCellTable} (hT : T = table104Six ∨ T = table104Permanent)
    {cs : List (List ℤ × ℤ)} (h : T.ChainsFit cs)
    (h10 : ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)),
      2 ^ below cs[c].1 10 ∣ (2 • a).val → 2 ^ below cs[c].1 11 ∣ (2 • a).val) :
    Nonempty (Stem104Two (Model cs)) :=
  ⟨{ T := T
     cases := hT
     lifts := (TopCellTable.modelHypotheses h).toLifts
     ten := fun (y : Model cs) hy ↦ (h.stage_iff T.stem).2 (h.mem_filt.2 fun c ↦
       h10 c (y c) (h.mem_filt.1 ((h.stage_iff T.stem).1 hy) c)) }⟩

/-- The chains of the five models: two for the first case, three for the second. -/
def modelChains104 : Fin 5 → List (List ℤ × ℤ) :=
  ![[([6], 0), ([10], 0), ([13], 0), ([16], 0), ([17], 0), ([51], 0)],
    [([10, 13], 0), ([6], 0), ([16], 0), ([17], 0), ([51], 0)],
    [([6], 0), ([9], 0), ([10], 0), ([13], 0), ([16], 0), ([17], 0), ([51], 0)],
    [([10, 13], 0), ([6], 0), ([9], 0), ([16], 0), ([17], 0), ([51], 0)],
    [([10, 13], 0), ([9, 16], 0), ([6], 0), ([17], 0), ([51], 0)]]

/-- *The hypotheses for the stem $`104` do not contradict each other, and do not decide between the
five groups*: for each group there is a model. The models are not the Adams spectral sequence. -/
theorem exists_model_stem104Two (i : Fin 5) : Nonempty (Stem104Two (Model (modelChains104 i))) := by
  fin_cases i
  · exact nonempty_stem104Two (.inl rfl) (by decide +kernel) (by decide +kernel)
  · exact nonempty_stem104Two (.inl rfl) (by decide +kernel) (by decide +kernel)
  · exact nonempty_stem104Two (.inr rfl) (by decide +kernel) (by decide +kernel)
  · exact nonempty_stem104Two (.inr rfl) (by decide +kernel) (by decide +kernel)
  · exact nonempty_stem104Two (.inr rfl) (by decide +kernel) (by decide +kernel)

end AtlasOfSpheres.Conditional
