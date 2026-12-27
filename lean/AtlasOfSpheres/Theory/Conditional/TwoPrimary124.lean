import AtlasOfSpheres.Theory.Conditional.TwoPrimary104

/-!
# Conditional: the stem 124 at 2 is one of five groups

*Conditional.* The 2-primary part of the stem $`124` is $`(\mathbb{Z}/2)^n \oplus (\mathbb{Z}/4)^j`
with $`(n + 2j, j)` one of $`(5, 0)`, $`(5, 1)`, $`(6, 1)`, $`(6, 2)` and $`(7, 2)`, if the
hypotheses below hold. They are not proved in Lean, so nothing here proves the stem.

The table leaves seven classes in the stem. Two differentials into it are open, on the classes in
$`(125, 9)` from $`d_7` on and in $`(125, 11)` from $`d_5` on. Each can hit one of the classes in
the filtrations $`16`, $`19` and $`23`, so there are $`13` cases (`hits124`). *The theorem holds in
all of them.* The steps:

* All classes but those in the filtrations $`14` and $`15` come from the top cell of $`S/2`, so they
  detect elements of order $`2`, and $`2\pi` has at most four elements.
* Twice an element of $`F^{14}` lies in $`F^{16}`, where all is killed by $`2`. So $`4\pi = 0`, and
  $`2\pi` has at most as many elements as $`F^{16}`.
* If the class in $`(124, 16)` is not hit, it detects the double of an element on the class in
  $`(124, 15)`. If the class in $`(124, 19)` is not hit, it detects a double too. So $`2\pi` has at
  least two elements if one of them is left, and four if both are.

*A second theorem* has one more hypothesis, an argument of ours: the class in $`(125, 9)` hits
nothing in the stem. Then one of three groups is left, with $`(n + 2j, j)` one of $`(6, 1)`,
$`(6, 2)` and $`(7, 2)` (`twoPrimary_stableStem_124_three`).

## Generality

`TopCellTable.card_stage` holds for any stem; the rest is this stem only.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

/-- The order of a part of the filtration: $`2` to the number of permanent lines in it. -/
theorem TopCellTable.card_stage {T : TopCellTable} {G : Type*} [AddCommGroup G] (h : T.Sound)
    (H : T.Lifts G) {a : ℕ} (ha : a ≤ 200) : Nat.card ((filtration H.finite_S).stage a) =
      2 ^ T.rows.countP (fun x ↦ x.2 = .permanent ∧ ¬ x.1 < (a : ℤ)) := by
  have h1 := (filtration H.finite_S).card_eq_prod_mul ⊤ a
  have h2 : ∏ s ∈ Finset.range a, Nat.card ((filtration H.finite_S).classes ⊤ s) =
      2 ^ T.rows.countP (fun x ↦ x.2 = .permanent ∧ x.1 < (a : ℤ)) := by
    rw [← prod_count h (· < (a : ℤ)), ← Finset.prod_subset (Finset.range_subset_range.2 ha)]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [ite_eq_left (by exact_mod_cast Finset.mem_range.1 hs), FiniteFiltration.classes_top,
        AddSubgroup.card_top, card_gr h H]
    · intro s _ hs
      rw [ite_eq_right (by simpa using hs)]
  have h3 : T.permanents = T.rows.countP (fun x ↦ x.2 = .permanent ∧ x.1 < (a : ℤ)) +
      T.rows.countP (fun x ↦ x.2 = .permanent ∧ ¬ x.1 < (a : ℤ)) := by
    rw [permanents]
    generalize T.rows = L
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [List.countP_cons, ih, Bool.decide_and]
      by_cases h4 : x.2 = .permanent <;> by_cases h5 : x.1 < (a : ℤ) <;> simp [h4, h5] <;> lia
  rw [AddSubgroup.card_top, card_eq h H, top_inf_eq, h2, h3, pow_add] at h1
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h1).symm

/-- The lines of the stem $`124` in the table. -/
def rows124 : List Row :=
  [(6, .supports 5), (7, .hit 2), (7, .supports 5), (7, .supports 3), (8, .supports 2),
   (9, .supports 3), (9, .supports 3), (9, .supports 2), (10, .hit 2), (10, .hit 4),
   (10, .hit 4), (10, .permanent), (10, .supports 5), (11, .hit 2), (11, .hit 2), (11, .hit 3),
   (11, .supports 4), (11, .supports 2), (12, .hit 2), (12, .hit 2), (12, .hit 2), (12, .hit 3),
   (12, .supports 2), (13, .hit 2), (13, .hit 3), (13, .permanent), (13, .supports 3),
   (14, .hit 2), (14, .hit 2), (14, .permanent), (14, .supports 2), (14, .supports 2),
   (15, .hit 4), (15, .permanent), (15, .supports 2), (15, .supports 2), (16, .hit 2),
   (16, .hit 3), (16, .permanent), (16, .supports 3), (16, .supports 2), (17, .hit 2),
   (17, .hit 2), (17, .supports 2), (17, .supports 2), (18, .hit 2), (18, .hit 2), (19, .hit 2),
   (19, .permanent), (20, .hit 2), (20, .hit 5), (21, .hit 2), (21, .hit 2), (22, .hit 2),
   (22, .hit 3), (22, .supports 2), (22, .supports 2), (23, .hit 2), (23, .hit 2), (23, .hit 3),
   (23, .permanent), (24, .hit 2), (24, .hit 2), (25, .hit 2), (25, .supports 2),
   (25, .supports 2), (26, .hit 2), (26, .hit 3), (26, .supports 3), (26, .supports 2),
   (27, .hit 2), (27, .supports 3), (28, .hit 2), (28, .supports 2), (29, .hit 2), (29, .hit 2),
   (29, .supports 4), (30, .hit 2), (30, .hit 2), (31, .supports 2), (32, .hit 2), (32, .hit 3),
   (34, .supports 2), (35, .hit 2), (35, .hit 4), (38, .hit 2), (38, .supports 4), (39, .hit 2),
   (40, .supports 2), (41, .hit 3), (41, .supports 4), (41, .supports 2), (42, .hit 2),
   (42, .supports 2), (43, .hit 2), (43, .hit 4), (44, .hit 2), (44, .hit 3), (45, .hit 2),
   (46, .hit 2), (47, .hit 4), (50, .supports 3), (56, .hit 4), (57, .hit 2), (58, .hit 2)]

/-- *The cases*: which classes the two open differentials hit, as filtration and length. The one on
$`(125, 9)` has length $`7`, $`10` or $`14`, the one on $`(125, 11)` has length $`5`, $`8` or
$`12`. -/
def hits124 : List (List (ℤ × ℤ)) :=
  [[], [(16, 7)], [(19, 10)], [(23, 14)], [(16, 5)], [(19, 8)], [(23, 12)],
    [(16, 7), (19, 8)], [(16, 7), (23, 12)], [(19, 10), (16, 5)], [(19, 10), (23, 12)],
    [(23, 14), (16, 5)], [(23, 14), (19, 8)]]

/-- *The lists in a case*: the permanent lines that are hit are changed. That `doubles` is empty
says nothing: `Lifts` does not use this list. -/
def table124 (c : List (ℤ × ℤ)) : TopCellTable where
  stem := 124
  rows := rows124.map fun x ↦ if x.2 = .permanent then
    (x.1, (c.lookup x.1).elim .permanent .hit) else x
  lifts := [10, 13, 16, 19, 23]
  doubles := []

/-- *The hypotheses for the stem $`124` at $`2`.* -/
structure Stem124Two (G : Type*) [AddCommGroup G] where
  /-- What the open differentials hit. -/
  c : List (ℤ × ℤ)
  /-- *It is one of the cases* (table). -/
  mem : c ∈ hits124
  /-- *The lists are right* (standard; table). -/
  lifts : (table124 c).Lifts G
  /-- *Twice an element of $`F^{14}` lies in $`F^{16}`* (table). -/
  fourteen : ∀ y ∈ (filtration lifts.finite_S).stage 14,
    2 • y ∈ (filtration lifts.finite_S).stage 16
  /-- *If the class in the filtration $`16` is not hit, it detects a double* (table: the row
  from the filtration $`15` to $`16`). -/
  fifteen : c.lookup 16 = .none → ∃ y : lifts.S.Group,
    2 • y ∈ (filtration lifts.finite_S).stage 16 ∧ 2 • y ∉ (filtration lifts.finite_S).stage 17
  /-- *If the class in the filtration $`19` is not hit, it detects a double* (table: the class
  is hit by a multiplication by $`2`, whose source is not named). -/
  nineteen : c.lookup 19 = .none → ∃ y : lifts.S.Group,
    2 • y ∈ (filtration lifts.finite_S).stage 19 ∧ 2 • y ∉ (filtration lifts.finite_S).stage 20

namespace Stem124Two

/-- What the lists have in common. -/
lemma checks : ∀ c ∈ hits124, (table124 c).Sound ∧
    (∀ x ∈ (table124 c).rows, x.2 = .permanent → 16 ≤ x.1 → x.1 ∈ (table124 c).lifts) ∧
    (∀ x ∈ (table124 c).rows, x.2 = .permanent → x.1 < (14 : ℕ) → x.1 ∈ (table124 c).lifts) ∧
    (table124 c).permanents = (table124 c).lifted + 2 ∧ 5 ≤ (table124 c).permanents ∧
    (table124 c).permanents ≤ 7 ∧ (table124 c).permanents = 4 +
      (table124 c).rows.countP (fun x ↦ x.2 = .permanent ∧ ¬ x.1 < ((16 : ℕ) : ℤ)) ∧
    ((table124 c).permanents = 7 → c.lookup 16 = .none ∧ c.lookup 19 = .none) ∧
    ((table124 c).permanents = 6 → c.lookup 16 = .none ∨ c.lookup 19 = .none) := by decide +kernel

variable {G : Type*} [AddCommGroup G] (H : Stem124Two G)

/-- *All doubles lie in $`F^{16}`.* -/
lemma two_nsmul_mem (x : H.lifts.S.Group) :
    2 • x ∈ (filtration H.lifts.finite_S).stage (16 : ℕ) := by
  obtain ⟨h, -, h2, -⟩ := checks _ H.mem
  obtain ⟨z, hz, hz'⟩ := H.lifts.exists_two_nsmul_eq h h2 x
  exact hz' ▸ H.fourteen z hz

/-- *The stem is killed by $`4`.* -/
theorem four_nsmul (x : H.lifts.S.Group) : 2 ^ 2 • x = 0 := by
  obtain ⟨h, h1, -⟩ := checks _ H.mem
  have h3 := H.lifts.two_nsmul_of_mem h h1 _ (H.two_nsmul_mem x)
  rwa [← mul_nsmul'] at h3

include H in
/-- *The group*, if the hypotheses hold, with the number of classes that are left. -/
theorem exists_nonempty_addEquiv : ∃ n j : ℕ, n + 2 * j = (table124 H.c).permanents ∧
    (n + 2 * j, j) ∈ [(5, 0), (5, 1), (6, 1), (6, 2), (7, 2)] ∧
      Nonempty (G ≃+ (Fin n → ZMod 2) × (Fin j → ZMod 4)) := by
  obtain ⟨h, -, -, h3, h4, h5, h6, h7, h8⟩ := checks _ H.mem
  have hc := TopCellTable.card_eq h H.lifts
  have : Finite H.lifts.S.Group := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (hc ▸ AddSubgroup.card_addSubgroup_dvd_card (multiples H.lifts.S.Group 2))
  have hj2 : j ≤ 2 := (Nat.pow_le_pow_iff_right (by norm_num)).1
    (hj ▸ TopCellTable.card_multiples_le h h3 H.lifts)
  have hj4 : 4 + j ≤ (table124 H.c).permanents := by
    rw [h6]
    refine Nat.add_le_add_left ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 ?_) 4
    rw [← hj, ← TopCellTable.card_stage h H.lifts (by norm_num)]
    refine Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le ?_)
    rintro _ ⟨y, rfl⟩
    exact H.two_nsmul_mem y
  have hone : H.c.lookup 16 = .none ∨ H.c.lookup 19 = .none → 1 ≤ j := fun h9 ↦ by
    obtain ⟨y, hy⟩ : ∃ y : H.lifts.S.Group, 2 • y ≠ 0 := by
      obtain h9 | h9 := h9
      · exact (H.fifteen h9).imp fun y hy h0 ↦ hy.2 (h0 ▸ zero_mem _)
      · exact (H.nineteen h9).imp fun y hy h0 ↦ hy.2 (h0 ▸ zero_mem _)
    by_contra h10
    obtain rfl : j = 0 := by lia
    have := Finite.card_le_one_iff_subsingleton.1 (hj.trans (pow_zero 2)).le
    exact hy (congrArg Subtype.val
      (Subsingleton.elim (⟨2 • y, y, rfl⟩ : multiples H.lifts.S.Group 2) 0))
  have htwo : H.c.lookup 16 = .none ∧ H.c.lookup 19 = .none → 2 ≤ j := fun h9 ↦ by
    obtain ⟨y, -, hy⟩ := H.fifteen h9.1
    obtain ⟨z, hz, hz'⟩ := H.nineteen h9.2
    by_contra h10
    obtain rfl : j = 1 := by have := hone (.inl h9.1); lia
    obtain ⟨w, -, hw⟩ := (Nat.card_eq_two_iff' (0 : multiples H.lifts.S.Group 2)).1
      (hj.trans (pow_one 2))
    have hy0 : 2 • y ≠ 0 := fun h0 ↦ hy (h0 ▸ zero_mem _)
    have hz0 : 2 • z ≠ 0 := fun h0 ↦ hz' (h0 ▸ zero_mem _)
    have h11 := hw ⟨2 • y, y, rfl⟩ fun h0 ↦ hy0 (congrArg Subtype.val h0)
    have h12 := hw ⟨2 • z, z, rfl⟩ fun h0 ↦ hz0 (congrArg Subtype.val h0)
    have h13 : 2 • y = 2 • z := congrArg Subtype.val (h11.trans h12.symm)
    exact hy (h13 ▸ (filtration H.lifts.finite_S).antitone (by norm_num) hz)
  have hj6 := fun h9 ↦ hone (h8 h9)
  have hj7 := fun h9 ↦ htwo (h7 h9)
  have hmem : ∀ k j : ℕ, 5 ≤ k → k ≤ 7 → j ≤ 2 → 4 + j ≤ k → (k = 6 → 1 ≤ j) →
      (k = 7 → 2 ≤ j) → (k, j) ∈ [(5, 0), (5, 1), (6, 1), (6, 2), (7, 2)] := by
    intro k j h1 h2 h3
    interval_cases k <;> interval_cases j <;> simp
  refine ⟨(table124 H.c).permanents - 2 * j, j, Nat.sub_add_cancel (by lia), ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by lia)]
    exact hmem _ j h4 h5 hj2 hj4 hj6 hj7
  exact (nonempty_addEquiv_of_two_layers (p := 2) (k := j)
    (by rw [hc]; congr 1; lia) H.four_nsmul hj).map H.lifts.equiv.symm.trans

end Stem124Two

/-- *Conditional: the 2-primary part of the stem $`124` is one of five groups*,
$`(\mathbb{Z}/2)^n \oplus (\mathbb{Z}/4)^j` with $`(n + 2j, j)` in the list, if the hypotheses
`Stem124Two` hold. -/
theorem twoPrimary_stableStem_124 (H : Stem124Two (TwoPrimaryStem 124)) :
    ∃ n j : ℕ, (n + 2 * j, j) ∈ [(5, 0), (5, 1), (6, 1), (6, 2), (7, 2)] ∧
      Nonempty (TwoPrimaryStem 124 ≃+ (Fin n → ZMod 2) × (Fin j → ZMod 4)) :=
  let ⟨n, j, _, h⟩ := H.exists_nonempty_addEquiv
  ⟨n, j, h⟩

/-- *The hypotheses with one more.* -/
structure Stem124TwoNine (G : Type*) [AddCommGroup G] extends Stem124Two G where
  /-- *The class in $`(125, 9)` hits nothing* (ours): no hit has one of its lengths $`7`, $`10` and
  $`14`. -/
  nine : ∀ x ∈ c, x.2 ∉ [(7 : ℤ), 10, 14]

/-- *Conditional: the 2-primary part of the stem $`124` is one of three groups*,
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`, $`(\mathbb{Z}/2)^2 \oplus (\mathbb{Z}/4)^2` or
$`(\mathbb{Z}/2)^3 \oplus (\mathbb{Z}/4)^2`, if the hypotheses `Stem124TwoNine` hold.

Proof: only one class can be hit, so six or seven classes are left. -/
theorem twoPrimary_stableStem_124_three (H : Stem124TwoNine (TwoPrimaryStem 124)) :
    ∃ n j : ℕ, (n, j) ∈ [(4, 1), (2, 2), (3, 2)] ∧
      Nonempty (TwoPrimaryStem 124 ≃+ (Fin n → ZMod 2) × (Fin j → ZMod 4)) := by
  have key : ∀ c ∈ hits124, (∀ x ∈ c, x.2 ∉ [(7 : ℤ), 10, 14]) → 6 ≤ (table124 c).permanents := by
    decide +kernel
  have h6 := key _ H.mem H.nine
  obtain ⟨n, j, h, hmem, e⟩ := H.toStem124Two.exists_nonempty_addEquiv
  refine ⟨n, j, ?_, e⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem ⊢
  lia

/-! ## The models -/

/-- The chains of the models: for each case with the sum of the cyclic groups. -/
def modelChains124 : List (List (ℤ × ℤ) × List (List ℤ × ℤ)) :=
  [([(16, 7), (19, 8)], [([10], 0), ([13], 0), ([14], 0), ([15], 0), ([23], 0)]),
    ([(16, 7), (19, 8)], [([14, 23], 0), ([10], 0), ([13], 0), ([15], 0)]),
    ([(19, 10)], [([15, 16], 0), ([10], 0), ([13], 0), ([14], 0), ([23], 0)]),
    ([(19, 10)], [([15, 16], 0), ([14, 23], 0), ([10], 0), ([13], 0)]),
    ([], [([15, 16], 0), ([14, 19], 0), ([10], 0), ([13], 0), ([23], 0)])]

/-- *The chains fit a case*: all conditions are computations. -/
def ModelFits124 (c : List (ℤ × ℤ)) (cs : List (List ℤ × ℤ)) : Prop :=
  (∀ (d : Fin cs.length) (a : ZMod (2 ^ cs[d].1.length)),
    2 ^ below cs[d].1 14 ∣ a.val → 2 ^ below cs[d].1 16 ∣ (2 • a).val) ∧
  ∀ s ∈ [(16 : ℤ), 19], c.lookup s = .none →
    ∃ (d : Fin cs.length) (a : ZMod (2 ^ cs[d].1.length)),
      2 ^ below cs[d].1 s ∣ (2 • a).val ∧ ¬ 2 ^ below cs[d].1 (s + 1) ∣ (2 • a).val

instance (c : List (ℤ × ℤ)) (cs : List (List ℤ × ℤ)) : Decidable (ModelFits124 c cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- *Chains that fit a case give a model of it.* -/
theorem exists_model_of_fits {m : List (ℤ × ℤ) × List (List ℤ × ℤ)} (h1 : m.1 ∈ hits124)
    (h2 : (table124 m.1).ChainsFit m.2) (h : ModelFits124 m.1 m.2) :
    ∃ H : Stem124Two (Model m.2), H.c = m.1 := by
  obtain ⟨h3, h4⟩ := h
  have h5 : ∀ s ∈ [(16 : ℤ), 19], m.1.lookup s = .none →
      ∃ y : (TopCellTable.modelHypotheses h2).S.Group,
        2 • y ∈ (filtration (TopCellTable.modelHypotheses h2).finite_S).stage s ∧
          2 • y ∉ (filtration (TopCellTable.modelHypotheses h2).finite_S).stage (s + 1) := by
    intro s hs h
    obtain ⟨c, a, ha, ha'⟩ := h4 s hs h
    refine ⟨(Pi.single c a : Model m.2), (h2.stage_iff _).2 (h2.mem_filt.2 fun d ↦ ?_),
      fun h6 ↦ ha' ?_⟩
    · change _ ∣ (2 • (Pi.single c a : Model m.2) d).val
      by_cases hd : d = c
      · subst hd
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hd, smul_zero, ZMod.val_zero]
        exact dvd_zero _
    · have h7 : _ ∣ (2 • (Pi.single c a : Model m.2) c).val :=
        h2.mem_filt.1 ((h2.stage_iff _).1 h6) c
      rwa [Pi.single_eq_same] at h7
  exact ⟨{
    c := m.1
    mem := h1
    lifts := (TopCellTable.modelHypotheses h2).toLifts
    fourteen := fun (y : Model m.2) hy ↦ (h2.stage_iff _).2 (h2.mem_filt.2 fun c ↦
      h3 c (y c) (h2.mem_filt.1 ((h2.stage_iff _).1 hy) c))
    fifteen := h5 16 (by simp)
    nineteen := h5 19 (by simp) }, rfl⟩

/-- *The hypotheses for the stem $`124` do not contradict each other, and do not decide
between the five groups*: there is a model with each. The models are not the Adams spectral
sequence. -/
theorem exists_model_stem124Two :
    ∀ m ∈ modelChains124, Nonempty (Stem124Two (Model m.2)) := by
  have key : ∀ m ∈ modelChains124, m.1 ∈ hits124 ∧ (table124 m.1).ChainsFit m.2 ∧
      ModelFits124 m.1 m.2 := by decide +kernel
  intro m hm
  obtain ⟨h1, h2, h3⟩ := key m hm
  obtain ⟨H, -⟩ := exists_model_of_fits h1 h2 h3
  exact ⟨H⟩

/-- The chains of the models with the hypothesis on $`(125, 9)`. -/
def modelChains124Three : List (List (ℤ × ℤ) × List (List ℤ × ℤ)) :=
  [([(19, 8)], [([15, 16], 0), ([10], 0), ([13], 0), ([14], 0), ([23], 0)]),
    ([(19, 8)], [([15, 16], 0), ([14, 23], 0), ([10], 0), ([13], 0)]),
    ([], [([15, 16], 0), ([14, 19], 0), ([10], 0), ([13], 0), ([23], 0)])]

/-- *The same with the hypothesis on $`(125, 9)`*: there is a model with each of the three
groups. -/
theorem exists_model_stem124TwoNine :
    ∀ m ∈ modelChains124Three, Nonempty (Stem124TwoNine (Model m.2)) := by
  have key : ∀ m ∈ modelChains124Three, m.1 ∈ hits124 ∧ (table124 m.1).ChainsFit m.2 ∧
      ModelFits124 m.1 m.2 ∧ ∀ x ∈ m.1, x.2 ∉ [(7 : ℤ), 10, 14] := by decide +kernel
  intro m hm
  obtain ⟨h1, h2, h3, h4⟩ := key m hm
  obtain ⟨H, hc⟩ := exists_model_of_fits h1 h2 h3
  exact ⟨{ toStem124Two := H, nine := hc ▸ h4 }⟩

end AtlasOfSpheres.Conditional
