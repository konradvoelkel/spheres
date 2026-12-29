import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Conditional.PageOrders

/-!
# The 3-primary stems 109 and 110, from named hypotheses

*These are conditional theorems.* They do not prove the two groups. They prove that the groups
follow from the hypotheses below, which are printed theorems, rows of a table that a program
computed, and steps of our own; none of them is proved in Lean. The design, the sources in full and
what this does not catch are in `research/conditional-stems.md`.

* `threePrimary_stableStem_110`: the 3-primary part of $`\pi^s_{110}` is $`(\mathbb{Z}/3)^2`.
* `threePrimary_stableStem_109`: the 3-primary part of $`\pi^s_{109}` is $`(\mathbb{Z}/3)^3`.

## The hypotheses

There is a spectral sequence $`E` of abelian groups, meant is the Adams–Novikov spectral sequence of
the sphere at $`3`, such that

* `PageInputs E`: the orders on the page $`2` in the stems 107 to 111, four differentials that are
  not zero, two that are zero;
* `ConvergesTo E n π`: it converges to the 3-primary part $`\pi` of the stem $`n`;
* `Lift110`, `Lifts109`: in filtration 2 of the stem 110, and in filtration 3 of the stem 109,
  enough classes are detected by elements killed by $`3`.

The Adams–Novikov spectral sequence is not defined in Lean, so $`E` is any spectral sequence with
these properties. That is weak: once the group is $`(\mathbb{Z}/3)^2`, the model of
`ThreePrimaryModel.lean` has all of them. The mathematics is in the claim, outside Lean, that the
Adams–Novikov spectral sequence has them. The model shows that they do not contradict each other.

## The deduction

`PageInputs.card_page_109` and `PageInputs.card_page_110` count the orders on all late pages: in the
stem 109 they are $`9` in filtration $`3` and $`3` in filtration $`7`, in the stem 110 they are
$`3` in the filtrations $`2` and $`6`. So the groups have the orders $`27` and $`9`
(`FiniteFiltration.card_step`), and the lifts exclude $`\mathbb{Z}/9` (`killed_of_one`,
`killed_of_two`).

## Generality

The two stems only. `Lift110` and `Lifts109` follow from one rule for maps whose image $`3` kills
(`ThreePrimaryExtensions.lean`). The general part is in `FilteredGroups.lean` and `PageOrders.lean`; the next
stem would need its own table and its own list of differentials.

## References

* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed. (online): p. 280
  and Theorem 7.5.3 for the differentials, Theorem 2.3.4 for the geometric boundary theorem.
* E. Belmont, K. Shimomura, _Beta families arising from a $`v_2^9` self map on $`S/(3, v_1^8)`_,
  arXiv:2109.01059v2: Table 1, Lemmas 3.4, 4.3 and 5.6, Theorem 5.1.
-/

namespace AtlasOfSpheres.Conditional

open StemSpectralSequence

/-- *The table*: the orders $`|E_2^{n,s}|` in the stems $`107 \leq n \leq 111`; all others there are
$`1`. For $`s \geq 2` these are the rows of `data/ext/adams-novikov-3.json`, computed by the program
`oddnov` (a test compares them); the two entries with $`s = 1` are the image of $`J`, of order
$`3^4` in the stem 107 and $`3` in the stem 111. -/
def tableE2 : List ((ℤ × ℤ) × ℕ) :=
  [((107, 1), 81), ((107, 5), 3), ((107, 13), 3), ((107, 17), 3),
   ((108, 4), 3), ((108, 12), 9),
   ((109, 3), 9), ((109, 7), 9), ((109, 19), 3),
   ((110, 2), 3), ((110, 6), 3), ((110, 14), 3), ((110, 22), 3),
   ((111, 1), 3), ((111, 9), 9), ((111, 13), 3)]

/-- The order at a position according to the table. -/
def orderE2 (x : ℤ × ℤ) : ℕ := (tableE2.lookup x).getD 1

/-- A position that is not listed has order $`1`. -/
lemma orderE2_eq_one {x : ℤ × ℤ} (hx : ∀ p ∈ tableE2, p.1 ≠ x) : orderE2 x = 1 := by
  rw [orderE2, List.lookup_eq_none_iff.2 fun p hp ↦ by simpa using (hx p hp).symm]
  rfl

/-- Closes a goal `orderE2 (n, s) = 1` by comparing with the positions in the table. -/
macro "not_in_table" : tactic => `(tactic|
  (refine orderE2_eq_one ?_
   simp only [tableE2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, ne_eq,
     Prod.mk.injEq, and_true]
   lia))

/-- *What is assumed about the pages.* `E` is meant to be the Adams–Novikov spectral sequence of the
sphere at $`3`. Each field is one input with its source. "Print" is a statement read in a published
text; "table" is a row computed by `oddnov`; "ours" is a step that no text states. -/
structure PageInputs (E : StemSpectralSequence) : Prop where
  /-- (T) *Table.* The page $`2` in the stems 107 to 111 has the orders of `tableE2`. -/
  order_E2 : ∀ n s, 107 ≤ n → n ≤ 111 → Nat.card (E.group 2 (n, s)) = orderE2 (n, s)
  /-- (D1) *Print and table.* $`d_5(\beta_1^5\beta_4) = \alpha_1\beta_1^7\beta_{3/3} \neq 0`: print
  is $`d_5(\beta_4) = \alpha_1\beta_1^2\beta_{3/3}` (Ravenel, p. 280), the rest is linearity over
  the permanent cycle $`\beta_1` and a product of the table. -/
  d5_108_12 : E.diff 5 (108, 12) (107, 17) ≠ 0
  /-- (D2) *Print and table.* $`d_5(\alpha_1\beta_1x_{96}) = \alpha_1\beta_1^3x_{75} \neq 0`: print
  is $`d_5(x_{96}) = \beta_1^2x_{75}` (Belmont–Shimomura, Lemma 3.4). -/
  d5_109_7 : E.diff 5 (109, 7) (108, 12) ≠ 0
  /-- (D3) *Print and table.* $`d_5(\alpha_1\beta_1^5x_{57}) = \pm\alpha_1\beta_1^8\beta_2 \neq 0`:
  print is $`d_5(x_{57}) = \beta_1^3\beta_2` (Ravenel, p. 280). -/
  d5_110_14 : E.diff 5 (110, 14) (109, 19) ≠ 0
  /-- (D4) *Print and table.* $`d_9(\alpha_1\beta_1^5\beta_4) = \beta_1^{11} \neq 0` on the page
  $`9`: print is $`d_9(\alpha_1\beta_4) = \beta_1^6` (Ravenel, p. 280). -/
  d9_111_13 : E.diff 9 (111, 13) (110, 22) ≠ 0
  /-- (P1) *Print.* $`\beta_{9/8}` is a permanent cycle (Belmont–Shimomura, Theorem 5.1 with
  Lemma 4.3), so $`d_5` is zero on it. -/
  d5_110_2 : E.diff 5 (110, 2) (109, 7) = 0
  /-- (P2) *Print.* The class in $`(111, 1)` is in the image of $`J` and a permanent cycle
  (Ravenel, Theorem 5.3.7), so $`d_5` is zero on it. -/
  d5_111_1 : E.diff 5 (111, 1) (110, 6) = 0

namespace PageInputs

variable {E : StemSpectralSequence} (h : PageInputs E)

include h

/-- A position that is not in the table is trivial on every page. -/
lemma card_eq_one {r n s : ℤ} (hr : 2 ≤ r) (h1 : 107 ≤ n) (h2 : n ≤ 111)
    (h0 : orderE2 (n, s) = 1) : Nat.card (E.group r (n, s)) = 1 :=
  card_eq_one_of_le le_rfl hr ((h.order_E2 n s h1 h2).trans h0)

/-- Nothing happens before the page $`r'` at a position whose sources and targets are not in the
table. -/
lemma card_eq_table {r' n s : ℤ} (hr : 2 ≤ r') (h1 : 108 ≤ n) (h2 : n ≤ 110)
    (h0 : ∀ t, 2 ≤ t → t < r' → orderE2 (n + 1, s - t) = 1 ∧ orderE2 (n - 1, s + t) = 1) :
    Nat.card (E.group r' (n, s)) = orderE2 (n, s) := by
  rw [← h.order_E2 n s (by lia) (by lia)]
  refine card_eq_of_le le_rfl hr fun t ht _ h3 ↦ ⟨?_, ?_⟩
  · exact eq_zero_of_card_eq_one _ (.inl (h.card_eq_one ht (by lia) (by lia) (h0 t ht h3).1))
  · exact eq_zero_of_card_eq_one _ (.inr (h.card_eq_one ht (by lia) (by lia) (h0 t ht h3).2))

/-- (T), (D1), (D2): *$`E_6^{108,12} = 0`, and $`|E_6^{109,7}| = 3`.* On the page $`5` the composite
$`E^{109,7} \to E^{108,12} \to E^{107,17}` is zero, the groups have the orders $`9, 9, 3`, and
neither map is zero. So the second kernel has order $`3` and is the image of the first map. With
(P1) nothing comes into $`(109, 7)`. -/
theorem card_page_six :
    Nat.card (E.group 6 (108, 12)) = 1 ∧ Nat.card (E.group 6 (109, 7)) = 3 := by
  have a1 : Nat.card (E.group 5 (109, 7)) = 9 := h.card_eq_table (by lia) (by lia) (by lia)
    fun t h1 h2 ↦ by constructor <;> not_in_table
  have a2 : Nat.card (E.group 5 (108, 12)) = 9 := h.card_eq_table (by lia) (by lia) (by lia)
    fun t h1 h2 ↦ by constructor <;> not_in_table
  have a3 : Nat.card (E.group 5 (107, 17)) ∣ 3 :=
    (card_dvd le_rfl (by lia) _).trans (h.order_E2 107 17 (by lia) (by lia)).dvd
  have b1 := card_ker_mul_card_range (E.diff 5 (108, 12) (107, 17))
  have b2 := card_ker_mul_card_range (E.diff 5 (109, 7) (108, 12))
  have b3 : Nat.card (E.diff 5 (108, 12) (107, 17)).range = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1
      ((AddSubgroup.card_addSubgroup_dvd_card _).trans a3)).resolve_left
      (card_range_ne_one h.d5_108_12)
  have c1 := card_next (E := E) (r := 5) (by lia) (w := (109, 7)) (x := (108, 12)) (y := (107, 17))
    rfl rfl
  have c2 := card_next (E := E) (r := 5) (by lia) (w := (110, 2)) (x := (109, 7)) (y := (108, 12))
    rfl rfl
  have b4 : Nat.card (E.diff 5 (108, 12) (107, 17)).ker = 3 :=
    Nat.eq_of_mul_eq_mul_right (show 0 < 3 by lia) (by rw [b3, a2] at b1; exact b1)
  have b5 : Nat.card (E.diff 5 (109, 7) (108, 12)).range = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1 (b4 ▸ Dvd.intro_left _ c1)).resolve_left
      (card_range_ne_one h.d5_109_7)
  rw [b4, b5] at c1
  rw [b5, a1] at b2
  rw [h.d5_110_2, AddMonoidHom.range_zero, AddSubgroup.card_bot] at c2
  exact ⟨by lia, by lia⟩

/-- (T), (D3): *$`E_6^{109,19} = 0` and $`E_6^{110,14} = 0`*, since $`d_5` between two groups of
order $`3` is not zero. -/
theorem card_page_six' :
    Nat.card (E.group 6 (109, 19)) = 1 ∧ Nat.card (E.group 6 (110, 14)) = 1 := by
  have a1 : Nat.card (E.group 5 (110, 14)) = 3 := h.card_eq_table (by lia) (by lia) (by lia)
    fun t h1 h2 ↦ by constructor <;> not_in_table
  have a2 : Nat.card (E.group 5 (109, 19)) = 3 := h.card_eq_table (by lia) (by lia) (by lia)
    fun t h1 h2 ↦ by constructor <;> not_in_table
  have b1 := card_ker_mul_card_range (E.diff 5 (110, 14) (109, 19))
  have b2 := card_ker_mul_card_range (E.diff 5 (109, 19) (108, 24))
  have b3 : Nat.card (E.diff 5 (110, 14) (109, 19)).range = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1
      ((AddSubgroup.card_addSubgroup_dvd_card _).trans a2.dvd)).resolve_left
      (card_range_ne_one h.d5_110_14)
  have c1 := card_next (E := E) (r := 5) (by lia) (w := (110, 14)) (x := (109, 19))
    (y := (108, 24)) rfl rfl
  have c2 := card_next (E := E) (r := 5) (by lia) (w := (111, 9)) (x := (110, 14))
    (y := (109, 19)) rfl rfl
  have d1 : Nat.card (E.group 6 (109, 19)) * 3 ∣ 3 := by
    rw [b3] at c1
    exact c1.dvd.trans (Dvd.intro _ (b2.trans a2))
  have d2 : Nat.card (E.diff 5 (110, 14) (109, 19)).ker = 1 :=
    Nat.eq_of_mul_eq_mul_right (show 0 < 3 by lia) (by rw [b3, a1] at b1; exact b1)
  exact ⟨Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right (show 0 < 3 by lia) (by simpa using d1)),
    Nat.dvd_one.1 (d2 ▸ Dvd.intro _ c2)⟩

/-- (T), (D4): *$`E_{10}^{110,22} = 0`*, since $`d_9` into this group of order at most $`3` is not
zero. -/
theorem card_page_ten : Nat.card (E.group 10 (110, 22)) = 1 := by
  have a1 : Nat.card (E.group 9 (110, 22)) = 3 := h.card_eq_table (by lia) (by lia) (by lia)
    fun t h1 h2 ↦ by constructor <;> not_in_table
  have b2 := card_ker_mul_card_range (E.diff 9 (110, 22) (109, 31))
  have b3 : Nat.card (E.diff 9 (111, 13) (110, 22)).range = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1
      ((AddSubgroup.card_addSubgroup_dvd_card _).trans a1.dvd)).resolve_left
      (card_range_ne_one h.d9_111_13)
  have c1 := card_next (E := E) (r := 9) (by lia) (w := (111, 13)) (x := (110, 22))
    (y := (109, 31)) rfl rfl
  have d1 : Nat.card (E.group 10 (110, 22)) * 3 ∣ 3 := by
    rw [b3] at c1
    exact c1.dvd.trans (Dvd.intro _ (b2.trans a1))
  exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right (show 0 < 3 by lia) (by simpa using d1))

/-- The orders of the limit page in the stem 109: $`9` in filtration $`3` and $`3` in filtration
$`7`. -/
def orderLimit109 (s : ℤ) : ℕ := if s = 3 then 9 else if s = 7 then 3 else 1

/-- The orders of the limit page in the stem 110: $`3` in the filtrations $`2` and $`6`. -/
def orderLimit110 (s : ℤ) : ℕ := if s = 2 ∨ s = 6 then 3 else 1

omit h in
/-- A trivial group on the page $`r₁` makes the differentials from and to it zero later on. -/
lemma diff_eq_zero {r₁ r : ℤ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r) {x y : ℤ × ℤ}
    (h1 : Nat.card (E.group r₁ x) = 1 ∨ Nat.card (E.group r₁ y) = 1) :
    E.diff r x y = 0 :=
  eq_zero_of_card_eq_one _ (h1.imp (card_eq_one_of_le hr₁ hr) (card_eq_one_of_le hr₁ hr))

/-- *The stem 109 on all late pages.* -/
theorem card_page_109 {r s : ℤ} (hr : 2 ≤ r) (h6 : 6 ≤ r) :
    Nat.card (E.group r (109, s)) = orderLimit109 s := by
  have hz : ∀ {n s : ℤ}, 107 ≤ n → n ≤ 111 → orderE2 (n, s) = 1 →
      Nat.card (E.group 2 (n, s)) = 1 := fun h1 h2 h3 ↦ (h.order_E2 _ _ h1 h2).trans h3
  rw [orderLimit109]
  split_ifs with h3 h7
  · subst h3
    refine (card_eq_of_le le_rfl hr fun t ht _ _ ↦ ⟨?_, ?_⟩).trans
      (h.order_E2 109 3 (by lia) (by lia))
    · exact diff_eq_zero le_rfl ht (.inl (hz (by lia) (by lia) (by not_in_table)))
    · by_cases h9 : t = 9
      · subst h9
        exact diff_eq_zero (r₁ := 6) (by lia) (by lia) (.inr h.card_page_six.1)
      · exact diff_eq_zero le_rfl ht (.inr (hz (by lia) (by lia) (by not_in_table)))
  · subst h7
    refine (card_eq_of_le (by lia) h6 fun t ht _ _ ↦ ⟨?_, ?_⟩).trans h.card_page_six.2
    · exact diff_eq_zero le_rfl ht (.inl (hz (by lia) (by lia) (by not_in_table)))
    · exact diff_eq_zero le_rfl ht (.inr (hz (by lia) (by lia) (by not_in_table)))
  · by_cases h19 : s = 19
    · subst h19
      exact card_eq_one_of_le (by lia) h6 h.card_page_six'.1
    · exact h.card_eq_one hr (by lia) (by lia) (by not_in_table)

/-- *The stem 110 on all late pages.* -/
theorem card_page_110 {r s : ℤ} (hr : 2 ≤ r) (h10 : 10 ≤ r) :
    Nat.card (E.group r (110, s)) = orderLimit110 s := by
  have hz : ∀ {n s : ℤ}, 107 ≤ n → n ≤ 111 → orderE2 (n, s) = 1 →
      Nat.card (E.group 2 (n, s)) = 1 := fun h1 h2 h3 ↦ (h.order_E2 _ _ h1 h2).trans h3
  rw [orderLimit110]
  split_ifs with h26
  · rcases h26 with rfl | rfl
    · refine (card_eq_of_le le_rfl hr fun t ht _ _ ↦ ⟨?_, ?_⟩).trans
        (h.order_E2 110 2 (by lia) (by lia))
      · exact diff_eq_zero le_rfl ht (.inl (hz (by lia) (by lia) (by not_in_table)))
      · by_cases h5 : t = 5
        · subst h5; exact h.d5_110_2
        by_cases h17 : t = 17
        · subst h17
          exact diff_eq_zero (r₁ := 6) (by lia) (by lia) (.inr h.card_page_six'.1)
        exact diff_eq_zero le_rfl ht (.inr (hz (by lia) (by lia) (by not_in_table)))
    · refine (card_eq_of_le le_rfl hr fun t ht _ _ ↦ ⟨?_, ?_⟩).trans
        (h.order_E2 110 6 (by lia) (by lia))
      · by_cases h5 : t = 5
        · subst h5; exact h.d5_111_1
        exact diff_eq_zero le_rfl ht (.inl (hz (by lia) (by lia) (by not_in_table)))
      · by_cases h13 : t = 13
        · subst h13
          exact diff_eq_zero (r₁ := 6) (by lia) (by lia) (.inr h.card_page_six'.1)
        exact diff_eq_zero le_rfl ht (.inr (hz (by lia) (by lia) (by not_in_table)))
  · by_cases h14 : s = 14
    · subst h14
      exact card_eq_one_of_le (by lia) (by lia) h.card_page_six'.2
    by_cases h22 : s = 22
    · subst h22
      exact card_eq_one_of_le (by lia) h10 h.card_page_ten
    exact h.card_eq_one hr (by lia) (by lia) (by not_in_table)

end PageInputs

section Groups

variable {E : StemSpectralSequence} {G : Type*} [AddCommGroup G]

/-- *What is assumed about extensions in the stem 110* (ours, from print): some element killed by
$`3` has filtration exactly $`2`.

Source: $`\beta_{9/8}` is the image of a permanent cycle in the $`E_2` page of $`S/3`
(Belmont–Shimomura, Lemma 4.3), so by the geometric boundary theorem (Ravenel, Theorem 2.3.4) it
detects the image $`j(\xi)` of some $`\xi \in \pi_{111}(S/3)`; and $`3j(\xi) = 0`, because
$`\pi_{111}(S/3) \to \pi_{110} \xrightarrow{3} \pi_{110}` is exact. -/
def Lift110 (C : ConvergesTo E 110 G) : Prop :=
  ∃ x : G, 3 • x = 0 ∧ x ∈ C.stage 2 ∧ x ∉ C.stage 3

/-- *What is assumed about extensions in the stem 109* (ours, from print): two elements killed by
$`3` have filtration $`3`, and their classes in $`F^3/F^4` are independent.

Source: $`x = \alpha_1\{x_{106}\}` with $`3\alpha_1 = 0`, where $`x_{106} = \beta_{9/9} +
c\beta_7` is a permanent cycle (Ravenel, Table A3.4, as used in Belmont–Shimomura, Lemma 4.3); and
$`y = j(j_2(u))`, detected by $`\alpha_1\beta_7`, where $`u \in \pi_{119}(S/(3, v_1^2))` is
detected by $`\alpha_1v_1v_2^7` (Belmont–Shimomura, Lemma 5.6), and $`3j = 0`. They are independent
because $`\alpha_1` is injective on $`E_2^{106,2}` (table) and nothing hits filtration $`3`. -/
def Lifts109 (C : ConvergesTo E 109 G) : Prop :=
  ∃ x y : G, 3 • x = 0 ∧ 3 • y = 0 ∧ x ∈ C.stage 3 ∧ y ∈ C.stage 3 ∧
    x ∉ C.stage 4 ∧ y ∉ C.stage 4 ⊔ AddSubgroup.zmultiples x

/-- *The order alone, stem 110*: the pages give $`|G| = 9` and $`F^3 = F^6` of order $`3`. No
hypothesis on extensions is used. -/
theorem card_stem_110 (h : PageInputs E) (C : ConvergesTo E 110 G) :
    Nat.card G = 3 ^ 2 ∧ Nat.card (C.stage 3) = 3 := by
  have hg : ∀ s, Nat.card (C.Gr s) = PageInputs.orderLimit110 s := fun s ↦
    C.card_gr (r₁ := 10) fun r hr h10 ↦ h.card_page_110 hr h10
  have h1 : ∀ s, ¬ (s = 2 ∨ s = 6) → Nat.card (C.Gr s) = 1 := fun s hs ↦
    (hg s).trans (ite_eq_right hs)
  have e1 := C.stage_eq (a := 0) (b := 2) (by lia) fun s _ _ ↦ h1 s (by lia)
  have e2 := C.stage_eq (a := 3) (b := 6) (by lia) fun s _ _ ↦ h1 s (by lia)
  have e3 := C.stage_eq_bot (a := 7) fun s _ ↦ h1 s (by lia)
  have c2 := C.card_step 2
  have c6 := C.card_step 6
  rw [hg, show (6 : ℤ) + 1 = 7 from rfl, e3, AddSubgroup.card_bot] at c6
  rw [hg, show (2 : ℤ) + 1 = 3 from rfl, e2, c6, ← e1, C.card_stage_zero] at c2
  exact ⟨c2, e2 ▸ c6⟩

/-- *The order alone, stem 109*: the pages give $`|G| = 27` and $`F^4 = F^7` of order $`3`. -/
theorem card_stem_109 (h : PageInputs E) (C : ConvergesTo E 109 G) :
    Nat.card G = 3 ^ 3 ∧ Nat.card (C.stage 4) = 3 := by
  have hg : ∀ s, Nat.card (C.Gr s) = PageInputs.orderLimit109 s := fun s ↦
    C.card_gr (r₁ := 6) fun r hr h6 ↦ h.card_page_109 hr h6
  have h1 : ∀ s, s ≠ 3 → s ≠ 7 → Nat.card (C.Gr s) = 1 := fun s h3 h7 ↦
    (hg s).trans ((ite_eq_right h3).trans (ite_eq_right h7))
  have e1 := C.stage_eq (a := 0) (b := 3) (by lia) fun s _ _ ↦ h1 s (by lia) (by lia)
  have e2 := C.stage_eq (a := 4) (b := 7) (by lia) fun s _ _ ↦ h1 s (by lia) (by lia)
  have e3 := C.stage_eq_bot (a := 8) fun s _ ↦ h1 s (by lia) (by lia)
  have c3 := C.card_step 3
  have c7 := C.card_step 7
  rw [hg, show (7 : ℤ) + 1 = 8 from rfl, e3, AddSubgroup.card_bot] at c7
  rw [hg, show (3 : ℤ) + 1 = 4 from rfl, e2, c7, ← e1, C.card_stage_zero] at c3
  exact ⟨c3, e2 ▸ c7⟩

/-- *The stem 110 from the hypotheses*, for any group to which `E` converges: $`(\mathbb{Z}/3)^2`.

Proof: the order is $`9` and $`F^3` has order $`3` (`card_stem_110`); an element of order $`3`
outside $`F^3` excludes $`\mathbb{Z}/9` (`killed_of_one`). -/
theorem nonempty_addEquiv_110 (h : PageInputs E) (C : ConvergesTo E 110 G) (hx : Lift110 C) :
    Nonempty (G ≃+ (Fin 2 → ZMod 3)) := by
  obtain ⟨x, hx, -, hx3⟩ := hx
  obtain ⟨h1, h2⟩ := card_stem_110 h C
  exact nonempty_addEquiv_of_card h1 (killed_of_one h1 h2 hx hx3)

/-- *The stem 109 from the hypotheses*, for any group to which `E` converges: $`(\mathbb{Z}/3)^3`.

Proof: the order is $`27` and $`F^4` has order $`3` (`card_stem_109`); two elements of order $`3`,
independent modulo $`F^4`, exclude the other groups (`killed_of_two`). -/
theorem nonempty_addEquiv_109 (h : PageInputs E) (C : ConvergesTo E 109 G) (hx : Lifts109 C) :
    Nonempty (G ≃+ (Fin 3 → ZMod 3)) := by
  obtain ⟨x, y, hx, hy, -, -, hx4, hy4⟩ := hx
  obtain ⟨h1, h2⟩ := card_stem_109 h C
  exact nonempty_addEquiv_of_card h1 (killed_of_two h1 h2 hx hy hx4 hy4)

end Groups

/-- The 3-primary part of the stable stem $`\pi^s_n` of the atlas: its elements of order a power of
$`3`. -/
abbrev ThreePrimaryStem (n : ℤ) : Type := AddCommGroup.primaryComponent (StableStem n) 3

/-- *Conditional: the 3-primary part of $`\pi^s_{110}` is $`(\mathbb{Z}/3)^2`*, if a spectral
sequence with the properties `PageInputs` converges to it and `Lift110` holds. The group in the
conclusion is that of the atlas; the hypotheses are not proved in Lean. -/
theorem threePrimary_stableStem_110 {E : StemSpectralSequence} (h : PageInputs E)
    (C : ConvergesTo E 110 (ThreePrimaryStem 110)) (hx : Lift110 C) :
    Nonempty (ThreePrimaryStem 110 ≃+ (Fin 2 → ZMod 3)) :=
  nonempty_addEquiv_110 h C hx

/-- *Conditional: the 3-primary part of $`\pi^s_{109}` is $`(\mathbb{Z}/3)^3`*, if a spectral
sequence with the properties `PageInputs` converges to it and `Lifts109` holds. The group in the
conclusion is that of the atlas; the hypotheses are not proved in Lean. -/
theorem threePrimary_stableStem_109 {E : StemSpectralSequence} (h : PageInputs E)
    (C : ConvergesTo E 109 (ThreePrimaryStem 109)) (hx : Lifts109 C) :
    Nonempty (ThreePrimaryStem 109 ≃+ (Fin 3 → ZMod 3)) :=
  nonempty_addEquiv_109 h C hx

end AtlasOfSpheres.Conditional
