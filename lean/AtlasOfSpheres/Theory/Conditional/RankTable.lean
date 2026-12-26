import AtlasOfSpheres.Theory.Conditional.PageOrders
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int

/-!
# From the differentials of a range of stems to the groups

A table for a whole range of stems, at any prime: the orders on the page $`2`, the differentials
that are not zero with their ranks, and a short list of differentials that are assumed to be zero.
All other differentials in the range are zero for a reason that this file proves, and a computation
in the table finds the reason:

* the source or the target is trivial on that page, or
* the next differential is injective on the target, and $`d \circ d = 0`.

Contents:

* `RankTable`, `RankTable.Holds`: the table, and that it is right for a spectral sequence.
* `RankTable.card_page`: *the order on every page*, from the table.
* `exists_surjective_page`: a later page is a quotient of a subgroup of an earlier one. So it is
  cyclic, or killed by $`p`, if the page $`2` is.
* `nonempty_addEquiv_of_split`: a group with a cyclic direct summand and a complement killed by
  $`p`.

## Generality

Any prime $`p`, any spectral sequence with this indexing. Ranks are counted by lengths: an image of
order $`p^k` has the rank $`k`, also in a group such as $`\mathbb{Z}/9`. `Rows.lean` is the case of
one stem at $`2` where all differentials are given.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory StemSpectralSequence

/-- *The table for a range of stems.* A position is a pair (stem, filtration), a differential is
given by its length and its source. -/
structure RankTable where
  /-- The positions with a group on the page $`2` that is not trivial, and its length. -/
  lengths : List ((ℤ × ℤ) × ℕ)
  /-- The differentials that are not zero, and their ranks. -/
  ranks : List ((ℤ × ℤ × ℤ) × ℕ)
  /-- Differentials that are assumed to be zero. -/
  zeros : List (ℤ × ℤ × ℤ)
  /-- The first stem of the range. -/
  first : ℤ
  /-- The last stem of the range. -/
  last : ℤ

namespace RankTable

variable (T : RankTable)

/-- The length of the group on the page $`2`. -/
def length (x : ℤ × ℤ) : ℕ := (T.lengths.lookup x).getD 0

/-- The rank of $`d_r` out of $`x` according to the table. -/
def rank (r : ℤ) (x : ℤ × ℤ) : ℕ := (T.ranks.map fun e ↦ if e.1 = (r, x) then e.2 else 0).sum

/-- What the differentials before the page $`r` take away at $`x`. -/
def used (r : ℤ) (x : ℤ × ℤ) : ℕ :=
  (T.ranks.map fun e ↦
    if e.1.1 < r ∧ (e.1.2 = x ∨ e.1.2 + (-1, e.1.1) = x) then e.2 else 0).sum

/-- The length that is left on the page $`r`. -/
def left (r : ℤ) (x : ℤ × ℤ) : ℕ := T.length x - T.used r x

/-- *The table is right for $`E`.* The stem before the first one is included in the orders, because
the differentials out of the first stem go there; so is the stem after the last one. -/
structure Holds (p : ℕ) (E : StemSpectralSequence) : Prop where
  /-- The orders on the page $`2`. -/
  order : ∀ n s, T.first - 1 ≤ n → n ≤ T.last + 1 →
    Nat.card (E.group 2 (n, s)) = p ^ T.length (n, s)
  /-- The differentials that are not zero. -/
  rank : ∀ e ∈ T.ranks, ∀ hr : 2 ≤ e.1.1,
    Nat.card (E.diff e.1.1 e.1.2 (e.1.2 + (-1, e.1.1))).range = p ^ T.rank e.1.1 e.1.2
  /-- The differentials that are assumed to be zero. -/
  zero : ∀ z ∈ T.zeros, ∀ hr : 2 ≤ z.1, E.diff z.1 z.2 (z.2 + (-1, z.1)) = 0

/-- The reasons for which $`d_r` from $`x` to $`y` is known: it is in one of the lists, or a group
is trivial on that page, or the next differential is injective on $`y`. -/
def Known (r : ℤ) (x y : ℤ × ℤ) : Prop :=
  (∃ e ∈ T.ranks, e.1 = (r, x)) ∨ (r, x) ∈ T.zeros ∨ T.left r x = 0 ∨ T.left r y = 0 ∨
    T.left r y ≤ T.rank r y

instance (r : ℤ) (x y : ℤ × ℤ) : Decidable (T.Known r x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

/-- *The table is complete*: nothing here is about topology, and `decide` checks it. The
differentials have length at least $`2`, none takes away more than there is, and every differential
between two groups of the table that comes out of the stems from the first one to the one after the
last is known. -/
def Complete : Prop :=
  (∀ e ∈ T.ranks, 2 ≤ e.1.1) ∧
    (∀ a ∈ T.lengths, T.first ≤ a.1.1 → a.1.1 ≤ T.last + 1 → ∀ b ∈ T.lengths,
      b.1.1 = a.1.1 - 1 → 2 ≤ b.1.2 - a.1.2 → T.Known (b.1.2 - a.1.2) a.1 b.1)

instance : Decidable T.Complete := inferInstanceAs (Decidable (_ ∧ _))

variable {T}

/-- A position that is not in the list has length $`0`. -/
lemma exists_of_length_ne_zero {x : ℤ × ℤ} (h : T.length x ≠ 0) :
    ∃ a ∈ T.lengths, a.1 = x := by
  by_contra! h0
  refine h ?_
  rw [length, List.lookup_eq_none_iff.2 fun a ha ↦ by simpa using (h0 a ha).symm]
  rfl

/-- *From one page to the next*: the differential out of $`x` and the one into $`x`. -/
lemma used_succ (r : ℤ) (x : ℤ × ℤ) :
    T.used (r + 1) x = T.used r x + T.rank r x + T.rank r (x - (-1, r)) := by
  simp only [used, rank]
  induction T.ranks with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨⟨t, y⟩, k⟩ := e
    simp only [List.map_cons, List.sum_cons, ih, Prod.mk.injEq]
    have h1 : y + (-1, t) = x ↔ y = x - (-1, t) := eq_sub_iff_add_eq.symm
    by_cases ht : t = r
    · subst ht
      have h2 : ¬ (y = x ∧ y = x - (-1, t)) := fun ⟨h3, h4⟩ ↦ by
        subst h3
        simpa using congrArg Prod.fst h4
      simp only [h1, lt_add_one, lt_irrefl, true_and, false_and, ite_false]
      by_cases h3 : y = x <;> by_cases h4 : y = x - (-1, t)
      · exact absurd ⟨h3, h4⟩ h2
      all_goals simp only [h3, h4, true_or, or_true, or_false, ite_true, ite_false]
      all_goals (try subst h3)
      all_goals simp_all
      all_goals ring
    · have h2 : t < r + 1 ↔ t < r := by lia
      simp only [h2, ht, false_and, ite_false]
      lia

/-- Nothing is taken away before the page $`2`. -/
lemma used_two (hT : ∀ e ∈ T.ranks, 2 ≤ e.1.1) (x : ℤ × ℤ) : T.used 2 x = 0 := by
  refine List.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
  exact ite_eq_right fun h ↦ (hT e he).not_gt h.1

/-- What is taken away grows with the page. -/
lemma rank_eq_zero {r : ℤ} {x : ℤ × ℤ} (h : ¬ ∃ e ∈ T.ranks, e.1 = (r, x)) : T.rank r x = 0 := by
  refine List.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
  exact ite_eq_right fun h1 ↦ h ⟨e, he, h1⟩

section Pages

variable {p : ℕ} [Fact p.Prime] {E : StemSpectralSequence}

omit [Fact p.Prime] in
/-- The order of the image is at least the one in the table, for every differential. -/
lemma Holds.rank_dvd (h : T.Holds p E) {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    p ^ T.rank r x ∣ Nat.card (E.diff r x (x + (-1, r))).range := by
  by_cases h1 : ∃ e ∈ T.ranks, e.1 = (r, x)
  · obtain ⟨⟨e, k⟩, he, rfl⟩ := h1
    exact (h.rank _ he hr).symm.dvd
  · rw [rank_eq_zero h1, pow_zero]
    exact one_dvd _

omit [Fact p.Prime] in
/-- *An upper bound on every page*, in the stem before the range and the one after it too. -/
theorem Holds.card_dvd (h : T.Holds p E) (hT : T.Complete) {r : ℤ} (hr : 2 ≤ r) {n s : ℤ}
    (h1 : T.first - 1 ≤ n) (h2 : n ≤ T.last + 1) :
    Nat.card (E.group r (n, s)) * p ^ T.used r (n, s) ∣ p ^ T.length (n, s) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 2 + k := ⟨(r - 2).toNat, by lia⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [used_two hT.1, pow_zero, mul_one, h.order n s h1 h2]
  | succ k ih =>
    have h3 := card_next (E := E) (r := 2 + k) (by lia) (w := (n, s) - (-1, 2 + (k : ℤ)))
      (x := (n, s)) (sub_add_cancel _ _) rfl
    have h4 := card_ker_mul_card_range (E.diff (2 + k) (n, s) ((n, s) + (-1, 2 + (k : ℤ))))
    have h5 := h.rank_dvd (r := 2 + k) (by lia) (n, s)
    have h6 := h.rank_dvd (r := 2 + k) (by lia) ((n, s) - (-1, 2 + (k : ℤ)))
    rw [sub_add_cancel] at h6
    simp only [Nat.cast_succ, ← add_assoc]
    rw [used_succ, pow_add, pow_add]
    refine Dvd.dvd.trans ?_ (ih (by lia))
    rw [← h4, ← h3]
    refine (mul_dvd_mul_left _ (mul_dvd_mul (mul_dvd_mul_left _ h5) h6)).trans (dvd_of_eq ?_)
    ring

/-- The order on the page $`r` divides $`p` to the length that is left. -/
lemma Holds.card_dvd_left (h : T.Holds p E) (hT : T.Complete) {r : ℤ} (hr : 2 ≤ r) {n s : ℤ}
    (h1 : T.first - 1 ≤ n) (h2 : n ≤ T.last + 1) :
    Nat.card (E.group r (n, s)) ∣ p ^ T.left r (n, s) := by
  have hp : p.Prime := Fact.out
  have h3 := h.card_dvd hT hr h1 h2 (s := s)
  have h4 : T.used r (n, s) ≤ T.length (n, s) :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 ((Dvd.intro_left _ rfl).trans h3)
  refine Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos (T.used r (n, s))) ?_
  rwa [left, ← pow_add, Nat.sub_add_cancel h4]

/-- *Every differential has the rank of the table*, for sources from the first stem to the one after
the last. For a differential in no list this is a theorem: a group is trivial, or the next
differential is injective and $`d \circ d = 0`. -/
theorem Holds.card_range (h : T.Holds p E) (hT : T.Complete) {r : ℤ} (hr : 2 ≤ r) {n s : ℤ}
    (h1 : T.first ≤ n) (h2 : n ≤ T.last + 1) :
    Nat.card (E.diff r (n, s) ((n, s) + (-1, r))).range = p ^ T.rank r (n, s) := by
  have hp : p.Prime := Fact.out
  by_cases h3 : ∃ e ∈ T.ranks, e.1 = (r, (n, s))
  · obtain ⟨⟨e, k⟩, he, rfl⟩ := h3
    exact h.rank _ he hr
  rw [rank_eq_zero h3, pow_zero]
  suffices h0 : E.diff r (n, s) ((n, s) + (-1, r)) = 0 by
    rw [h0, AddMonoidHom.range_zero, AddSubgroup.card_bot]
  have hy : ((n, s) + (-1, r) : ℤ × ℤ) = (n - 1, s + r) := rfl
  have b1 := h.card_dvd_left hT hr (by lia : T.first - 1 ≤ n) h2 (s := s)
  have b2 := h.card_dvd_left hT hr (by lia : T.first - 1 ≤ n - 1) (by lia) (s := s + r)
  have t1 : T.left r (n, s) = 0 → E.diff r (n, s) ((n, s) + (-1, r)) = 0 := fun h4 ↦
    eq_zero_of_card_eq_one _ (.inl (Nat.dvd_one.1 (by rwa [h4, pow_zero] at b1)))
  have t2 : T.left r (n - 1, s + r) = 0 → E.diff r (n, s) ((n, s) + (-1, r)) = 0 := fun h4 ↦
    eq_zero_of_card_eq_one _ (.inr (Nat.dvd_one.1 (by rwa [h4, pow_zero] at b2)))
  by_cases c1 : T.length (n, s) = 0
  · exact t1 (by rw [left, c1, Nat.zero_sub])
  by_cases c2 : T.length (n - 1, s + r) = 0
  · exact t2 (by rw [left, c2, Nat.zero_sub])
  obtain ⟨a, ha, ha'⟩ := exists_of_length_ne_zero c1
  obtain ⟨b, hb, hb'⟩ := exists_of_length_ne_zero c2
  have h4 := hT.2 a ha (by rw [ha']; exact h1) (by rw [ha']; exact h2) b hb (by rw [ha', hb'])
    (by rw [ha', hb']; lia)
  rw [ha', hb', show s + r - s = r by lia] at h4
  rcases h4 with h4 | h4 | h4 | h4 | h4
  · exact absurd h4 h3
  · exact h.zero _ h4 hr
  · exact t1 h4
  · exact t2 h4
  · -- the next differential is injective on the target
    let d' := E.diff r (n - 1, s + r) ((n - 1, s + r) + (-1, r))
    have k1 := card_ker_mul_card_range d'
    have k2 : p ^ T.left r (n - 1, s + r) ∣ Nat.card d'.range :=
      (pow_dvd_pow p h4).trans (h.rank_dvd hr _)
    have k0 : 0 < Nat.card (E.group r (n - 1, s + r)) :=
      Nat.pos_of_dvd_of_pos b2 (pow_pos hp.pos _)
    have k3 : Nat.card d'.ker = 1 := by
      have k4 : Nat.card (E.group r (n - 1, s + r)) ∣ Nat.card d'.range := b2.trans k2
      have k5 : 0 < Nat.card d'.range := Nat.pos_of_ne_zero fun h5 ↦ by
        rw [h5, mul_zero] at k1
        lia
      refine Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right k5 ?_)
      rwa [k1, one_mul]
    have k4 : d'.ker = ⊥ := AddSubgroup.card_eq_one.1 k3
    refine AddMonoidHom.ext fun g ↦ ?_
    have k5 : E.diff r (n, s) ((n, s) + (-1, r)) hr g ∈ d'.ker :=
      congrArg (fun f : (E.page r hr).X (n, s) ⟶ _ ↦ f.hom g)
        ((E.page r hr).d_comp_d (n, s) (n - 1, s + r) ((n - 1, s + r) + (-1, r)))
    rw [k4] at k5
    exact AddSubgroup.mem_bot.1 k5

/-- *The order on every page*, in all stems of the range. -/
theorem Holds.card_page (h : T.Holds p E) (hT : T.Complete) {r : ℤ} (hr : 2 ≤ r) {n s : ℤ}
    (h1 : T.first ≤ n) (h2 : n ≤ T.last) :
    Nat.card (E.group r (n, s)) = p ^ T.left r (n, s) := by
  have hp : p.Prime := Fact.out
  suffices h0 : Nat.card (E.group r (n, s)) * p ^ T.used r (n, s) = p ^ T.length (n, s) by
    have h4 : T.used r (n, s) ≤ T.length (n, s) :=
      (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (Dvd.intro_left _ h0)
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (T.used r (n, s))) ?_
    rw [h0, left, ← pow_add, Nat.sub_add_cancel h4]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 2 + k := ⟨(r - 2).toNat, by lia⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [used_two hT.1, pow_zero, mul_one, h.order n s (by lia) (by lia)]
  | succ k ih =>
    have h3 := card_next (E := E) (r := 2 + k) (by lia) (w := (n, s) - (-1, 2 + (k : ℤ)))
      (x := (n, s)) (sub_add_cancel _ _) rfl
    have h4 := card_ker_mul_card_range (E.diff (2 + k) (n, s) ((n, s) + (-1, 2 + (k : ℤ))))
    have h5 := h.card_range hT (r := 2 + k) (by lia) h1 (by lia : n ≤ T.last + 1) (s := s)
    have h6 := h.card_range hT (r := 2 + k) (by lia) (n := n + 1) (s := s - (2 + k)) (by lia)
      (by lia)
    have e1 : ((n + 1, s - (2 + k)) : ℤ × ℤ) = (n, s) - (-1, 2 + (k : ℤ)) := by
      ext <;> simp
    rw [e1, sub_add_cancel] at h6
    simp only [Nat.cast_succ, ← add_assoc]
    rw [used_succ, pow_add, pow_add, ← ih (by lia), ← h4, ← h3, h5, h6]
    ring

end Pages

end RankTable

/-- *A later page is a quotient of a subgroup of an earlier one.* -/
theorem exists_surjective_page (E : StemSpectralSequence) {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    ∃ (S : AddSubgroup (E.group 2 x)) (f : S →+ E.group r x), Function.Surjective f := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r = 2 + k := ⟨(r - 2).toNat, by lia⟩
  induction k generalizing r with
  | zero =>
    obtain rfl : r = 2 := by simpa using hk
    exact ⟨⊤, AddSubgroup.subtype _, fun y ↦ ⟨⟨y, trivial⟩, rfl⟩⟩
  | succ k ih =>
    obtain ⟨S, f, hf⟩ := ih (r := 2 + k) (by lia) rfl
    obtain rfl : r = 2 + k + 1 := by rw [hk]; push_cast; ring
    let Q := (E.page (2 + k) (by lia)).sc x
    let e := (Q.abHomologyIso.symm ≪≫
      E.iso (2 + k) (2 + k + 1) x).addCommGroupIsoToAddEquiv
    let S' : AddSubgroup S := Q.g.hom.ker.comap f
    let g : S' →+ Q.g.hom.ker := f.addSubgroupComap _
    refine ⟨S'.map S.subtype, (e.toAddMonoidHom.comp ((QuotientAddGroup.mk' _).comp g)).comp
      (AddSubgroup.equivMapOfInjective S' S.subtype Subtype.val_injective).symm.toAddMonoidHom, ?_⟩
    refine (e.surjective.comp ((QuotientAddGroup.mk'_surjective _).comp ?_)).comp
      (AddEquiv.surjective _)
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := hf y
    exact ⟨⟨z, hy⟩, rfl⟩

namespace FiniteFiltration

variable {G : Type*} [AddCommGroup G] (F : FiniteFiltration G)

/-- *The order of a stage* is $`p` to the sum of the lengths from there on. -/
theorem card_stage {p : ℕ} {l : ℤ → ℕ} (h : ∀ s, Nat.card (F.Gr s) = p ^ l s) {a N : ℤ}
    (haN : a ≤ N) (hN : ∀ s, N ≤ s → l s = 0) :
    Nat.card (F.stage a) = p ^ ∑ s ∈ Finset.Ico a N, l s := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = N - k := ⟨(N - a).toNat, by lia⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, Finset.Ico_self, Finset.sum_empty, pow_zero]
    rw [F.stage_eq_bot fun s hs ↦ by rw [h, hN s hs, pow_zero], AddSubgroup.card_bot]
  | succ k ih =>
    have h1 : N - ((k + 1 : ℕ) : ℤ) + 1 = N - k := by push_cast; ring
    rw [F.card_step, h, h1, ih (by lia), ← pow_add,
      ← Finset.insert_Ico_add_one_left_eq_Ico (by lia : N - ((k + 1 : ℕ) : ℤ) < N), h1,
      Finset.sum_insert (by rw [Finset.mem_Ico]; lia)]

/-- *No hidden extension*: if in each filtration from $`a` on every class is detected by an element
killed by $`p`, then $`p` kills $`F^a`. -/
theorem stage_le_killedBy {p : ℕ} {a : ℤ}
    (h : ∀ s, a ≤ s → F.stage s ≤ F.stage (s + 1) ⊔ killedBy G p) : F.stage a ≤ killedBy G p := by
  obtain ⟨N, hN⟩ := F.exists_stage_eq_bot
  rcases le_total N a with h1 | h1
  · exact (F.antitone h1).trans (hN ▸ bot_le)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = N - k := ⟨(N - a).toNat, by lia⟩
  induction k with
  | zero => simp [hN]
  | succ k ih =>
    refine (h _ le_rfl).trans (sup_le ?_ le_rfl)
    rw [show N - ((k + 1 : ℕ) : ℤ) + 1 = N - k by push_cast; ring]
    exact ih (fun s hs ↦ h s (by lia)) (by lia)

/-- The last stage that is not zero is its own quotient. -/
lemma nsmul_eq_zero_of_last {p : ℕ} {s : ℤ} (h : F.stage (s + 1) = ⊥)
    (hp : ∀ g : F.Gr s, p • g = 0) : F.stage s ≤ killedBy G p := fun x hx ↦ by
  have h1 := (QuotientAddGroup.eq_zero_iff _).1 (hp (QuotientAddGroup.mk ⟨x, hx⟩))
  exact AddSubgroup.mem_bot.1 (h ▸ h1 : p • x ∈ (⊥ : AddSubgroup G))

end FiniteFiltration

/-- *A cyclic direct summand*: let $`H` have order $`p^m` and be killed by $`p`, and let $`x` be
killed by $`p^k` and generate $`G` together with $`H`. If $`|G| = p^{k + m}`, then
$`G \cong \mathbb{Z}/p^k \oplus (\mathbb{Z}/p)^m`. -/
theorem nonempty_addEquiv_of_split {G : Type*} [AddCommGroup G] {p k m : ℕ} [Fact p.Prime]
    {H : AddSubgroup G} (hG : Nat.card G = p ^ (k + m)) (hH : Nat.card H = p ^ m)
    (hp : H ≤ killedBy G p) {x : G} (hx : p ^ k • x = 0) (hs : H ⊔ .zmultiples x = ⊤) :
    Nonempty (G ≃+ ZMod (p ^ k) × (Fin m → ZMod p)) := by
  have h0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ k) := ⟨(pow_pos h0 k).ne'⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos h0 _).ne')
  obtain ⟨e⟩ := nonempty_addEquiv_of_card hH fun y ↦ Subtype.ext (hp y.2)
  have hx' : zmultiplesHom G x ((p ^ k : ℕ) : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, hx]
  let a : ZMod (p ^ k) →+ G := ZMod.lift (p ^ k) ⟨zmultiplesHom G x, hx'⟩
  have ha : a 1 = x := by
    have := ZMod.lift_coe (p ^ k) ⟨zmultiplesHom G x, hx'⟩ 1
    simpa using this
  let f : ZMod (p ^ k) × H →+ G := a.coprod H.subtype
  have hf : Function.Surjective f := by
    rw [← AddMonoidHom.range_eq_top, ← top_le_iff, ← hs, sup_le_iff, AddSubgroup.zmultiples_le]
    exact ⟨fun y hy ↦ ⟨(0, ⟨y, hy⟩), by simp [f]⟩, ⟨(1, 0), by simp [f, ha]⟩⟩
  have hc : Nat.card (ZMod (p ^ k) × H) = Nat.card G := by
    rw [Nat.card_prod, Nat.card_zmod, hH, hG, pow_add]
  have hb : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hc⟩
  exact ⟨(AddEquiv.ofBijective f hb).symm.trans ((AddEquiv.refl _).prodCongr e)⟩

/-! ## Reading a stem -/

/-- *How a stem is read.* The part of the group with a cyclic summand is in the filtration `cyclic`;
above it the filtrations in `lifts` need an input on extensions. -/
structure StemPlan where
  /-- The stem. -/
  stem : ℤ
  /-- The filtration of the cyclic summand. -/
  cyclic : ℤ
  /-- Its length. -/
  k : ℕ
  /-- The number of the other summands, of order $`p`. -/
  m : ℕ
  /-- The filtrations in which a class must be detected by an element killed by $`p`. -/
  lifts : List ℤ
  deriving DecidableEq

namespace RankTable

variable (T : RankTable) (N : ℤ) (big : List (ℤ × ℤ)) (P : StemPlan)

/-- *The plan fits the table*; nothing here is about topology, and `decide` checks it. All
filtrations and all differentials are below $`N`. Below the filtration `cyclic` nothing is left, in
it the length $`k`, above it $`m` in all. Above it each filtration is empty, or in `lifts`, or the
last one and killed by $`p`: because its length is $`1`, or because the page $`2` is (`big` lists
the positions where it is not). -/
def Fits : Prop :=
  (∀ a ∈ T.lengths, 0 ≤ a.1.2 ∧ a.1.2 < N) ∧ (2 ≤ N ∧ 0 ≤ P.cyclic ∧ P.cyclic < N) ∧
    (T.first ≤ P.stem ∧ P.stem ≤ T.last) ∧
    (∀ s ∈ Finset.Ico 0 P.cyclic, T.left N (P.stem, s) = 0) ∧
    T.left N (P.stem, P.cyclic) = P.k ∧
    ∑ s ∈ Finset.Ico (P.cyclic + 1) N, T.left N (P.stem, s) = P.m ∧
    ∀ s ∈ Finset.Ico (P.cyclic + 1) N, T.left N (P.stem, s) = 0 ∨ s ∈ P.lifts ∨
      (∀ u ∈ Finset.Ico (s + 1) N, T.left N (P.stem, u) = 0) ∧
        (T.left N (P.stem, s) = 1 ∨ (P.stem, s) ∉ big)

instance : Decidable (T.Fits N big P) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- No differential of the table is as long as $`N`. -/
def Short : Prop := ∀ e ∈ T.ranks, e.1.1 < N

instance : Decidable (T.Short N) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

variable {T N big P}

/-- After the last differential nothing changes. -/
lemma left_eq (h : T.Short N) {r : ℤ} (hr : N ≤ r) (x : ℤ × ℤ) : T.left r x = T.left N x := by
  rw [left, left]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
  simp [h e he, (h e he).trans_le hr]

end RankTable

/-- *What is assumed about extensions in a stem*, for a spectral sequence that converges to $`G`. -/
structure Extensions (p : ℕ) (P : StemPlan) {E : StemSpectralSequence} {G : Type*} [AddCommGroup G]
    (C : ConvergesTo E P.stem G) : Prop where
  /-- In the filtrations of the list every class is detected by an element killed by $`p`. -/
  lifts : ∀ s ∈ P.lifts, C.stage s ≤ C.stage (s + 1) ⊔ killedBy G p
  /-- If there is a cyclic summand and something above it, then some element that is killed by
  $`p^k` generates the group modulo the higher filtration. -/
  split : P.k ≠ 0 → P.m ≠ 0 →
    ∃ x : G, p ^ P.k • x = 0 ∧ C.stage (P.cyclic + 1) ⊔ .zmultiples x = ⊤

/-- *The group from the table*: $`\mathbb{Z}/p^k \oplus (\mathbb{Z}/p)^m`.

Proof. The table gives the orders of all quotients of the filtration (`Holds.card_page`). In the
filtrations above the cyclic one there is no hidden extension: by the hypothesis `lifts`, or because
it is the last one and its group is a quotient of a subgroup of the page $`2`. So this part is
killed by $`p`. If the cyclic part is not zero, it splits off by hypothesis, or it is everything and
is cyclic because the page $`2` is. -/
theorem RankTable.Holds.nonempty_addEquiv {T : RankTable} {N : ℤ} {big : List (ℤ × ℤ)}
    {P : StemPlan} {p : ℕ} [Fact p.Prime] {E : StemSpectralSequence} (h : T.Holds p E)
    (hT : T.Complete) (hN : T.Short N) (hP : T.Fits N big P)
    (hbig : ∀ s, 2 ≤ s → (P.stem, s) ∉ big → ∀ g : E.group 2 (P.stem, s), p • g = 0) (hc : 1 ≤ P.cyclic)
    (hcyc : P.k ≠ 0 → IsAddCyclic (E.group 2 (P.stem, P.cyclic)))
    {G : Type*} [AddCommGroup G] (C : ConvergesTo E P.stem G) (X : Extensions p P C) :
    Nonempty (G ≃+ ZMod (p ^ P.k) × (Fin P.m → ZMod p)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h1, ⟨h2, -, h4⟩, ⟨h5, h6⟩, h7, h8, h9, h10⟩ := hP
  set l : ℤ → ℕ := fun s ↦ T.left N (P.stem, s) with hl
  have g1 : ∀ s, Nat.card (C.Gr s) = p ^ l s := fun s ↦
    C.card_gr (r₁ := N) fun r hr hr' ↦ by rw [h.card_page hT hr h5 h6, left_eq hN hr']
  have g2 : ∀ s, N ≤ s → l s = 0 := fun s hs ↦ by
    have : T.length (P.stem, s) = 0 := by
      by_contra h0
      obtain ⟨a, ha, ha'⟩ := exists_of_length_ne_zero h0
      have := (h1 a ha).2
      rw [ha'] at this
      exact this.not_ge hs
    simp only [hl, left, this, Nat.zero_sub]
  have c1 : Nat.card (C.stage (P.cyclic + 1)) = p ^ P.m := by
    rw [C.card_stage g1 (by lia) g2, h9]
  have c2 : C.stage P.cyclic = ⊤ := by
    rw [← C.stage_zero]
    exact (C.stage_eq (by lia) fun s hs hs' ↦ by
      rw [g1, show l s = 0 from h7 s (Finset.mem_Ico.2 ⟨hs, hs'⟩), pow_zero]).symm
  have c3 : Nat.card G = p ^ (P.k + P.m) := by
    rw [← AddSubgroup.card_top, ← c2, C.card_step, g1, c1, ← pow_add, ← h8]
  -- the part above the cyclic one is killed by `p`
  have c4 : C.stage (P.cyclic + 1) ≤ killedBy G p := C.stage_le_killedBy fun s hs ↦ by
    rcases le_or_gt N s with hs' | hs'
    · rw [C.stage_eq_bot fun u hu ↦ by rw [g1, g2 u (hs'.trans hu), pow_zero]]
      exact bot_le
    rcases h10 s (Finset.mem_Ico.2 ⟨hs, hs'⟩) with h0 | h0 | ⟨h0, h11⟩
    · rw [C.stage_succ_eq (by rw [g1, show l s = 0 from h0, pow_zero])]
      exact le_sup_left
    · exact X.lifts s h0
    · refine le_sup_of_le_right (C.nsmul_eq_zero_of_last (C.stage_eq_bot fun u hu ↦ ?_) ?_)
      · rcases le_or_gt N u with hu' | hu'
        · rw [g1, g2 u hu', pow_zero]
        · rw [g1, show l u = 0 from h0 u (Finset.mem_Ico.2 ⟨hu, hu'⟩), pow_zero]
      · intro g
        rcases h11 with h11 | h11
        · have := card_nsmul_eq_zero' (x := g)
          rwa [g1, show l s = 1 from h11, pow_one] at this
        · obtain ⟨r₀, hr₀⟩ := C.gr_equiv s
          obtain ⟨e⟩ := hr₀ (max 2 r₀) (le_max_left _ _) (le_max_right _ _)
          obtain ⟨S, f, hf⟩ := exists_surjective_page E (le_max_left 2 r₀) (P.stem, s)
          obtain ⟨y, hy⟩ := hf (e g)
          apply e.injective
          rw [map_nsmul, ← hy, ← map_nsmul, map_zero,
            show p • y = 0 from Subtype.ext (hbig _ (by lia) h11 y.1), map_zero]
  by_cases hk : P.k = 0
  · refine nonempty_addEquiv_of_split c3 c1 c4 (x := 0) (nsmul_zero _) ?_
    rw [C.stage_succ_eq (by rw [g1, show l P.cyclic = 0 from h8.trans hk, pow_zero]), c2, top_sup_eq]
  by_cases hm : P.m = 0
  · -- only the cyclic part
    rw [hm, pow_zero] at c1
    have c5 : C.stage (P.cyclic + 1) = ⊥ := AddSubgroup.card_eq_one.1 c1
    have := hcyc hk
    obtain ⟨r₀, hr₀⟩ := C.gr_equiv P.cyclic
    obtain ⟨e⟩ := hr₀ (max 2 r₀) (le_max_left _ _) (le_max_right _ _)
    obtain ⟨S, f, hf⟩ := exists_surjective_page E (le_max_left 2 r₀) (P.stem, P.cyclic)
    have c6 : IsAddCyclic (C.Gr P.cyclic) :=
      isAddCyclic_of_surjective (e.symm.toAddMonoidHom.comp f) (e.symm.surjective.comp hf)
    obtain ⟨g, hg⟩ := c6.exists_generator
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    refine nonempty_addEquiv_of_split c3 (by rw [c1, hm, pow_zero]) c4 (x := x) ?_ ?_
    · have := card_nsmul_eq_zero' (x := x)
      rwa [c3, hm, add_zero] at this
    · rw [c5, bot_sup_eq, AddSubgroup.eq_top_iff']
      intro y
      obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1
        (hg (QuotientAddGroup.mk ⟨y, c2 ▸ AddSubgroup.mem_top y⟩))
      have h12 := (QuotientAddGroup.eq (s := (C.stage (P.cyclic + 1)).addSubgroupOf _)).1 hi
      have h13 : -(i • x) + y ∈ C.stage (P.cyclic + 1) := h12
      rw [c5, AddSubgroup.mem_bot, neg_add_eq_zero] at h13
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨i, h13⟩
  · obtain ⟨x, hx, hs⟩ := X.split hk hm
    exact nonempty_addEquiv_of_split c3 c1 c4 hx hs

end AtlasOfSpheres.Conditional
