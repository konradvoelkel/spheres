import AtlasOfSpheres.Theory.Conditional.CyclicTower
import AtlasOfSpheres.Theory.Conditional.FiltrationPieces
import AtlasOfSpheres.Theory.Conditional.Reader
import AtlasOfSpheres.Theory.Conditional.TwoPrimary94

/-!
# Conditional: from rows for the top cell of $`S/2` to the 2-primary stem

*Conditional.* As in `Reader.lean`, the theorems have hypotheses that are not proved in Lean. The
reader there needs a named row for every class under $`S \to S/2`. Here the other end of the
cofibre sequence is used, the map $`S/2 \to S^1` to the top cell: what comes from there is killed by
$`2`. The tables often say that a class comes from there without a name for the source, and this is
enough.

* `TopCellTable`: the lines of a stem, the filtrations in which every class comes from the top cell,
  and the multiplications by $`2`.
* `TopCellTable.Lifts`, `TopCellTable.Hypotheses`: that the lists are right for a group, without and
  with the multiplications by $`2`.
* `TopCellTable.card_eq`, `TopCellTable.card_multiples_le`: the order $`2^N`, and
  $`|2G| \leq 2^m`, for $`m` classes that are not known to come from the top cell.
* `TopCellTable.nonempty_addEquiv_of_isTower`, `TopCellTable.nonempty_addEquiv_of_nil`: *the group*,
  if the doubles form one tower, or if there are none.

*The deduction.* The image $`K` of the top cell has all classes in the listed filtrations, so
$`|K| \geq 2^{N - m}`. It is killed by $`2`, so $`|2G| \leq 2^m`.

## Generality

Any stem, any lists; the prime is $`2`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemSpectralSequence

/-- *The lists for a stem.* -/
structure TopCellTable where
  /-- The stem. -/
  stem : ℤ
  /-- The lines of the Adams spectral sequence: filtration and fate. -/
  rows : List Row
  /-- The filtrations in which every class that is left comes from the top cell of $`S/2`. -/
  lifts : List ℤ
  /-- The multiplications by $`2`: filtration and jump. -/
  doubles : List (ℤ × ℤ)

namespace TopCellTable

variable (T : TopCellTable)

/-- The number of permanent lines. -/
def permanents : ℕ := T.rows.countP (·.2 = .permanent)

/-- The number of permanent lines in the listed filtrations. -/
def lifted : ℕ := T.rows.countP (fun x ↦ x.2 = .permanent ∧ x.1 ∈ T.lifts)

/-- *The lines make sense*: the differentials have length at least $`2`, and the filtrations lie
between $`0` and $`200`. -/
def Sound : Prop :=
  ∀ x ∈ T.rows, x.2.Alive 2 ∧ (x.2.Alive 200 → x.2 = .permanent) ∧ 0 ≤ x.1 ∧ x.1 < 200

instance : Decidable T.Sound := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- *The lists fit together*: nothing here is about topology, and `decide` checks it. -/
def Fits : Prop := T.Sound ∧ T.permanents = T.lifted + T.doubles.length

instance : Decidable T.Fits := inferInstanceAs (Decidable (_ ∧ _))

/-- *The lines and the filtrations from the top cell are right for the group $`G`.* The fields are
hypotheses of the conditional theorems; none is proved in Lean. -/
structure Lifts (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem. -/
  S : ConvergingStem T.stem
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)
  /-- *The lines of the stem.* -/
  rows : HasRows S.E T.stem T.rows
  /-- The next stem of $`S/2`. -/
  M : Type
  /-- It is an abelian group. -/
  [groupM : AddCommGroup M]
  /-- The map to the top cell (standard). -/
  q : M →+ S.Group
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q x = 0
  /-- *In the listed filtrations every element comes from the top cell*, up to elements of higher
  filtration (table). -/
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)

attribute [instance] Lifts.groupM

/-- *All lists are right for the group $`G`.* -/
structure Hypotheses (G : Type*) [AddCommGroup G] extends T.Lifts G where
  /-- *The multiplications by $`2`* (table). -/
  tower : (filtration finite_S).Tower T.doubles

variable {T} {G : Type*} [AddCommGroup G]

/-- The orders of the quotients of the filtration. -/
lemma card_gr (h : T.Sound) (H : T.Lifts G) (s : ℤ) :
    Nat.card ((filtration H.finite_S).Gr s) = 2 ^ T.rows.count (s, .permanent) :=
  H.rows.card_gr (b := 200) (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h x hx).2.1)
    (convergesTo H.finite_S H.rows.finite) s

/-- The product over the filtrations of the permanent lines with a property. -/
lemma prod_count (h : T.Sound) (p : ℤ → Prop) [DecidablePred p] :
    ∏ s ∈ Finset.range 200, (if p (s : ℤ) then 2 ^ T.rows.count ((s : ℤ), .permanent) else 1) =
      2 ^ T.rows.countP (fun x ↦ x.2 = .permanent ∧ p x.1) := by
  rw [List.countP_eq_length_filter, ← prod_two_pow_countP (fun x : Row ↦ x.1) _ (M := 200)
    fun x hx ↦ (h x (List.mem_of_mem_filter hx)).2.2]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [List.countP_filter]
  split_ifs with hs
  · refine congrArg _ (List.countP_congr fun x _ ↦ ?_)
    obtain ⟨a, b⟩ := x
    simp only [beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, hs⟩
    · rintro ⟨rfl, rfl, _⟩
      exact ⟨rfl, rfl⟩
  · rw [List.countP_eq_zero.2, pow_zero]
    intro x _ hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hs (hx.1 ▸ hx.2.2)

lemma stage_200 (h : T.Sound) (H : T.Lifts G) : (filtration H.finite_S).stage 200 = ⊥ :=
  FiniteFiltration.stage_eq_bot _ fun s hs ↦ by
    rw [card_gr h H, List.count_eq_zero.2 fun hx ↦ absurd (h _ hx).2.2.2 (by simpa using hs),
      pow_zero]

/-- *The order*: $`2` to the number of permanent lines. -/
theorem card_eq (h : T.Sound) (H : T.Lifts G) : Nat.card H.S.Group = 2 ^ T.permanents := by
  rw [(filtration H.finite_S).card_eq_prod (N := 200) (stage_200 h H)]
  refine (Finset.prod_congr rfl fun s _ ↦ ?_).trans ((prod_count h fun _ ↦ True).trans ?_)
  · rw [card_gr h H, ite_eq_left trivial]
  · simp only [and_true, permanents]

/-- *The elements killed by $`2` have all classes in the listed filtrations.* -/
lemma Lifts.card_classes_ge (H : T.Lifts G) (h : T.Sound) {s : ℤ} (hs : s ∈ T.lifts) :
    2 ^ T.rows.count (s, .permanent) ≤
      Nat.card ((filtration H.finite_S).classes (killedBy H.S.Group 2) s) := by
  have hf : Finite H.S.Group :=
    Nat.finite_of_card_ne_zero (by rw [card_eq h H]; positivity)
  rw [← card_gr h H, ← AddSubgroup.card_top (G := (filtration H.finite_S).Gr s)]
  refine Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le fun g _ ↦ ?_)
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨x, hx⟩ := H.lifts s hs y hy
  have hqx : H.q x ∈ (filtration H.finite_S).stage s := by
    simpa using sub_mem hy ((filtration H.finite_S).antitone (by lia) hx)
  refine AddSubgroup.mem_map.2 ⟨⟨H.q x, hqx⟩, ?_, ?_⟩
  · exact H.two_q x
  · refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
    exact hx

/-- A bound for the multiples of $`2` from one for the elements killed by $`2`. -/
lemma card_multiples_le_of_killedBy (h : T.Sound) {l m : ℕ} (hm : T.permanents = l + m)
    (H : T.Lifts G) (h1 : 2 ^ l ≤ Nat.card (killedBy H.S.Group 2)) :
    Nat.card (multiples H.S.Group 2) ≤ 2 ^ m := by
  have h2 := StemSpectralSequence.card_ker_mul_card_range (nsmulAddMonoidHom (α := H.S.Group) 2)
  have h3 : Nat.card (killedBy H.S.Group 2) * Nat.card (multiples H.S.Group 2) =
      2 ^ T.permanents := h2.trans (card_eq h H)
  rw [hm, pow_add] at h3
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h1).trans h3.le) (by positivity)

/-- *At most $`2^m` multiples of $`2`*, for $`m` classes outside the listed filtrations. -/
theorem card_multiples_le (h : T.Sound) {m : ℕ} (hm : T.permanents = T.lifted + m)
    (H : T.Lifts G) : Nat.card (multiples H.S.Group 2) ≤ 2 ^ m := by
  have hf : Finite H.S.Group :=
    Nat.finite_of_card_ne_zero (by rw [card_eq h H]; positivity)
  refine card_multiples_le_of_killedBy h hm H ?_
  rw [lifted, ← prod_count h (· ∈ T.lifts)]
  refine (filtration H.finite_S).prod_le_card _ fun s _ ↦ ?_
  split_ifs with hs
  · exact H.card_classes_ge h hs
  · exact Nat.card_pos

/-- *The same with one more element killed by $`2`*, in a filtration that is not in the list since
not all of its classes come from the top cell. -/
theorem card_multiples_le_of_mem (h : T.Sound) {m : ℕ} (hm : T.permanents = T.lifted + 1 + m)
    (H : T.Lifts G) {t : ℕ} (ht : (t : ℤ) ∉ T.lifts) (ht' : t < 200) {u : H.S.Group}
    (hu : u ∈ (filtration H.finite_S).stage t) (hu' : u ∉ (filtration H.finite_S).stage (t + 1))
    (h2 : 2 • u = 0) : Nat.card (multiples H.S.Group 2) ≤ 2 ^ m := by
  have hf : Finite H.S.Group :=
    Nat.finite_of_card_ne_zero (by rw [card_eq h H]; positivity)
  refine card_multiples_le_of_killedBy h hm H ?_
  have h1 : 2 ^ (T.lifted + 1) = ∏ s ∈ Finset.range 200,
      ((if (s : ℤ) ∈ T.lifts then 2 ^ T.rows.count ((s : ℤ), .permanent) else 1) *
        if s = t then 2 else 1) := by
    rw [Finset.prod_mul_distrib, prod_count h (· ∈ T.lifts), Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_range.2 ht'), pow_succ, lifted]
  rw [h1]
  refine (filtration H.finite_S).prod_le_card _ fun s _ ↦ ?_
  split_ifs with hs h3 h3
  · exact absurd (h3 ▸ hs) ht
  · rw [mul_one]
    exact H.card_classes_ge h hs
  · subst h3
    have : Nontrivial ((filtration H.finite_S).classes (killedBy H.S.Group 2) (s : ℤ)) := by
      refine ⟨⟨⟨QuotientAddGroup.mk' _ ⟨u, hu⟩, AddSubgroup.mem_map.2 ⟨⟨u, hu⟩, h2, rfl⟩⟩, 0,
        fun h5 ↦ hu' ?_⟩⟩
      exact AddSubgroup.mem_addSubgroupOf.1
        ((QuotientAddGroup.eq_zero_iff _).1 (congrArg Subtype.val h5))
    rw [one_mul]
    exact Finite.one_lt_card
  · exact Nat.card_pos

/-- *The reader for one tower.* With $`h` doubles in one tower and $`r + 1` classes from the top
cell the group is $`(\mathbb{Z}/2)^r \oplus \mathbb{Z}/2^{h + 1}`. -/
theorem nonempty_addEquiv_of_isTower (h : T.Fits) (ht : FiniteFiltration.IsTower T.doubles)
    (h0 : T.doubles ≠ []) {r : ℕ} (hr : T.permanents = r + T.doubles.length + 1)
    (H : T.Hypotheses G) :
    Nonempty (G ≃+ (Fin r → ZMod 2) × ZMod (2 ^ (T.doubles.length + 1))) := by
  obtain ⟨z, hz⟩ := H.tower.exists_ne_zero ht h0 H.raises
  exact (nonempty_addEquiv_of_tower (by rw [card_eq h.1 H.toLifts, hr])
    (card_multiples_le h.1 h.2 H.toLifts) hz).map
    H.equiv.symm.trans

/-- *All lists are right, and one more element is known that is killed by $`2`*: in filtration $`t`,
where only some of the classes come from the top cell. -/
structure HypothesesPlus (T : TopCellTable) (t : ℕ) (G : Type*) [AddCommGroup G] extends
    T.Hypotheses G where
  /-- The element. -/
  u : S.Group
  /-- Its filtration. -/
  u_mem : u ∈ (filtration finite_S).stage t
  /-- Its filtration is not higher. -/
  u_not_mem : u ∉ (filtration finite_S).stage (t + 1)
  /-- *It is killed by $`2`* (table). -/
  two_u : 2 • u = 0

/-- *The reader for one tower and one more element killed by $`2`.* -/
theorem nonempty_addEquiv_of_isTower_plus (h : T.Sound) {t : ℕ}
    (hm : T.permanents = T.lifted + 1 + T.doubles.length) (h1 : (t : ℤ) ∉ T.lifts) (h2 : t < 200)
    (ht : FiniteFiltration.IsTower T.doubles) (h0 : T.doubles ≠ []) {r : ℕ}
    (hr : T.permanents = r + T.doubles.length + 1) (H : T.HypothesesPlus t G) :
    Nonempty (G ≃+ (Fin r → ZMod 2) × ZMod (2 ^ (T.doubles.length + 1))) := by
  obtain ⟨z, hz⟩ := H.tower.exists_ne_zero ht h0 H.raises
  exact (nonempty_addEquiv_of_tower (by rw [card_eq h H.toLifts, hr])
    (card_multiples_le_of_mem h hm H.toLifts h1 h2 H.u_mem H.u_not_mem H.two_u) hz).map
    H.equiv.symm.trans

/-- *The reader without doubles*: the group is $`(\mathbb{Z}/2)^N`. -/
theorem nonempty_addEquiv_of_nil (h : T.Fits) (h0 : T.doubles = []) (H : T.Hypotheses G) :
    Nonempty (G ≃+ (Fin T.permanents → ZMod 2)) := by
  have hle := card_multiples_le h.1 h.2 H.toLifts
  rw [h0, List.length_nil, pow_zero] at hle
  have : Finite H.S.Group := Nat.finite_of_card_ne_zero (by rw [card_eq h.1 H.toLifts]; positivity)
  have : Subsingleton (multiples H.S.Group 2) := Finite.card_le_one_iff_subsingleton.1 hle
  exact (nonempty_addEquiv_of_card (card_eq h.1 H.toLifts) fun x ↦
    congrArg Subtype.val (Subsingleton.elim (⟨2 • x, x, rfl⟩ : multiples H.S.Group 2) 0)).map
      H.equiv.symm.trans

end TopCellTable

end AtlasOfSpheres.Conditional
