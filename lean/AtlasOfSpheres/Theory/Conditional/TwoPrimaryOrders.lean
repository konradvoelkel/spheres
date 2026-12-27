import AtlasOfSpheres.Theory.Conditional.Reader
import AtlasOfSpheres.Theory.Conditional.FiltrationPieces
import AtlasOfSpheres.Theory.Conditional.RowsModel

/-!
# Conditional: bounds for the orders of the 2-primary stems 91 to 127

*Conditional.* The hypotheses are not proved in Lean, so nothing here proves an order.

* `twoPrimary_stem_order_bounds`: *for each stem $`n` from $`91` to $`124` the 2-primary group has
  order $`2^k` with $`k` in the range of `orderBounds`.*
* `twoPrimary_stem_order_bounds_settled`: the narrower ranges of `settledBounds`, if $`16` open
  lines are settled as we conclude.
* `twoPrimary_stem_order_bounds_capped`: the ranges of `cappedBounds`, if moreover the places for
  the targets are counted.
* `twoPrimary_stem_order_bounds_narrow`: the ranges of `narrowBounds`, to the stem $`127`, if
  moreover five open differentials are not zero.
* `twoPrimary_stem_orders_linked`: the orders of $`99` and $`100` determine each other, and so for
  $`103`, $`106` and $`111` and the stem after it.
* `CountedRows E n N a o`: the stem $`n` has $`N` classes on the page $`2`, and between $`a` and
  $`a + o` of them support a differential that is not zero.
* `card_bounds`: the count for one stem.
* `exists_model_orderBounds`, `exists_model_settledBounds`, `exists_model_cappedBounds`,
  `exists_model_narrowBounds`: the hypotheses do not contradict each other.

*What is assumed.* Four numbers for each stem from $`91` to $`125`: the stem, the number of its
lines in the machine table of Lin, Wang and Xu, the number of lines with a known differential, and
the number of open lines. For the first theorem all are counted in the table; no argument of ours
and no other source is used. For the second one $`16` open lines are settled: one by the table
itself, two by other published sources and thirteen by arguments of ours that nobody outside has
checked. For the third one the number of open lines that can support a differential is bounded,
since each needs a target of its own. For the fourth one five more differentials are known, by
arguments of ours, and the list goes on to the stem $`128`.

*The deduction.* A differential out of the stem $`n + 1` is one into the stem $`n`. So of the $`N`
classes of the stem $`n` those are left that do not support a differential and are not hit by one
from the stem $`n + 1`. If $`k` classes are left, then
$`N - (a + o) - (a' + o') \leq k \leq N - a - a'`, with $`a'` and $`o'` for the stem $`n + 1`.

## Generality

The count holds for every stem of every spectral sequence with this indexing. The prime is $`2`.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`.
* W. Lin, G. Wang, Z. Xu, _Machine proofs for Adams differentials and extension problems_,
  arXiv 2412.10876v2, Notation 3.5: how a line is read.
-/

namespace AtlasOfSpheres.Conditional

open StemSpectralSequence

/-! ## The count -/

/-- The line supports a differential. -/
def Fate.IsSource : Fate → Bool
  | .supports _ => true
  | _ => false

/-- The line is hit. -/
def Fate.IsTarget : Fate → Bool
  | .hit _ => true
  | _ => false

/-- *What is assumed about one stem*: there is a list of lines that is right for it, with $`N`
lines, of which at least $`a` and at most $`a + o` support a differential. -/
def CountedRows (E : StemSpectralSequence) (n : ℤ) (N a o : ℕ) : Prop :=
  ∃ L : List Row, HasRows E n L ∧ (∀ x ∈ L, x.2.Alive 2 ∧ 0 ≤ x.1) ∧ L.length = N ∧
    a ≤ L.countP (·.2.IsSource) ∧ L.countP (·.2.IsSource) ≤ a + o

/-- Each line is one of three. -/
lemma length_eq_add (L : List Row) : L.length =
    L.countP (·.2 = .permanent) + L.countP (·.2.IsTarget) + L.countP (·.2.IsSource) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨s, f⟩ := x
    simp only [List.length_cons, List.countP_cons, ih]
    rcases f with _ | r | r <;> simp [Fate.IsTarget, Fate.IsSource] <;> lia

/-- The place that a line with a differential hits. -/
def hitOf : Row → Option Row
  | (s, .supports r) => some (s + r, .hit r)
  | _ => none

/-- *A differential out of the stem $`n + 1` is one into the stem $`n`.* -/
lemma countP_isTarget {E : StemSpectralSequence} {n : ℤ} {L L' : List Row} (h : HasRows E n L)
    (h' : HasRows E (n + 1) L') (hL : ∀ x ∈ L, x.2.Alive 2) (hL' : ∀ x ∈ L', x.2.Alive 2) :
    L.countP (·.2.IsTarget) = L'.countP (·.2.IsSource) := by
  have h1 : ∀ r, 2 ≤ r → ∀ s, L.count (s + r, .hit r) = L'.count (s, .supports r) := by
    intro r hr s
    have h2 := h.card_in r hr (s + r)
    have h3 := h'.card_out r hr s
    rw [add_sub_cancel_right] at h2 h3
    exact Nat.pow_right_injective le_rfl (h2.symm.trans h3)
  have h4 : (L.filter (·.2.IsTarget)).Perm (L'.filterMap hitOf) := by
    rw [List.perm_iff_count]
    rintro ⟨t, f⟩
    have none' : ∀ f : Fate, f.IsTarget = false →
        (L.filter (·.2.IsTarget)).count (t, f) = (L'.filterMap hitOf).count (t, f) := by
      intro f hf
      rw [List.count_eq_zero.2, List.count_eq_zero.2]
      · intro h5
        obtain ⟨⟨s, g⟩, -, h6⟩ := List.mem_filterMap.1 h5
        rcases g with _ | r | r <;> simp [hitOf] at h6
        rw [← h6.2] at hf
        simp [Fate.IsTarget] at hf
      · intro h5
        have h6 := (List.mem_filter.1 h5).2
        simp [hf] at h6
    rcases f with _ | r | r
    · exact none' _ rfl
    · rw [List.count_filter (by rfl)]
      by_cases hr : 2 ≤ r
      · have h5 := h1 r hr (t - r)
        rw [sub_add_cancel] at h5
        rw [h5]
        clear h5 h1 h' hL' none'
        induction L' with
        | nil => rfl
        | cons x L' ih =>
          obtain ⟨s, g⟩ := x
          rw [List.count_cons, ih, List.filterMap_cons]
          rcases g with _ | u | u
          · simp [hitOf]
          · simp [hitOf]
          · simp only [hitOf, List.count_cons]
            congr 1
            refine if_congr ?_ rfl rfl
            simp only [beq_iff_eq, Prod.mk.injEq, Fate.supports.injEq, Fate.hit.injEq]
            constructor <;> rintro ⟨h6, rfl⟩ <;> exact ⟨by lia, rfl⟩
      · rw [List.count_eq_zero.2 fun h5 ↦ hr (hL _ h5 r rfl), List.count_eq_zero.2]
        intro h5
        obtain ⟨⟨s, g⟩, h6, h7⟩ := List.mem_filterMap.1 h5
        rcases g with _ | u | u <;> simp [hitOf] at h7
        obtain ⟨-, rfl⟩ := h7
        exact hr (hL' _ h6 u rfl)
    · exact none' _ rfl
  rw [List.countP_eq_length_filter, h4.length_eq, List.length_filterMap_eq_countP]
  refine List.countP_congr fun x _ ↦ ?_
  obtain ⟨s, g⟩ := x
  rcases g with _ | u | u <;> simp [hitOf, Fate.IsSource]

/-- *The order* is $`2` to the number of permanent lines. -/
lemma HasRows.card_eq {E : StemSpectralSequence} {n : ℤ} {L : List Row} (h : HasRows E n L)
    (hL : ∀ x ∈ L, x.2.Alive 2 ∧ 0 ≤ x.1) {G : Type*} [AddCommGroup G] (C : ConvergesTo E n G) :
    Nat.card G = 2 ^ L.countP (·.2 = .permanent) := by
  -- a bound for the lengths and the filtrations
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ L, x.1 < M ∧ ∀ t ∈ x.2.length?, t < M := by
    clear h hL
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons x L ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max M (max (x.1 + 1).toNat ((x.2.length?.getD 0) + 1).toNat), fun y hy ↦ ?_⟩
      obtain rfl | hy := List.mem_cons.1 hy
      · refine ⟨by lia, fun t ht ↦ ?_⟩
        rw [Option.mem_def.1 ht, Option.getD_some]
        lia
      · exact ⟨by have := (hM y hy).1; lia, fun t ht ↦ by have := (hM y hy).2 t ht; lia⟩
  have hg : ∀ s, Nat.card (C.Gr s) = 2 ^ L.count (s, .permanent) := by
    refine h.card_gr (fun x hx ↦ (hL x hx).1) (b := M) (fun x hx h1 ↦ ?_) C
    obtain ⟨s, f⟩ := x
    rcases f with _ | r | r
    · rfl
    · exact absurd ((hM _ hx).2 r rfl) (h1 r rfl).not_gt
    · exact absurd ((hM _ hx).2 r rfl) (h1 r rfl).not_gt
  have hbot : C.stage M = ⊥ := C.stage_eq_bot fun s hs ↦ by
    rw [hg, List.count_eq_zero.2 fun hx ↦ absurd (hM _ hx).1 (by simpa using hs), pow_zero]
  rw [C.card_eq_prod (N := M) hbot, List.countP_eq_length_filter,
    ← prod_two_pow_countP (fun x : Row ↦ x.1) _ (M := M) fun x hx ↦
      ⟨(hL x (List.mem_of_mem_filter hx)).2, (hM x (List.mem_of_mem_filter hx)).1⟩]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [hg, List.countP_filter, List.count]
  refine congrArg _ (List.countP_congr fun x _ ↦ ?_)
  obtain ⟨a, b⟩ := x
  simp

/-- *Bounds for the order*, from the counts for two stems. -/
theorem card_bounds {E : StemSpectralSequence} {n : ℤ} {N a o N' a' o' : ℕ}
    (h : CountedRows E n N a o) (h' : CountedRows E (n + 1) N' a' o') {G : Type*} [AddCommGroup G]
    (C : ConvergesTo E n G) :
    ∃ k, Nat.card G = 2 ^ k ∧ N ≤ k + (a + o) + (a' + o') ∧ k + a + a' ≤ N := by
  obtain ⟨L, hL, h1, h2, h3, h4⟩ := h
  obtain ⟨L', hL', h1', -, h3', h4'⟩ := h'
  refine ⟨_, hL.card_eq h1 C, ?_⟩
  have h5 := length_eq_add L
  rw [countP_isTarget hL hL' (fun x hx ↦ (h1 x hx).1) (fun x hx ↦ (h1' x hx).1)] at h5
  lia

/-- *Two neighbouring orders determine each other*, if only the stem between the two known ones has
open lines: the number of differentials from the stem $`n + 1` to the stem $`n` enters both. -/
theorem card_link {E : StemSpectralSequence} {n : ℤ} {N a N' a' o' N'' a'' : ℕ}
    (h : CountedRows E n N a 0) (h' : CountedRows E (n + 1) N' a' o')
    (h'' : CountedRows E (n + 1 + 1) N'' a'' 0) {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (C : ConvergesTo E n G) (C' : ConvergesTo E (n + 1) G') :
    ∃ k k', Nat.card G = 2 ^ k ∧ Nat.card G' = 2 ^ k' ∧ k + a + N' = N + a'' + k' := by
  obtain ⟨L, hL, h1, h2, h3, h4⟩ := h
  obtain ⟨L', hL', h1', h2', -, -⟩ := h'
  obtain ⟨L'', hL'', h1'', -, h3'', h4''⟩ := h''
  refine ⟨_, _, hL.card_eq h1 C, hL'.card_eq h1' C', ?_⟩
  have h5 := length_eq_add L
  have h6 := length_eq_add L'
  rw [countP_isTarget hL hL' (fun x hx ↦ (h1 x hx).1) (fun x hx ↦ (h1' x hx).1)] at h5
  rw [countP_isTarget hL' hL'' (fun x hx ↦ (h1' x hx).1) (fun x hx ↦ (h1'' x hx).1)] at h6
  lia

/-! ## The stems 91 to 124 -/

/-- *The counts* (table): the stem, the number of lines, the number of lines with a known
differential out of the class, and the number of open lines. -/
def orderCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 11, 1), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 2),
    (96, 44, 16, 2), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 12, 1), (100, 53, 23, 4),
    (101, 61, 21, 1), (102, 59, 32, 1), (103, 46, 17, 2), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 1), (107, 54, 24, 3), (108, 53, 20, 1), (109, 67, 28, 1), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 3), (113, 65, 26, 1), (114, 56, 28, 3), (115, 58, 17, 2),
    (116, 68, 27, 0), (117, 80, 32, 2), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 3),
    (121, 69, 33, 6), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 2)]

/-- *The hypothesis*: the counts of the list are right for the spectral sequence $`E`. It is not
proved in Lean. -/
def OrderInputs (E : StemSpectralSequence) (T : List (ℤ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ T, CountedRows E c.1 c.2.1 c.2.2.1 c.2.2.2

/-- *The bounds*: the stem, and the range for the exponent of $`2`. -/
def orderBounds : List (ℤ × ℕ × ℕ) :=
  [(91, 5, 6), (92, 5, 6), (93, 8, 8), (94, 5, 7), (95, 12, 16), (96, 8, 10), (97, 7, 7),
    (98, 6, 7), (99, 8, 13), (100, 4, 9), (101, 6, 8), (102, 7, 10), (103, 6, 9), (104, 6, 7),
    (105, 5, 6), (106, 2, 6), (107, 6, 10), (108, 3, 5), (109, 6, 7), (110, 12, 12),
    (111, 13, 16), (112, 6, 10), (113, 7, 11), (114, 6, 11), (115, 12, 14), (116, 7, 9),
    (117, 4, 10), (118, 5, 13), (119, 7, 14), (120, 0, 8), (121, 3, 10), (122, 5, 7),
    (123, 5, 6), (124, 5, 7)]

/-- *The counts with $`16` open lines settled*: one by the table itself, two by other published
sources, thirteen by arguments of ours. -/
def settledCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 12, 0), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 0),
    (96, 44, 16, 0), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 13, 0), (100, 53, 23, 4),
    (101, 61, 21, 0), (102, 59, 33, 0), (103, 46, 17, 0), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 0), (107, 54, 24, 3), (108, 53, 21, 0), (109, 67, 29, 0), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 3), (113, 65, 27, 0), (114, 56, 28, 3), (115, 58, 17, 2),
    (116, 68, 27, 0), (117, 80, 32, 2), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 2),
    (121, 69, 34, 5), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 2)]

/-- *The bounds with $`16` open lines settled.* -/
def settledBounds : List (ℤ × ℕ × ℕ) :=
  [(91, 5, 5), (92, 5, 5), (93, 8, 8), (94, 7, 7), (95, 16, 16), (96, 10, 10), (97, 7, 7),
    (98, 6, 6), (99, 8, 12), (100, 5, 9), (101, 7, 7), (102, 9, 9), (103, 8, 9), (104, 6, 7),
    (105, 6, 6), (106, 3, 6), (107, 6, 9), (108, 3, 3), (109, 6, 6), (110, 12, 12),
    (111, 13, 16), (112, 6, 9), (113, 7, 10), (114, 6, 11), (115, 12, 14), (116, 7, 9),
    (117, 4, 10), (118, 5, 13), (119, 8, 14), (120, 0, 7), (121, 3, 9), (122, 5, 7), (123, 5, 6),
    (124, 5, 7)]

/-- *The bounds follow from the counts of two stems*; `decide` checks it. -/
def BoundsFit (T : List (ℤ × ℕ × ℕ × ℕ)) (B : List (ℤ × ℕ × ℕ)) : Prop :=
  ∀ b ∈ B, ∃ c ∈ T, ∃ c' ∈ T, c.1 = b.1 ∧ c'.1 = b.1 + 1 ∧
    (b.2.1 = 0 ∨ b.2.1 + (c.2.2.1 + c.2.2.2) + (c'.2.2.1 + c'.2.2.2) ≤ c.2.1) ∧
    c.2.1 ≤ b.2.2 + c.2.2.1 + c'.2.2.1

instance (T : List (ℤ × ℕ × ℕ × ℕ)) (B : List (ℤ × ℕ × ℕ)) : Decidable (BoundsFit T B) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

lemma boundsFit_orderBounds : BoundsFit orderCounts orderBounds := by decide +kernel

lemma boundsFit_settledBounds : BoundsFit settledCounts settledBounds := by decide +kernel

/-- The stems of the two lists. -/
lemma stems_orderBounds : orderBounds.map (·.1) = (List.range 34).map (fun i ↦ (91 + i : ℤ)) ∧
    settledBounds.map (·.1) = (List.range 34).map fun i ↦ (91 + i : ℤ) := by decide +kernel

/-- *Bounds for the orders, for any group to which the spectral sequence converges.* -/
theorem OrderInputs.card_bounds {E : StemSpectralSequence} {T : List (ℤ × ℕ × ℕ × ℕ)}
    (h : OrderInputs E T) {B : List (ℤ × ℕ × ℕ)} (hB : BoundsFit T B) {b : ℤ × ℕ × ℕ} (hb : b ∈ B)
    {G : Type*} [AddCommGroup G] (C : ConvergesTo E b.1 G) :
    ∃ k, Nat.card G = 2 ^ k ∧ b.2.1 ≤ k ∧ k ≤ b.2.2 := by
  obtain ⟨c, hc, c', hc', h1, h2, h3, h4⟩ := hB b hb
  obtain ⟨k, h5, h6, h7⟩ := Conditional.card_bounds (h1 ▸ h c hc) (h2 ▸ h c' hc') C
  exact ⟨k, h5, by lia, by lia⟩

/-- *Conditional*: the orders of the 2-primary stems $`91` to $`124` lie in the ranges of
`orderBounds`, if the counts of the machine table are right for a spectral sequence that converges
to them. -/
theorem twoPrimary_stem_order_bounds {E : StemSpectralSequence} (h : OrderInputs E orderCounts)
    {b : ℤ × ℕ × ℕ} (hb : b ∈ orderBounds) (C : ConvergesTo E b.1 (TwoPrimaryStem b.1)) :
    ∃ k, Nat.card (TwoPrimaryStem b.1) = 2 ^ k ∧ b.2.1 ≤ k ∧ k ≤ b.2.2 :=
  h.card_bounds boundsFit_orderBounds hb C

/-- *Conditional*: the narrower ranges of `settledBounds`, if $`16` open lines of the machine table
are settled as we conclude. -/
theorem twoPrimary_stem_order_bounds_settled {E : StemSpectralSequence}
    (h : OrderInputs E settledCounts) {b : ℤ × ℕ × ℕ} (hb : b ∈ settledBounds)
    (C : ConvergesTo E b.1 (TwoPrimaryStem b.1)) :
    ∃ k, Nat.card (TwoPrimaryStem b.1) = 2 ^ k ∧ b.2.1 ≤ k ∧ k ≤ b.2.2 :=
  h.card_bounds boundsFit_settledBounds hb C

/-- *The counts with caps*: as `settledCounts`, but the last number is the greatest number of the
open lines that can support a differential, by the places where such a differential could end. -/
def cappedCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 12, 0), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 0),
    (96, 44, 16, 0), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 13, 0), (100, 53, 23, 3),
    (101, 61, 21, 0), (102, 59, 33, 0), (103, 46, 17, 0), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 0), (107, 54, 24, 2), (108, 53, 21, 0), (109, 67, 29, 0), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 2), (113, 65, 27, 0), (114, 56, 28, 3), (115, 58, 17, 2),
    (116, 68, 27, 0), (117, 80, 32, 1), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 2),
    (121, 69, 34, 1), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 2)]

/-- *The bounds with caps.* -/
def cappedBounds : List (ℤ × ℕ × ℕ) :=
  [(91, 5, 5), (92, 5, 5), (93, 8, 8), (94, 7, 7), (95, 16, 16), (96, 10, 10), (97, 7, 7),
    (98, 6, 6), (99, 9, 12), (100, 6, 9), (101, 7, 7), (102, 9, 9), (103, 8, 9), (104, 6, 7),
    (105, 6, 6), (106, 4, 6), (107, 7, 9), (108, 3, 3), (109, 6, 6), (110, 12, 12),
    (111, 14, 16), (112, 7, 9), (113, 7, 10), (114, 6, 11), (115, 12, 14), (116, 8, 9),
    (117, 5, 10), (118, 5, 13), (119, 8, 14), (120, 4, 7), (121, 7, 9), (122, 5, 7), (123, 5, 6),
    (124, 5, 7)]

lemma boundsFit_cappedBounds : BoundsFit cappedCounts cappedBounds := by decide +kernel

/-- *Settling open lines only adds to the hypothesis*: if each count of `T` has one in `T'` for
the same stem with a smaller range for the number of differentials, then `T'` implies `T`. -/
lemma OrderInputs.mono {E : StemSpectralSequence} {T T' : List (ℤ × ℕ × ℕ × ℕ)}
    (h : OrderInputs E T') (hT : ∀ c ∈ T, ∃ d ∈ T', c.1 = d.1 ∧ c.2.1 = d.2.1 ∧
      c.2.2.1 ≤ d.2.2.1 ∧ d.2.2.1 + d.2.2.2 ≤ c.2.2.1 + c.2.2.2) : OrderInputs E T := by
  intro c hc
  obtain ⟨d, hd, h2, h3, h4, h5⟩ := hT c hc
  obtain ⟨L, hL, h6, h7, h8, h9⟩ := h d hd
  rw [h2, h3]
  exact ⟨L, hL, h6, h7, by lia, by lia⟩

/-- *The caps only add to the hypothesis.* -/
lemma OrderInputs.of_capped {E : StemSpectralSequence} (h : OrderInputs E cappedCounts) :
    OrderInputs E settledCounts :=
  h.mono (by decide +kernel)

/-- *Conditional*: the ranges of `cappedBounds`, if moreover not more of the open lines support a
differential than there are places left for the targets. -/
theorem twoPrimary_stem_order_bounds_capped {E : StemSpectralSequence}
    (h : OrderInputs E cappedCounts) {b : ℤ × ℕ × ℕ} (hb : b ∈ cappedBounds)
    (C : ConvergesTo E b.1 (TwoPrimaryStem b.1)) :
    ∃ k, Nat.card (TwoPrimaryStem b.1) = 2 ^ k ∧ b.2.1 ≤ k ∧ k ≤ b.2.2 :=
  h.card_bounds boundsFit_cappedBounds hb C

/-- *The counts with caps and the five differentials of 2026-12-27*, to the stem $`128`. As
`cappedCounts`, but the differentials out of $`(114, 6)`, $`(114, 12)`, $`(115, 6)`, $`(126, 6)`
and $`(126, 21)` are known, and so is that the open class in $`(125, 9)` is permanent. -/
def narrowCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 12, 0), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 0),
    (96, 44, 16, 0), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 13, 0), (100, 53, 23, 3),
    (101, 61, 21, 0), (102, 59, 33, 0), (103, 46, 17, 0), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 0), (107, 54, 24, 2), (108, 53, 21, 0), (109, 67, 29, 0), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 2), (113, 65, 27, 0), (114, 56, 30, 1), (115, 58, 18, 1),
    (116, 68, 27, 0), (117, 80, 32, 1), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 2),
    (121, 69, 34, 1), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 1),
    (126, 141, 40, 1), (127, 168, 93, 2), (128, 103, 51, 4)]

/-- *The bounds with the five differentials*, to the stem $`127`. -/
def narrowBounds : List (ℤ × ℕ × ℕ) :=
  [(91, 5, 5), (92, 5, 5), (93, 8, 8), (94, 7, 7), (95, 16, 16), (96, 10, 10), (97, 7, 7),
    (98, 6, 6), (99, 9, 12), (100, 6, 9), (101, 7, 7), (102, 9, 9), (103, 8, 9), (104, 6, 7),
    (105, 6, 6), (106, 4, 6), (107, 7, 9), (108, 3, 3), (109, 6, 6), (110, 12, 12),
    (111, 14, 16), (112, 7, 9), (113, 7, 8), (114, 6, 8), (115, 12, 13), (116, 8, 9),
    (117, 5, 10), (118, 5, 13), (119, 8, 14), (120, 4, 7), (121, 7, 9), (122, 5, 7), (123, 5, 6),
    (124, 6, 7), (125, 2, 4), (126, 5, 8), (127, 18, 24)]

lemma boundsFit_narrowBounds : BoundsFit narrowCounts narrowBounds := by decide +kernel

/-- The stems of the list. -/
lemma stems_narrowBounds :
    narrowBounds.map (·.1) = (List.range 37).map fun i ↦ (91 + i : ℤ) := by decide +kernel

/-- *The five differentials only add to the hypothesis.* -/
lemma OrderInputs.of_narrow {E : StemSpectralSequence} (h : OrderInputs E narrowCounts) :
    OrderInputs E cappedCounts :=
  h.mono (by decide +kernel)

/-- *Conditional*: the ranges of `narrowBounds`, if moreover the five differentials are not zero.
In the stems $`113`, $`114`, $`115` and $`124` they are narrower than those of `cappedBounds`, and
$`125`, $`126` and $`127` are new. -/
theorem twoPrimary_stem_order_bounds_narrow {E : StemSpectralSequence}
    (h : OrderInputs E narrowCounts) {b : ℤ × ℕ × ℕ} (hb : b ∈ narrowBounds)
    (C : ConvergesTo E b.1 (TwoPrimaryStem b.1)) :
    ∃ k, Nat.card (TwoPrimaryStem b.1) = 2 ^ k ∧ b.2.1 ≤ k ∧ k ≤ b.2.2 :=
  h.card_bounds boundsFit_narrowBounds hb C

/-- *The links*: the stem $`n`, and the difference of the exponents of the stems $`n` and
$`n + 1`. -/
def orderLinks : List (ℤ × ℤ) := [(99, 3), (103, 2), (106, -3), (111, 7)]

lemma orderLinks_check : ∀ l ∈ orderLinks, ∃ c ∈ settledCounts, ∃ c' ∈ settledCounts,
    ∃ c'' ∈ settledCounts, c.1 = l.1 ∧ c'.1 = l.1 + 1 ∧ c''.1 = l.1 + 1 + 1 ∧ c.2.2.2 = 0 ∧
      c''.2.2.2 = 0 ∧ (c.2.1 : ℤ) + c''.2.2.1 = l.2 + c.2.2.1 + c'.2.1 := by decide +kernel

/-- *Conditional*: the orders of the stems $`99` and $`100` determine each other, and so do those of
$`103` and $`104`, of $`106` and $`107`, and of $`111` and $`112`. The hypothesis is that of
`twoPrimary_stem_order_bounds_settled`. -/
theorem twoPrimary_stem_orders_linked {E : StemSpectralSequence} (h : OrderInputs E settledCounts)
    {l : ℤ × ℤ} (hl : l ∈ orderLinks) (C : ConvergesTo E l.1 (TwoPrimaryStem l.1))
    (C' : ConvergesTo E (l.1 + 1) (TwoPrimaryStem (l.1 + 1))) :
    ∃ k k' : ℕ, Nat.card (TwoPrimaryStem l.1) = 2 ^ k ∧
      Nat.card (TwoPrimaryStem (l.1 + 1)) = 2 ^ k' ∧ (k : ℤ) = k' + l.2 := by
  obtain ⟨c, hc, c', hc', c'', hc'', h1, h2, h3, h4, h5, h6⟩ := orderLinks_check l hl
  have i := h c hc
  have i'' := h c'' hc''
  rw [h1, h4] at i
  rw [h3, h5] at i''
  obtain ⟨k, k', h7, h8, h9⟩ := card_link i (h2 ▸ h c' hc') i'' C C'
  exact ⟨k, k', h7, h8, by lia⟩

/-! ## A model -/

/-- The lines of the stem $`m` that a line of the stem $`n`, not hit, contributes: itself, or the
place that it hits. -/
def seenIn (n m : ℤ) (x : Row) : List Row :=
  if m = n then [x] else if m = n - 1 then (hitOf x).toList else []

/-- One line of the model gives lines in two stems. -/
lemma hasRows_seenIn (n m : ℤ) {x : Row} (hx : x.2.Alive 2) (h0 : x.2.IsTarget = false) :
    HasRows (rowPiece n x) m (seenIn n m x) := by
  rw [seenIn]
  split_ifs with h1 h2
  · exact h1 ▸ hasRows_rowPiece n x hx
  all_goals
    obtain ⟨s, f⟩ := x
    rcases f with _ | r | r
  · exact ⟨fun t ↦ (card_single _ _).trans (by simp [h1, hitOf]),
      fun r hr t ↦ (card_range_constant _ hr _ _).trans (by simp [hitOf]),
      fun r hr t ↦ (card_range_constant _ hr _ _).trans (by simp [hitOf])⟩
  · simp [Fate.IsTarget] at h0
  · subst h2
    have h3 := hasRows_rowPiece (n - 1) (s + r, .hit r) hx
    rwa [rowPiece, sub_add_cancel, add_sub_cancel_right] at h3
  · exact ⟨fun t ↦ (card_single _ _).trans (by simp [h1]),
      fun r hr t ↦ (card_range_constant _ hr _ _).trans (by simp),
      fun r hr t ↦ (card_range_constant _ hr _ _).trans (by simp)⟩
  · simp [Fate.IsTarget] at h0
  · have hr : 2 ≤ r := hx r rfl
    refine ⟨fun t ↦ (card_pair Z2 _ le_rfl hr _).trans ?_,
      fun u hu t ↦ (card_range_pair Z2 _ hu (by ext <;> simp [sub_eq_add_neg])).trans ?_,
      fun u hu t ↦ (card_range_pair Z2 _ hu (by ext <;> simp)).trans ?_⟩
    · rw [ite_eq_right]
      · simp
      · simp only [Prod.ext_iff, Prod.fst_add, not_or, not_and]
        exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd (h.trans (by ring)) h2⟩
    · rw [ite_eq_right]
      · simp
      · simp only [Prod.ext_iff, not_and]
        exact fun _ h ↦ absurd h h1
    · rw [ite_eq_right]
      · simp
      · simp only [Prod.ext_iff, not_and]
        exact fun _ h ↦ absurd (show m = n - 1 by lia) h2

/-- The sum of the pieces for lines in several stems. -/
noncomputable def manyRows (D : List (ℤ × Row)) : StemSpectralSequence :=
  D.foldr (fun d E ↦ (rowPiece d.1 d.2).add E) (constant fun _ ↦ AddCommGrpCat.of PUnit)

/-- The lines of the model in the stem $`m`. -/
def linesIn (D : List (ℤ × Row)) (m : ℤ) : List Row := D.flatMap fun d ↦ seenIn d.1 m d.2

lemma hasRows_manyRows (m : ℤ) (D : List (ℤ × Row))
    (h : ∀ d ∈ D, d.2.2.Alive 2 ∧ d.2.2.IsTarget = false) :
    HasRows (manyRows D) m (linesIn D m) := by
  induction D with
  | nil => exact hasRows_rowsModel m [] (by simp)
  | cons d D ih =>
    rw [linesIn, List.flatMap_cons]
    exact (hasRows_seenIn d.1 m (h d (by simp)).1 (h d (by simp)).2).add
      (ih fun x hx ↦ h x (by simp [hx]))

lemma killedBy_manyRows (D : List (ℤ × Row)) : (manyRows D).KilledBy 2 := by
  induction D with
  | nil => exact killedBy_rowsModel 0 []
  | cons d D ih =>
    refine KilledBy.add ?_ ih
    obtain ⟨n, t, f⟩ := d
    rcases f with _ | u | u
    · refine killedBy_constant fun k g ↦ ?_
      have h : Nat.card (single (n, t) k) ∣ 2 := by
        rw [card_single]
        split_ifs <;> norm_num
      obtain ⟨m, hm⟩ := h
      rw [hm, mul_comm, mul_nsmul', card_nsmul_eq_zero', nsmul_zero]
    all_goals exact Nat.card_zmod 2 ▸ killedBy_pair Z2 _ _

/-- The lines of the model: in each stem $`a` lines support a $`d_2` from the filtration $`0`, and
the others that are not hit are permanent in the filtration $`0`. -/
def orderModelLines (T : List (ℤ × ℕ × ℕ × ℕ)) : List (ℤ × Row) :=
  (T.zip (T.tail.map (·.2.2.1) ++ [0])).flatMap fun (c, a') ↦
    List.replicate c.2.2.1 (c.1, 0, .supports 2) ++
      List.replicate (c.2.1 - c.2.2.1 - a') (c.1, 0, .permanent)

/-- *The model has the counts of the list*; `decide` checks it. -/
def ModelFits (T : List (ℤ × ℕ × ℕ × ℕ)) : Prop :=
  (∀ d ∈ orderModelLines T, d.2.2.Alive 2 ∧ d.2.2.IsTarget = false) ∧
    ∀ c ∈ T, (∀ x ∈ linesIn (orderModelLines T) c.1, x.2.Alive 2 ∧ 0 ≤ x.1 ∧
        (x.2.Alive 3 → x.2 = .permanent) ∧ (x.2 = .permanent → x.1 = 0)) ∧
      (linesIn (orderModelLines T) c.1).length = c.2.1 ∧
      (linesIn (orderModelLines T) c.1).countP (·.2.IsSource) = c.2.2.1

instance (T : List (ℤ × ℕ × ℕ × ℕ)) : Decidable (ModelFits T) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ ∈ _, _))

/-- A spectral sequence whose permanent lines lie in the filtration $`0` converges to a group killed
by $`2`. -/
lemma HasRows.exists_convergesTo {E : StemSpectralSequence} {n : ℤ} {L : List Row}
    (hR : HasRows E n L) (hk : E.KilledBy 2) (h1 : ∀ x ∈ L, x.2.Alive 2)
    (h0 : ∀ x ∈ L, x.2.Alive 3 → x.2 = .permanent)
    (h4 : ∀ x ∈ L, x.2 = .permanent → x.1 = 0) :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (ConvergesTo E n G) := by
  let F : FiniteFiltration (Fin (L.count (0, .permanent)) → ZMod 2) :=
    .pi fun _ ↦ .oneStep le_rfl
  have hF : ∀ s, Nat.card (F.Gr s) = 2 ^ L.count (s, .permanent) := fun s ↦ by
    rw [FiniteFiltration.card_gr_pi]
    simp only [FiniteFiltration.card_gr_oneStep]
    by_cases hs : s = 0
    · subst hs
      simp
    · rw [(List.count_eq_zero (a := (s, Fate.permanent))).2 fun h ↦ hs (h4 _ h rfl)]
      simp [hs]
  refine ⟨_, inferInstance,
    ⟨{ toFiniteFiltration := F, gr_equiv := fun s ↦ ⟨3, fun r hr h3 ↦ ?_⟩ }⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := nonempty_addEquiv_of_card (hF s) (fun g ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective g
    rw [← QuotientAddGroup.mk_nsmul]
    have : 2 • y = 0 := Subtype.ext (funext fun i ↦ by
      change 2 • (y : Fin _ → ZMod 2) i = 0
      rw [two_nsmul, CharTwo.add_self_eq_zero])
    rw [this, QuotientAddGroup.mk_zero])
  obtain ⟨e'⟩ := nonempty_addEquiv_of_card (hR.card_late h1 h0 hr h3 s) (hk r hr (n, s))
  exact ⟨e.trans e'.symm⟩

/-- A model of a list of counts. All open lines are permanent there. -/
theorem ModelFits.exists_model {T : List (ℤ × ℕ × ℕ × ℕ)} (h : ModelFits T) :
    ∃ E, OrderInputs E T ∧ ∀ c ∈ T,
      ∃ (G : Type) (_ : AddCommGroup G), Nonempty (ConvergesTo E c.1 G) := by
  refine ⟨manyRows (orderModelLines T), fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;>
    obtain ⟨h1, h2, h3⟩ := h.2 c hc
  · exact ⟨_, hasRows_manyRows c.1 _ h.1, fun x hx ↦ ⟨(h1 x hx).1, (h1 x hx).2.1⟩, h2, h3.ge,
      by rw [h3]; lia⟩
  · exact (hasRows_manyRows c.1 _ h.1).exists_convergesTo (killedBy_manyRows _)
      (fun x hx ↦ (h1 x hx).1) (fun x hx ↦ (h1 x hx).2.2.1) fun x hx ↦ (h1 x hx).2.2.2

/-- *The hypotheses do not contradict each other*: there is a spectral sequence with the counts of
the table, and in each stem from $`91` to $`125` it converges to a group. The orders are those at
the upper end. It is not the Adams spectral sequence. -/
theorem exists_model_orderBounds : ∃ E, OrderInputs E orderCounts ∧ ∀ c ∈ orderCounts,
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (ConvergesTo E c.1 G) :=
  ModelFits.exists_model (by decide +kernel)

/-- *The same for the counts with $`16` open lines settled.* -/
theorem exists_model_settledBounds : ∃ E, OrderInputs E settledCounts ∧ ∀ c ∈ settledCounts,
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (ConvergesTo E c.1 G) :=
  ModelFits.exists_model (by decide +kernel)

/-- *The same for the counts with caps.* -/
theorem exists_model_cappedBounds : ∃ E, OrderInputs E cappedCounts ∧ ∀ c ∈ cappedCounts,
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (ConvergesTo E c.1 G) :=
  ModelFits.exists_model (by decide +kernel)

/-- *The same with the five differentials.* -/
theorem exists_model_narrowBounds : ∃ E, OrderInputs E narrowCounts ∧ ∀ c ∈ narrowCounts,
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (ConvergesTo E c.1 G) :=
  ModelFits.exists_model (by decide +kernel)

end AtlasOfSpheres.Conditional
