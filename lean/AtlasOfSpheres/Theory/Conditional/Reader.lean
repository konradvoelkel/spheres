import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Conditional.CyclicTower
import AtlasOfSpheres.Theory.Conditional.Rows

/-!
# Conditional: from complete rows to the 2-primary stem

*Conditional.* The theorems of this file have hypotheses that are not proved in Lean: rows of the
tables of Lin, Wang and Xu for one stem, and their reading in homotopy. They say what follows from
such rows, once for all stems.

* `StemTable`: three lists for a stem. The lines of the Adams spectral sequence, the rows for the
  map $`i \colon S \to S/2`, and the rows for the multiplication by $`2`.
* `StemTable.Hypotheses`: that the three lists are right for a group.
* `StemTable.card_eq`, `StemTable.card_multiples_le`: the order $`2^N` of the group, and
  $`|2G| \leq 2^h`. Here $`N` is the number of permanent lines and $`h` the number of doubles.
* `StemTable.nonempty_addEquiv`: if the doubles form one tower, the group is
  $`(\mathbb{Z}/2)^r \oplus \mathbb{Z}/2^k`, with $`r` and $`k` read off the lists.

*The deduction.* The permanent lines give the order. The kernel of $`i` is $`2G`, and the image of
$`i` has at least $`2^{N - h}` elements, so $`|2G| \leq 2^h`. The tower gives an element that is not
killed by $`2^h`. Then `nonempty_addEquiv_of_tower` applies.

*What it does not say.* As in `ThreePrimary.lean`, the theorems are about any spectral sequence with
these properties. If the doubles do not form one tower, the rows can leave several groups; then only
the order and the bound are proved here.

## Generality

Any stem, any lists; the prime is $`2`. `TwoPrimary110.lean` uses the same `CofibreRows`, and
`CompleteStems.lean` has the stems with complete rows.

## References

* W. Lin, G. Wang, Z. Xu, _Machine proofs for Adams differentials and extension problems_,
  arXiv 2412.10876v2, Notations 3.5 and 3.6; their tables, Zenodo 14875701.
-/

namespace AtlasOfSpheres.Conditional

open TauCeti

/-- The 2-primary part of the stable stem $`\pi^s_n` of the atlas: its elements of order a power of
$`2`. -/
abbrev TwoPrimaryStem (n : ℤ) : Type := AddCommGroup.primaryComponent (StableStem n) 2

/-- *A product over the filtrations counts a list.* -/
lemma prod_two_pow_countP {α : Type*} (f : α → ℤ) (L : List α) {M : ℕ}
    (hL : ∀ x ∈ L, 0 ≤ f x ∧ f x < M) :
    ∏ t ∈ Finset.range M, 2 ^ L.countP (fun x ↦ f x = (t : ℤ)) = 2 ^ L.length := by
  rw [Finset.prod_pow_eq_pow_sum]
  refine congrArg _ ?_
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨h0, h1⟩ := hL x List.mem_cons_self
    simp only [List.countP_cons, List.length_cons, Finset.sum_add_distrib]
    rw [ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)]
    refine congrArg _ ?_
    rw [Finset.sum_eq_single (f x).toNat]
    · simp [Int.toNat_of_nonneg h0]
    · intro b _ hb
      have : f x ≠ b := fun h ↦ hb (by rw [h, Int.toNat_natCast])
      simp [this]
    · intro h
      exact absurd (Finset.mem_range.2 (by lia)) h

/-- The number of rows (filtration, jump) with target in the filtration $`t`. -/
def targets (L : List (ℤ × ℤ)) (t : ℕ) : ℕ := L.countP fun x ↦ x.1 + x.2 = (t : ℤ)

/-- *The cofibre of 2 in a stem*: the exact sequence
$`\pi_n(S) \xrightarrow{2} \pi_n(S) \xrightarrow{i} \pi_n(S/2)` at the 2-primary part, and rows of a
table for $`i` with their reading. -/
structure CofibreRows (L : List (ℤ × ℤ)) (G : Type*) [AddCommGroup G] where
  /-- The group $`\pi_n(S/2)`. -/
  P : Type
  [groupP : AddCommGroup P]
  /-- Its Adams filtration. -/
  D : FiniteFiltration P
  /-- The map $`i`. -/
  i : G →+ P
  /-- *Exactness* (standard). -/
  exact : ∀ y, i y = 0 ↔ ∃ z, 2 • z = y
  /-- *The rows* (table), read as in `Reading`: the rows themselves, and that their targets are not
  hit in $`S/2`. The second is from another table, `C2_AdamsE2_ss.csv`. -/
  reading : ∀ t : ℕ, Nonempty (Reading D i.range t (targets L t))

/-- *The rows for $`i` bound the multiples of $`2`*: if $`|G| = 2^{m + h}` and there are $`m` rows,
then $`|2G| \leq 2^h`. -/
theorem CofibreRows.card_multiples_le {L : List (ℤ × ℤ)} {G : Type*} [AddCommGroup G]
    (K : CofibreRows L G) {M h : ℕ} (hL : ∀ x ∈ L, 0 ≤ x.1 + x.2 ∧ x.1 + x.2 < M)
    (hG : Nat.card G = 2 ^ (L.length + h)) : Nat.card (multiples G 2) ≤ 2 ^ h := by
  let _ := K.groupP
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have : Finite K.i.range := Set.finite_range K.i
  have h1 : 2 ^ L.length ≤ Nat.card K.i.range := by
    rw [← prod_two_pow_countP (fun x : ℤ × ℤ ↦ x.1 + x.2) L hL]
    exact K.D.prod_le_card K.i.range fun t _ ↦ (K.reading t).some.le_card
  have h2 := StemSpectralSequence.card_ker_mul_card_range K.i
  have h3 : K.i.ker = multiples G 2 := AddSubgroup.ext fun y ↦ K.exact y
  rw [h3, hG, pow_add, mul_comm] at h2
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ h1).trans h2.le) (by positivity)

/-- *The three lists for a stem.* -/
structure StemTable where
  /-- The stem. -/
  stem : ℤ
  /-- The lines of `S0_AdamsE2_ss.csv`: filtration and fate. -/
  rows : List Row
  /-- The rows of `cofseq_S0__C2__S0.csv` for $`S \to S/2`: filtration and jump. -/
  image : List (ℤ × ℤ)
  /-- The rows of the same file for the multiplication by $`2`: filtration and jump. -/
  doubles : List (ℤ × ℤ)

namespace StemTable

variable (T : StemTable)

/-- The number of permanent lines. -/
def permanents : ℕ := T.rows.countP (·.2 = .permanent)

/-- *The lists fit together*: nothing here is about topology, and `decide` checks it. The
differentials have length at least $`2`, the filtrations lie between $`0` and $`200`, and the
number of permanent lines is that of the rows for $`i` and the doubles together. -/
def Fits : Prop :=
  (∀ x ∈ T.rows, x.2.Alive 2 ∧ (x.2.Alive 200 → x.2 = .permanent) ∧ 0 ≤ x.1 ∧ x.1 < 200) ∧
    (∀ x ∈ T.image, 0 ≤ x.1 + x.2 ∧ x.1 + x.2 < 200) ∧
    T.permanents = T.image.length + T.doubles.length

instance : Decidable T.Fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- *The lists are right for the group $`G`*, to which the spectral sequence $`E` converges. The
fields are the hypotheses of the conditional theorems; none is proved in Lean. -/
structure Hypotheses (E : StemSpectralSequence) (G : Type*) [AddCommGroup G] where
  /-- *The lines of the stem* (table). -/
  rows : HasRows E T.stem T.rows
  /-- *Convergence* (standard). -/
  conv : ConvergesTo E T.stem G
  /-- *Exactness for $`S/2` and the rows for $`i`* (standard; two tables). -/
  cofibre : CofibreRows T.image G
  /-- *The multiplications by $`2`* (table). -/
  tower : conv.Tower T.doubles
  /-- *$`2` raises the filtration* (standard): $`2` has filtration $`1`. -/
  two_nsmul : ∀ s, ∀ x ∈ conv.stage s, 2 • x ∈ conv.stage (s + 1)

variable {T} {E : StemSpectralSequence} {G : Type*} [AddCommGroup G]

/-- *The order*: $`2` to the number of permanent lines. -/
theorem card_eq (h : T.Fits) (H : T.Hypotheses E G) : Nat.card G = 2 ^ T.permanents := by
  have hg : ∀ s, Nat.card (H.conv.Gr s) = 2 ^ T.rows.count (s, .permanent) :=
    H.rows.card_gr (fun x hx ↦ (h.1 x hx).1) (fun x hx ↦ (h.1 x hx).2.1) H.conv
  have hbot : H.conv.stage 200 = ⊥ := H.conv.stage_eq_bot fun s hs ↦ by
    rw [hg, List.count_eq_zero.2 fun hx ↦ absurd (h.1 _ hx).2.2.2 (by simpa using hs), pow_zero]
  rw [H.conv.card_eq_prod (N := 200) hbot, permanents, List.countP_eq_length_filter,
    ← prod_two_pow_countP (fun x : Row ↦ x.1) _ (M := 200) fun x hx ↦
      (h.1 x (List.mem_of_mem_filter hx)).2.2]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [hg, List.countP_filter, List.count]
  refine congrArg _ (List.countP_congr fun x _ ↦ ?_)
  obtain ⟨a, b⟩ := x
  simp

/-- *At most $`2^h` multiples of $`2`*, for $`h` doubles. -/
theorem card_multiples_le (h : T.Fits) (H : T.Hypotheses E G) :
    Nat.card (multiples G 2) ≤ 2 ^ T.doubles.length :=
  H.cofibre.card_multiples_le h.2.1 (by rw [card_eq h H, h.2.2])

/-- *The reader for one tower.* If the doubles of a table form one tower, its rows give the group
$`(\mathbb{Z}/2)^{m - 1} \oplus \mathbb{Z}/2^{h + 1}`, for $`m` rows for $`i` and $`h` doubles. -/
theorem nonempty_addEquiv_of_isTower (h : T.Fits) (ht : FiniteFiltration.IsTower T.doubles)
    (h0 : T.doubles ≠ []) {r : ℕ} (hr : T.image.length = r + 1) (H : T.Hypotheses E G) :
    Nonempty (G ≃+ (Fin r → ZMod 2) × ZMod (2 ^ (T.doubles.length + 1))) := by
  obtain ⟨z, hz⟩ := H.tower.exists_ne_zero ht h0 H.two_nsmul
  refine nonempty_addEquiv_of_tower ?_ (card_multiples_le h H) hz
  rw [card_eq h H, h.2.2, hr]
  ring

/-- *The reader without doubles*: the group is $`(\mathbb{Z}/2)^m`. -/
theorem nonempty_addEquiv_of_nil (h : T.Fits) (h0 : T.doubles = []) (H : T.Hypotheses E G) :
    Nonempty (G ≃+ (Fin T.image.length → ZMod 2)) := by
  have hc := card_eq h H
  have hle := card_multiples_le h H
  rw [h.2.2, h0, List.length_nil, add_zero] at hc
  rw [h0, List.length_nil, pow_zero] at hle
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  have : Subsingleton (multiples G 2) := Finite.card_le_one_iff_subsingleton.1 hle
  exact nonempty_addEquiv_of_card hc fun x ↦
    congrArg Subtype.val (Subsingleton.elim (⟨2 • x, x, rfl⟩ : multiples G 2) 0)

end StemTable

end AtlasOfSpheres.Conditional
