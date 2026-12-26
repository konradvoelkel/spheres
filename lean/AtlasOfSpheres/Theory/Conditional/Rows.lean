import AtlasOfSpheres.Theory.Conditional.PageOrders

/-!
# Rows of a table of an Adams spectral sequence, taken literally

A table of an Adams spectral sequence at $`2` gives in each position a basis of the page $`2`, and
for each basis element one of three things: it is hit by a $`d_r`, it supports a $`d_r` that is not
zero, or it is a permanent cycle that is not hit. This file states what such a table says about one
stem (`HasRows`) and deduces the orders of the groups on all late pages (`HasRows.card_late`).

* `Row`: one line of the table.
* `HasRows E n L`: the list $`L` is right for the stem $`n` of $`E`. It is a statement about orders:
  of the page $`2`, and of the images of the differentials into and out of the stem.
* `HasRows.card_late`: after the last differential, $`2^m` is left, for $`m` permanent rows.

## Generality

Any spectral sequence with this indexing and any finite list. The prime is $`2`. Names of classes
are not kept; so a relation between a row and a product is not visible here.

## References

* W. Lin, G. Wang, Z. Xu, _Machine proofs for Adams differentials and extension problems_,
  arXiv 2412.10876v2, Notation 3.5: how the lines of their tables are read.
-/

namespace AtlasOfSpheres.Conditional

/-- What a line of the table says about its class. -/
inductive Fate
  /-- The class is a permanent cycle and is not hit. -/
  | permanent
  /-- The class is hit by a $`d_r`. -/
  | hit (r : ℤ)
  /-- The class supports a $`d_r` that is not zero. -/
  | supports (r : ℤ)
  deriving DecidableEq

/-- A line of the table: the filtration of the class and what happens to it. -/
abbrev Row : Type := ℤ × Fate

/-- The length of the differential of a line, if there is one. -/
def Fate.length? : Fate → Option ℤ
  | .permanent => none
  | .hit r => some r
  | .supports r => some r

/-- The class is still there on the page $`r`. -/
def Fate.Alive (r : ℤ) (f : Fate) : Prop := ∀ t ∈ f.length?, r ≤ t

instance (r : ℤ) : DecidablePred (Fate.Alive r) := fun f ↦
  match f with
  | .permanent => isTrue (by simp [Fate.Alive, Fate.length?])
  | .hit t => decidable_of_iff (r ≤ t) (by simp [Fate.Alive, Fate.length?])
  | .supports t => decidable_of_iff (r ≤ t) (by simp [Fate.Alive, Fate.length?])

/-- The number of classes in the filtration $`s` that are there on the page $`r`. -/
def aliveCount (L : List Row) (r s : ℤ) : ℕ := L.countP fun x ↦ x.1 = s ∧ x.2.Alive r

/-- *From one page to the next* the classes that are hit and those that support a differential of
this length leave. -/
lemma aliveCount_succ (L : List Row) (r s : ℤ) :
    aliveCount L r s =
      aliveCount L (r + 1) s + L.count (s, .hit r) + L.count (s, .supports r) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨t, f⟩ := x
    simp only [aliveCount, List.countP_cons, List.count_cons] at ih ⊢
    rw [ih]
    by_cases hs : t = s
    · subst hs
      rcases f with _ | u | u
      · simp [Fate.Alive, Fate.length?]
        lia
      · rcases lt_trichotomy u r with h | rfl | h
        · simp [Fate.Alive, Fate.length?, h.ne, h.not_ge]; lia
        · simp [Fate.Alive, Fate.length?]; lia
        · simp [Fate.Alive, Fate.length?, h.ne', h.le]; lia
      · rcases lt_trichotomy u r with h | rfl | h
        · simp [Fate.Alive, Fate.length?, h.ne, h.not_ge]; lia
        · simp [Fate.Alive, Fate.length?]; lia
        · simp [Fate.Alive, Fate.length?, h.ne', h.le]; lia
    · simp [hs]

open StemSpectralSequence in
/-- *The table $`L` is right for the stem $`n`.* The page $`2` has one basis element for each line;
the image of the $`d_r` out of $`(n, s)` has one for each line there that supports a $`d_r`; the
image of the $`d_r` into $`(n, s)` has one for each line there that is hit by a $`d_r`. -/
structure HasRows (E : StemSpectralSequence) (n : ℤ) (L : List Row) : Prop where
  /-- The basis of the page $`2`. -/
  card_two : ∀ s, Nat.card (E.group 2 (n, s)) = 2 ^ L.countP (·.1 = s)
  /-- The differentials out of the stem. -/
  card_out : ∀ r (hr : 2 ≤ r) s,
    Nat.card (E.diff r (n, s) (n - 1, s + r)).range = 2 ^ L.count (s, .supports r)
  /-- The differentials into the stem. -/
  card_in : ∀ r (hr : 2 ≤ r) s,
    Nat.card (E.diff r (n + 1, s - r) (n, s)).range = 2 ^ L.count (s, .hit r)

namespace HasRows

variable {E : StemSpectralSequence} {n : ℤ} {L : List Row}

/-- *The order on the page $`r`* is $`2` to the number of classes that are still there. -/
theorem card_page (h : HasRows E n L) (hL : ∀ x ∈ L, x.2.Alive 2) {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (E.group r (n, s)) = 2 ^ aliveCount L r s := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 2 + k := ⟨(r - 2).toNat, by lia⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [h.card_two, aliveCount]
    exact congrArg _ (List.countP_congr fun x hx ↦ by simp [hL x hx])
  | succ k ih =>
    have h1 := StemSpectralSequence.card_next (E := E) (r := 2 + k) (by lia)
      (w := (n + 1, s - (2 + k))) (x := (n, s)) (y := (n - 1, s + (2 + k)))
      (by ext <;> simp) (by ext <;> simp [sub_eq_add_neg])
    have h2 := StemSpectralSequence.card_ker_mul_card_range
      (E.diff (2 + k) (n, s) (n - 1, s + (2 + k)))
    rw [← h1, h.card_in _ (by lia), h.card_out _ (by lia), ih (by lia),
      aliveCount_succ L (2 + k) s, pow_add, pow_add] at h2
    simp only [Nat.cast_succ, ← add_assoc]
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos
      (pow_pos two_pos (L.count (s, .hit (2 + k))))
      (pow_pos two_pos (L.count (s, .supports (2 + k))))) ?_
    rw [← mul_assoc, ← mul_assoc]
    exact h2

/-- *What is left.* If all differentials of the table are shorter than $`b`, then from the page
$`b` on the order is $`2` to the number of permanent lines. -/
theorem card_late (h : HasRows E n L) (hL : ∀ x ∈ L, x.2.Alive 2) {b : ℤ}
    (hb : ∀ x ∈ L, x.2.Alive b → x.2 = .permanent) {r : ℤ} (hr : 2 ≤ r) (hbr : b ≤ r) (s : ℤ) :
    Nat.card (E.group r (n, s)) = 2 ^ L.count (s, .permanent) := by
  rw [h.card_page hL hr, aliveCount, List.count]
  refine congrArg _ (List.countP_congr fun x hx ↦ ?_)
  obtain ⟨t, f⟩ := x
  simp only [decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
  refine and_congr_right fun _ ↦ ⟨fun h1 ↦ hb _ hx fun u hu ↦ hbr.trans (h1 u hu), ?_⟩
  rintro rfl
  simp [Fate.Alive, Fate.length?]

/-- The quotients of the filtration of the group to which $`E` converges. -/
theorem card_gr (h : HasRows E n L) (hL : ∀ x ∈ L, x.2.Alive 2) {b : ℤ}
    (hb : ∀ x ∈ L, x.2.Alive b → x.2 = .permanent) {G : Type*} [AddCommGroup G]
    (C : ConvergesTo E n G) (s : ℤ) : Nat.card (C.Gr s) = 2 ^ L.count (s, .permanent) :=
  C.card_gr (r₁ := b) fun _ hr hbr ↦ h.card_late hL hb hr hbr s

end HasRows

end AtlasOfSpheres.Conditional
