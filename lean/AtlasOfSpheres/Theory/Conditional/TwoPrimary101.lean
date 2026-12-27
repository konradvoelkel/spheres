import AtlasOfSpheres.Theory.Conditional.OneExtension
import AtlasOfSpheres.Theory.Conditional.ShiftMap

/-!
# Conditional: the stem 101 at 2 is one of two groups

*Conditional.* The 2-primary part of the stem $`101` is $`(\mathbb{Z}/2)^7` or
$`(\mathbb{Z}/2)^5 \oplus \mathbb{Z}/4`, if the hypotheses below hold. They are not proved in Lean,
so nothing here proves the stem. They do not decide between the two groups:
`TwoPrimary101Model.lean` has a model for each. With more hypotheses it is the first group:
`TwoPrimary101Whole.lean`.

Seven classes are left, in the filtrations $`7, 7, 9, 9, 11, 14, 15`. An element of filtration
$`9`, $`11` or $`14` has a nonzero image in $`S/2`, so it is not divisible by $`2`. So all doubles
lie in filtration $`15`, where only $`h_2x_{98,14}` is left.

* `Stem101Two.card_eq`: the order is $`2^7`.
* `Stem101Two.two_nsmul_mem`: the doubles have filtration $`15`.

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

/-- The lines of the stem $`101`. -/
def rows101 : List Row :=
  [(5, .supports 3), (7, .permanent), (7, .supports 2), (7, .permanent), (8, .supports 2),
    (8, .supports 2), (9, .permanent), (9, .permanent), (9, .supports 2), (9, .supports 3),
    (10, .hit 2), (10, .supports 4), (11, .hit 2), (11, .permanent), (11, .supports 2),
    (12, .hit 2), (13, .hit 2), (14, .permanent), (15, .permanent), (16, .supports 2),
    (17, .hit 2), (17, .hit 3), (18, .hit 2), (18, .supports 2), (19, .hit 3), (19, .hit 3),
    (19, .supports 4), (20, .hit 3), (21, .hit 2), (21, .supports 2), (22, .hit 2), (22, .hit 2),
    (22, .hit 3), (23, .hit 2), (24, .hit 2), (24, .hit 3), (24, .supports 2), (25, .hit 2),
    (25, .hit 2), (25, .supports 2), (26, .hit 2), (26, .supports 2), (27, .supports 4),
    (28, .hit 3), (29, .supports 3), (31, .supports 4), (34, .hit 4), (34, .hit 4),
    (35, .hit 2), (36, .hit 2), (37, .hit 2), (37, .hit 4), (38, .hit 2), (39, .hit 2),
    (40, .hit 2), (40, .supports 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .hit 4)]

/-- The table has no differential of length $`9` or more on $`(101, 7)`. -/
lemma count_seven {r : ℤ} (h9 : 9 ≤ r) : rows101.count (7, .supports r) = 0 := by
  rw [List.count_eq_zero]
  intro hm
  have : ∀ x ∈ rows101, ∀ t ∈ x.2.length?, x.2 = .supports t → ¬ (x.1 = 7 ∧ 9 ≤ t) := by
    decide +kernel
  exact this _ hm r rfl rfl ⟨rfl, h9⟩

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`101` at $`2`.* -/
structure Stem101Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`101`. -/
  S : ConvergingStem 101
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (101, s)) =
    2 ^ rows101.countP (·.1 = s)
  /-- The differentials out of the stem, but for the open one: a $`d_r` on $`(101, 7)` with
  $`r \geq 9` (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s, ¬ (s = 7 ∧ 9 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (101, s) (100, s + r)).range =
      2 ^ rows101.count (s, .supports r)
  /-- The differentials into the stem (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (102, s - r)
    (101, s)).range = 2 ^ rows101.count (s, .hit r)
  /-- *$`x_{101,7}` is a permanent cycle*: no $`d_r` with $`r \geq 9` leaves $`(101, 7)`. -/
  seven : ∀ r (hr : 2 ≤ r), 9 ≤ r →
    Nat.card (StemSpectralSequence.diff S.E r (101, 7) (100, 7 + r)).range = 1
  /-- The stem $`101` of $`S/2`. -/
  P : Type
  /-- It is an abelian group. -/
  [groupP : AddCommGroup P]
  /-- The map $`S \to S/2` (standard). -/
  i : S.Group →+ P
  /-- Exactness (standard). -/
  i_two : ∀ x, i (2 • x) = 0
  /-- *An element of filtration exactly $`9`, $`11` or $`14` has a nonzero image in $`S/2`* (table:
  rows with jump $`0` and $`1`). -/
  i_ne_zero : ∀ s ∈ [(9 : ℤ), 11, 14], ∀ y ∈ (filtration finite_S).stage s,
    y ∉ (filtration finite_S).stage (s + 1) → i y ≠ 0

attribute [instance] Stem101Two.groupP

/-! ## The order -/

namespace Stem101Two

variable {G : Type*} [AddCommGroup G] (H : Stem101Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- *The table with the open differential filled in.* -/
theorem hasRows : HasRows H.S.E 101 rows101 where
  card_two := H.card_two
  card_out r hr s := by
    by_cases h : s = 7 ∧ 9 ≤ r
    · obtain ⟨rfl, h9⟩ := h
      refine (H.seven r hr h9).trans ?_
      rw [count_seven h9, pow_zero]
    · exact H.card_out r hr s h
  card_in := H.card_in

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows101.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.hasRows.finite) s

/-- Filtrations without a permanent line. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ rows101, x.2 = .permanent → x.1 < a ∨ b ≤ x.1) : H.F.stage a = H.F.stage b :=
  H.F.stage_eq hab fun s h1 h2 ↦ by
    rw [H.card_gr, List.count_eq_zero.2, pow_zero]
    intro hm
    have := h _ hm rfl
    simp only at this
    lia

/-- $`F^{16} = 0`. -/
lemma stage_16 : H.F.stage 16 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows101, x.2 = .permanent → x.1 < 16 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^7`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 7 := by
  rw [H.F.card_eq_prod (N := 16) H.stage_16]
  simp only [H.card_gr]
  decide +kernel

lemma finite : Finite H.S.Group :=
  Nat.finite_of_card_ne_zero (by rw [H.card_eq]; positivity)

/-! ## The doubles -/

/-- One step up for an element that is divisible by $`2`. -/
lemma mem_succ {s : ℤ} (hs : s ∈ [(9 : ℤ), 11, 14]) {x : H.S.Group}
    (h : 2 • x ∈ H.F.stage s) : 2 • x ∈ H.F.stage (s + 1) := by
  by_contra h'
  exact H.i_ne_zero s hs _ h h' (H.i_two x)

/-- *The doubles have filtration $`15`.* -/
theorem two_nsmul_mem (x : H.S.Group) : 2 • x ∈ H.F.stage 15 := by
  have h7 : x ∈ H.F.stage 7 := by
    rw [← H.stage_eq (by lia : (0 : ℤ) ≤ 7) (by decide +kernel), H.F.stage_zero]
    trivial
  have h9 := H.raises 7 x h7
  rw [H.stage_eq (by lia : (7 + 1 : ℤ) ≤ 9) (by decide +kernel)] at h9
  have h11 := H.mem_succ (by simp) h9
  rw [H.stage_eq (by lia : (9 + 1 : ℤ) ≤ 11) (by decide +kernel)] at h11
  have h14 := H.mem_succ (by simp) h11
  rw [H.stage_eq (by lia : (11 + 1 : ℤ) ≤ 14) (by decide +kernel)] at h14
  exact H.mem_succ (by simp) h14

/-- *At most one element is divisible by $`2`.* -/
theorem card_multiples_le : Nat.card (multiples H.S.Group 2) ≤ 2 := by
  have hf := H.finite
  have h15 : Nat.card (H.F.stage 15) = 2 := by
    rw [H.F.card_step 15, H.card_gr, show (15 + 1 : ℤ) = 16 from rfl, H.stage_16,
      AddSubgroup.card_bot]
    decide +kernel
  refine (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le ?_)).trans_eq h15
  rintro _ ⟨x, rfl⟩
  exact H.two_nsmul_mem x

/-- *One of two groups*, if the hypotheses hold. -/
theorem nonempty_addEquiv_or :
    Nonempty (G ≃+ (Fin 7 → ZMod 2)) ∨ Nonempty (G ≃+ (Fin 5 → ZMod 2) × ZMod 4) :=
  (nonempty_or_of_card_multiples_le (n := 5) H.card_eq H.card_multiples_le).imp
    (·.map H.equiv.symm.trans) (·.map H.equiv.symm.trans)

end Stem101Two

/-- *Conditional: the 2-primary part of the stem $`101` is $`(\mathbb{Z}/2)^7` or
$`(\mathbb{Z}/2)^5 \oplus \mathbb{Z}/4`*, if the hypotheses `Stem101Two` hold. -/
theorem twoPrimary_stableStem_101 (H : Stem101Two (TwoPrimaryStem 101)) :
    Nonempty (TwoPrimaryStem 101 ≃+ (Fin 7 → ZMod 2)) ∨
      Nonempty (TwoPrimaryStem 101 ≃+ (Fin 5 → ZMod 2) × ZMod 4) :=
  H.nonempty_addEquiv_or

end AtlasOfSpheres.Conditional
