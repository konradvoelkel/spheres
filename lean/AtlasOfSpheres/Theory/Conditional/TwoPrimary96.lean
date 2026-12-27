import AtlasOfSpheres.Theory.Conditional.GroupInvariants
import AtlasOfSpheres.Theory.Conditional.TwoPrimary94

/-!
# Conditional: the stem 96 at 2

*Conditional.* The 2-primary part of the stem $`96` is
$`\mathbb{Z}/8 \oplus (\mathbb{Z}/4)^2 \oplus (\mathbb{Z}/2)^3`, if the hypotheses below hold. They
are not proved in Lean, so nothing here proves the stem.

Ten classes are left, in the filtrations $`5, 6, 8, 8, 12, 13, 15, 16, 17, 47`. The steps proved
here:

* `Stem96Two.exists_delta`: an element $`\delta` on $`\Delta_1g_2` can be changed so that
  $`2\delta` lies in filtration $`15`. Here $`\eta` separates the class in filtration $`12`.
* `Stem96Two.four_nsmul_mem`: *the group $`4\pi` is $`\{0, 4\delta\}`*, also for the element on
  $`ph_6`, whose double is known only up to filtration $`12`.
* `Stem96Two.card_multiples`: *$`2\pi` has order $`2^4`.* It has elements in four filtrations, and
  the elements of order $`2` in six; as the order is $`2^{10}`, there is no more in either.
* `FiniteFiltration.two_pow_le_card`: the count of filtrations, for any subgroup.

## Generality

Only this stem, but the count is general.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv`,
  `cofseq_S0__C2__S0.csv` and `cofseq_S0__Ceta__S0.csv`.
* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_, arXiv
  2001.04511v3, and their tables, Zenodo 6987227.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The count of filtrations -/

/-- *A subgroup with elements in $`k` filtrations has at least $`2^k` elements.* -/
theorem FiniteFiltration.two_pow_le_card {G : Type*} [AddCommGroup G] [Finite G]
    (F : FiniteFiltration G) (T : AddSubgroup G) {l : List ℤ} (hl : l.Pairwise (· < ·))
    (h : ∀ s ∈ l, ∃ t ∈ T, t ∈ F.stage s ∧ t ∉ F.stage (s + 1)) {m : ℤ} (hm : ∀ s ∈ l, m ≤ s) :
    2 ^ l.length ≤ Nat.card (T ⊓ F.stage m : AddSubgroup G) := by
  induction l generalizing m with
  | nil => exact Nat.card_pos
  | cons s l ih =>
    rw [List.pairwise_cons] at hl
    have h1 := ih hl.2 (fun t ht ↦ h t (List.mem_cons_of_mem _ ht)) (m := s + 1)
      fun t ht ↦ hl.1 t ht
    obtain ⟨t, ht, hs, hs'⟩ := h s List.mem_cons_self
    have h2 : T ⊓ F.stage (s + 1) ≤ T ⊓ F.stage m :=
      inf_le_inf_left _ (F.antitone (by have := hm s List.mem_cons_self; lia))
    have h3 := AddSubgroup.card_dvd_of_le h2
    have h4 : Nat.card (T ⊓ F.stage (s + 1) : AddSubgroup G) ≠
        Nat.card (T ⊓ F.stage m : AddSubgroup G) := fun h5 ↦ by
      have h6 := AddSubgroup.eq_of_le_of_card_ge h2 h5.ge
      have h7 : t ∈ T ⊓ F.stage (s + 1) := by
        rw [h6]
        exact ⟨ht, F.antitone (hm s List.mem_cons_self) hs⟩
      exact hs' h7.2
    have h5 : 0 < Nat.card (T ⊓ F.stage m : AddSubgroup G) := Nat.card_pos
    obtain ⟨k, hk⟩ := h3
    rw [List.length_cons, pow_succ]
    rcases k with _ | _ | k
    · lia
    · lia
    · rw [hk]
      nlinarith

/-! ## The table -/

/-- The lines of the stem $`96`. -/
def rows96 : List Row :=
  [(5, .permanent), (6, .permanent), (8, .permanent), (8, .permanent), (9, .hit 2),
    (9, .supports 4), (10, .hit 2), (12, .permanent), (12, .supports 2), (13, .hit 3),
    (13, .permanent), (13, .supports 2), (14, .hit 2), (14, .hit 3), (15, .hit 2),
    (15, .permanent), (16, .permanent), (17, .hit 3), (17, .permanent), (18, .hit 3),
    (18, .supports 4), (20, .supports 2), (21, .hit 2), (21, .supports 2), (22, .supports 3),
    (22, .supports 3), (23, .hit 3), (24, .hit 2), (24, .supports 2), (25, .supports 2),
    (27, .hit 4), (30, .supports 2), (30, .supports 4), (31, .hit 2), (32, .hit 2), (33, .hit 2),
    (33, .supports 4), (36, .hit 4), (38, .hit 3), (39, .supports 2), (40, .supports 2),
    (41, .supports 4), (46, .hit 2), (47, .permanent)]

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`96` at $`2`.* -/
structure Stem96Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`96`. -/
  S : ConvergingStem 96
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (96, s)) =
    2 ^ rows96.countP (·.1 = s)
  /-- The differentials out of the stem, but for the two open ones: a $`d_r` on $`ph_6` with
  $`r \geq 11` and one on $`\Delta_1g_2` with $`r \geq 3` (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s, ¬ (s = 5 ∧ 11 ≤ r ∨ s = 8 ∧ 3 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (96, s) (95, s + r)).range =
      2 ^ rows96.count (s, .supports r)
  /-- The differentials into the stem (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (97, s - r)
    (96, s)).range = 2 ^ rows96.count (s, .hit r)
  /-- *$`ph_6` is a permanent cycle.* -/
  five : permanentCycles S.E (96, 5) = ⊤
  /-- *$`\Delta_1g_2` is a permanent cycle*, and so is the other class of filtration $`8`. -/
  eight : permanentCycles S.E (96, 8) = ⊤
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`97`. -/
  M : ConvergingStem 97
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M S 0
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q.hom x = 0
  /-- *In four filtrations what is left comes from $`S/2`* (table: rows with jump $`0`). -/
  lines : ∀ s ∈ [(6 : ℤ), 13, 17, 47], ∀ b ∈ permanentCycles S.E (96, s + 0),
    ∃ a ∈ permanentCycles M.E (97, s), b - q.page s a ∈ boundaries S.E (96, s + 0)
  /-- An element of $`S/2`. -/
  w : M.Group
  /-- *Its image lies on the class in filtration $`16`* (table: a row with jump $`2`). -/
  w_mem : q.hom w ∈ (filtration finite_S).stage 16
  /-- The class is not hit. -/
  w_not_mem : q.hom w ∉ (filtration finite_S).stage 17
  /-- An element on $`\Delta_1g_2`. -/
  δ : S.Group
  /-- The class $`\Delta_1g_2`. -/
  d : (S.E.page 2 le_rfl).X (96, 8)
  /-- It detects `δ`. -/
  detects_d : DetectsAt 8 d δ
  /-- *No element on $`\Delta_1g_2` is killed by $`4`*, and four times the element has filtration
  at most $`16` (from the cofibre of $`\tau`). -/
  four_delta : ∀ y ∈ (filtration finite_S).stage 9,
    2 • 2 • (δ + y) ∉ (filtration finite_S).stage 17
  /-- An element of $`S/2`. -/
  v : M.Group
  /-- The class $`h_1\Delta h_1h_3h_6`. -/
  f : (S.E.page 2 le_rfl).X (96, 8)
  /-- It detects the image of `v` (table: a row with jump $`0`). -/
  detects_f : DetectsAt 8 f (q.hom v)
  /-- It is not hit (table). -/
  f_not_mem : f ∉ boundaries S.E (96, 8)
  /-- *What is left in filtration $`8`* is spanned by these two classes (table). -/
  span : ∀ b ∈ permanentCycles S.E (96, 8), ∃ k l : ℕ, b - (k • d + l • f) ∈ boundaries S.E (96, 8)
  /-- *The double of an element of filtration $`12` has filtration $`13`* (table: a row with
  jump $`1`). -/
  two_twelve : ∀ z ∈ (filtration finite_S).stage 12, z ∉ (filtration finite_S).stage 13 →
    2 • z ∉ (filtration finite_S).stage 14
  /-- The stem $`97`. -/
  T : ConvergingStem 97
  /-- Finiteness of the filtration (standard). -/
  finite_T : T.IsFinite
  /-- The product with $`\eta` (standard). -/
  η : ShiftMap S T 1
  /-- $`2\eta = 0` (standard). -/
  two_eta : ∀ x, 2 • η.hom x = 0
  /-- *The product of an element of filtration $`12` with $`\eta` has filtration $`13`* (table: a
  row with jump $`1`). -/
  eta_twelve : ∀ z ∈ (filtration finite_S).stage 12, z ∉ (filtration finite_S).stage 13 →
    η.hom z ∉ (filtration finite_T).stage 14
  /-- An element on $`ph_6`. -/
  x : S.Group
  /-- It has filtration $`5`. -/
  x_mem : x ∈ (filtration finite_S).stage 5
  /-- The class is not hit (table). -/
  x_not_mem : x ∉ (filtration finite_S).stage 6
  /-- *Its double lies on $`h_0ph_6`* (table: a product in Ext that is not hit). -/
  two_x : 2 • x ∉ (filtration finite_S).stage 7
  /-- A multiple of $`\eta`. -/
  a : S.Group
  /-- It is killed by $`2` (standard). -/
  two_a : 2 • a = 0
  /-- *The double of `x` is `a`, up to filtration $`12`.* -/
  two_x_sub : 2 • x - a ∈ (filtration finite_S).stage 12
  /-- *The product of `a` with $`\eta` has filtration $`14`.* -/
  eta_a : η.hom a ∈ (filtration finite_T).stage 14

/-! ## The order -/

namespace Stem96Two

variable {G : Type*} [AddCommGroup G] (H : Stem96Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- *The table with the open differentials filled in.* -/
theorem hasRows : HasRows H.S.E 96 rows96 where
  card_two := H.card_two
  card_out r hr s := by
    by_cases h : s = 5 ∧ 11 ≤ r ∨ s = 8 ∧ 3 ≤ r
    · have h1 : permanentCycles H.S.E (96, s) = ⊤ := by
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact H.five
        · exact H.eight
      have h2 : StemSpectralSequence.diff H.S.E r (96, s) (95, s + r) = 0 :=
        diff_eq_zero_of_permanentCycles h1 hr
      refine (congrArg (fun f : _ →+ _ ↦ Nat.card f.range) h2).trans ?_
      rw [AddMonoidHom.range_zero, AddSubgroup.card_bot, List.count_eq_zero.2, pow_zero]
      intro hm
      have : ∀ x ∈ rows96, ∀ t ∈ x.2.length?, x.2 = .supports t →
          ¬ (x.1 = 5 ∧ 11 ≤ t ∨ x.1 = 8 ∧ 3 ≤ t) := by decide +kernel
      exact this _ hm r rfl rfl h
    · exact H.card_out r hr s h
  card_in := H.card_in

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows96.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.hasRows.finite) s

/-- Filtrations without a permanent line. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ rows96, x.2 = .permanent → x.1 < a ∨ b ≤ x.1) : H.F.stage a = H.F.stage b :=
  H.F.stage_eq hab fun s h1 h2 ↦ by
    rw [H.card_gr, List.count_eq_zero.2, pow_zero]
    intro hm
    have := h _ hm rfl
    simp only at this
    lia

/-- $`F^{48} = 0`. -/
lemma stage_48 : H.F.stage 48 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows96, x.2 = .permanent → x.1 < 48 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^{10}`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 10 := by
  rw [H.F.card_eq_prod (N := 48) H.stage_48]
  simp only [H.card_gr]
  decide +kernel

/-! ## Elements of order 2 -/

/-- In four filtrations every element is an image from $`S/2`, up to the next filtration. -/
lemma exists_q {s : ℤ} (hs : s ∈ [(6 : ℤ), 13, 17, 47]) {y : H.S.Group} (hy : y ∈ H.F.stage s) :
    ∃ w, y - H.q.hom w ∈ H.F.stage (s + 1) := by
  have hy' : y ∈ H.F.stage (s + 0) := by rwa [add_zero]
  obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy'
  obtain ⟨a, ha, hab⟩ := H.lines s hs b (mem_permanentCycles hb)
  obtain ⟨w, hw⟩ := Detects.exists_of_mem (X := H.M) (x := (97, s)) (Set.mem_singleton _) ha
  have h1 := (mem_stage_succ_iff H.finite_S (Detects.sub hb (H.q.detects hw))).2 hab
  rw [add_zero] at h1
  exact ⟨w, h1⟩

/-- One step down in such a filtration. -/
lemma step {K : AddSubgroup H.S.Group} {s : ℤ} (hs : s ∈ [(6 : ℤ), 13, 17, 47])
    (h : ∀ y ∈ H.F.stage (s + 1), 2 • y ∈ K) : ∀ y ∈ H.F.stage s, 2 • y ∈ K := fun y hy ↦ by
  obtain ⟨w, hw⟩ := H.exists_q hs hy
  have h2 := h _ hw
  rwa [nsmul_sub, H.two_q, sub_zero] at h2

/-- An element of filtration $`16` has order $`2`. -/
lemma two_nsmul_of_16 {y : H.S.Group} (hy : y ∈ H.F.stage 16) : 2 • y = 0 := by
  have h48 : ∀ y ∈ H.F.stage (47 + 1), 2 • y ∈ (⊥ : AddSubgroup H.S.Group) := fun y hy ↦ by
    rw [show (47 + 1 : ℤ) = 48 from rfl, H.stage_48, AddSubgroup.mem_bot] at hy
    rw [hy, nsmul_zero]
    exact zero_mem _
  have h47 := H.step (by simp) h48
  rw [← H.stage_eq (by lia : (17 + 1 : ℤ) ≤ 47) (by decide +kernel)] at h47
  have h17 := H.step (by simp) h47
  by_cases h : y ∈ H.F.stage 17
  · exact AddSubgroup.mem_bot.1 (h17 y h)
  · have h1 := H.F.sub_mem_of_card_eq_two (s := 16) ((H.card_gr 16).trans (by decide +kernel)) hy h
      H.w_mem H.w_not_mem
    have h2 := AddSubgroup.mem_bot.1 (h17 _ h1)
    rwa [nsmul_sub, H.two_q, sub_zero] at h2

/-! ## The element of order 8 -/

/-- $`\eta` separates the class in filtration $`12`. -/
lemma mem_13 {y : H.S.Group} (hy : y ∈ H.F.stage 12)
    (h : H.η.hom y ∈ (filtration H.finite_T).stage 14) : y ∈ H.F.stage 13 := by
  by_contra h'
  exact H.eta_twelve y hy h' h

/-- *An element on $`\Delta_1g_2` with its double in filtration $`15`.* -/
theorem exists_delta : ∃ e, e ∈ H.F.stage 8 ∧ e - H.δ ∈ H.F.stage 9 ∧ 2 • e ∈ H.F.stage 15 ∧
    2 • 2 • e ∉ H.F.stage 17 := by
  have h8 := ConvergingStem.mem_stage H.finite_S H.detects_d
  have h9 : 2 • H.δ ∈ H.F.stage 12 := by
    have h := H.raises 8 _ h8
    rwa [H.stage_eq (by lia : (8 + 1 : ℤ) ≤ 12) (by decide +kernel)] at h
  have h13 : 2 • H.δ ∈ H.F.stage 13 := H.mem_13 h9 (by
    rw [map_nsmul, H.two_eta]
    exact zero_mem _)
  have e14 := H.stage_eq (by lia : (13 + 1 : ℤ) ≤ 15) (by decide +kernel)
  by_cases h14 : 2 • H.δ ∈ H.F.stage 15
  · refine ⟨H.δ, h8, by rw [sub_self]; exact zero_mem _, h14, ?_⟩
    have h := H.four_delta 0 (zero_mem _)
    rwa [add_zero] at h
  · -- an element on the class in filtration 12
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ H.F.stage 12, z ∉ H.F.stage 13 := by
      by_contra! h
      have h1 := H.F.card_step 12
      rw [show (12 + 1 : ℤ) = 13 from rfl, H.card_gr,
        show rows96.count (12, .permanent) = 1 by decide +kernel,
        le_antisymm h (H.F.antitone (by lia))] at h1
      have hf : Finite H.S.Group := Nat.finite_of_card_ne_zero (by rw [H.card_eq]; positivity)
      have h2 : 0 < Nat.card (H.F.stage 13) := Nat.card_pos
      lia
    have h1 := H.raises 12 z hz
    have h2 := H.two_twelve z hz hz'
    have h3 := H.F.sub_mem_of_card_eq_two (s := 13) ((H.card_gr 13).trans (by decide +kernel))
      h13 (by rwa [e14]) h1 h2
    have h4 : -z ∈ H.F.stage 9 := by
      rw [H.stage_eq (by lia : (9 : ℤ) ≤ 12) (by decide +kernel)]
      exact neg_mem hz
    refine ⟨H.δ + -z, add_mem h8 (H.F.antitone (by lia) h4), by simpa using h4, ?_,
      H.four_delta _ h4⟩
    rwa [e14, ← nsmul_sub, sub_eq_add_neg] at h3

/-- The group $`4\pi`, once such an element is chosen. -/
theorem four_nsmul_mem {e : H.S.Group} (h9 : e - H.δ ∈ H.F.stage 9) (h15 : 2 • e ∈ H.F.stage 15)
    (h4 : 2 • 2 • e ∉ H.F.stage 17) (y : H.S.Group) :
    2 • 2 • y ∈ AddSubgroup.zmultiples (2 • 2 • e) := by
  -- `2 • e` is on the class in filtration 15
  have h16 : 2 • e ∉ H.F.stage 16 := fun h ↦ h4 (by
    rw [H.two_nsmul_of_16 h]
    exact zero_mem _)
  have k15 : ∀ y ∈ H.F.stage (13 + 1), 2 • y ∈ AddSubgroup.zmultiples (2 • 2 • e) := fun y hy ↦ by
    rw [H.stage_eq (by lia : (13 + 1 : ℤ) ≤ 15) (by decide +kernel)] at hy
    by_cases hy' : y ∈ H.F.stage 16
    · rw [H.two_nsmul_of_16 hy']
      exact zero_mem _
    · have h := H.F.sub_mem_of_card_eq_two (s := 15) ((H.card_gr 15).trans (by decide +kernel))
        hy hy' h15 h16
      have h1 := H.two_nsmul_of_16 h
      rw [nsmul_sub, sub_eq_zero] at h1
      rw [h1]
      exact AddSubgroup.mem_zmultiples _
  have k13 := H.step (by simp) k15
  have k12 : ∀ y ∈ H.F.stage 12, 2 • 2 • y ∈ AddSubgroup.zmultiples (2 • 2 • e) := fun y hy ↦
    k13 _ (H.raises 12 y hy)
  have kδ : 2 • 2 • H.δ ∈ AddSubgroup.zmultiples (2 • 2 • e) := by
    rw [H.stage_eq (by lia : (9 : ℤ) ≤ 12) (by decide +kernel)] at h9
    have h := sub_mem (AddSubgroup.mem_zmultiples (2 • 2 • e)) (k12 _ h9)
    rwa [← nsmul_sub, ← nsmul_sub, sub_sub_cancel] at h
  have k8 : ∀ y ∈ H.F.stage 8, 2 • 2 • y ∈ AddSubgroup.zmultiples (2 • 2 • e) := fun y hy ↦ by
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy
    obtain ⟨k, l, hab⟩ := H.span b (mem_permanentCycles hb)
    have h1 : DetectsAt (X := H.S) 8 (k • H.d + l • H.f) (k • H.δ + l • H.q.hom H.v) :=
      Detects.add (detectsAt_nsmul H.detects_d k) (detectsAt_nsmul H.detects_f l)
    have h2 := (mem_stage_succ_iff H.finite_S (Detects.sub hb h1)).2 hab
    rw [H.stage_eq (by lia : (8 + 1 : ℤ) ≤ 12) (by decide +kernel)] at h2
    have h3 := k12 _ h2
    have h4 : 2 • 2 • (k • H.δ + l • H.q.hom H.v) ∈ AddSubgroup.zmultiples (2 • 2 • e) := by
      rw [nsmul_add, nsmul_left_comm _ l 2, H.two_q, nsmul_zero, add_zero, nsmul_left_comm _ k 2,
        nsmul_left_comm _ k 2]
      exact nsmul_mem kδ k
    rw [nsmul_sub, nsmul_sub] at h3
    simpa using add_mem h3 h4
  have k6 : ∀ y ∈ H.F.stage 6, 2 • 2 • y ∈ AddSubgroup.zmultiples (2 • 2 • e) := fun y hy ↦ by
    obtain ⟨w, hw⟩ := H.exists_q (by simp) hy
    rw [H.stage_eq (by lia : (6 + 1 : ℤ) ≤ 8) (by decide +kernel)] at hw
    have h := k8 _ hw
    rwa [nsmul_sub, H.two_q, sub_zero] at h
  have kx : 2 • 2 • H.x ∈ AddSubgroup.zmultiples (2 • 2 • e) := by
    have h1 := H.mem_13 H.two_x_sub (by
      rw [map_sub, map_nsmul, H.two_eta, zero_sub]
      exact neg_mem H.eta_a)
    have h2 := k13 _ h1
    rwa [nsmul_sub, H.two_a, sub_zero] at h2
  have hy : y ∈ H.F.stage 5 := by
    rw [← H.stage_eq (by lia : (0 : ℤ) ≤ 5) (by decide +kernel), H.F.stage_zero]
    trivial
  by_cases hy' : y ∈ H.F.stage 6
  · exact k6 y hy'
  · have h := k6 _ (H.F.sub_mem_of_card_eq_two (s := 5) ((H.card_gr 5).trans (by decide +kernel))
      hy hy' H.x_mem H.x_not_mem)
    rw [nsmul_sub, nsmul_sub] at h
    simpa using add_mem h kx

/-! ## The group -/

/-- *$`2\pi` has order $`2^4`.* -/
theorem card_multiples : Nat.card (multiples H.S.Group 2) = 2 ^ 4 := by
  have hf : Finite H.S.Group := Nat.finite_of_card_ne_zero (by rw [H.card_eq]; positivity)
  obtain ⟨e, -, -, h15, h4⟩ := H.exists_delta
  -- a filtration with a class has an element
  have hex : ∀ s, rows96.count (s, .permanent) = 1 →
      ∃ y ∈ H.F.stage s, y ∉ H.F.stage (s + 1) := fun s hs ↦ by
    by_contra! h
    have h1 := H.F.card_step s
    rw [H.card_gr, hs, le_antisymm h (H.F.antitone (by lia))] at h1
    have h2 : 0 < Nat.card (H.F.stage (s + 1)) := Nat.card_pos
    lia
  have h1 : 2 ^ 4 ≤ Nat.card (multiples H.S.Group 2) := by
    have h := H.F.two_pow_le_card (multiples H.S.Group 2) (l := [6, 13, 15, 16]) (by decide)
      (m := 0) (fun s hs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨_, ⟨H.x, rfl⟩, H.raises 5 _ H.x_mem, H.two_x⟩
        · obtain ⟨z, hz, hz'⟩ := hex 12 (by decide +kernel)
          exact ⟨_, ⟨z, rfl⟩, H.raises 12 _ hz, H.two_twelve z hz hz'⟩
        · exact ⟨_, ⟨e, rfl⟩, h15, fun h ↦ h4 (by
            change 2 • e ∈ _ at h
            rw [H.two_nsmul_of_16 h]
            exact zero_mem _)⟩
        · exact ⟨_, ⟨2 • e, rfl⟩, H.raises 15 _ h15, h4⟩) (by decide)
    rwa [H.F.stage_zero, inf_top_eq] at h
  have h2 : 2 ^ 6 ≤ Nat.card (killedBy H.S.Group 2) := by
    have h := H.F.two_pow_le_card (killedBy H.S.Group 2) (l := [6, 8, 13, 16, 17, 47]) (by decide)
      (m := 0) (fun s hs ↦ by
        have hq : s ∈ [(6 : ℤ), 13, 17, 47] → rows96.count (s, .permanent) = 1 →
            ∃ t ∈ killedBy H.S.Group 2, t ∈ H.F.stage s ∧ t ∉ H.F.stage (s + 1) := fun h1 h2 ↦ by
          obtain ⟨y, hy, hy'⟩ := hex s h2
          obtain ⟨w, hw⟩ := H.exists_q h1 hy
          refine ⟨H.q.hom w, H.two_q w, ?_, fun h ↦ hy' ?_⟩
          · simpa using sub_mem hy (H.F.antitone (by lia : s ≤ s + 1) hw)
          · simpa using add_mem hw h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hq (by simp) (by decide +kernel)
        · exact ⟨_, H.two_q H.v, ConvergingStem.mem_stage H.finite_S H.detects_f, fun h ↦
            H.f_not_mem ((mem_stage_succ_iff H.finite_S H.detects_f).1 h)⟩
        · exact hq (by simp) (by decide +kernel)
        · exact ⟨_, H.two_q H.w, H.w_mem, H.w_not_mem⟩
        · exact hq (by simp) (by decide +kernel)
        · exact hq (by simp) (by decide +kernel)) (by decide)
    rwa [H.F.stage_zero, inf_top_eq] at h
  have h3 := StemSpectralSequence.card_ker_mul_card_range (nsmulAddMonoidHom (α := H.S.Group) 2)
  have h4 : Nat.card (killedBy H.S.Group 2) * Nat.card (multiples H.S.Group 2) = 2 ^ 10 :=
    h3.trans H.card_eq
  nlinarith

/-- *The group*, if the hypotheses hold. -/
theorem nonempty_addEquiv :
    Nonempty (G ≃+ (Fin 3 → ZMod 2) × (Fin 2 → ZMod 4) × ZMod 8) := by
  obtain ⟨e, -, h9, h15, h4⟩ := H.exists_delta
  have h8 : 2 • 2 • 2 • e = 0 := H.two_nsmul_of_16 (H.raises 15 _ h15)
  have h0 : ∀ y : H.S.Group, 2 ^ 2 • y = 2 • 2 • y := fun y ↦ by
    rw [← mul_nsmul']
    rfl
  have hm : multiples H.S.Group (2 ^ 2) = AddSubgroup.zmultiples (2 • 2 • e) := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le_of_mem ⟨e, h0 e⟩)
    rintro _ ⟨y, rfl⟩
    change 2 ^ 2 • y ∈ _
    rw [h0]
    exact H.four_nsmul_mem h9 h15 h4 y
  obtain ⟨g⟩ := nonempty_addEquiv_of_three_layers (G := H.S.Group) (p := 2) (n := 3) (k := 2)
    (m := 1) H.card_eq H.card_multiples (by
      rw [hm, Nat.card_zmultiples, pow_one]
      exact addOrderOf_eq_prime h8 fun h ↦ h4 (by rw [h]; exact zero_mem _)) fun y ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (H.four_nsmul_mem h9 h15 h4 y)
      rw [pow_succ', mul_nsmul', h0, ← hk, smul_comm, h8, smul_zero]
  exact ⟨H.equiv.symm.trans (g.trans ((AddEquiv.refl _).prodCongr
    ((AddEquiv.refl _).prodCongr (AddEquiv.piUnique fun _ : Fin 1 ↦ ZMod (2 ^ 3)))))⟩

end Stem96Two

/-- *Conditional: the 2-primary part of the stem $`96` is
$`\mathbb{Z}/8 \oplus (\mathbb{Z}/4)^2 \oplus (\mathbb{Z}/2)^3`*, if the hypotheses `Stem96Two`
hold. -/
theorem twoPrimary_stableStem_96 (H : Stem96Two (TwoPrimaryStem 96)) :
    Nonempty (TwoPrimaryStem 96 ≃+ (Fin 3 → ZMod 2) × (Fin 2 → ZMod 4) × ZMod 8) :=
  H.nonempty_addEquiv

end AtlasOfSpheres.Conditional
