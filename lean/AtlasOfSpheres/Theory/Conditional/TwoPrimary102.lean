import AtlasOfSpheres.Theory.Conditional.TwoPrimary94

/-!
# Conditional: the stem 102 at 2

*Conditional.* The 2-primary part of the stem $`102` is $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^7`, if
the hypotheses below hold. They are not proved in Lean, so nothing here proves the stem.

Nine classes are left, in the filtrations $`6, 8, 8, 10, 10, 12, 13, 13, 17`. These steps are proved
here:

* `Stem102Two.two_nsmul_of_13`: *an element of filtration $`13` has order $`2`.* Its double could
  only lie on the class in filtration $`17`. The product of this class with $`\nu` is left in
  filtration $`18`, but the product of the double with $`\nu` has filtration $`19`, because the stem
  $`105` has nothing in the filtrations $`14` to $`17`.
* `Stem102Two.two_nsmul_ne_zero`: *the element $`\sigma\beta` has $`2\sigma\beta \neq 0`*, for an
  element $`\beta` on $`h_1x_{94,8}` in the stem $`95`, from the class of $`2\beta`.
* `Stem102Two.two_nsmul_mem`: every double is a multiple of $`2\sigma\beta`, because all other
  classes carry elements of order $`2`, from $`S/2`.

## Generality

Only this stem.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv`,
  `cofseq_S0__C2__S0.csv` and `cofseq_S0__Cnu__S0.csv`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The table -/

/-- The lines of the stem $`102`. -/
def rows102 : List Row :=
  [(6, .permanent), (8, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2),
    (10, .permanent), (10, .permanent), (10, .supports 2), (11, .supports 2), (12, .permanent),
    (13, .permanent), (13, .permanent), (14, .hit 2), (14, .supports 3), (15, .supports 2),
    (16, .supports 2), (16, .supports 3), (16, .supports 3), (17, .permanent), (17, .supports 3),
    (18, .hit 3), (18, .hit 6), (19, .supports 2), (19, .supports 3), (20, .supports 2),
    (20, .supports 2), (21, .hit 2), (21, .supports 2), (21, .supports 3), (22, .supports 2),
    (23, .supports 2), (23, .supports 2), (24, .hit 2), (24, .hit 4), (24, .supports 2),
    (25, .hit 2), (25, .supports 3), (27, .hit 2), (30, .hit 2), (30, .supports 4),
    (30, .supports 4), (31, .hit 2), (32, .hit 2), (33, .supports 2), (33, .supports 4),
    (34, .supports 2), (35, .hit 4), (35, .supports 2), (36, .hit 4), (36, .supports 2),
    (37, .supports 2), (38, .supports 2), (39, .hit 4), (39, .supports 2), (40, .supports 2),
    (41, .supports 4), (48, .hit 4), (49, .hit 2), (50, .hit 2)]

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`102` at $`2`.* -/
structure Stem102Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`102`. -/
  S : ConvergingStem 102
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (102, s)) =
    2 ^ rows102.countP (·.1 = s)
  /-- The differentials out of the stem (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (102, s)
    (101, s + r)).range = 2 ^ rows102.count (s, .supports r)
  /-- The differentials into the stem, but for the two open ones: a $`d_r` out of $`(103, 7)` with
  $`r \geq 5` and one out of $`(103, 9)` with $`r \geq 3` (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 7 ∧ 5 ≤ r ∨ s - r = 9 ∧ 3 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (103, s - r) (102, s)).range =
      2 ^ rows102.count (s, .hit r)
  /-- *$`x_{103,7}` is a permanent cycle*, and the other class of $`(103, 7)` is hit. -/
  seven : permanentCycles S.E (103, 7) = ⊤
  /-- *$`h_3\Delta_1g_2` is a permanent cycle.* -/
  nine : permanentCycles S.E (103, 9) = ⊤
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`103`. -/
  M : ConvergingStem 103
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M S 0
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q.hom x = 0
  /-- *In the filtrations $`6`, $`8` and $`12` what is left comes from $`S/2`* (table: rows with
  jump $`0`). -/
  lines : ∀ s ∈ [(6 : ℤ), 8, 12], ∀ b ∈ permanentCycles S.E (102, s + 0),
    ∃ a ∈ permanentCycles M.E (103, s), b - q.page s a ∈ boundaries S.E (102, s + 0)
  /-- The stem $`95`. -/
  A : ConvergingStem 95
  /-- Finiteness of the filtration (standard). -/
  finite_A : A.IsFinite
  /-- The product with $`\sigma` (standard). -/
  σ : ShiftMap A S 1
  /-- An element on $`h_1x_{94,8}`. -/
  β : A.Group
  /-- The class $`h_0x_{95,10}`. -/
  B : (A.E.page 2 le_rfl).X (95, 11)
  /-- *The double of `β` lies on $`h_0x_{95,10}`.* -/
  detects_B : DetectsAt 11 B (2 • β)
  /-- *$`h_0h_3x_{95,10}` is not hit* (table, and the two permanent cycles above). -/
  h3_B : σ.page 11 B ∉ boundaries S.E (102, 11 + 1)
  /-- The class $`h_1h_3x_{94,8}`. -/
  c : (S.E.page 2 le_rfl).X (102, 10)
  /-- It detects $`\sigma\beta` (standard: a product in Ext). -/
  detects_c : DetectsAt 10 c (σ.hom β)
  /-- An element of $`S/2`. -/
  x : M.Group
  /-- The other class of $`(102, 10)` that is left. -/
  f : (S.E.page 2 le_rfl).X (102, 10)
  /-- It detects the image of `x` (table: a row with jump $`0`). -/
  detects_f : DetectsAt 10 f (q.hom x)
  /-- *What is left in filtration $`10`* is spanned by these two classes (table). -/
  ten : ∀ b ∈ permanentCycles S.E (102, 10), ∃ k l : ℕ,
    b - (k • c + l • f) ∈ boundaries S.E (102, 10)
  /-- The stem $`105`. -/
  N : ConvergingStem 105
  /-- Finiteness of the filtration (standard). -/
  finite_N : N.IsFinite
  /-- The groups on the page $`2` are finite (standard). -/
  finite_105 : ∀ s, Finite (StemSpectralSequence.group N.E 2 (105, s))
  /-- $`2` raises the filtration (standard). -/
  raises_N : ∀ s, ∀ x ∈ (filtration finite_N).stage s, 2 • x ∈ (filtration finite_N).stage (s + 1)
  /-- *In the filtrations $`14` to $`17` nothing is left* (table). -/
  gone_105 : ∀ s, 14 ≤ s → s < 18 → Nat.card (StemSpectralSequence.group N.E 200 (105, s)) = 1
  /-- The product with $`\nu` (standard). -/
  ν : ShiftMap S N 1
  /-- *An element on the class in filtration $`17` has a product with $`\nu` in filtration $`18`*
  (table). -/
  nu_17 : ∀ y ∈ (filtration finite_S).stage 17, y ∉ (filtration finite_S).stage 18 →
    ν.hom y ∉ (filtration finite_N).stage 19

/-! ## The order -/

namespace Stem102Two

variable {G : Type*} [AddCommGroup G] (H : Stem102Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- *The table with the open differentials filled in.* -/
theorem hasRows : HasRows H.S.E 102 rows102 where
  card_two := H.card_two
  card_out := H.card_out
  card_in r hr s := by
    by_cases h : s - r = 7 ∧ 5 ≤ r ∨ s - r = 9 ∧ 3 ≤ r
    · have h1 : permanentCycles H.S.E (103, s - r) = ⊤ := by
        rcases h with ⟨h7, -⟩ | ⟨h9, -⟩
        · rw [h7]; exact H.seven
        · rw [h9]; exact H.nine
      have h2 : StemSpectralSequence.diff H.S.E r (103, s - r) (102, s) = 0 := by
        have h3 := diff_eq_zero_of_permanentCycles h1 hr
        have h4 : ((103, s - r) : ℤ × ℤ) + (-1, r) = (102, s) := by ext <;> simp
        rwa [h4] at h3
      refine (congrArg (fun f : _ →+ _ ↦ Nat.card f.range) h2).trans ?_
      rw [AddMonoidHom.range_zero, AddSubgroup.card_bot, List.count_eq_zero.2, pow_zero]
      intro hm
      have : ∀ x ∈ rows102, ∀ t ∈ x.2.length?, x.2 = .hit t →
          ¬ (x.1 - t = 7 ∧ 5 ≤ t ∨ x.1 - t = 9 ∧ 3 ≤ t) := by decide +kernel
      exact this _ hm r rfl rfl h
    · exact H.card_in r hr s h

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows102.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.hasRows.finite) s

/-- Filtrations without a permanent line. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ rows102, x.2 = .permanent → x.1 < a ∨ b ≤ x.1) : H.F.stage a = H.F.stage b :=
  H.F.stage_eq hab fun s h1 h2 ↦ by
    rw [H.card_gr, List.count_eq_zero.2, pow_zero]
    intro hm
    have := h _ hm rfl
    simp only at this
    lia

/-- $`F^{18} = 0`. -/
lemma stage_18 : H.F.stage 18 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows102, x.2 = .permanent → x.1 < 18 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^9`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 9 := by
  rw [H.F.card_eq_prod (N := 18) H.stage_18]
  simp only [H.card_gr]
  decide +kernel

/-! ## Elements of order 2 -/

/-- *An element of filtration $`13` has order $`2`.* -/
theorem two_nsmul_of_13 {a : H.S.Group} (ha : a ∈ H.F.stage 13) : 2 • a = 0 := by
  have h1 := H.raises 13 a ha
  rw [H.stage_eq (by lia : (13 + 1 : ℤ) ≤ 17) (by decide +kernel)] at h1
  have h2 : 2 • a ∈ H.F.stage 18 := by
    by_contra h
    refine H.nu_17 _ h1 h ?_
    have h3 := H.ν.mem_stage H.finite_S H.finite_N ha
    rw [stage_eq_of_page H.finite_N H.finite_105 (by lia : (13 + 1 : ℤ) ≤ 18) fun s h4 h5 ↦
      ⟨200, by lia, H.gone_105 s (by lia) h5⟩] at h3
    have h6 := H.raises_N 18 _ h3
    rwa [← map_nsmul] at h6
  rwa [H.stage_18, AddSubgroup.mem_bot] at h2

/-- One step down in a filtration where all that is left comes from $`S/2`. -/
lemma step {K : AddSubgroup H.S.Group} {s : ℤ} (hs : s ∈ [(6 : ℤ), 8, 12])
    (h : ∀ y ∈ H.F.stage (s + 1), 2 • y ∈ K) : ∀ y ∈ H.F.stage s, 2 • y ∈ K := fun y hy ↦ by
  have hy' : y ∈ H.F.stage (s + 0) := by rwa [add_zero]
  obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy'
  obtain ⟨a, ha, hab⟩ := H.lines s hs b (mem_permanentCycles hb)
  obtain ⟨w, hw⟩ := Detects.exists_of_mem (X := H.M) (x := (103, s)) (Set.mem_singleton _) ha
  have h1 := (mem_stage_succ_iff H.finite_S (Detects.sub hb (H.q.detects hw))).2 hab
  rw [add_zero] at h1
  have h2 := h _ h1
  rwa [nsmul_sub, H.two_q, sub_zero] at h2

/-- An element of filtration $`12` has order $`2`. -/
lemma two_nsmul_of_12 {a : H.S.Group} (ha : a ∈ H.F.stage 12) : 2 • a = 0 :=
  AddSubgroup.mem_bot.1 (H.step (K := ⊥) (by simp)
    (fun _ hy ↦ AddSubgroup.mem_bot.2 (H.two_nsmul_of_13 hy)) a ha)

/-! ## The element of order 4 -/

/-- $`2\sigma\beta` lies in $`F^{12}`. -/
lemma two_nsmul_mem_12 : 2 • H.σ.hom H.β ∈ H.F.stage 12 := by
  have h := ConvergingStem.mem_stage H.finite_S (H.σ.detects H.detects_B)
  rwa [map_nsmul] at h

/-- *$`2\sigma\beta \neq 0`.* -/
theorem two_nsmul_ne_zero : 2 • H.σ.hom H.β ≠ 0 := fun h ↦ by
  refine H.h3_B ((mem_stage_succ_iff H.finite_S (H.σ.detects H.detects_B)).1 ?_)
  rw [map_nsmul, h]
  exact zero_mem _

/-- *Every double is a multiple of $`2\sigma\beta`.* -/
theorem two_nsmul_mem (y : H.S.Group) :
    2 • y ∈ AddSubgroup.zmultiples (2 • H.σ.hom H.β) := by
  have h12 : ∀ y ∈ H.F.stage 12, 2 • y ∈ AddSubgroup.zmultiples (2 • H.σ.hom H.β) := fun y hy ↦ by
    rw [H.two_nsmul_of_12 hy]
    exact zero_mem _
  rw [← H.stage_eq (by lia : (10 + 1 : ℤ) ≤ 12) (by decide +kernel)] at h12
  have h10 : ∀ y ∈ H.F.stage 10, 2 • y ∈ AddSubgroup.zmultiples (2 • H.σ.hom H.β) := fun y hy ↦ by
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy
    obtain ⟨k, l, hab⟩ := H.ten b (mem_permanentCycles hb)
    have h1 : DetectsAt (X := H.S) 10 (k • H.c + l • H.f)
        (k • H.σ.hom H.β + l • H.q.hom H.x) :=
      Detects.add (detectsAt_nsmul H.detects_c k) (detectsAt_nsmul H.detects_f l)
    have h2 := h12 _ ((mem_stage_succ_iff H.finite_S (Detects.sub hb h1)).2 hab)
    have h3 : 2 • (k • H.σ.hom H.β + l • H.q.hom H.x) ∈
        AddSubgroup.zmultiples (2 • H.σ.hom H.β) := by
      rw [nsmul_add, nsmul_left_comm _ k 2, nsmul_left_comm _ l 2, H.two_q, nsmul_zero, add_zero]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) k
    rw [nsmul_sub] at h2
    simpa using add_mem h2 h3
  rw [← H.stage_eq (by lia : (8 + 1 : ℤ) ≤ 10) (by decide +kernel)] at h10
  have h8 := H.step (by simp) h10
  rw [← H.stage_eq (by lia : (6 + 1 : ℤ) ≤ 8) (by decide +kernel)] at h8
  refine H.step (by simp) h8 y ?_
  rw [← H.stage_eq (by lia : (0 : ℤ) ≤ 6) (by decide +kernel), H.F.stage_zero]
  trivial

/-! ## The group -/

/-- *The doubles are $`0` and $`2\sigma\beta`.* -/
theorem multiples_eq : multiples H.S.Group 2 = AddSubgroup.zmultiples (2 • H.σ.hom H.β) := by
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le_of_mem ⟨_, rfl⟩)
  rintro _ ⟨y, rfl⟩
  exact H.two_nsmul_mem y

/-- $`4` kills the group. -/
lemma four_nsmul (y : H.S.Group) : 2 ^ 2 • y = 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (H.two_nsmul_mem y)
  have h : 2 • 2 • y = 0 := by
    rw [← hk, smul_comm, H.two_nsmul_of_12 H.two_nsmul_mem_12, smul_zero]
  rwa [← mul_nsmul'] at h

/-- There are two doubles. -/
lemma card_multiples : Nat.card (multiples H.S.Group 2) = 2 := by
  rw [H.multiples_eq, Nat.card_zmultiples]
  exact addOrderOf_eq_prime (H.two_nsmul_of_12 H.two_nsmul_mem_12) H.two_nsmul_ne_zero

/-- *The group*, if the hypotheses hold. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 7 → ZMod 2) × ZMod 4) := by
  obtain ⟨e⟩ := nonempty_addEquiv_of_two_layers (G := H.S.Group) (p := 2) (n := 7) (k := 1)
    H.card_eq H.four_nsmul (by rw [H.card_multiples, pow_one])
  exact ⟨H.equiv.symm.trans (e.trans
    ((AddEquiv.refl _).prodCongr (AddEquiv.piUnique fun _ : Fin 1 ↦ ZMod (2 ^ 2))))⟩

end Stem102Two

/-- *Conditional: the 2-primary part of the stem $`102` is
$`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^7`*, if the hypotheses `Stem102Two` hold. -/
theorem twoPrimary_stableStem_102 (H : Stem102Two (TwoPrimaryStem 102)) :
    Nonempty (TwoPrimaryStem 102 ≃+ (Fin 7 → ZMod 2) × ZMod 4) :=
  H.nonempty_addEquiv

end AtlasOfSpheres.Conditional
