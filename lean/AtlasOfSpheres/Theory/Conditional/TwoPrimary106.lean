import AtlasOfSpheres.Theory.Conditional.TwoPrimary105

/-!
# Conditional: the stem 106 at 2, up to its order

*Conditional.* The 2-primary part of the stem $`106` is $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^k` with
$`k = 2`, $`3` or $`4`, if the hypotheses below hold. They are not proved in Lean, so nothing here
proves the stem.

The class $`C_1` in filtration $`6` is a permanent cycle by the argument for the stem $`105`
(`CSigmaLift.permanentCycles_eq_top`). Above it at most five classes are left, in the filtrations
$`8`, $`10`, $`12`, $`15` and $`54`; whether those in $`12` and $`15` are hit is open, and this is
the reason for the three values of $`k`. The steps that are proved here:

* `Stem106Two.two_nsmul_eq_zero`: *$`F^8` is killed by $`2`*, because each class that is left comes
  from $`S/2`.
* `Stem106Two.mem_7`: *an element that $`2` kills lies in $`F^7`.* Its lift to $`S/2` would
  otherwise lie on the class over $`C_1`, and that one supports a $`d_2`. So the double of an
  element on $`C_1` is not zero, and no argument about hidden extensions is needed.
* `nonempty_addEquiv_of_killed`: hence exactly one summand is $`\mathbb{Z}/4`.

## Generality

Only this stem. The lemma on groups is for any group with a subgroup of index $`2`.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-! ## Two lemmas on groups -/

/-- *If one element represents all classes of $`F^s/F^{s+1}`*, the order of this quotient is
$`1` or $`2`, and it is $`2` if the quotient is not trivial. -/
lemma FiniteFiltration.card_gr_of_line {G : Type*} [AddCommGroup G] (F : FiniteFiltration G)
    {s : ℤ} {x : G} (hx : x ∈ F.stage s)
    (h : ∀ y ∈ F.stage s, y ∈ F.stage (s + 1) ∨ y - x ∈ F.stage (s + 1)) :
    ∃ d ≤ 1, Nat.card (F.Gr s) = 2 ^ d ∧
      ((∃ y ∈ F.stage s, y ∉ F.stage (s + 1)) → d = 1) := by
  let π := QuotientAddGroup.mk' ((F.stage (s + 1)).addSubgroupOf (F.stage s))
  have h0 : ∀ z : F.stage s, π z = 0 ↔ z.1 ∈ F.stage (s + 1) := fun z ↦
    (QuotientAddGroup.eq_zero_iff z).trans AddSubgroup.mem_addSubgroupOf
  have h1 : ∀ g : F.Gr s, g = 0 ∨ g = π ⟨x, hx⟩ := fun g ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ g
    refine (h z z.2).imp (h0 z).2 fun h2 ↦ ?_
    rw [← sub_eq_zero, ← map_sub]
    exact (h0 (z - ⟨x, hx⟩)).2 h2
  by_cases hx' : x ∈ F.stage (s + 1)
  · refine ⟨0, by lia, ?_, fun ⟨y, hy, hy'⟩ ↦ absurd ?_ hy'⟩
    · have : Unique (F.Gr s) := ⟨⟨0⟩, fun g ↦ (h1 g).elim id fun h2 ↦ h2.trans ((h0 _).2 hx')⟩
      exact Nat.card_unique
    · exact (h y hy).elim id fun h2 ↦ by simpa using add_mem h2 hx'
  · exact ⟨1, le_rfl, (Nat.card_eq_two_iff' (0 : F.Gr s)).2
      ⟨π ⟨x, hx⟩, fun h2 ↦ hx' ((h0 _).1 h2), fun g hg ↦ (h1 g).resolve_left hg⟩, fun _ ↦ rfl⟩

/-- *Exactly one summand $`\mathbb{Z}/4`.* The elements that $`2` kills form a subgroup of index
$`2`. -/
theorem nonempty_addEquiv_of_killed {G : Type*} [AddCommGroup G] {n : ℕ} (K : AddSubgroup G)
    (hG : Nat.card G = 2 ^ (n + 2)) (hi : Nat.card G = 2 * Nat.card K)
    (hK : ∀ x, x ∈ K ↔ 2 • x = 0) :
    Nonempty (G ≃+ (Fin n → ZMod 2) × ZMod 4) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  let f : G →+ G := nsmulAddMonoidHom 2
  have h1 : f.ker = K := by
    ext x
    exact (hK x).symm
  have h2 : Nat.card f.range = 2 := by
    have h := StemSpectralSequence.card_ker_mul_card_range f
    rw [h1, hi, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
  have h4 : ∀ x : G, 2 ^ 2 • x = 0 := fun x ↦ by
    have h : 2 • (⟨f x, x, rfl⟩ : f.range) = 0 := by
      rw [← h2]
      exact card_nsmul_eq_zero'
    have h' : 2 • 2 • x = 0 := congrArg Subtype.val h
    rwa [← mul_nsmul'] at h'
  obtain ⟨e⟩ := nonempty_addEquiv_of_two_layers (G := G) (p := 2) (n := n) (k := 1) hG h4
    (h2.trans (pow_one 2).symm)
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr (AddEquiv.piUnique fun _ : Fin 1 ↦ ZMod (2 ^ 2)))⟩

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`106` at $`2`.* -/
structure Stem106Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`106`. -/
  S : ConvergingStem 106
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- The groups on the page $`2` are finite (standard). -/
  finite_106 : ∀ s, Finite (StemSpectralSequence.group S.E 2 (106, s))
  /-- Nothing below the filtration $`6` (table). -/
  card_low : ∀ s, 0 ≤ s → s < 6 → Nat.card (StemSpectralSequence.group S.E 2 (106, s)) = 1
  /-- One class $`C_1` in filtration $`6` (table). -/
  card_6 : Nat.card (StemSpectralSequence.group S.E 2 (106, 6)) = 2
  /-- *It is not hit*: the stem $`107` begins in filtration $`5` (table). -/
  not_hit_6 : ∀ a ∈ boundaries S.E (106, 6), a = 0
  /-- The stem $`98`. -/
  P : Stem98
  /-- The stem $`105`. -/
  R : Type
  [groupR : AddCommGroup R]
  /-- The product with $`\sigma` (standard). -/
  σ : P.B.Group →+ R
  /-- The facts for $`C_1`. -/
  lift : CSigmaLift S P σ
  /-- *Nothing is left in the other filtrations* (table). -/
  gone : ∀ s, 7 ≤ s → s ∉ [(8 : ℤ), 10, 12, 15, 54] →
    Nat.card (StemSpectralSequence.group S.E 200 (106, s)) = 1
  /-- One class $`h_3x_{99,7}` in filtration $`8` (table). -/
  card_8 : Nat.card (StemSpectralSequence.group S.E 2 (106, 8)) = 2
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`107`. -/
  M : ConvergingStem 107
  /-- Finiteness of the filtration (standard). -/
  finite_M : M.IsFinite
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M S 0
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q.hom x = 0
  /-- Exactness (standard). -/
  exact : ∀ y, 2 • y = 0 → ∃ x, q.hom x = y
  /-- The groups of $`S/2` on the page $`2` are finite (standard). -/
  finite_107 : ∀ s, Finite (StemSpectralSequence.group M.E 2 (107, s))
  /-- Nothing in $`S/2` below the filtration $`5` (table). -/
  card_M_low : ∀ s, 0 ≤ s → s < 5 → Nat.card (StemSpectralSequence.group M.E 2 (107, s)) = 1
  /-- One class $`i(h_4g_3)` in filtration $`5` (table). -/
  card_M_5 : Nat.card (StemSpectralSequence.group M.E 2 (107, 5)) = 2
  /-- *The one class in filtration $`6` lies over $`C_1` and supports a $`d_2`* (table). -/
  card_M_6 : Nat.card (StemSpectralSequence.group M.E 3 (107, 6)) = 1
  /-- An element on $`i(h_4g_3)`. -/
  h : M.Group
  /-- It has filtration $`5`; the class is a permanent cycle (table). -/
  h_mem : h ∈ (filtration finite_M).stage 5
  /-- The class is not hit (table). -/
  h_not_mem : h ∉ (filtration finite_M).stage 6
  /-- *On the top cell it lies on $`h_3x_{99,7}`* (table: a row with jump $`3`). -/
  q_h_mem : q.hom h ∈ (filtration finite_S).stage 8
  /-- And that class is not hit (table). -/
  q_h_not_mem : q.hom h ∉ (filtration finite_S).stage 9
  /-- *One class is left at most in each of these filtrations, and it comes from $`S/2`* (table:
  rows with jump $`0`). -/
  lines : ∀ s ∈ [(10 : ℤ), 12, 15, 54], ∃ a ∈ permanentCycles M.E (107, s),
    ∀ b ∈ permanentCycles S.E (106, s + 0), b ∈ boundaries S.E (106, s + 0) ∨
      b - q.page s a ∈ boundaries S.E (106, s + 0)
  /-- *In filtration $`10` a class is left* (table). -/
  ten : ∃ b ∈ permanentCycles S.E (106, 10), b ∉ boundaries S.E (106, 10)
  /-- *In filtration $`54` too*: $`\eta` times the element $`\mu` of the stem $`105` (print). -/
  high : ∃ y ∈ (filtration finite_S).stage 54, y ≠ 0

namespace Stem106Two

attribute [instance] groupR

variable {G : Type*} [AddCommGroup G] (H : Stem106Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- Filtrations in which nothing is left. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b) (h7 : 7 ≤ a)
    (h : ∀ x ∈ [(8 : ℤ), 10, 12, 15, 54], x < a ∨ b ≤ x) : H.F.stage a = H.F.stage b :=
  stage_eq_of_page H.finite_S H.finite_106 hab fun s h1 h2 ↦
    ⟨200, by lia, H.gone s (by lia) fun hs ↦ by have := h s hs; lia⟩

/-- $`F^{55} = 0`. -/
lemma stage_55 : H.F.stage 55 = ⊥ := by
  obtain ⟨N, hN⟩ := H.F.exists_stage_eq_bot
  rcases le_total 55 N with h | h
  · rw [H.stage_eq h (by lia) (by simp only [List.forall_mem_cons]; simp), hN]
  · exact le_bot_iff.1 (hN ▸ H.F.antitone h)

/-- $`F^6` is everything. -/
lemma stage_6 : H.F.stage 6 = ⊤ := by
  rw [← stage_eq_of_page H.finite_S H.finite_106 (by lia : (0 : ℤ) ≤ 6) fun s h1 h2 ↦
    ⟨2, le_rfl, H.card_low s h1 h2⟩, H.F.stage_zero]

/-- *In each filtration from $`8` on an element that $`2` kills represents what is left.* -/
lemma line {s : ℤ} (hs : s ∈ [(8 : ℤ), 10, 12, 15, 54]) : ∃ x ∈ H.F.stage s, 2 • x = 0 ∧
    ∀ y ∈ H.F.stage s, y ∈ H.F.stage (s + 1) ∨ y - x ∈ H.F.stage (s + 1) := by
  rcases List.mem_cons.1 hs with rfl | hs
  · refine ⟨_, H.q_h_mem, H.two_q _, fun y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_detectsAt H.finite_S hy
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S H.q_h_mem
    have hb0 : b ≠ 0 := fun h0 ↦ H.q_h_not_mem
      ((mem_stage_succ_iff H.finite_S hb).2 (h0 ▸ zero_mem _))
    by_cases ha0 : a = 0
    · exact .inl ((mem_stage_succ_iff H.finite_S ha).2 (ha0 ▸ zero_mem _))
    · have hab : a = b := ((Nat.card_eq_two_iff' (0 : StemSpectralSequence.group H.S.E 2
        (106, 8) le_rfl)).1 H.card_8).unique ha0 hb0
      subst hab
      refine .inr ((mem_stage_succ_iff H.finite_S (Detects.sub ha hb)).2 ?_)
      rw [sub_self]
      exact zero_mem _
  · obtain ⟨a, ha, h⟩ := H.lines s hs
    obtain ⟨x, hx⟩ := Detects.exists_of_mem (X := H.M) (x := (107, s)) (Set.mem_singleton _) ha
    have hq := H.q.detects hx
    have e : s + 0 + 1 = s + 1 := by lia
    refine ⟨H.q.hom x, ?_, H.two_q x, fun y hy ↦ ?_⟩
    · have h1 := ConvergingStem.mem_stage H.finite_S hq
      rwa [add_zero] at h1
    · rw [← add_zero s] at hy
      obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy
      rw [← e]
      exact (h b (mem_permanentCycles hb)).imp (mem_stage_succ_iff H.finite_S hb).2
        (mem_stage_succ_iff H.finite_S (Detects.sub hb hq)).2

/-- One step of the descent: from $`F^{s+1}` to $`F^s`. -/
lemma two_nsmul_step {s : ℤ} (hs : s ∈ [(8 : ℤ), 10, 12, 15, 54])
    (h : ∀ y ∈ H.F.stage (s + 1), 2 • y = 0) : ∀ y ∈ H.F.stage s, 2 • y = 0 := fun y hy ↦ by
  obtain ⟨x, -, hx, h1⟩ := H.line hs
  rcases h1 y hy with h2 | h2
  · exact h y h2
  · have h3 := h _ h2
    rwa [nsmul_sub, hx, sub_zero] at h3

/-- *$`F^8` is killed by $`2`.* -/
theorem two_nsmul_eq_zero : ∀ y ∈ H.F.stage 8, 2 • y = 0 := by
  refine H.two_nsmul_step (by simp) ?_
  rw [H.stage_eq (by lia : (8 + 1 : ℤ) ≤ 10) (by lia) (by decide)]
  refine H.two_nsmul_step (by simp) ?_
  rw [H.stage_eq (by lia : (10 + 1 : ℤ) ≤ 12) (by lia) (by decide)]
  refine H.two_nsmul_step (by simp) ?_
  rw [H.stage_eq (by lia : (12 + 1 : ℤ) ≤ 15) (by lia) (by decide)]
  refine H.two_nsmul_step (by simp) ?_
  rw [H.stage_eq (by lia : (15 + 1 : ℤ) ≤ 54) (by lia) (by decide)]
  refine H.two_nsmul_step (by simp) fun y hy ↦ ?_
  rw [show (54 + 1 : ℤ) = 55 from rfl, H.stage_55, AddSubgroup.mem_bot] at hy
  rw [hy, nsmul_zero]

/-- *An element that $`2` kills lies in $`F^7`.* Proof: it comes from an element of $`S/2`. In
filtration $`6` nothing is left there, and the element on the class in filtration $`5` goes to
$`F^8`. -/
theorem mem_7 {y : H.S.Group} (hy : 2 • y = 0) : y ∈ H.F.stage 7 := by
  let D := filtration H.finite_M
  obtain ⟨x, rfl⟩ := H.exact y hy
  have h67 : D.stage 6 = D.stage 7 :=
    stage_eq_of_page H.finite_M H.finite_107 (by lia) fun s h1 h2 ↦ by
      obtain rfl : s = 6 := by lia
      exact ⟨3, by lia, H.card_M_6⟩
  have h6 : ∀ x ∈ D.stage 6, H.q.hom x ∈ H.F.stage 7 := fun x hx ↦ by
    have h := H.q.mem_stage H.finite_M H.finite_S (s := 7) (h67.le hx)
    rwa [add_zero] at h
  have h5 : x ∈ D.stage 5 := by
    rw [← stage_eq_of_page H.finite_M H.finite_107 (by lia : (0 : ℤ) ≤ 5) fun s h1 h2 ↦
      ⟨2, le_rfl, H.card_M_low s h1 h2⟩, D.stage_zero]
    trivial
  by_cases hx : x ∈ D.stage 6
  · exact h6 x hx
  · obtain ⟨a, ha⟩ := exists_detectsAt H.finite_M h5
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_M H.h_mem
    have hab : a = b := ((Nat.card_eq_two_iff' (0 : StemSpectralSequence.group H.M.E 2
      (107, 5) le_rfl)).1 H.card_M_5).unique
        (fun h0 ↦ hx ((mem_stage_succ_iff H.finite_M ha).2 (h0 ▸ zero_mem _)))
        (fun h0 ↦ H.h_not_mem ((mem_stage_succ_iff H.finite_M hb).2 (h0 ▸ zero_mem _)))
    subst hab
    have h1 : x - H.h ∈ D.stage 6 := (mem_stage_succ_iff H.finite_M (Detects.sub ha hb)).2 (by
      rw [sub_self]
      exact zero_mem _)
    have h2 : H.q.hom (x - H.h) + H.q.hom H.h ∈ H.F.stage 7 :=
      add_mem (h6 _ h1) (H.F.antitone (by lia : (7 : ℤ) ≤ 8) H.q_h_mem)
    rwa [map_sub, sub_add_cancel] at h2

/-- $`C_1` detects an element, and one class is all there is: $`F^6/F^7` has order $`2`. -/
lemma card_gr_6 : Nat.card (H.F.Gr 6) = 2 := by
  have hp : permanentCycles H.S.E (106, 6) = ⊤ :=
    H.lift.permanentCycles_eq_top H.finite_S H.finite_106 H.card_low H.card_6
  obtain ⟨a, ha, hu⟩ := (Nat.card_eq_two_iff' (0 : StemSpectralSequence.group H.S.E 2 (106, 6)
    le_rfl)).1 H.card_6
  obtain ⟨x, hx⟩ := Detects.exists_of_mem (X := H.S) (x := (106, 6)) (Set.mem_singleton _)
    (hp.ge (AddSubgroup.mem_top a))
  have hx' : x ∉ H.F.stage 7 := fun h ↦
    ha (H.not_hit_6 a ((mem_stage_succ_iff H.finite_S hx).1 h))
  obtain ⟨d, -, hd, h1⟩ := H.F.card_gr_of_line (ConvergingStem.mem_stage H.finite_S hx)
    fun y hy ↦ by
      obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy
      by_cases h0 : b = 0
      · exact .inl ((mem_stage_succ_iff H.finite_S hb).2 (h0 ▸ zero_mem _))
      · obtain rfl := hu b h0
        refine .inr ((mem_stage_succ_iff H.finite_S (Detects.sub hb hx)).2 ?_)
        rw [sub_self]
        exact zero_mem _
  rw [hd, h1 ⟨x, ConvergingStem.mem_stage H.finite_S hx, hx'⟩, pow_one]

/-- One step of the count. -/
lemma card_step {s t : ℤ} (hs : s ∈ [(8 : ℤ), 10, 12, 15, 54])
    (ht : H.F.stage (s + 1) = H.F.stage t) : ∃ d ≤ 1, Nat.card (H.F.stage s) =
      2 ^ d * Nat.card (H.F.stage t) ∧
        ((∃ y ∈ H.F.stage s, y ∉ H.F.stage (s + 1)) → d = 1) := by
  obtain ⟨x, hx, -, h⟩ := H.line hs
  obtain ⟨d, hd, hc, h1⟩ := H.F.card_gr_of_line hx h
  exact ⟨d, hd, by rw [H.F.card_step s, hc, ht], h1⟩

/-- *The order* of $`F^8` is $`2^3`, $`2^4` or $`2^5`. -/
theorem card_stage_8 : ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ Nat.card (H.F.stage 8) = 2 ^ (k + 1) := by
  obtain ⟨d₁, h₁, c₁, e₁⟩ := H.card_step (s := 8) (by simp)
    (H.stage_eq (by lia : (8 + 1 : ℤ) ≤ 10) (by lia) (by decide))
  obtain ⟨d₂, h₂, c₂, e₂⟩ := H.card_step (s := 10) (by simp)
    (H.stage_eq (by lia : (10 + 1 : ℤ) ≤ 12) (by lia) (by decide))
  obtain ⟨d₃, h₃, c₃, -⟩ := H.card_step (s := 12) (by simp)
    (H.stage_eq (by lia : (12 + 1 : ℤ) ≤ 15) (by lia) (by decide))
  obtain ⟨d₄, h₄, c₄, -⟩ := H.card_step (s := 15) (by simp)
    (H.stage_eq (by lia : (15 + 1 : ℤ) ≤ 54) (by lia) (by decide))
  obtain ⟨d₅, h₅, c₅, e₅⟩ := H.card_step (s := 54) (t := 55) (by simp) rfl
  rw [H.stage_55, AddSubgroup.card_bot, mul_one] at c₅
  have f₁ := e₁ ⟨_, H.q_h_mem, H.q_h_not_mem⟩
  have f₂ := e₂ (by
    obtain ⟨b, hb, hb'⟩ := H.ten
    obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := H.S) (x := (106, 10)) (Set.mem_singleton _) hb
    exact ⟨y, ConvergingStem.mem_stage H.finite_S hy,
      fun h ↦ hb' ((mem_stage_succ_iff H.finite_S hy).1 h)⟩)
  have f₅ := e₅ (by
    obtain ⟨y, hy, hy'⟩ := H.high
    exact ⟨y, hy, fun h ↦ hy' (by simpa [H.stage_55] using (show y ∈ H.F.stage 55 from h))⟩)
  subst f₁ f₂ f₅
  refine ⟨2 + d₃ + d₄, by lia, by lia, ?_⟩
  rw [c₁, c₂, c₃, c₄, c₅]
  ring

/-- *The group*, if the hypotheses hold. -/
theorem exists_nonempty_addEquiv :
    ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ Nonempty (G ≃+ (Fin k → ZMod 2) × ZMod 4) := by
  obtain ⟨k, h2, h4, hc⟩ := H.card_stage_8
  have h78 : H.F.stage 7 = H.F.stage 8 := H.stage_eq (by lia) le_rfl (by decide)
  have hi : Nat.card H.S.Group = 2 * Nat.card (H.F.stage 7) := by
    have h := H.F.card_step 6
    rwa [H.card_gr_6, H.stage_6, AddSubgroup.card_top] at h
  obtain ⟨e⟩ := nonempty_addEquiv_of_killed (n := k) (H.F.stage 7)
    (by rw [hi, h78, hc]; ring) hi fun x ↦
      ⟨fun hx ↦ H.two_nsmul_eq_zero x (h78 ▸ hx), H.mem_7⟩
  exact ⟨k, h2, h4, ⟨H.equiv.symm.trans e⟩⟩

end Stem106Two

/-- *Conditional: the 2-primary part of the stem $`106` is $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^k`
with $`k = 2`, $`3` or $`4`*, if the hypotheses `Stem106Two` hold. -/
theorem twoPrimary_stableStem_106 (H : Stem106Two (TwoPrimaryStem 106)) :
    ∃ k, 2 ≤ k ∧ k ≤ 4 ∧ Nonempty (TwoPrimaryStem 106 ≃+ (Fin k → ZMod 2) × ZMod 4) :=
  H.exists_nonempty_addEquiv

end AtlasOfSpheres.Conditional
