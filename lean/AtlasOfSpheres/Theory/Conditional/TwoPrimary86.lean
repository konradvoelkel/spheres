import AtlasOfSpheres.Theory.Conditional.GroupInvariants
import AtlasOfSpheres.Theory.Conditional.ShiftMap

/-!
# Conditional: the stem 86 at 2

*Conditional.* The 2-primary part of the stem $`86` is
$`(\mathbb{Z}/2)^4 \oplus (\mathbb{Z}/8)^2`, if the hypotheses below hold. They are not proved in
Lean, so nothing here proves the stem.

Ten classes are left, in the filtrations $`5, 6, 6, 7, 7, 10, 11, 12, 13, 14`. The group is found by
counting alone:

* `Stem86Two.card_eq`: the order is $`2^{10}`.
* `Stem86Two.card_multiples`: *$`2\pi` has order $`2^4`.* It has elements in the filtrations
  $`7, 10, 12, 13`, and the elements of order $`2` are in $`5, 6, 7, 10, 13, 14`.
* `Stem86Two.card_multiples_four`: *$`4\pi` has order $`2^2`*, because $`8\pi = 0`, and because
  $`2\pi` has elements of order $`2` in two filtrations.

Isaksen, Wang and Xu leave two groups possible, this one and
$`(\mathbb{Z}/2)^2 \oplus \mathbb{Z}/4 \oplus (\mathbb{Z}/8)^2`. The field `alpha` decides: an
element of order $`2` in filtration exactly $`7`.

## Generality

Only this stem.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_, arXiv
  2001.04511v3: Table 1, Lemmas 5.52, 5.53, 5.77 and 5.78.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The table -/

/-- The lines of the stem $`86`. -/
def rows86 : List Row :=
  [(4, .supports 4), (5, .permanent), (6, .permanent), (6, .permanent), (7, .permanent),
    (7, .permanent), (8, .supports 2), (9, .supports 2), (10, .permanent), (10, .supports 5),
    (11, .permanent), (11, .supports 5), (12, .permanent), (12, .supports 3), (13, .permanent),
    (14, .permanent), (14, .supports 2), (15, .supports 2), (16, .hit 3), (16, .hit 6),
    (16, .supports 2), (17, .hit 2), (17, .supports 3), (19, .hit 2), (22, .hit 2),
    (22, .supports 4), (22, .supports 4), (23, .hit 2), (24, .hit 2), (25, .supports 2),
    (25, .supports 4), (26, .supports 2), (27, .hit 4), (27, .supports 2), (28, .hit 4),
    (28, .supports 2), (29, .supports 2), (30, .supports 2), (31, .hit 4), (31, .supports 2),
    (32, .supports 2), (33, .supports 4), (40, .hit 4), (41, .hit 2), (42, .hit 2)]

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`86` at $`2`.* -/
structure Stem86Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`86`. -/
  S : ConvergingStem 86
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (86, s)) =
    2 ^ rows86.countP (·.1 = s)
  /-- The differentials out of the stem (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s,
    Nat.card (StemSpectralSequence.diff S.E r (86, s) (85, s + r)).range =
      2 ^ rows86.count (s, .supports r)
  /-- The differentials into the stem, but for the three open lines of the stem $`87` (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s,
    ¬ (s - r = 5 ∧ 11 ≤ r ∨ s - r = 7 ∧ 7 ≤ r ∨ s - r = 10 ∧ 4 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (87, s - r) (86, s)).range =
      2 ^ rows86.count (s, .hit r)
  /-- *$`h_1^2c_3` is a permanent cycle* (print). -/
  five : permanentCycles S.E (87, 5) = ⊤
  /-- *$`x_{87,7}` is a permanent cycle* (print). -/
  seven : permanentCycles S.E (87, 7) = ⊤
  /-- *$`\Delta h_1H_1` supports a $`d_6`, onto the one class of $`(86, 16)` that is left, and no
  other differential* (print). -/
  ten : ∀ r (hr : 2 ≤ r) s, s - r = 10 → 4 ≤ r →
    Nat.card (StemSpectralSequence.diff S.E r (87, s - r) (86, s)).range =
      2 ^ rows86.count (s, .hit r)
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`87`. -/
  M : ConvergingStem 87
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M S 0
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q.hom x = 0
  /-- *In five filtrations there is a class that comes from $`S/2` and is not hit* (table: rows
  with jump $`0`). -/
  lines : ∀ s ∈ [(5 : ℤ), 6, 10, 13, 14], ∃ a ∈ permanentCycles M.E (87, s),
    q.page s a ∉ boundaries S.E (86, s + 0)
  /-- An element on $`h_1x_{85,6}`, up to the other class of filtration $`7`. -/
  α : S.Group
  /-- It has filtration at least $`7`. -/
  alpha_mem : α ∈ (filtration finite_S).stage 7
  /-- It has filtration at most $`7`. -/
  alpha_not_mem : α ∉ (filtration finite_S).stage 8
  /-- *It has order $`2`.* This decides between the two groups. -/
  two_alpha : 2 • α = 0
  /-- An element on $`h_2h_6g`. -/
  δ : S.Group
  /-- Its double lies in filtration $`7`. -/
  two_delta : 2 • δ ∈ (filtration finite_S).stage 7
  /-- *The double lies on $`h_0h_2h_6g`* (table: a row with jump $`1`). -/
  two_delta_not_mem : 2 • δ ∉ (filtration finite_S).stage 8
  /-- Four times the element lies in filtration $`10`. -/
  four_delta : 2 • 2 • δ ∈ (filtration finite_S).stage 10
  /-- *Four times the element lies on $`Ph_1h_6d_0`* (table: a row with jump $`3`). -/
  four_delta_not_mem : 2 • 2 • δ ∉ (filtration finite_S).stage 11
  /-- An element on $`h_0^3h_6i`. -/
  ε : S.Group
  /-- Its double lies in filtration $`12`. -/
  two_eps : 2 • ε ∈ (filtration finite_S).stage 12
  /-- *The double lies on $`h_0^4h_6i`* (table: a row with jump $`1`). -/
  two_eps_not_mem : 2 • ε ∉ (filtration finite_S).stage 13
  /-- Four times the element lies in filtration $`13`. -/
  four_eps : 2 • 2 • ε ∈ (filtration finite_S).stage 13
  /-- *Four times the element lies on $`h_0^5h_6i`* (table: a row with jump $`1`). -/
  four_eps_not_mem : 2 • 2 • ε ∉ (filtration finite_S).stage 14
  /-- *$`8\pi = 0`* (print: both groups that are possible have this property). -/
  eight : ∀ x : S.Group, 2 • 2 • 2 • x = 0

/-! ## The order -/

namespace Stem86Two

variable {G : Type*} [AddCommGroup G] (H : Stem86Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- *The table with the open differentials filled in.* -/
theorem hasRows : HasRows H.S.E 86 rows86 where
  card_two := H.card_two
  card_out := H.card_out
  card_in r hr s := by
    by_cases h : s - r = 5 ∧ 11 ≤ r ∨ s - r = 7 ∧ 7 ≤ r
    · have h1 : permanentCycles H.S.E (87, s - r) = ⊤ := by
        rcases h with ⟨h5, -⟩ | ⟨h7, -⟩
        · rw [h5]; exact H.five
        · rw [h7]; exact H.seven
      have h2 : StemSpectralSequence.diff H.S.E r (87, s - r) (86, s) = 0 := by
        have h3 := diff_eq_zero_of_permanentCycles h1 hr
        have h4 : ((87, s - r) : ℤ × ℤ) + (-1, r) = (86, s) := by ext <;> simp
        rwa [h4] at h3
      refine (congrArg (fun f : _ →+ _ ↦ Nat.card f.range) h2).trans ?_
      rw [AddMonoidHom.range_zero, AddSubgroup.card_bot, List.count_eq_zero.2, pow_zero]
      intro hm
      have : ∀ x ∈ rows86, ∀ t ∈ x.2.length?, x.2 = .hit t →
          ¬ (x.1 - t = 5 ∧ 11 ≤ t ∨ x.1 - t = 7 ∧ 7 ≤ t) := by decide +kernel
      exact this _ hm r rfl rfl h
    · by_cases h' : s - r = 10 ∧ 4 ≤ r
      · exact H.ten r hr s h'.1 h'.2
      · exact H.card_in r hr s (by tauto)

/-- *The order* is $`2^{10}`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 10 := by
  have h (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows86.count (s, .permanent) :=
    H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
      (convergesTo H.finite_S H.hasRows.finite) s
  have h15 : H.F.stage 15 = ⊥ := H.F.stage_eq_bot fun s hs ↦ by
    rw [h, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows86, x.2 = .permanent → x.1 < 15 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)
  rw [H.F.card_eq_prod (N := 15) h15]
  simp only [h]
  decide +kernel

lemma finite : Finite H.S.Group :=
  Nat.finite_of_card_ne_zero (by rw [H.card_eq]; positivity)

/-! ## The count -/

/-- In five filtrations there is an element of order $`2` from $`S/2`. -/
lemma exists_killed {s : ℤ} (hs : s ∈ [(5 : ℤ), 6, 10, 13, 14]) :
    ∃ t ∈ killedBy H.S.Group 2, t ∈ H.F.stage s ∧ t ∉ H.F.stage (s + 1) := by
  obtain ⟨a, ha, hn⟩ := H.lines s hs
  obtain ⟨w, hw⟩ := Detects.exists_of_mem (X := H.M) (x := (87, s)) (Set.mem_singleton _) ha
  have h1 := H.q.detects hw
  have h2 := ConvergingStem.mem_stage H.finite_S h1
  have h3 := mt (mem_stage_succ_iff H.finite_S h1).1 hn
  rw [add_zero] at h2 h3
  exact ⟨_, H.two_q w, h2, h3⟩

/-- *$`2\pi` has order $`2^4`.* -/
theorem card_multiples : Nat.card (multiples H.S.Group 2) = 2 ^ 4 := by
  have hf := H.finite
  have h1 : 2 ^ 4 ≤ Nat.card (multiples H.S.Group 2) := by
    have h := H.F.two_pow_le_card (multiples H.S.Group 2) (l := [7, 10, 12, 13]) (by decide)
      (m := 0) (fun s hs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact ⟨_, ⟨H.δ, rfl⟩, H.two_delta, H.two_delta_not_mem⟩
        · exact ⟨_, ⟨2 • H.δ, rfl⟩, H.four_delta, H.four_delta_not_mem⟩
        · exact ⟨_, ⟨H.ε, rfl⟩, H.two_eps, H.two_eps_not_mem⟩
        · exact ⟨_, ⟨2 • H.ε, rfl⟩, H.four_eps, H.four_eps_not_mem⟩) (by decide)
    rwa [H.F.stage_zero, inf_top_eq] at h
  have h2 : 2 ^ 6 ≤ Nat.card (killedBy H.S.Group 2) := by
    have h := H.F.two_pow_le_card (killedBy H.S.Group 2) (l := [5, 6, 7, 10, 13, 14]) (by decide)
      (m := 0) (fun s hs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact H.exists_killed (by simp)
        · exact H.exists_killed (by simp)
        · exact ⟨H.α, H.two_alpha, H.alpha_mem, H.alpha_not_mem⟩
        · exact H.exists_killed (by simp)
        · exact H.exists_killed (by simp)
        · exact H.exists_killed (by simp)) (by decide)
    rwa [H.F.stage_zero, inf_top_eq] at h
  have h3 := StemSpectralSequence.card_ker_mul_card_range (nsmulAddMonoidHom (α := H.S.Group) 2)
  have h4 : Nat.card (killedBy H.S.Group 2) * Nat.card (multiples H.S.Group 2) = 2 ^ 10 :=
    h3.trans H.card_eq
  nlinarith

/-- *$`4\pi` has order $`2^2`.* -/
theorem card_multiples_four : Nat.card (multiples H.S.Group (2 ^ 2)) = 2 ^ 2 := by
  have hf := H.finite
  have h0 : ∀ y : H.S.Group, 2 ^ 2 • y = 2 • 2 • y := fun y ↦ by
    rw [← mul_nsmul']
    rfl
  have h1 : 2 ^ 2 ≤ Nat.card (multiples H.S.Group (2 ^ 2)) := by
    have h := H.F.two_pow_le_card (multiples H.S.Group (2 ^ 2)) (l := [10, 13]) (by decide)
      (m := 0) (fun s hs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨_, ⟨H.δ, h0 _⟩, H.four_delta, H.four_delta_not_mem⟩
        · exact ⟨_, ⟨H.ε, h0 _⟩, H.four_eps, H.four_eps_not_mem⟩) (by decide)
    rwa [H.F.stage_zero, inf_top_eq] at h
  -- multiplication by `2` on `2π`: the image is `4π`, and `4π` is in the kernel
  let f : multiples H.S.Group 2 →+ H.S.Group :=
    (nsmulAddMonoidHom 2).comp (multiples H.S.Group 2).subtype
  have hr : f.range = multiples H.S.Group (2 ^ 2) := by
    ext y
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, h0 x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, x, rfl⟩, (h0 x).symm⟩
  have hk : Nat.card (multiples H.S.Group (2 ^ 2)) ≤ Nat.card f.ker := by
    refine Nat.card_le_card_of_injective (fun y ↦ (⟨⟨y.1, ?_⟩, ?_⟩ : f.ker)) fun y z h ↦ ?_
    · obtain ⟨_, x, rfl⟩ := y
      exact ⟨2 • x, (h0 x).symm⟩
    · obtain ⟨_, x, rfl⟩ := y
      change 2 • 2 ^ 2 • x = 0
      rw [h0, H.eight]
    · exact Subtype.ext (congrArg (fun a : f.ker ↦ (a.1.1 : H.S.Group)) h)
  have h3 := StemSpectralSequence.card_ker_mul_card_range f
  rw [hr, H.card_multiples] at h3
  nlinarith

/-- *The group*, if the hypotheses hold. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 4 → ZMod 2) × (Fin 2 → ZMod 8)) := by
  obtain ⟨g⟩ := nonempty_addEquiv_of_three_layers (G := H.S.Group) (p := 2) (n := 4) (k := 0)
    (m := 2) H.card_eq H.card_multiples H.card_multiples_four fun y ↦ by
      have h : 2 ^ 3 • y = 2 • 2 • 2 • y := by
        rw [← mul_nsmul', ← mul_nsmul']
        rfl
      rw [h, H.eight]
  exact ⟨H.equiv.symm.trans (g.trans ((AddEquiv.refl _).prodCongr AddEquiv.uniqueProd))⟩

end Stem86Two

/-- *Conditional: the 2-primary part of the stem $`86` is
$`(\mathbb{Z}/2)^4 \oplus (\mathbb{Z}/8)^2`*, if the hypotheses `Stem86Two` hold. -/
theorem twoPrimary_stableStem_86 (H : Stem86Two (TwoPrimaryStem 86)) :
    Nonempty (TwoPrimaryStem 86 ≃+ (Fin 4 → ZMod 2) × (Fin 2 → ZMod 8)) :=
  H.nonempty_addEquiv

end AtlasOfSpheres.Conditional
