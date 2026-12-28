import AtlasOfSpheres.Theory.Conditional.DoublingLemma
import AtlasOfSpheres.Theory.Conditional.TwoPrimary109

/-!
# Conditional: the stem 108

*Conditional.* The 2-primary part of the stem $`108` is $`(\mathbb{Z}/2)^3`, and the whole stem is
this and $`\mathbb{Z}/3`, if the hypotheses below hold. They are not proved in Lean, so nothing here
proves the stem.

The table of Lin, Wang and Xu leaves two things open. Both are settled from other hypotheses:

* *Which classes are hit.* The differentials into the stem $`108` are those out of the stem $`109`,
  so its table gives them (`Stem108Two.card_in`), and the open one, on $`D_{11}`, is not zero
  by `OverC.diff_ne_zero`. It hits a combination of the two classes in filtration $`10`; the table
  does not say which.
* *The class $`h_0x_{108,6}` in filtration $`7`* is not a permanent cycle, by `DoublingStep`: the
  one class of $`S/2` over $`d_2(x_{108,6})` supports a $`d_5`. The length of its differential
  stays unknown, so the table `rows108` has it as a parameter.

Then the order is $`2^3`, and each class that is left detects an element killed by $`2`:

* `FilledRows`: every permanent cycle of a filtration comes from $`S/2`. So it does not matter which
  combination is hit.
* `twoPrimary_stableStem_108`, `threePrimary_stableStem_108`, `stableStem_108`: the conclusions.

At $`3` the hypotheses are those of the stems $`109` and $`110`, and one more differential.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv`,
  `cofseq_S0__C2__S0.csv`.
* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed. (online),
  Table A3.4.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## Every permanent cycle of a filtration lifts -/

/-- *Every permanent cycle in the filtration $`t` comes from the source of the map.* Unlike
`MapRows` this allows that some of them are hit. -/
structure FilledRows {n : ℤ} {X Y : ConvergingStem n} (φ : X ⟶ Y) (t : ℤ) where
  /-- The span of the targets of the rows with a jump. -/
  J : AddSubgroup ((Y.E.page 2).X (n, t))
  /-- *The rows of jump $`0`*: up to rows with a jump, a permanent cycle is $`f_*(a)` on the page
  $`2`, for a permanent cycle $`a`. -/
  row : ∀ b ∈ permanentCycles Y.E (n, t), ∃ a ∈ permanentCycles X.E (n, t),
    b - onPageTwo φ t a ∈ J
  /-- *The rows with a jump*: a target detects some $`f(y)`. This is about homotopy. -/
  jump : ∀ b ∈ J, ∃ y, DetectsAt t b (onGroups φ y)

/-- *Then every class of $`F^t/F^{t+1}` is the class of some $`f(y)`.* -/
theorem FilledRows.classes_eq_top {n : ℤ} {X Y : ConvergingStem n} {φ : X ⟶ Y} {t : ℤ}
    (M : FilledRows φ t) (h : Y.IsFinite) :
    (filtration h).classes (onGroups φ).range t = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  obtain ⟨⟨p, hp⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨b, hb⟩ := Detects.exists_of_mem_step (X := Y) (x := (n, t)) (Set.mem_singleton _) hp
  have hbZ := mem_permanentCycles hb
  obtain ⟨a, ha, hJ⟩ := M.row b hbZ
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := X) (x := (n, t)) (Set.mem_singleton _) ha
  obtain ⟨y', hy'⟩ := M.jump _ hJ
  have h1 : DetectsAt (X := Y) t (onPageTwo φ t a) (onGroups φ y) := hy.map φ
  have h2 : DetectsAt (X := Y) t (onPageTwo φ t a + (b - onPageTwo φ t a))
      (onGroups φ y + onGroups φ y') := Detects.add h1 hy'
  rw [add_sub_cancel, ← map_add] at h2
  have h3 := cycleClass_mem_classes h (onGroups φ).range ⟨b, hbZ⟩ h2 ⟨_, rfl⟩
  rwa [cycleClass_eq h (a := ⟨b, hbZ⟩) hb hp] at h3

/-! ## The table -/

/-- The lines of the stem $`108`, without the open one in filtration $`7`. -/
def rest108 : List Row :=
  [(6, .permanent), (6, .supports 2), (9, .supports 2), (10, .permanent), (10, .hit 5),
    (11, .hit 2), (11, .supports 3), (13, .permanent), (14, .supports 2), (15, .hit 3),
    (15, .supports 2), (16, .hit 2), (16, .hit 2), (16, .supports 2), (17, .hit 2),
    (17, .supports 2), (17, .supports 4), (18, .supports 2), (19, .hit 2), (19, .supports 3),
    (20, .hit 2), (20, .supports 2), (21, .hit 2), (21, .supports 4), (22, .hit 2), (22, .hit 2),
    (23, .supports 2), (24, .hit 2), (24, .hit 3), (26, .supports 2), (27, .hit 2), (27, .hit 4),
    (30, .hit 2), (30, .supports 4), (31, .hit 2), (32, .supports 2), (33, .hit 3),
    (33, .supports 2), (33, .supports 4), (34, .hit 2), (34, .supports 2), (35, .hit 2),
    (35, .hit 4), (36, .hit 2), (36, .hit 3), (37, .hit 2), (38, .hit 2), (39, .hit 4),
    (42, .supports 3), (48, .hit 4), (49, .hit 2), (50, .hit 2)]

/-- All lines, with a $`d_r` on the class $`h_0x_{108,6}` in filtration $`7`. In the data set this
line is open from the page $`4` on. -/
def rows108 (r : ℤ) : List Row := (7, .supports r) :: rest108

/-- A differential between the two stems, by its source in the stem $`109`. -/
def Fate.outOf (s : ℤ) : Fate → Option (ℤ × ℤ)
  | .supports r => some (s, r)
  | _ => none

/-- A differential between the two stems, by its source, read from its target. -/
def Fate.into (s : ℤ) : Fate → Option (ℤ × ℤ)
  | .hit r => some (s - r, r)
  | _ => none

lemma count_supports (L : List Row) (s r : ℤ) :
    L.count (s, .supports r) = (L.filterMap fun x ↦ x.2.outOf x.1).count (s, r) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨t, f⟩ := x
    rcases f with _ | u | u <;> simp [Fate.outOf, List.count_cons, ih]

lemma count_hit (L : List Row) (s r : ℤ) :
    L.count (s, .hit r) = (L.filterMap fun x ↦ x.2.into x.1).count (s - r, r) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨t, f⟩ := x
    rcases f with _ | u | u
    · simp [Fate.into, ih]
    · have h : ((t, Fate.hit u) == (s, .hit r)) = ((t - u, u) == (s - r, r)) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq, Prod.mk.injEq, Fate.hit.injEq]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> lia
      rw [List.count_cons, h, ih, ← List.count_cons]
      rfl
    · simp [Fate.into, ih]

/-- *The two tables agree*: the differentials into the stem $`108` are those out of the stem
$`109`. -/
lemma rows_agree (s r : ℤ) :
    rows109.count (s - r, .supports r) = rest108.count (s, .hit r) := by
  rw [count_supports, count_hit]
  exact (show (rows109.filterMap fun x ↦ x.2.outOf x.1).Perm
    (rest108.filterMap fun x ↦ x.2.into x.1) by decide +kernel).count_eq _

/-- The two rows of jump $`0` outside the filtration $`10`. -/
def lifts108 : List (ℤ × ℤ) := [(6, 0), (13, 0)]

/-- *The hypotheses for the stem $`108` at $`2`.* -/
structure Stem108Two (G : Type*) [AddCommGroup G] where
  /-- The map $`S/2 \to S^1` and its rows in the filtrations $`6` and $`13` (standard; table). -/
  map : LiftMap 108 lifts108 G
  /-- Both classes in filtration $`10` come from $`S/2` (table). -/
  ten : FilledRows map.φ 10
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group map.Y.E 2 (108, s)) =
    2 ^ (rows108 4).countP (·.1 = s)
  /-- The differentials out of the stem, but for the open line (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s, (s = 7 → r < 4) →
    Nat.card (StemSpectralSequence.diff map.Y.E r (108, s) (107, s + r)).range =
      2 ^ (rows108 4).count (s, .supports r)
  /-- The lines of the stem $`109`, without the open differential (table). -/
  rows_109 : HasRowsExcept map.Y.E 109 rows109 5 5
  /-- The facts over $`\mathbb{C}` about $`D_{11}` (tables). -/
  overC : OverC map.Y.E
  /-- The Adams tower at $`x_{108,6}` (standard; $`d_2(x_{108,6}) \neq 0` and the product with
  $`h_0` from the table). The stem $`108` of $`S/2` is written as $`107`. -/
  step : DoublingStep map.Y.E map.X.E (108, 7) (107, 8)
  /-- One class of $`S/2` in the stem $`108` and filtration $`8` (table). -/
  card_moore : Nat.card (StemSpectralSequence.group map.X.E 2 (107, 8)) = 2
  /-- *It supports a $`d_5`* (table). -/
  diff_moore : StemSpectralSequence.diff map.X.E 5 (107, 8) (106, 13) ≠ 0

namespace Stem108Two

variable {G : Type*} [AddCommGroup G] (H : Stem108Two G)
include H

/-- The class in $`(108, 9)` has a $`d_2` that is not zero. -/
lemma diff_108 :
    Function.Injective (StemSpectralSequence.diff H.map.Y.E 2 (108, 9) (107, 11)) := by
  have h1 := H.card_two 9
  have h2 := H.card_out 2 le_rfl 9 (by lia)
  rw [show (rows108 4).countP (·.1 = 9) = 1 by decide +kernel, pow_one] at h1
  rw [show (rows108 4).count (9, .supports 2) = 1 by decide +kernel, pow_one] at h2
  have h3 := card_ker_mul_card_range
    (StemSpectralSequence.diff H.map.Y.E 2 (108, 9) (107, 9 + 2))
  rw [h1, h2] at h3
  exact (AddMonoidHom.ker_eq_bot_iff _).1 (AddSubgroup.card_eq_one.1 (by lia))

/-- *The differentials into the stem*, from the table of the stem $`109`. -/
theorem card_in {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.diff H.map.Y.E r (109, s - r) (108, s)).range =
      2 ^ rest108.count (s, .hit r) := by
  have h := (H.rows_109.hasRows (by lia) (by decide +kernel) (by decide)
    (H.overC.diff_ne_zero H.rows_109 H.diff_108)).card_out r hr (s - r)
  rw [rows_agree] at h
  have h' : ∀ u, s - r + r = u → Nat.card (StemSpectralSequence.diff H.map.Y.E r (109, s - r)
      (108, u)).range = 2 ^ rest108.count (s, .hit r) := by
    rintro _ rfl
    exact h
  exact h' s (sub_add_cancel s r)

/-- *The table with the open line filled in*, by a differential of unknown length. -/
theorem exists_hasRows : ∃ r, 4 ≤ r ∧ HasRows H.map.Y.E 108 (rows108 r) := by
  have h : HasRowsExcept H.map.Y.E 108 (rows108 4) 7 4 :=
    ⟨H.card_two, H.card_out, fun r hr s ↦ (H.card_in hr s).trans (by simp [rows108])⟩
  obtain ⟨r, h4, -, h1⟩ := h.exists_hasRows (by decide +kernel) (by
    refine H.step.exists_diff_ne_zero H.card_moore (r := 5) (by lia) H.diff_moore ?_
    rw [H.card_two, show (rows108 4).countP (·.1 = 7) = 1 by decide +kernel]
    decide)
  exact ⟨r, h4, h1⟩

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card ((filtration H.map.finite_Y).Gr s) =
    2 ^ rest108.count (s, .permanent) := by
  obtain ⟨r, h4, h⟩ := H.exists_hasRows
  have h2 : ∀ x ∈ rest108, x.2.Alive 2 := by decide +kernel
  have hb : ∀ x ∈ rest108, x.2.Alive 200 → x.2 = .permanent := by decide +kernel
  have h1 := h.card_gr (b := max 200 (r + 1)) (fun x hx ↦ ?_) (fun x hx hx' ↦ ?_)
    (convergesTo H.map.finite_Y fun s ↦ h.finite s) s
  · refine h1.trans ?_
    simp [rows108]
  · rcases List.mem_cons.1 hx with rfl | hx
    · simp [Fate.Alive, Fate.length?]
      lia
    · exact h2 x hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · have := hx' r rfl
      lia
    · exact hb x hx fun t ht ↦ (le_max_left _ _).trans (hx' t ht)

/-- $`F^{14} = 0`. -/
lemma stage_14 : (filtration H.map.finite_Y).stage 14 = ⊥ :=
  (filtration H.map.finite_Y).stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rest108, x.2 = .permanent → x.1 < 14 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^3`. -/
theorem card_eq : Nat.card H.map.Y.Group = 2 ^ 3 := by
  rw [(filtration H.map.finite_Y).card_eq_prod (N := 14) H.stage_14]
  simp only [H.card_gr]
  decide +kernel

/-- *Every element is killed by $`2`*: there are $`2^3` such elements. -/
theorem two_nsmul_eq_zero (y : H.map.Y.Group) : 2 • y = 0 := by
  have : Finite H.map.Y.Group := Nat.finite_of_card_ne_zero (by rw [H.card_eq]; decide)
  have hK : (onGroups H.map.φ).range = killedBy H.map.Y.Group 2 :=
    AddSubgroup.ext fun y ↦ (H.map.exact y).symm
  have h := (filtration H.map.finite_Y).prod_le_card (killedBy H.map.Y.Group 2) (N := 14)
    (m := fun t ↦ if t = 10 then 2 else 2 ^ targets lifts108 t) fun t _ ↦ by
      split_ifs with ht
      · subst ht
        have hc := H.ten.classes_eq_top H.map.finite_Y
        rw [hK] at hc
        refine le_of_eq (Eq.trans ?_ (congrArg (fun K : AddSubgroup _ ↦ Nat.card K) hc).symm)
        rw [AddSubgroup.card_top, H.card_gr]
        decide +kernel
      · have h := ((H.map.rows t).reading H.map.finite_Y).le_card
        rwa [hK] at h
  have ht : killedBy H.map.Y.Group 2 = ⊤ :=
    AddSubgroup.eq_top_of_le_card _ (H.card_eq.le.trans (le_trans (by decide +kernel) h))
  exact (ht.ge (AddSubgroup.mem_top y) : y ∈ killedBy H.map.Y.Group 2)

/-- *The group*: $`(\mathbb{Z}/2)^3`. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 3 → ZMod 2)) :=
  (nonempty_addEquiv_of_card H.card_eq H.two_nsmul_eq_zero).map H.map.e.symm.trans

end Stem108Two

/-! ## The prime 3 -/

/-- (P3) *Print.* The class $`\beta_2\beta_{6/3}` in filtration $`4` is a product of permanent
cycles, so its $`d_9` is zero. The table alone would allow a $`d_9` onto $`(107, 13)`. -/
def D9Zero (E : StemSpectralSequence) : Prop := E.diff 9 (108, 4) (107, 13) = 0

/-- *The stem $`108` at $`3` on all late pages*: $`3` in filtration $`4`. -/
theorem PageInputs.card_page_108 {E : StemSpectralSequence} (h : PageInputs E)
    (h9 : D9Zero E) {r s : ℤ} (hr : 2 ≤ r) (h6 : 6 ≤ r) :
    Nat.card (E.group r (108, s)) = if s = 4 then 3 else 1 := by
  have hz : ∀ {n s : ℤ}, 107 ≤ n → n ≤ 111 → orderE2 (n, s) = 1 →
      Nat.card (E.group 2 (n, s)) = 1 := fun h1 h2 h3 ↦ (h.order_E2 _ _ h1 h2).trans h3
  -- `d₅` leaves nothing at `(107, 17)`
  have h17 : Nat.card (E.group 6 (107, 17)) = 1 := by
    have a1 : Nat.card (E.group 5 (107, 17)) ∣ 3 :=
      (card_dvd le_rfl (by lia) _).trans (h.order_E2 107 17 (by lia) (by lia)).dvd
    have a2 : Nat.card (E.diff 5 (108, 12) (107, 17)).range = 3 :=
      ((Nat.dvd_prime Nat.prime_three).1
        ((AddSubgroup.card_addSubgroup_dvd_card _).trans a1)).resolve_left
        (card_range_ne_one h.d5_108_12)
    have a3 := card_next (E := E) (r := 5) (by lia) (w := (108, 12)) (x := (107, 17))
      (y := (106, 22)) rfl rfl
    have a4 := Nat.le_of_dvd (by lia) ((AddSubgroup.card_addSubgroup_dvd_card
      (E.diff 5 (107, 17) (106, 22)).ker).trans a1)
    have a5 : Nat.card (E.diff 5 (107, 17) (106, 22)).ker ≠ 0 := fun h0 ↦ by
      have := (AddSubgroup.card_addSubgroup_dvd_card (E.diff 5 (107, 17) (106, 22)).ker).trans a1
      rw [h0] at this
      simp at this
    rw [a2] at a3
    lia
  split_ifs with h4
  · subst h4
    refine (card_eq_of_le le_rfl hr fun t ht _ _ ↦ ⟨?_, ?_⟩).trans
      (h.order_E2 108 4 (by lia) (by lia))
    · exact diff_eq_zero le_rfl ht (.inl (hz (by lia) (by lia) (by not_in_table)))
    · by_cases h9' : t = 9
      · subst h9'; exact h9
      by_cases h13 : t = 13
      · subst h13
        exact diff_eq_zero (r₁ := 6) (by lia) (by lia) (.inr h17)
      exact diff_eq_zero le_rfl ht (.inr (hz (by lia) (by lia) (by not_in_table)))
  · by_cases h12 : s = 12
    · subst h12
      exact card_eq_one_of_le (by lia) h6 h.card_page_six.1
    · exact h.card_eq_one hr (by lia) (by lia) (by not_in_table)

/-- *The 3-primary part*, for any group to which $`E` converges: $`\mathbb{Z}/3`. -/
theorem nonempty_addEquiv_108 {E : StemSpectralSequence} {G : Type*} [AddCommGroup G]
    (h : PageInputs E) (h9 : D9Zero E) (C : ConvergesTo E 108 G) :
    Nonempty (G ≃+ ZMod 3) := by
  have hg : ∀ s, Nat.card (C.Gr s) = if s = 4 then 3 else 1 := fun s ↦
    C.card_gr (r₁ := 6) fun r hr h6 ↦ h.card_page_108 h9 hr h6
  have h1 : ∀ s, s ≠ 4 → Nat.card (C.Gr s) = 1 := fun s hs ↦ (hg s).trans (ite_eq_right hs)
  have e1 := C.stage_eq (a := 0) (b := 4) (by lia) fun s _ _ ↦ h1 s (by lia)
  have e2 := C.stage_eq_bot (a := 5) fun s _ ↦ h1 s (by lia)
  have c4 := C.card_step 4
  rw [hg, show (4 : ℤ) + 1 = 5 from rfl, e2, AddSubgroup.card_bot, ← e1, C.card_stage_zero] at c4
  have hc : Nat.card G = 3 := by simpa using c4
  have : IsAddCyclic G := isAddCyclic_of_prime_card (p := 3) hc
  exact ⟨(zmodAddCyclicAddEquiv this).symm.trans (ZMod.ringEquivCongr hc).toAddEquiv⟩

/-! ## The stem -/

/-- *Conditional: the 2-primary part of $`\pi^s_{108}` is $`(\mathbb{Z}/2)^3`*, if the hypotheses
`Stem108Two` hold. -/
theorem twoPrimary_stableStem_108 (H : Stem108Two (TwoPrimaryStem 108)) :
    Nonempty (TwoPrimaryStem 108 ≃+ (Fin 3 → ZMod 2)) := H.nonempty_addEquiv

/-- *Conditional: the 3-primary part of $`\pi^s_{108}` is $`\mathbb{Z}/3`*, if a spectral sequence
with the properties `PageInputs` and one more converges to it. -/
theorem threePrimary_stableStem_108 {E : StemSpectralSequence} (h : PageInputs E)
    (h9 : D9Zero E) (C : ConvergesTo E 108 (ThreePrimaryStem 108)) :
    Nonempty (ThreePrimaryStem 108 ≃+ ZMod 3) := nonempty_addEquiv_108 h h9 C

/-- *Conditional: the stem $`108` is $`(\mathbb{Z}/2)^3 \oplus \mathbb{Z}/3`*, the statement of the
atlas, if the hypotheses at $`2` and at $`3` hold and no other prime occurs. None of them is proved
in Lean. -/
theorem stableStem_108 (h₀ : OnlyTwoAndThree (StableStem 108))
    (H : Stem108Two (TwoPrimaryStem 108))
    {E₃ : StemSpectralSequence} (h₃ : PageInputs E₃) (h9 : D9Zero E₃)
    (C₃ : ConvergesTo E₃ 108 (ThreePrimaryStem 108)) :
    Nonempty (StableStem 108 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_primaryComponent
    (addOrderOf_stableStem_ne_zero (by norm_num)) h₀
  obtain ⟨e₂⟩ := twoPrimary_stableStem_108 H
  obtain ⟨e₃⟩ := threePrimary_stableStem_108 h₃ h9 C₃
  obtain ⟨f⟩ := nonempty_addEquiv_of_card (p := 2) (n := 3) (G := ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans ((e₂.trans f.symm).prodCongr e₃)⟩

end AtlasOfSpheres.Conditional
