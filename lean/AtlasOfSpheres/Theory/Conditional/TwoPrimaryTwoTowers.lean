import AtlasOfSpheres.Theory.Conditional.TopCellModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary71

/-!
# Conditional: the stems 74, 78 and 81, each up to two groups

*Conditional.* The hypotheses are not proved in Lean, so nothing here proves a stem.

In these stems the multiplications by $`2` form several towers, and the rows leave open whether a
multiple of an element at the bottom of one tower lies in another tower, in higher filtration. The
rows give the order, the number of cyclic summands and the number of multiples of $`2`; then two
groups are left.

* `twoPrimary_stableStem_74`: $`(\mathbb{Z}/4)^3 \oplus \mathbb{Z}/2` or
  $`\mathbb{Z}/8 \oplus \mathbb{Z}/4 \oplus (\mathbb{Z}/2)^2`.
* `twoPrimary_stableStem_78`: $`(\mathbb{Z}/4)^2 \oplus (\mathbb{Z}/2)^3` or
  $`\mathbb{Z}/8 \oplus (\mathbb{Z}/2)^4`.
* `twoPrimary_stableStem_81`: $`\mathbb{Z}/8 \oplus \mathbb{Z}/4 \oplus (\mathbb{Z}/2)^5` or
  $`\mathbb{Z}/16 \oplus (\mathbb{Z}/2)^6`.
* `exists_model_stem74Two`, `exists_model_stem78Two`, `exists_model_stem81Two`: the hypotheses do
  not contradict each other. Each model has the first of the two groups.

*In print* the first group is stated in each case, in the table of Isaksen, Wang and Xu. We do not
know an argument in print that excludes the second one.

*The deduction for the stems 74 and 78.* The multiples of $`4` lie in a filtration in which only two
multiples of $`2` are left, so $`|4G| \leq 2`.

## References

* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_,
  arXiv 2001.04511v3, Table 1 and Lemma 5.16.
* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

/-! ## Groups -/

/-- A proper subgroup has at most half of the elements. -/
lemma two_mul_card_le_of_lt {A : Type*} [AddCommGroup A] [Finite A] {U V : AddSubgroup A}
    (h : U < V) : 2 * Nat.card U ≤ Nat.card V := by
  obtain ⟨k, hk⟩ := AddSubgroup.card_dvd_of_le h.le
  have h1 : 0 < Nat.card V := Nat.card_pos
  have h2 : k ≠ 1 := by
    rintro rfl
    exact h.ne (AddSubgroup.eq_of_le_of_card_ge h.le (by lia))
  have h3 : k ≠ 0 := by
    rintro rfl
    lia
  rw [hk, mul_comm]
  exact Nat.mul_le_mul_left _ (by lia)

/-- *At most two multiples of $`4`*: then two groups are left. -/
theorem nonempty_or_of_card_multiples_four {K : Type*} [AddCommGroup K] {n k : ℕ}
    (hK : Nat.card K = 2 ^ (n + 2 * (k + 2))) (h2 : Nat.card (multiples K 2) = 2 ^ (k + 2))
    (h4 : Nat.card (multiples K 4) ≤ 2) :
    Nonempty (K ≃+ (Fin n → ZMod 2) × (Fin (k + 2) → ZMod (2 ^ 2))) ∨
      Nonempty (K ≃+ (Fin (n + 1) → ZMod (2 ^ 1)) × (Fin k → ZMod (2 ^ 2)) ×
        (Fin 1 → ZMod (2 ^ 3))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  have hpos : 0 < Nat.card (multiples K 4) := Nat.card_pos
  obtain h1 | h1 : Nat.card (multiples K 4) = 1 ∨ Nat.card (multiples K 4) = 2 := by lia
  · refine .inl (nonempty_addEquiv_of_two_layers hK (fun x ↦ ?_) h2)
    have h3 : multiples K 4 = ⊥ := AddSubgroup.card_eq_one.1 h1
    exact (AddSubgroup.mem_bot).1 (h3.le ⟨x, rfl⟩)
  · refine .inr (nonempty_addEquiv_of_three_layers (p := 2) (hK.trans (congrArg _ (by ring)))
      (h2.trans (congrArg _ (by ring))) h1 fun x ↦ ?_)
    have h3 := card_nsmul_eq_zero' (x := (⟨4 • x, x, rfl⟩ : multiples K 4))
    rw [h1] at h3
    exact (mul_nsmul x 4 2).trans (congrArg Subtype.val h3)

namespace TopCellTable

variable {T : TopCellTable} {G : Type*} [AddCommGroup G]

lemma finite_group (h : T.Sound) (H : T.Lifts G) : Finite H.S.Group :=
  Nat.finite_of_card_ne_zero (by rw [card_eq h H]; positivity)

/-- Two stages are the same if no permanent line lies between them. -/
lemma stage_eq (h : T.Sound) (H : T.Lifts G) {a b : ℤ} (hab : a ≤ b)
    (h0 : ∀ s ∈ Finset.Ico a b, T.rows.count (s, .permanent) = 0) :
    (filtration H.finite_S).stage a = (filtration H.finite_S).stage b :=
  FiniteFiltration.stage_eq _ hab fun s h1 h2 ↦ by
    rw [card_gr h H, h0 s (Finset.mem_Ico.2 ⟨h1, h2⟩), pow_zero]

/-- *The elements of high filtration are killed by $`2`*, if from there on every filtration with a
permanent line is in the list. -/
lemma two_nsmul_eq_zero (h : T.Sound) (H : T.Lifts G) {a : ℤ} (ha : a ≤ 200)
    (h0 : ∀ s ∈ Finset.Ico a 200, s ∈ T.lifts ∨ T.rows.count (s, .permanent) = 0) {y : H.S.Group}
    (hy : y ∈ (filtration H.finite_S).stage a) : 2 • y = 0 := by
  have key : ∀ k : ℕ, a + k ≤ 200 → ∃ x, y - H.q x ∈ (filtration H.finite_S).stage (a + k) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨0, by simpa using hy⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx⟩ := ih (by lia)
      rw [Nat.cast_succ, ← add_assoc]
      obtain h1 | h1 := h0 (a + k) (Finset.mem_Ico.2 ⟨by lia, by lia⟩)
      · obtain ⟨x', hx'⟩ := H.lifts _ h1 _ hx
        exact ⟨x + x', by rwa [map_add, ← sub_sub]⟩
      · refine ⟨x, (FiniteFiltration.stage_succ_eq _ ?_).ge hx⟩
        rw [card_gr h H, h1, pow_zero]
  obtain ⟨x, hx⟩ := key (200 - a).toNat (by lia)
  rw [show a + ((200 - a).toNat : ℤ) = 200 by lia, stage_200 h H, AddSubgroup.mem_bot,
    sub_eq_zero] at hx
  rw [hx, H.two_q]

end TopCellTable

open TopCellTable

/-! ## The stem 74 -/

/-- The lists for the stem $`74`: lines of the table. That `doubles` is empty says nothing; the
three doubles are fields of `Stem74Two`. -/
def table74 : TopCellTable where
  stem := 74
  rows := [(6, .permanent), (6, .supports 3), (7, .permanent), (8, .permanent), (8, .permanent),
    (9, .hit 4), (10, .hit 3), (11, .hit 2), (12, .hit 2), (13, .supports 2), (14, .permanent),
    (14, .supports 2), (15, .hit 4), (16, .permanent), (19, .hit 4), (22, .supports 4),
    (25, .supports 2), (28, .hit 4), (29, .hit 2), (30, .hit 2), (31, .supports 2),
    (32, .supports 2), (33, .supports 2), (38, .permanent)]
  lifts := [8, 16, 38]
  doubles := []

/-- *The hypotheses for the stem $`74` at $`2`.* None is proved in Lean. -/
structure Stem74Two (G : Type*) [AddCommGroup G] extends table74.Lifts G where
  /-- An element on the class that is left in filtration $`6`, in print $`h_3(Q_3 + n_1)`. -/
  x : S.Group
  /-- Its filtration is not higher. -/
  x_not_mem : x ∉ (filtration finite_S).stage 7
  /-- *The first double* (table), from the filtration $`6` to $`8`: not to $`7`. -/
  two_x : 2 • x ∈ (filtration finite_S).stage 8
  /-- An element on $`h_0 \cdot Ph_2h_6`, in filtration $`7`. The filtration is not needed. -/
  y : S.Group
  /-- *The first two doubles are independent* in filtration $`8` (table): the first one. -/
  two_x_not_mem : 2 • x ∉ (filtration finite_S).stage 9
  /-- The second one, from the filtration $`7` to $`8`. -/
  two_y_not_mem : 2 • y ∉ (filtration finite_S).stage 9
  /-- They are different. -/
  two_sub_not_mem : 2 • (x - y) ∉ (filtration finite_S).stage 9
  /-- An element on $`h_2x_{71,13}`, in filtration $`14`. -/
  z : S.Group
  /-- Its filtration. -/
  z_mem : z ∈ (filtration finite_S).stage 14
  /-- *The third double* (table), from the filtration $`14` to exactly $`16`. -/
  two_z : 2 • z ∉ (filtration finite_S).stage 17

/-- *One of two groups, from the hypotheses.* -/
theorem Stem74Two.nonempty_addEquiv_or {G : Type*} [AddCommGroup G] (H : Stem74Two G) :
    Nonempty (G ≃+ (Fin 1 → ZMod 2) × (Fin 3 → ZMod (2 ^ 2))) ∨
      Nonempty (G ≃+ (Fin 2 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) := by
  have hs : table74.Sound := by decide +kernel
  have hK : Nat.card H.S.Group = 2 ^ 7 := card_eq hs H.toLifts
  have hle := card_multiples_le (m := 3) hs (by decide +kernel) H.toLifts
  have : Finite H.S.Group := finite_group hs H.toLifts
  have hanti := (filtration H.finite_S).antitone
  let F := (filtration H.finite_S).stage
  have h6 : ∀ g, g ∈ F 6 := fun g ↦
    (stage_eq hs H.toLifts (by lia : (0 : ℤ) ≤ 6) (by decide +kernel)).le
      ((filtration H.finite_S).stage_zero ▸ AddSubgroup.mem_top g)
  have hg6 : Nat.card ((filtration H.finite_S).Gr 6) = 2 := by
    rw [card_gr hs H.toLifts]
    decide +kernel
  have h8 : ∀ g, 2 • g ∈ F 8 := fun g ↦ by
    by_cases hg : g ∈ F 7
    · exact H.raises 7 g hg
    · have h1 := H.raises 7 _ ((filtration H.finite_S).sub_mem_of_card_eq_two hg6 (h6 g) hg
        (h6 H.x) H.x_not_mem)
      rw [nsmul_sub] at h1
      exact (sub_add_cancel (2 • g) (2 • H.x)) ▸ add_mem h1 H.two_x
  let M := multiples H.S.Group 2
  let W := M ⊓ F 9
  let V := W ⊔ AddSubgroup.zmultiples (2 • H.x)
  have hWV : W < V := lt_of_le_of_ne le_sup_left fun h ↦ H.two_x_not_mem
    (h.ge ((le_sup_right : _ ≤ V) (AddSubgroup.mem_zmultiples _))).2
  have hVM : V < M := by
    refine lt_of_le_of_ne (sup_le inf_le_left (AddSubgroup.zmultiples_le_of_mem ⟨H.x, rfl⟩))
      fun h ↦ ?_
    obtain ⟨u, hu, v, hv, huv⟩ := AddSubgroup.mem_sup.1 (h.ge ⟨H.y, rfl⟩ : 2 • H.y ∈ V)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hv
    have h4 : 2 • 2 • H.x ∈ F 9 := H.raises 8 _ H.two_x
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
    · refine H.two_y_not_mem (huv ▸ add_mem hu.2 ?_)
      rw [mul_comm, mul_zsmul]
      exact AddSubgroup.zsmul_mem _ (by simpa [two_zsmul, two_nsmul] using h4) j
    · refine H.two_sub_not_mem ?_
      have h5 : 2 • (H.x - H.y) = -(u + j • 2 • 2 • H.x) := by
        rw [nsmul_sub, ← huv]
        module
      exact h5 ▸ neg_mem (add_mem hu.2 (AddSubgroup.zsmul_mem _ h4 j))
  have hW0 : ⊥ < W := by
    refine bot_lt_iff_ne_bot.2 fun h ↦ ?_
    have h1 : 2 • H.z ∈ W := ⟨⟨H.z, rfl⟩, hanti (by lia) (H.raises 14 _ H.z_mem)⟩
    rw [h, AddSubgroup.mem_bot] at h1
    exact H.two_z (h1 ▸ zero_mem _)
  have c1 := two_mul_card_le_of_lt hWV
  have c2 := two_mul_card_le_of_lt hVM
  have c3 := two_mul_card_le_of_lt hW0
  rw [AddSubgroup.card_bot] at c3
  have h4 : multiples H.S.Group 4 ≤ W := by
    rintro _ ⟨g, rfl⟩
    have h1 : 4 • g = 2 • 2 • g := by rw [← mul_nsmul]
    exact ⟨⟨2 • g, h1.symm⟩, (congrArg (· ∈ F 9) h1).mpr (H.raises 8 _ (h8 g))⟩
  refine (nonempty_or_of_card_multiples_four (n := 1) (k := 1) hK ?_
    ((AddSubgroup.card_le_of_le h4).trans ?_)).imp (·.map H.equiv.symm.trans)
      (·.map H.equiv.symm.trans)
  · change Nat.card M = 8
    change Nat.card M ≤ 8 at hle
    lia
  · change Nat.card M ≤ 8 at hle
    lia

/-- *Conditional*: the 2-primary stem $`74` is one of two groups, if the hypotheses hold. -/
theorem twoPrimary_stableStem_74 (H : Stem74Two (TwoPrimaryStem 74)) :
    Nonempty (TwoPrimaryStem 74 ≃+ (Fin 1 → ZMod 2) × (Fin 3 → ZMod (2 ^ 2))) ∨
      Nonempty (TwoPrimaryStem 74 ≃+
        (Fin 2 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) :=
  H.nonempty_addEquiv_or

/-! ## The stem 78 -/

/-- The lists for the stem $`78`. The line (8, hit 3) is from print; all others are lines of the
table. That `doubles` is empty says nothing; the two doubles are fields of `Stem78Two`. -/
def table78 : TopCellTable where
  stem := 78
  rows := [(2, .supports 2), (3, .supports 3), (4, .supports 3), (5, .supports 4), (6, .permanent),
    (6, .supports 2), (6, .supports 4), (7, .supports 2), (7, .supports 4), (8, .hit 3),
    (8, .permanent), (8, .permanent), (9, .permanent), (9, .permanent), (10, .permanent),
    (10, .supports 2), (11, .supports 2), (12, .supports 2), (13, .permanent), (13, .supports 3),
    (18, .hit 2), (18, .supports 3), (18, .supports 4), (19, .hit 2), (20, .hit 2),
    (21, .supports 4), (23, .hit 4), (24, .hit 4), (27, .hit 4), (30, .supports 3), (31, .hit 2),
    (32, .hit 2), (33, .hit 2), (34, .hit 2), (35, .hit 2), (36, .hit 4), (37, .hit 3),
    (38, .hit 3)]
  lifts := [6, 9, 13]
  doubles := []

/-- *The hypotheses for the stem $`78` at $`2`.* None is proved in Lean. -/
structure Stem78Two (G : Type*) [AddCommGroup G] extends table78.Lifts G where
  /-- An element on $`h_1^2x_{76,6}`, in filtration $`8`, from the top cell of $`S/2`. -/
  u : S.Group
  /-- Its filtration. -/
  u_mem : u ∈ (filtration finite_S).stage 8
  /-- Its filtration is not higher. -/
  u_not_mem : u ∉ (filtration finite_S).stage 9
  /-- *It is killed by $`2`* (table). -/
  two_u : 2 • u = 0
  /-- An element on $`h_0^6h_4h_6`, in filtration $`8`. -/
  x : S.Group
  /-- *The first double* (table), from the filtration $`8` to exactly $`9`. -/
  two_x : 2 • x ∉ (filtration finite_S).stage 10
  /-- An element on $`e_0A'`, in filtration $`10`. -/
  y : S.Group
  /-- Its filtration. -/
  y_mem : y ∈ (filtration finite_S).stage 10
  /-- *The second double* (table), from the filtration $`10` to exactly $`13`. -/
  two_y : 2 • y ∉ (filtration finite_S).stage 14

/-- *One of two groups, from the hypotheses.* -/
theorem Stem78Two.nonempty_addEquiv_or {G : Type*} [AddCommGroup G] (H : Stem78Two G) :
    Nonempty (G ≃+ (Fin 3 → ZMod 2) × (Fin 2 → ZMod (2 ^ 2))) ∨
      Nonempty (G ≃+ (Fin 4 → ZMod (2 ^ 1)) × (Fin 0 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) := by
  have hs : table78.Sound := by decide +kernel
  have hK : Nat.card H.S.Group = 2 ^ 7 := card_eq hs H.toLifts
  have : Finite H.S.Group := finite_group hs H.toLifts
  have hanti := (filtration H.finite_S).antitone
  let F := (filtration H.finite_S).stage
  let M := multiples H.S.Group 2
  have h9 : ∀ g, 2 • g ∈ F 9 := fun g ↦ by
    have h6 : g ∈ F 6 := (stage_eq hs H.toLifts (by lia : (0 : ℤ) ≤ 6) (by decide +kernel)).le
      ((filtration H.finite_S).stage_zero ▸ AddSubgroup.mem_top g)
    obtain ⟨x, hx⟩ := H.lifts 6 (by decide) g h6
    have h1 := H.raises 8 _ ((stage_eq hs H.toLifts (by lia : (7 : ℤ) ≤ 8)
      (by decide +kernel)).le hx)
    rwa [nsmul_sub, H.two_q, sub_zero] at h1
  -- the elements killed by `2`
  have hker : 2 ^ 5 ≤ Nat.card (killedBy H.S.Group 2) := by
    have h1 := (filtration H.finite_S).prod_le_card (killedBy H.S.Group 2) (N := 200)
      (m := fun s ↦ if (s : ℤ) ∈ table78.lifts then 2 ^ table78.rows.count ((s : ℤ), .permanent)
        else if s = 8 then 2 else 1) fun s _ ↦ ?_
    · refine le_trans (le_of_eq ?_) h1
      decide +kernel
    · split_ifs with h2 h3
      · exact H.toLifts.card_classes_ge hs h2
      · subst h3
        have h4 : (filtration H.finite_S).classes (killedBy H.S.Group 2) (8 : ℕ) ≠ ⊥ := fun h4 ↦ by
          have h5 : QuotientAddGroup.mk' _ (⟨H.u, H.u_mem⟩ : F 8) ∈
              (filtration H.finite_S).classes (killedBy H.S.Group 2) (8 : ℕ) :=
            AddSubgroup.mem_map.2 ⟨⟨H.u, H.u_mem⟩, H.two_u, rfl⟩
          rw [h4, AddSubgroup.mem_bot] at h5
          exact H.u_not_mem (AddSubgroup.mem_addSubgroupOf.1
            ((QuotientAddGroup.eq_zero_iff _).1 h5))
        have h5 := two_mul_card_le_of_lt (bot_lt_iff_ne_bot.2 h4)
        rwa [AddSubgroup.card_bot] at h5
      · exact Nat.card_pos
  have hle : Nat.card M ≤ 4 := by
    have h2 : Nat.card (killedBy H.S.Group 2) * Nat.card M = 2 ^ 7 :=
      (StemSpectralSequence.card_ker_mul_card_range
        (nsmulAddMonoidHom (α := H.S.Group) 2)).trans hK
    nlinarith
  let W := M ⊓ F 10
  have hWM : W < M := lt_of_le_of_ne inf_le_left fun h ↦ H.two_x (h.ge ⟨H.x, rfl⟩).2
  have hW0 : ⊥ < W := by
    refine bot_lt_iff_ne_bot.2 fun h ↦ ?_
    have h1 : 2 • H.y ∈ W := ⟨⟨H.y, rfl⟩, hanti (by lia) (H.raises 10 _ H.y_mem)⟩
    rw [h, AddSubgroup.mem_bot] at h1
    exact H.two_y (h1 ▸ zero_mem _)
  have c1 := two_mul_card_le_of_lt hWM
  have c2 := two_mul_card_le_of_lt hW0
  rw [AddSubgroup.card_bot] at c2
  have h4 : multiples H.S.Group 4 ≤ W := by
    rintro _ ⟨g, rfl⟩
    have h1 : 4 • g = 2 • 2 • g := by rw [← mul_nsmul]
    exact ⟨⟨2 • g, h1.symm⟩, (congrArg (· ∈ F 10) h1).mpr (H.raises 9 _ (h9 g))⟩
  refine (nonempty_or_of_card_multiples_four (n := 3) (k := 0) hK ?_
    ((AddSubgroup.card_le_of_le h4).trans (by lia))).imp (·.map H.equiv.symm.trans)
      (·.map H.equiv.symm.trans)
  change Nat.card M = 4
  lia

/-- *Conditional*: the 2-primary stem $`78` is one of two groups, if the hypotheses hold. -/
theorem twoPrimary_stableStem_78 (H : Stem78Two (TwoPrimaryStem 78)) :
    Nonempty (TwoPrimaryStem 78 ≃+ (Fin 3 → ZMod 2) × (Fin 2 → ZMod (2 ^ 2))) ∨
      Nonempty (TwoPrimaryStem 78 ≃+
        (Fin 4 → ZMod (2 ^ 1)) × (Fin 0 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) :=
  H.nonempty_addEquiv_or

/-! ## The stem 81 -/

/-- The lists for the stem $`81`: lines of the table. The list `doubles` has the longer tower only;
the other double is a field of `Stem81Two`. -/
def table81 : TopCellTable where
  stem := 81
  rows := [(3, .permanent), (4, .permanent), (5, .permanent), (5, .supports 2), (6, .supports 2),
    (7, .permanent), (8, .permanent), (9, .hit 3), (10, .hit 3), (10, .supports 5), (11, .hit 2),
    (11, .permanent), (12, .permanent), (13, .permanent), (15, .hit 3), (15, .supports 4),
    (18, .hit 2), (18, .hit 4), (19, .hit 2), (20, .hit 2), (21, .hit 4), (21, .supports 2),
    (22, .supports 2), (23, .supports 2), (24, .supports 4), (27, .supports 3), (30, .hit 4),
    (31, .hit 2), (36, .supports 2), (37, .hit 2), (38, .hit 2), (39, .hit 2), (40, .permanent),
    (41, .permanent)]
  lifts := [5, 7, 8, 11, 13, 40, 41]
  doubles := [(3, 1), (4, 1)]

/-- *The hypotheses for the stem $`81` at $`2`.* None is proved in Lean. -/
structure Stem81Two (G : Type*) [AddCommGroup G] extends table81.Hypotheses G where
  /-- An element on $`\Delta^2p`, in filtration $`12`. -/
  w : S.Group
  /-- Its filtration. -/
  w_mem : w ∈ (filtration finite_S).stage 12
  /-- *Its double* (table), in filtration exactly $`13`. -/
  two_w : 2 • w ∉ (filtration finite_S).stage 14

/-- *One of two groups, from the hypotheses.* -/
theorem Stem81Two.nonempty_addEquiv_or {G : Type*} [AddCommGroup G] (H : Stem81Two G) :
    Nonempty (G ≃+ (Fin 5 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) ∨
      Nonempty (G ≃+ (Fin 6 → ZMod 2) × ZMod (2 ^ 4)) := by
  have hs : table81.Sound := by decide +kernel
  have hK : Nat.card H.S.Group = 2 ^ 10 := card_eq hs H.toLifts
  have hle := card_multiples_le (m := 3) hs (by decide +kernel) H.toLifts
  have hz := H.tower.pow_nsmul_not_mem (by
    refine List.isChain_iff_getElem.2 fun k hk ↦ ?_
    obtain rfl : k = 0 := by
      change k + 1 < 2 at hk
      lia
    exact ⟨rfl, H.raises _⟩) (by decide)
  have hz3 := H.tower.mem 0 (by decide)
  set a := H.tower.z 0
  let F := (filtration H.finite_S).stage
  have hz' : 4 • a ∉ F 6 := hz
  have h2a : 2 • a ∈ F 4 := H.raises 3 _ hz3
  have h4 : ∀ g : H.S.Group, 4 • g = 2 • 2 • g := fun g ↦ by rw [← mul_nsmul]
  have h4a : 4 • a ∈ F 5 := (congrArg (· ∈ F 5) (h4 a)).mpr (H.raises 4 _ h2a)
  have h8a : 2 • 4 • a ∈ F 6 := H.raises 5 _ h4a
  by_cases h0 : 2 • 4 • a = 0
  · refine .inl ((nonempty_addEquiv_of_two_towers hK hle (w := a) (b := H.w)
      (fun h ↦ hz' (h ▸ zero_mem _)) ?_ fun h ↦ ?_).map H.equiv.symm.trans)
    · rw [h4]
      exact two_nsmul_eq_zero hs H.toLifts (by lia) (by decide +kernel) (H.raises 12 _ H.w_mem)
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have hw : 2 • H.w ∈ F 6 :=
        (filtration H.finite_S).antitone (by lia) (H.raises 12 _ H.w_mem)
      obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
      · obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' j
        · have h1 : 2 • H.w = i • 2 • 4 • a := by
            rw [← hk]
            module
          rw [h0, smul_zero] at h1
          exact H.two_w (h1 ▸ zero_mem _)
        · have h1 : 4 • a = 2 • H.w - i • 2 • 4 • a := by
            rw [← hk]
            module
          exact hz' (h1 ▸ sub_mem hw (AddSubgroup.zsmul_mem _ h8a i))
      · have h1 : 4 • a = 2 • 2 • H.w - j • 2 • 4 • a := by
          rw [← hk]
          module
        exact hz' (h1 ▸ sub_mem (AddSubgroup.nsmul_mem _ hw 2) (AddSubgroup.zsmul_mem _ h8a j))
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine .inr ((nonempty_addEquiv_of_tower (r := 6) (h := 3) (z := a) hK hle ?_).map
      H.equiv.symm.trans)
    rwa [show 2 ^ 3 = 4 * 2 from rfl, mul_nsmul]

/-- *Conditional*: the 2-primary stem $`81` is one of two groups, if the hypotheses hold. -/
theorem twoPrimary_stableStem_81 (H : Stem81Two (TwoPrimaryStem 81)) :
    Nonempty (TwoPrimaryStem 81 ≃+
        (Fin 5 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) ∨
      Nonempty (TwoPrimaryStem 81 ≃+ (Fin 6 → ZMod 2) × ZMod (2 ^ 4)) :=
  H.nonempty_addEquiv_or

/-! ## Models -/

/-- The chains of the model for the stem $`74`. -/
def modelChains74 : List (List ℤ × ℤ) := [([6, 8], 0), ([7, 8], 0), ([14, 16], 0), ([38], 0)]

/-- The chains of the model for the stem $`78`. -/
def modelChains78 : List (List ℤ × ℤ) :=
  [([8, 9], 0), ([10, 13], 0), ([6], 0), ([8], 0), ([9], 0)]

/-- The chains of the model for the stem $`81`. -/
def modelChains81 : List (List ℤ × ℤ) :=
  [([3, 4, 5], 0), ([12, 13], 0), ([7], 0), ([8], 0), ([11], 0), ([40], 0), ([41], 0)]

lemma chainsFit74 : table74.ChainsFit modelChains74 where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide +kernel
  target := by decide +kernel

lemma chainsFit78 : table78.ChainsFit modelChains78 where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide +kernel
  target := by decide +kernel

lemma chainsFit81 : table81.ChainsFit modelChains81 where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide +kernel
  target := by decide +kernel

/-- An element of a model whose coordinates show that it is not in a stage. -/
lemma not_mem_model {T : TopCellTable} {cs : List (List ℤ × ℤ)} (h : T.ChainsFit cs) {t : ℤ}
    (y : Model cs) (c : ℕ) (hlt : c < cs.length)
    (hc : ¬ 2 ^ below cs[c].1 t ∣ (y ⟨c, hlt⟩).val) :
    (show (modelHypotheses h).S.Group from y) ∉
      (filtration (modelHypotheses h).finite_S).stage t :=
  fun h1 ↦ hc (h.mem_filt.1 ((h.stage_iff T.stem).1 h1) ⟨c, hlt⟩)

/-- An element of a model whose coordinates show that it is in a stage. -/
lemma mem_model {T : TopCellTable} {cs : List (List ℤ × ℤ)} (h : T.ChainsFit cs) {t : ℤ}
    (y : Model cs) (hc : ∀ c : Fin cs.length, 2 ^ below cs[c].1 t ∣ (y c).val) :
    (show (modelHypotheses h).S.Group from y) ∈
      (filtration (modelHypotheses h).finite_S).stage t :=
  (h.stage_iff T.stem).2 (h.mem_filt.2 hc)

/-- *The hypotheses for the stem $`74` do not contradict each other.* The model is not the Adams
spectral sequence. -/
theorem exists_model_stem74Two :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem74Two G) :=
  let u := unit modelChains74
  ⟨Model modelChains74, inferInstance, ⟨{
    toLifts := (modelHypotheses chainsFit74).toLifts
    x := u (0, 0)
    x_not_mem := not_mem_model chainsFit74 (u (0, 0)) 0 (by decide) (by decide +kernel)
    two_x := mem_model chainsFit74 (2 • u (0, 0)) (by decide +kernel)
    y := u (1, 0)
    two_x_not_mem := not_mem_model chainsFit74 (2 • u (0, 0)) 0 (by decide) (by decide +kernel)
    two_y_not_mem := not_mem_model chainsFit74 (2 • u (1, 0)) 1 (by decide) (by decide +kernel)
    two_sub_not_mem := not_mem_model chainsFit74 (2 • (u (0, 0) - u (1, 0))) 0 (by decide)
      (by decide +kernel)
    z := u (2, 0)
    z_mem := mem_model chainsFit74 (u (2, 0)) (by decide +kernel)
    two_z := not_mem_model chainsFit74 (2 • u (2, 0)) 2 (by decide) (by decide +kernel) }⟩⟩

/-- *The hypotheses for the stem $`78` do not contradict each other.* The model is not the Adams
spectral sequence. -/
theorem exists_model_stem78Two :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem78Two G) :=
  let u := unit modelChains78
  ⟨Model modelChains78, inferInstance, ⟨{
    toLifts := (modelHypotheses chainsFit78).toLifts
    u := u (3, 0)
    u_mem := mem_model chainsFit78 (u (3, 0)) (by decide +kernel)
    u_not_mem := not_mem_model chainsFit78 (u (3, 0)) 3 (by decide) (by decide +kernel)
    two_u := (by decide +kernel : 2 • unit modelChains78 (3, 0) = 0)
    x := u (0, 0)
    two_x := not_mem_model chainsFit78 (2 • u (0, 0)) 0 (by decide) (by decide +kernel)
    y := u (1, 0)
    y_mem := mem_model chainsFit78 (u (1, 0)) (by decide +kernel)
    two_y := not_mem_model chainsFit78 (2 • u (1, 0)) 1 (by decide) (by decide +kernel) }⟩⟩

/-- *The hypotheses for the stem $`81` do not contradict each other.* The model is not the Adams
spectral sequence. -/
theorem exists_model_stem81Two :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem81Two G) :=
  let u := unit modelChains81
  ⟨Model modelChains81, inferInstance, ⟨{
    toHypotheses := modelHypotheses chainsFit81
    w := u (1, 0)
    w_mem := mem_model chainsFit81 (u (1, 0)) (by decide +kernel)
    two_w := not_mem_model chainsFit81 (2 • u (1, 0)) 1 (by decide) (by decide +kernel) }⟩⟩

end AtlasOfSpheres.Conditional
