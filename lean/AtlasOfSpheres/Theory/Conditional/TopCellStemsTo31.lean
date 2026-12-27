import AtlasOfSpheres.Theory.Conditional.TopCellModel
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the stems 1 to 31

*Conditional.* 30 stems from the tables of Lin, Wang and Xu, with the reader of `TopCell.lean`.
The tables give the length of every differential in these stems and in the stems after them, and the
multiplications by $`2` form at most one tower. So all hypotheses are lines of the tables and
standard facts; no statement from print is added. They are not proved in Lean, so nothing here
proves a stem.

The groups of these stems are in print: up to the stem $`19` by Toda, the others in the table of
Isaksen, Wang and Xu. The theorems here say that the tables of Lin, Wang and Xu give the same
groups.

For each stem $`n` (from $`1` to $`31`; the stem $`23` is in
`TwoPrimary23.lean`):

* `table‹n›`: the lists, and `exists_model_table‹n›`: the hypotheses do not contradict each other.
* `twoPrimary_stableStem_‹n›`: the 2-primary group.
* `stableStem_‹n›`: the whole group, with the odd part as a hypothesis (`HasOddPart`). The
  conclusion is the statement of an atlas entry.
* `TopCellTable.HypothesesPlus`, for the stem $`15`: in one filtration only one of two classes comes
  from the top cell of $`S/2`, so an element there is a hypothesis of its own.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv` and `cofseq_S0__C2__S0.csv`.
* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed.: Theorems 1.1.13
  and 1.1.14, Tables A3.4 and A3.5, for the odd parts.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-! ## Two steps for the whole stems -/

/-- A group that is killed by $`2`. -/
class Elementary (A : Type*) [AddCommGroup A] : Prop where
  /-- It is killed by $`2`. -/
  two_nsmul (x : A) : 2 • x = 0

instance : Elementary (ZMod 2) := ⟨ZModModule.char_nsmul_eq_zero 2⟩

instance : Elementary Unit := ⟨fun _ ↦ rfl⟩

instance {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Elementary A] [Elementary B] :
    Elementary (A × B) :=
  ⟨fun x ↦ Prod.ext (Elementary.two_nsmul x.1) (Elementary.two_nsmul x.2)⟩

/-- Elementary groups with the same order are isomorphic, for a product of copies of
$`\mathbb{Z}/2`. -/
lemma nonempty_of_twoPrimary {G A O C : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup O]
    [AddCommGroup C] [Elementary A] {n : ℕ} (e : Nonempty (G ≃+ (Fin n → ZMod 2) × O))
    (g : A × O ≃+ C) (hA : Nat.card A = 2 ^ n := by simp [Nat.card_prod]) : Nonempty (G ≃+ C) := by
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := nonempty_pi_addEquiv hA Elementary.two_nsmul
  exact ⟨e.trans ((f.prodCongr (AddEquiv.refl _)).trans g)⟩

/-- The same with a cyclic summand. -/
lemma nonempty_of_twoPrimary_tower {G A O C Z : Type*} [AddCommGroup G] [AddCommGroup A]
    [AddCommGroup O] [AddCommGroup C] [AddCommGroup Z] [Elementary A] {n : ℕ}
    (e : Nonempty (G ≃+ ((Fin n → ZMod 2) × Z) × O)) (g : (A × Z) × O ≃+ C)
    (hA : Nat.card A = 2 ^ n := by simp [Nat.card_prod]) : Nonempty (G ≃+ C) := by
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := nonempty_pi_addEquiv hA Elementary.two_nsmul
  exact ⟨e.trans (((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans g)⟩

/-! ## The stem 1 -/

/-- The lists for the stem $`1`. All lines are lines of the table. -/
def table1 : TopCellTable where
  stem := 1
  rows := [(1, .permanent)]
  lifts := [1]
  doubles := []

/-- The hypotheses for the stem $`1` do not contradict each other. -/
theorem exists_model_table1 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table1.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([1], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`1`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_1 (H : table1.Hypotheses (TwoPrimaryStem 1)) :
    Nonempty (TwoPrimaryStem 1 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`1`*, the statement of `toda_stable_stems.k1`. -/
theorem stableStem_1 (h : HasOddPart (StableStem 1) Unit)
    (H : table1.Hypotheses (TwoPrimaryStem 1)) :
    Nonempty (StableStem 1 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_1 H)) g

/-! ## The stem 2 -/

/-- The lists for the stem $`2`. All lines are lines of the table. -/
def table2 : TopCellTable where
  stem := 2
  rows := [(2, .permanent)]
  lifts := [2]
  doubles := []

/-- The hypotheses for the stem $`2` do not contradict each other. -/
theorem exists_model_table2 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table2.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`2`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_2 (H : table2.Hypotheses (TwoPrimaryStem 2)) :
    Nonempty (TwoPrimaryStem 2 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`2`*, the statement of `toda_stable_stems.k2`. -/
theorem stableStem_2 (h : HasOddPart (StableStem 2) Unit)
    (H : table2.Hypotheses (TwoPrimaryStem 2)) :
    Nonempty (StableStem 2 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_2 H)) g

/-! ## The stem 3 -/

/-- The lists for the stem $`3`. All lines are lines of the table. -/
def table3 : TopCellTable where
  stem := 3
  rows := [(1, .permanent), (2, .permanent), (3, .permanent)]
  lifts := [3]
  doubles := [(1, 1), (2, 1)]

/-- The hypotheses for the stem $`3` do not contradict each other. -/
theorem exists_model_table3 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table3.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([1, 2, 3], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`3`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_3 (H : table3.Hypotheses (TwoPrimaryStem 3)) :
    Nonempty (TwoPrimaryStem 3 ≃+ (Fin 0 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`3`*, the statement of `toda_stable_stems.k3`. -/
theorem stableStem_3 (h : HasOddPart (StableStem 3) (ZMod 3))
    (H : table3.Hypotheses (TwoPrimaryStem 3)) :
    Nonempty (StableStem 3 ≃+ ZMod 24) := by
  let g : (Unit × ZMod 8) × ZMod 3 ≃+ ZMod 8 × ZMod 3 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_3 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 3) (by decide)).symm.toAddEquiv))

/-! ## The stem 4 -/

/-- The lists for the stem $`4`. All lines are lines of the table. -/
def table4 : TopCellTable where
  stem := 4
  rows := []
  lifts := []
  doubles := []

/-- The hypotheses for the stem $`4` do not contradict each other. -/
theorem exists_model_table4 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table4.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`4`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_4 (H : table4.Hypotheses (TwoPrimaryStem 4)) :
    Nonempty (TwoPrimaryStem 4 ≃+ (Fin 0 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`4`*, the statement of `toda_stable_stems.k4`. -/
theorem stableStem_4 (h : HasOddPart (StableStem 4) Unit)
    (H : table4.Hypotheses (TwoPrimaryStem 4)) :
    Nonempty (StableStem 4 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_4 H)) g

/-! ## The stem 5 -/

/-- The lists for the stem $`5`. All lines are lines of the table. -/
def table5 : TopCellTable where
  stem := 5
  rows := []
  lifts := []
  doubles := []

/-- The hypotheses for the stem $`5` do not contradict each other. -/
theorem exists_model_table5 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table5.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`5`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_5 (H : table5.Hypotheses (TwoPrimaryStem 5)) :
    Nonempty (TwoPrimaryStem 5 ≃+ (Fin 0 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`5`*, the statement of `toda_stable_stems.k5`. -/
theorem stableStem_5 (h : HasOddPart (StableStem 5) Unit)
    (H : table5.Hypotheses (TwoPrimaryStem 5)) :
    Nonempty (StableStem 5 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_5 H)) g

/-! ## The stem 6 -/

/-- The lists for the stem $`6`. All lines are lines of the table. -/
def table6 : TopCellTable where
  stem := 6
  rows := [(2, .permanent)]
  lifts := [2]
  doubles := []

/-- The hypotheses for the stem $`6` do not contradict each other. -/
theorem exists_model_table6 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table6.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`6`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_6 (H : table6.Hypotheses (TwoPrimaryStem 6)) :
    Nonempty (TwoPrimaryStem 6 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`6`*, the statement of `toda_stable_stems.k6`. -/
theorem stableStem_6 (h : HasOddPart (StableStem 6) Unit)
    (H : table6.Hypotheses (TwoPrimaryStem 6)) :
    Nonempty (StableStem 6 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_6 H)) g

/-! ## The stem 7 -/

/-- The lists for the stem $`7`. All lines are lines of the table. -/
def table7 : TopCellTable where
  stem := 7
  rows := [(1, .permanent), (2, .permanent), (3, .permanent), (4, .permanent)]
  lifts := [4]
  doubles := [(1, 1), (2, 1), (3, 1)]

/-- The hypotheses for the stem $`7` do not contradict each other. -/
theorem exists_model_table7 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table7.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([1, 2, 3, 4], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`7`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_7 (H : table7.Hypotheses (TwoPrimaryStem 7)) :
    Nonempty (TwoPrimaryStem 7 ≃+ (Fin 0 → ZMod 2) × ZMod 16) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`7`*, the statement of `toda_stable_stems.k7`. -/
theorem stableStem_7 (h : HasOddPart (StableStem 7) (ZMod 15))
    (H : table7.Hypotheses (TwoPrimaryStem 7)) :
    Nonempty (StableStem 7 ≃+ ZMod 240) := by
  let g : (Unit × ZMod 16) × ZMod 15 ≃+ ZMod 16 × ZMod 15 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_7 H))
    (g.trans ((ZMod.chineseRemainder (m := 16) (n := 15) (by decide)).symm.toAddEquiv))

/-! ## The stem 8 -/

/-- The lists for the stem $`8`. All lines are lines of the table. -/
def table8 : TopCellTable where
  stem := 8
  rows := [(2, .permanent), (3, .permanent)]
  lifts := [2, 3]
  doubles := []

/-- The hypotheses for the stem $`8` do not contradict each other. -/
theorem exists_model_table8 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table8.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0), ([3], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`8`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_8 (H : table8.Hypotheses (TwoPrimaryStem 8)) :
    Nonempty (TwoPrimaryStem 8 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`8`*, the statement of `toda_stable_stems.k8`. -/
theorem stableStem_8 (h : HasOddPart (StableStem 8) Unit)
    (H : table8.Hypotheses (TwoPrimaryStem 8)) :
    Nonempty (StableStem 8 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_8 H)) g

/-! ## The stem 9 -/

/-- The lists for the stem $`9`. All lines are lines of the table. -/
def table9 : TopCellTable where
  stem := 9
  rows := [(3, .permanent), (4, .permanent), (5, .permanent)]
  lifts := [3, 4, 5]
  doubles := []

/-- The hypotheses for the stem $`9` do not contradict each other. -/
theorem exists_model_table9 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table9.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3], 0), ([4], 0), ([5], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`9`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_9 (H : table9.Hypotheses (TwoPrimaryStem 9)) :
    Nonempty (TwoPrimaryStem 9 ≃+ (Fin 3 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`9`*, the statement of `toda_stable_stems.k9`. -/
theorem stableStem_9 (h : HasOddPart (StableStem 9) Unit)
    (H : table9.Hypotheses (TwoPrimaryStem 9)) :
    Nonempty (StableStem 9 ≃+ ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × ZMod 2) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2)
      invFun x := ((x.1, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_9 H)) g

/-! ## The stem 10 -/

/-- The lists for the stem $`10`. All lines are lines of the table. -/
def table10 : TopCellTable where
  stem := 10
  rows := [(6, .permanent)]
  lifts := [6]
  doubles := []

/-- The hypotheses for the stem $`10` do not contradict each other. -/
theorem exists_model_table10 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table10.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`10`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_10 (H : table10.Hypotheses (TwoPrimaryStem 10)) :
    Nonempty (TwoPrimaryStem 10 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`10`*, the statement of `toda_stable_stems.k10`. -/
theorem stableStem_10 (h : HasOddPart (StableStem 10) (ZMod 3))
    (H : table10.Hypotheses (TwoPrimaryStem 10)) :
    Nonempty (StableStem 10 ≃+ ZMod 6) := by
  let g : ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod 3 :=
    { toFun x := (x.1, x.2)
      invFun x := (x.1, x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_10 H))
    (g.trans ((ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).symm.toAddEquiv))

/-! ## The stem 11 -/

/-- The lists for the stem $`11`. All lines are lines of the table. -/
def table11 : TopCellTable where
  stem := 11
  rows := [(5, .permanent), (6, .permanent), (7, .permanent)]
  lifts := [7]
  doubles := [(5, 1), (6, 1)]

/-- The hypotheses for the stem $`11` do not contradict each other. -/
theorem exists_model_table11 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table11.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([5, 6, 7], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`11`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_11 (H : table11.Hypotheses (TwoPrimaryStem 11)) :
    Nonempty (TwoPrimaryStem 11 ≃+ (Fin 0 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`11`*, the statement of `toda_stable_stems.k11`. -/
theorem stableStem_11 (h : HasOddPart (StableStem 11) (ZMod 63))
    (H : table11.Hypotheses (TwoPrimaryStem 11)) :
    Nonempty (StableStem 11 ≃+ ZMod 504) := by
  let g : (Unit × ZMod 8) × ZMod 63 ≃+ ZMod 8 × ZMod 63 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_11 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 63) (by decide)).symm.toAddEquiv))

/-! ## The stem 12 -/

/-- The lists for the stem $`12`. All lines are lines of the table. -/
def table12 : TopCellTable where
  stem := 12
  rows := []
  lifts := []
  doubles := []

/-- The hypotheses for the stem $`12` do not contradict each other. -/
theorem exists_model_table12 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table12.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`12`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_12 (H : table12.Hypotheses (TwoPrimaryStem 12)) :
    Nonempty (TwoPrimaryStem 12 ≃+ (Fin 0 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`12`*, the statement of `toda_stable_stems.k12`. -/
theorem stableStem_12 (h : HasOddPart (StableStem 12) Unit)
    (H : table12.Hypotheses (TwoPrimaryStem 12)) :
    Nonempty (StableStem 12 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_12 H)) g

/-! ## The stem 13 -/

/-- The lists for the stem $`13`. All lines are lines of the table. -/
def table13 : TopCellTable where
  stem := 13
  rows := []
  lifts := []
  doubles := []

/-- The hypotheses for the stem $`13` do not contradict each other. -/
theorem exists_model_table13 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table13.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`13`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_13 (H : table13.Hypotheses (TwoPrimaryStem 13)) :
    Nonempty (TwoPrimaryStem 13 ≃+ (Fin 0 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`13`*, the statement of `toda_stable_stems.k13`. -/
theorem stableStem_13 (h : HasOddPart (StableStem 13) (ZMod 3))
    (H : table13.Hypotheses (TwoPrimaryStem 13)) :
    Nonempty (StableStem 13 ≃+ ZMod 3) := by
  let g : Unit × ZMod 3 ≃+ ZMod 3 :=
    { toFun x := x.2
      invFun x := ((), x)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_13 H)) g

/-! ## The stem 14 -/

/-- The lists for the stem $`14`. All lines are lines of the table. -/
def table14 : TopCellTable where
  stem := 14
  rows := [(2, .permanent), (3, .hit 2), (4, .permanent), (5, .hit 3), (6, .hit 3)]
  lifts := [2, 4]
  doubles := []

/-- The hypotheses for the stem $`14` do not contradict each other. -/
theorem exists_model_table14 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table14.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0), ([4], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`14`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_14 (H : table14.Hypotheses (TwoPrimaryStem 14)) :
    Nonempty (TwoPrimaryStem 14 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`14`*, the statement of `toda_stable_stems.k14`. -/
theorem stableStem_14 (h : HasOddPart (StableStem 14) Unit)
    (H : table14.Hypotheses (TwoPrimaryStem 14)) :
    Nonempty (StableStem 14 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_14 H)) g

/-! ## The stem 15 -/

/-- The lists for the stem $`15`. All lines are lines of the table. -/
def table15 : TopCellTable where
  stem := 15
  rows := [(1, .supports 2), (2, .supports 3), (3, .supports 3), (4, .permanent), (5, .permanent),
    (5, .permanent), (6, .permanent), (7, .permanent), (8, .permanent)]
  lifts := [8]
  doubles := [(4, 1), (5, 1), (6, 1), (7, 1)]

/-- The hypotheses for the stem $`15` do not contradict each other. -/
theorem exists_model_table15 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table15.HypothesesPlus 5 G) :=
  ⟨_, _, TopCellTable.exists_model_plus
    (cs := [([4, 5, 6, 7, 8], 0), ([5], 0)])
    (by decide +kernel) 1 rfl (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`15`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_15 (H : table15.HypothesesPlus 5 (TwoPrimaryStem 15)) :
    Nonempty (TwoPrimaryStem 15 ≃+ (Fin 1 → ZMod 2) × ZMod 32) :=
  TopCellTable.nonempty_addEquiv_of_isTower_plus (r := 1) (by decide +kernel)
    (by decide +kernel) (by decide) (by lia) (by decide) (by decide) (by decide +kernel) H

/-- *Conditional: the whole stem $`15`*, the statement of `toda_stable_stems.k15`. -/
theorem stableStem_15 (h : HasOddPart (StableStem 15) (ZMod 15))
    (H : table15.HypothesesPlus 5 (TwoPrimaryStem 15)) :
    Nonempty (StableStem 15 ≃+ ZMod 480 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 32) × ZMod 15 ≃+ (ZMod 32 × ZMod 15) × ZMod 2 :=
    { toFun x := ((x.1.2, x.2), x.1.1)
      invFun x := ((x.2, x.1.1), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_15 H))
    (g.trans ((ZMod.chineseRemainder (m := 32) (n := 15) (by decide)).symm.toAddEquiv.prodCongr
      (AddEquiv.refl _)))

/-! ## The stem 16 -/

/-- The lists for the stem $`16`. All lines are lines of the table. -/
def table16 : TopCellTable where
  stem := 16
  rows := [(2, .permanent), (6, .hit 2), (7, .permanent)]
  lifts := [2, 7]
  doubles := []

/-- The hypotheses for the stem $`16` do not contradict each other. -/
theorem exists_model_table16 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table16.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0), ([7], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`16`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_16 (H : table16.Hypotheses (TwoPrimaryStem 16)) :
    Nonempty (TwoPrimaryStem 16 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`16`*, the statement of `toda_stable_stems.k16`. -/
theorem stableStem_16 (h : HasOddPart (StableStem 16) Unit)
    (H : table16.Hypotheses (TwoPrimaryStem 16)) :
    Nonempty (StableStem 16 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_16 H)) g

/-! ## The stem 17 -/

/-- The lists for the stem $`17`. All lines are lines of the table. -/
def table17 : TopCellTable where
  stem := 17
  rows := [(3, .permanent), (4, .supports 2), (5, .permanent), (6, .hit 2), (7, .hit 2),
    (8, .permanent), (9, .permanent)]
  lifts := [3, 5, 8, 9]
  doubles := []

/-- The hypotheses for the stem $`17` do not contradict each other. -/
theorem exists_model_table17 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table17.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3], 0), ([5], 0), ([8], 0), ([9], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`17`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_17 (H : table17.Hypotheses (TwoPrimaryStem 17)) :
    Nonempty (TwoPrimaryStem 17 ≃+ (Fin 4 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`17`*, the statement of `toda_stable_stems.k17`. -/
theorem stableStem_17 (h : HasOddPart (StableStem 17) Unit)
    (H : table17.Hypotheses (TwoPrimaryStem 17)) :
    Nonempty (StableStem 17 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      invFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_17 H)) g

/-! ## The stem 18 -/

/-- The lists for the stem $`18`. All lines are lines of the table. -/
def table18 : TopCellTable where
  stem := 18
  rows := [(2, .permanent), (3, .permanent), (4, .permanent), (4, .supports 2), (5, .supports 2),
    (10, .permanent)]
  lifts := [4, 10]
  doubles := [(2, 1), (3, 1)]

/-- The hypotheses for the stem $`18` do not contradict each other. -/
theorem exists_model_table18 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table18.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2, 3, 4], 0), ([10], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`18`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_18 (H : table18.Hypotheses (TwoPrimaryStem 18)) :
    Nonempty (TwoPrimaryStem 18 ≃+ (Fin 1 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 1) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`18`*, the statement of `toda_stable_stems.k18`. -/
theorem stableStem_18 (h : HasOddPart (StableStem 18) Unit)
    (H : table18.Hypotheses (TwoPrimaryStem 18)) :
    Nonempty (StableStem 18 ≃+ ZMod 8 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 8) × Unit ≃+ ZMod 8 × ZMod 2 :=
    { toFun x := (x.1.2, x.1.1)
      invFun x := ((x.2, x.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_18 H)) g

/-! ## The stem 19 -/

/-- The lists for the stem $`19`. All lines are lines of the table. -/
def table19 : TopCellTable where
  stem := 19
  rows := [(3, .permanent), (9, .permanent), (10, .permanent), (11, .permanent)]
  lifts := [3, 11]
  doubles := [(9, 1), (10, 1)]

/-- The hypotheses for the stem $`19` do not contradict each other. -/
theorem exists_model_table19 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table19.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([9, 10, 11], 0), ([3], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`19`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_19 (H : table19.Hypotheses (TwoPrimaryStem 19)) :
    Nonempty (TwoPrimaryStem 19 ≃+ (Fin 1 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 1) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`19`*, the statement of `toda_stable_stems.k19`. -/
theorem stableStem_19 (h : HasOddPart (StableStem 19) (ZMod 33))
    (H : table19.Hypotheses (TwoPrimaryStem 19)) :
    Nonempty (StableStem 19 ≃+ ZMod 264 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 8) × ZMod 33 ≃+ (ZMod 8 × ZMod 33) × ZMod 2 :=
    { toFun x := ((x.1.2, x.2), x.1.1)
      invFun x := ((x.2, x.1.1), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_19 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 33) (by decide)).symm.toAddEquiv.prodCongr
      (AddEquiv.refl _)))

/-! ## The stem 20 -/

/-- The lists for the stem $`20`. All lines are lines of the table. -/
def table20 : TopCellTable where
  stem := 20
  rows := [(4, .permanent), (5, .permanent), (6, .permanent)]
  lifts := [6]
  doubles := [(4, 1), (5, 1)]

/-- The hypotheses for the stem $`20` do not contradict each other. -/
theorem exists_model_table20 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table20.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4, 5, 6], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`20`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_20 (H : table20.Hypotheses (TwoPrimaryStem 20)) :
    Nonempty (TwoPrimaryStem 20 ≃+ (Fin 0 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`20`*, the statement of `iwx_stable_stems_20_21.k20`. -/
theorem stableStem_20 (h : HasOddPart (StableStem 20) (ZMod 3))
    (H : table20.Hypotheses (TwoPrimaryStem 20)) :
    Nonempty (StableStem 20 ≃+ ZMod 24) := by
  let g : (Unit × ZMod 8) × ZMod 3 ≃+ ZMod 8 × ZMod 3 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_20 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 3) (by decide)).symm.toAddEquiv))

/-! ## The stem 21 -/

/-- The lists for the stem $`21`. All lines are lines of the table. -/
def table21 : TopCellTable where
  stem := 21
  rows := [(3, .permanent), (5, .permanent)]
  lifts := [3, 5]
  doubles := []

/-- The hypotheses for the stem $`21` do not contradict each other. -/
theorem exists_model_table21 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table21.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3], 0), ([5], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`21`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_21 (H : table21.Hypotheses (TwoPrimaryStem 21)) :
    Nonempty (TwoPrimaryStem 21 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`21`*, the statement of `iwx_stable_stems_20_21.k21`. -/
theorem stableStem_21 (h : HasOddPart (StableStem 21) Unit)
    (H : table21.Hypotheses (TwoPrimaryStem 21)) :
    Nonempty (StableStem 21 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_21 H)) g

/-! ## The stem 22 -/

/-- The lists for the stem $`22`. All lines are lines of the table. -/
def table22 : TopCellTable where
  stem := 22
  rows := [(4, .permanent), (8, .permanent), (9, .hit 2), (10, .hit 2)]
  lifts := [4, 8]
  doubles := []

/-- The hypotheses for the stem $`22` do not contradict each other. -/
theorem exists_model_table22 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table22.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4], 0), ([8], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`22`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_22 (H : table22.Hypotheses (TwoPrimaryStem 22)) :
    Nonempty (TwoPrimaryStem 22 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`22`*, the statement of `iwx_stable_stems_20_90.k22`. -/
theorem stableStem_22 (h : HasOddPart (StableStem 22) Unit)
    (H : table22.Hypotheses (TwoPrimaryStem 22)) :
    Nonempty (StableStem 22 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_22 H)) g

/-! ## The stem 24 -/

/-- The lists for the stem $`24`. All lines are lines of the table. -/
def table24 : TopCellTable where
  stem := 24
  rows := [(5, .permanent), (10, .hit 2), (11, .permanent)]
  lifts := [5, 11]
  doubles := []

/-- The hypotheses for the stem $`24` do not contradict each other. -/
theorem exists_model_table24 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table24.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([5], 0), ([11], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`24`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_24 (H : table24.Hypotheses (TwoPrimaryStem 24)) :
    Nonempty (TwoPrimaryStem 24 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`24`*, the statement of `iwx_stable_stems_20_90.k24`. -/
theorem stableStem_24 (h : HasOddPart (StableStem 24) Unit)
    (H : table24.Hypotheses (TwoPrimaryStem 24)) :
    Nonempty (StableStem 24 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_24 H)) g

/-! ## The stem 25 -/

/-- The lists for the stem $`25`. All lines are lines of the table. -/
def table25 : TopCellTable where
  stem := 25
  rows := [(8, .supports 2), (9, .hit 2), (10, .hit 2), (11, .hit 2), (12, .permanent),
    (13, .permanent)]
  lifts := [12, 13]
  doubles := []

/-- The hypotheses for the stem $`25` do not contradict each other. -/
theorem exists_model_table25 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table25.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([12], 0), ([13], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`25`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_25 (H : table25.Hypotheses (TwoPrimaryStem 25)) :
    Nonempty (TwoPrimaryStem 25 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`25`*, the statement of `iwx_stable_stems_20_90.k25`. -/
theorem stableStem_25 (h : HasOddPart (StableStem 25) Unit)
    (H : table25.Hypotheses (TwoPrimaryStem 25)) :
    Nonempty (StableStem 25 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_25 H)) g

/-! ## The stem 26 -/

/-- The lists for the stem $`26`. All lines are lines of the table. -/
def table26 : TopCellTable where
  stem := 26
  rows := [(6, .permanent), (7, .supports 2), (8, .supports 2), (9, .supports 2), (14, .permanent)]
  lifts := [6, 14]
  doubles := []

/-- The hypotheses for the stem $`26` do not contradict each other. -/
theorem exists_model_table26 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table26.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6], 0), ([14], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`26`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_26 (H : table26.Hypotheses (TwoPrimaryStem 26)) :
    Nonempty (TwoPrimaryStem 26 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`26`*, the statement of `iwx_stable_stems_20_90.k26`. -/
theorem stableStem_26 (h : HasOddPart (StableStem 26) (ZMod 3))
    (H : table26.Hypotheses (TwoPrimaryStem 26)) :
    Nonempty (StableStem 26 ≃+ ZMod 2 × ZMod 3 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ ZMod 2 × (ZMod 3 × ZMod 2) :=
    { toFun x := (x.1.1, x.2, x.1.2)
      invFun x := ((x.1, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_26 H)) g

/-! ## The stem 27 -/

/-- The lists for the stem $`27`. All lines are lines of the table. -/
def table27 : TopCellTable where
  stem := 27
  rows := [(13, .permanent), (14, .permanent), (15, .permanent)]
  lifts := [15]
  doubles := [(13, 1), (14, 1)]

/-- The hypotheses for the stem $`27` do not contradict each other. -/
theorem exists_model_table27 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table27.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([13, 14, 15], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`27`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_27 (H : table27.Hypotheses (TwoPrimaryStem 27)) :
    Nonempty (TwoPrimaryStem 27 ≃+ (Fin 0 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`27`*, the statement of `iwx_stable_stems_20_90.k27`. -/
theorem stableStem_27 (h : HasOddPart (StableStem 27) (ZMod 3))
    (H : table27.Hypotheses (TwoPrimaryStem 27)) :
    Nonempty (StableStem 27 ≃+ ZMod 8 × ZMod 3) := by
  let g : (Unit × ZMod 8) × ZMod 3 ≃+ ZMod 8 × ZMod 3 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_27 H)) g

/-! ## The stem 28 -/

/-- The lists for the stem $`28`. All lines are lines of the table. -/
def table28 : TopCellTable where
  stem := 28
  rows := [(8, .permanent), (9, .hit 2), (10, .hit 2)]
  lifts := [8]
  doubles := []

/-- The hypotheses for the stem $`28` do not contradict each other. -/
theorem exists_model_table28 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table28.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([8], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`28`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_28 (H : table28.Hypotheses (TwoPrimaryStem 28)) :
    Nonempty (TwoPrimaryStem 28 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`28`*, the statement of `iwx_stable_stems_20_90.k28`. -/
theorem stableStem_28 (h : HasOddPart (StableStem 28) Unit)
    (H : table28.Hypotheses (TwoPrimaryStem 28)) :
    Nonempty (StableStem 28 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_28 H)) g

/-! ## The stem 29 -/

/-- The lists for the stem $`29`. All lines are lines of the table. -/
def table29 : TopCellTable where
  stem := 29
  rows := [(7, .supports 2), (8, .supports 2), (9, .hit 3)]
  lifts := []
  doubles := []

/-- The hypotheses for the stem $`29` do not contradict each other. -/
theorem exists_model_table29 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table29.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`29`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_29 (H : table29.Hypotheses (TwoPrimaryStem 29)) :
    Nonempty (TwoPrimaryStem 29 ≃+ (Fin 0 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`29`*, the statement of `iwx_stable_stems_20_90.k29`. -/
theorem stableStem_29 (h : HasOddPart (StableStem 29) (ZMod 3))
    (H : table29.Hypotheses (TwoPrimaryStem 29)) :
    Nonempty (StableStem 29 ≃+ ZMod 3) := by
  let g : Unit × ZMod 3 ≃+ ZMod 3 :=
    { toFun x := x.2
      invFun x := ((), x)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_29 H)) g

/-! ## The stem 30 -/

/-- The lists for the stem $`30`. All lines are lines of the table. -/
def table30 : TopCellTable where
  stem := 30
  rows := [(2, .permanent), (3, .hit 2), (4, .hit 2), (5, .hit 2), (6, .supports 3), (7, .hit 3),
    (8, .hit 3), (9, .hit 3), (10, .hit 3), (11, .hit 3), (12, .hit 4), (13, .hit 4), (14, .hit 4)]
  lifts := [2]
  doubles := []

/-- The hypotheses for the stem $`30` do not contradict each other. -/
theorem exists_model_table30 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table30.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`30`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_30 (H : table30.Hypotheses (TwoPrimaryStem 30)) :
    Nonempty (TwoPrimaryStem 30 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`30`*, the statement of `iwx_stable_stems_20_90.k30`. -/
theorem stableStem_30 (h : HasOddPart (StableStem 30) (ZMod 3))
    (H : table30.Hypotheses (TwoPrimaryStem 30)) :
    Nonempty (StableStem 30 ≃+ ZMod 2 × ZMod 3) := by
  let g : ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod 3 :=
    { toFun x := (x.1, x.2)
      invFun x := (x.1, x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_30 H)) g

/-! ## The stem 31 -/

/-- The lists for the stem $`31`. All lines are lines of the table. -/
def table31 : TopCellTable where
  stem := 31
  rows := [(1, .supports 2), (2, .supports 2), (3, .permanent), (3, .supports 2), (4, .supports 3),
    (5, .permanent), (5, .supports 3), (6, .supports 3), (7, .supports 3), (8, .supports 3),
    (8, .supports 4), (9, .hit 2), (9, .supports 4), (10, .hit 2), (10, .supports 4),
    (11, .permanent), (12, .permanent), (13, .hit 4), (13, .permanent), (14, .permanent),
    (15, .permanent), (16, .permanent)]
  lifts := [3, 5, 16]
  doubles := [(11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]

/-- The hypotheses for the stem $`31` do not contradict each other. -/
theorem exists_model_table31 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table31.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([11, 12, 13, 14, 15, 16], 0), ([3], 0), ([5], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`31`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_31 (H : table31.Hypotheses (TwoPrimaryStem 31)) :
    Nonempty (TwoPrimaryStem 31 ≃+ (Fin 2 → ZMod 2) × ZMod 64) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 2) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`31`*, the statement of `iwx_stable_stems_20_90.k31`. -/
theorem stableStem_31 (h : HasOddPart (StableStem 31) (ZMod 3 × ZMod 5 × ZMod 17))
    (H : table31.Hypotheses (TwoPrimaryStem 31)) :
    Nonempty (StableStem 31 ≃+ (ZMod 2 × ZMod 2) × ZMod 64 × ZMod 3 × ZMod 5 × ZMod 17) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 64) × (ZMod 3 × ZMod 5 × ZMod 17) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 64 × (ZMod 3 × (ZMod 5 × ZMod 17))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2.1, x.2.2.1, x.2.2.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), (x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_31 H)) g

end AtlasOfSpheres.Conditional
