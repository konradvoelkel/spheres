import AtlasOfSpheres.Theory.Conditional.TopCellStemsTo31

/-!
# Conditional: the stems 64, 65, 75, 76, 84, 88 and 89

*Conditional.* 7 stems from the tables of Lin, Wang and Xu, with the reader of `TopCell.lean`.
The tables give the length of every differential in these stems and in the stems after them, and the
multiplications by $`2` form at most one tower. So all hypotheses are lines of the tables and
standard facts; no statement from print is added. They are not proved in Lean, so nothing here
proves a stem.

The groups of these stems are in print: up to the stem $`19` by Toda, the others in the table of
Isaksen, Wang and Xu. The theorems here say that the tables of Lin, Wang and Xu give the same
groups.

For each stem $`n` (seven stems):

* `table‹n›`: the lists, and `exists_model_table‹n›`: the hypotheses do not contradict each other.
* `twoPrimary_stableStem_‹n›`: the 2-primary group.
* `stableStem_‹n›`: the whole group, with the odd part as a hypothesis (`HasOddPart`). The
  conclusion is the statement of an atlas entry.
* `TopCellTable.HypothesesPlus`, for the stem $`88`: in one filtration only one of two classes comes
  from the top cell of $`S/2`, so an element there is a hypothesis of its own.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv` and `cofseq_S0__C2__S0.csv`.
* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed.: Theorems 1.1.13
  and 1.1.14, Tables A3.4 and A3.5, for the odd parts.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-! ## The stem 64 -/

/-- The lists for the stem $`64`. All lines are lines of the table. -/
def table64 : TopCellTable where
  stem := 64
  rows := [(2, .permanent), (4, .permanent), (5, .permanent), (6, .supports 2), (7, .permanent),
    (7, .supports 2), (8, .hit 2), (8, .permanent), (8, .permanent), (9, .hit 2), (10, .hit 2),
    (10, .permanent), (14, .supports 2), (14, .supports 4), (15, .hit 2), (16, .hit 2),
    (17, .hit 2), (17, .supports 4), (20, .hit 4), (22, .hit 3), (23, .supports 2),
    (24, .supports 2), (25, .supports 4), (30, .hit 2), (31, .permanent)]
  lifts := [4, 5, 7, 8, 10, 31]
  doubles := [(2, 2)]

/-- The hypotheses for the stem $`64` do not contradict each other. -/
theorem exists_model_table64 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table64.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2, 4], 0), ([5], 0), ([7], 0), ([8], 0), ([8], 0), ([10], 0), ([31], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`64`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_64 (H : table64.Hypotheses (TwoPrimaryStem 64)) :
    Nonempty (TwoPrimaryStem 64 ≃+ (Fin 6 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 6) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`64`*, the statement of `iwx_stable_stems_20_90.k64`. -/
theorem stableStem_64 (h : HasOddPart (StableStem 64) Unit)
    (H : table64.Hypotheses (TwoPrimaryStem 64)) :
    Nonempty (StableStem 64 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod
      2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × (ZMod 4 × ZMod 2) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.1.1.2.2.2.2.1), x.1.2,
        x.1.1.2.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2, x.2.2), x.2.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_64 H)) g

/-! ## The stem 65 -/

/-- The lists for the stem $`65`. All lines are lines of the table. -/
def table65 : TopCellTable where
  stem := 65
  rows := [(3, .permanent), (3, .permanent), (4, .hit 2), (5, .hit 2), (6, .supports 2),
    (7, .permanent), (7, .supports 2), (8, .supports 2), (9, .hit 2), (9, .permanent),
    (10, .permanent), (11, .permanent), (11, .permanent), (12, .hit 2), (12, .permanent),
    (13, .permanent), (13, .supports 2), (14, .supports 2), (15, .supports 2), (16, .supports 4),
    (19, .supports 3), (22, .hit 4), (23, .hit 2), (28, .supports 2), (29, .hit 2), (30, .hit 2),
    (31, .hit 2), (32, .permanent), (33, .permanent)]
  lifts := [3, 7, 9, 11, 12, 13, 32, 33]
  doubles := [(10, 1)]

/-- The hypotheses for the stem $`65` do not contradict each other. -/
theorem exists_model_table65 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table65.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([10, 11], 0), ([3], 0), ([3], 0), ([7], 0), ([9], 0), ([11], 0), ([12], 0), ([13], 0),
      ([32], 0), ([33], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`65`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_65 (H : table65.Hypotheses (TwoPrimaryStem 65)) :
    Nonempty (TwoPrimaryStem 65 ≃+ (Fin 9 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 9) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`65`*, the statement of `iwx_stable_stems_20_90.k65`. -/
theorem stableStem_65 (h : HasOddPart (StableStem 65) (ZMod 3))
    (H : table65.Hypotheses (TwoPrimaryStem 65)) :
    Nonempty (StableStem 65 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
      ZMod 4 × ZMod 3 × (ZMod 2 × ZMod 2)) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod
      4) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))))) × (ZMod 4 × (ZMod 3
        × (ZMod 2 × ZMod 2))) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.1.1.2.2.2.2.1,
        x.1.1.2.2.2.2.2.1, x.1.1.2.2.2.2.2.2.1), x.1.2, x.2, x.1.1.2.2.2.2.2.2.2.1,
        x.1.1.2.2.2.2.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2, x.2.2.2.1, x.2.2.2.2), x.2.1), x.2.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_65 H)) g

/-! ## The stem 75 -/

/-- The lists for the stem $`75`. All lines are lines of the table. -/
def table75 : TopCellTable where
  stem := 75
  rows := [(5, .supports 4), (6, .permanent), (7, .supports 3), (8, .hit 2), (8, .hit 3),
    (9, .hit 2), (9, .supports 2), (10, .supports 2), (11, .supports 4), (15, .supports 4),
    (18, .hit 2), (18, .hit 4), (19, .hit 2), (20, .hit 2), (21, .hit 4), (24, .supports 4),
    (27, .supports 2), (28, .supports 2), (29, .hit 3), (37, .permanent), (38, .permanent),
    (39, .permanent)]
  lifts := [6, 39]
  doubles := [(37, 1), (38, 1)]

/-- The hypotheses for the stem $`75` do not contradict each other. -/
theorem exists_model_table75 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table75.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([37, 38, 39], 0), ([6], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`75`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_75 (H : table75.Hypotheses (TwoPrimaryStem 75)) :
    Nonempty (TwoPrimaryStem 75 ≃+ (Fin 1 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 1) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`75`*, the statement of `iwx_stable_stems_20_90.k75`. -/
theorem stableStem_75 (h : HasOddPart (StableStem 75) (ZMod 9 × ZMod 3))
    (H : table75.Hypotheses (TwoPrimaryStem 75)) :
    Nonempty (StableStem 75 ≃+ ZMod 2 × ZMod 9 × ZMod 8 × ZMod 3) := by
  let g : (ZMod 2 × ZMod 8) × (ZMod 9 × ZMod 3) ≃+ ZMod 2 × (ZMod 9 × (ZMod 8 × ZMod 3)) :=
    { toFun x := (x.1.1, x.2.1, x.1.2, x.2.2)
      invFun x := ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_75 H)) g

/-! ## The stem 76 -/

/-- The lists for the stem $`76`. All lines are lines of the table. -/
def table76 : TopCellTable where
  stem := 76
  rows := [(5, .supports 3), (6, .supports 2), (7, .permanent), (7, .supports 2), (8, .permanent),
    (8, .permanent), (9, .hit 2), (9, .permanent), (10, .hit 2), (14, .hit 3), (14, .supports 4),
    (15, .hit 2), (16, .supports 2), (17, .hit 3), (17, .supports 2), (17, .supports 4),
    (18, .hit 2), (18, .supports 2), (19, .hit 2), (19, .hit 4), (20, .hit 2), (20, .hit 3),
    (21, .hit 2), (22, .hit 2), (23, .hit 4), (26, .supports 3), (32, .hit 4), (33, .hit 2),
    (34, .hit 2)]
  lifts := [8, 9]
  doubles := [(7, 1)]

/-- The hypotheses for the stem $`76` do not contradict each other. -/
theorem exists_model_table76 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table76.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([7, 8], 0), ([8], 0), ([9], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`76`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_76 (H : table76.Hypotheses (TwoPrimaryStem 76)) :
    Nonempty (TwoPrimaryStem 76 ≃+ (Fin 2 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 2) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`76`*, the statement of `iwx_stable_stems_20_90.k76`. -/
theorem stableStem_76 (h : HasOddPart (StableStem 76) (ZMod 5))
    (H : table76.Hypotheses (TwoPrimaryStem 76)) :
    Nonempty (StableStem 76 ≃+ (ZMod 2 × ZMod 2) × ZMod 4 × ZMod 5) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 4) × ZMod 5 ≃+ (ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 5) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), x.2.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_76 H)) g

/-! ## The stem 84 -/

/-- The lists for the stem $`84`. All lines are lines of the table. -/
def table84 : TopCellTable where
  stem := 84
  rows := [(4, .permanent), (4, .supports 3), (5, .hit 2), (6, .hit 2), (6, .permanent),
    (7, .hit 2), (8, .hit 2), (9, .permanent), (10, .permanent), (14, .permanent), (15, .hit 9),
    (15, .supports 2), (16, .supports 2), (17, .supports 2), (18, .hit 2), (18, .supports 2),
    (18, .supports 4), (19, .hit 2), (19, .supports 3), (20, .hit 2), (21, .supports 2),
    (21, .supports 4), (22, .supports 2), (23, .hit 4), (24, .hit 3), (27, .hit 4),
    (30, .supports 3), (36, .hit 4), (37, .hit 2), (38, .hit 2)]
  lifts := [4, 6, 9, 10, 14]
  doubles := []

/-- The hypotheses for the stem $`84` do not contradict each other. -/
theorem exists_model_table84 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table84.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4], 0), ([6], 0), ([9], 0), ([10], 0), ([14], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`84`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_84 (H : table84.Hypotheses (TwoPrimaryStem 84)) :
    Nonempty (TwoPrimaryStem 84 ≃+ (Fin 5 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`84`*, the statement of `classical_stable_pi_84_lwx`. -/
theorem stableStem_84 (h : HasOddPart (StableStem 84) (ZMod 3 × ZMod 3))
    (H : table84.Hypotheses (TwoPrimaryStem 84)) :
    Nonempty (StableStem 84 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod
      3)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × (ZMod 3 × ZMod 3) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), x.2.1, x.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), (x.2.1, x.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_84 H)) g

/-! ## The stem 88 -/

/-- The lists for the stem $`88`. All lines are lines of the table. -/
def table88 : TopCellTable where
  stem := 88
  rows := [(8, .permanent), (8, .permanent), (9, .permanent), (9, .supports 2), (10, .hit 2),
    (11, .hit 2), (12, .hit 2), (12, .permanent), (12, .supports 6), (13, .hit 2),
    (13, .permanent), (14, .hit 2), (14, .permanent), (16, .supports 2), (17, .supports 2),
    (18, .supports 3), (18, .supports 3), (19, .hit 3), (20, .hit 2), (20, .supports 2),
    (21, .supports 2), (23, .hit 4), (26, .supports 2), (26, .supports 4), (27, .hit 2),
    (28, .hit 2), (29, .hit 2), (29, .supports 4), (32, .hit 4), (34, .hit 3), (35, .supports 2),
    (36, .supports 2), (37, .supports 4), (42, .hit 2), (43, .permanent)]
  lifts := [9, 12, 13, 14, 43]
  doubles := [(8, 1)]

/-- The hypotheses for the stem $`88` do not contradict each other. -/
theorem exists_model_table88 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table88.HypothesesPlus 8 G) :=
  ⟨_, _, TopCellTable.exists_model_plus
    (cs := [([8, 9], 0), ([8], 0), ([12], 0), ([13], 0), ([14], 0), ([43], 0)])
    (by decide +kernel) 1 rfl (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`88`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_88 (H : table88.HypothesesPlus 8 (TwoPrimaryStem 88)) :
    Nonempty (TwoPrimaryStem 88 ≃+ (Fin 5 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower_plus (r := 5) (by decide +kernel)
    (by decide +kernel) (by decide) (by lia) (by decide) (by decide) (by decide +kernel) H

/-- *Conditional: the whole stem $`88`*, the statement of `iwx_stable_stems_20_90.k88`. -/
theorem stableStem_88 (h : HasOddPart (StableStem 88) Unit)
    (H : table88.HypothesesPlus 8 (TwoPrimaryStem 88)) :
    Nonempty (StableStem 88 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × (ZMod 4 × ZMod 2) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1), x.1.2, x.1.1.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.2), x.2.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_88 H)) g

/-! ## The stem 89 -/

/-- The lists for the stem $`89`. All lines are lines of the table. -/
def table89 : TopCellTable where
  stem := 89
  rows := [(7, .permanent), (8, .supports 2), (9, .supports 2), (10, .supports 2),
    (11, .supports 2), (12, .supports 2), (13, .permanent), (15, .permanent), (16, .supports 3),
    (18, .supports 2), (19, .hit 2), (19, .supports 4), (22, .hit 2), (22, .hit 4), (23, .hit 2),
    (24, .hit 2), (25, .hit 4), (25, .supports 2), (26, .supports 2), (27, .supports 2),
    (28, .supports 4), (31, .supports 3), (34, .hit 4), (35, .hit 2), (40, .supports 2),
    (41, .hit 2), (42, .hit 2), (43, .hit 2), (44, .permanent), (45, .permanent)]
  lifts := [7, 13, 15, 44, 45]
  doubles := []

/-- The hypotheses for the stem $`89` do not contradict each other. -/
theorem exists_model_table89 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table89.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([7], 0), ([13], 0), ([15], 0), ([44], 0), ([45], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`89`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_89 (H : table89.Hypotheses (TwoPrimaryStem 89)) :
    Nonempty (TwoPrimaryStem 89 ≃+ (Fin 5 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`89`*, the statement of `iwx_stable_stems_20_90.k89`. -/
theorem stableStem_89 (h : HasOddPart (StableStem 89) Unit)
    (H : table89.Hypotheses (TwoPrimaryStem 89)) :
    Nonempty (StableStem 89 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2.1, x.1.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_89 H)) g

end AtlasOfSpheres.Conditional
