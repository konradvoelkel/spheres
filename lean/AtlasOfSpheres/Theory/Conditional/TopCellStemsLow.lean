import AtlasOfSpheres.Theory.Conditional.MapModel
import AtlasOfSpheres.Theory.Conditional.TopCellModel
import AtlasOfSpheres.Theory.Conditional.WholeStemsLow

/-!
# Conditional: the stems 66, 68, 69, 72, 73, 77 and 80

*Conditional.* The 2-primary parts of seven stems from the tables of Lin, Wang and Xu, for $`66` and
$`72` with the reader for $`S \to S/2` (`MapOfStems.lean`), for the others with the reader of
`TopCell.lean`. The statements from print that are added are named at the definition of the
lists. The hypotheses are not proved in Lean, so nothing here proves a stem.

For each stem $`n`:

* `table‹n›`: the lists, and `exists_model_table‹n›`: the hypotheses do not contradict each other.
* `twoPrimary_stableStem_‹n›`: the 2-primary group; `stableStem_68`: the whole group.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv` and `cofseq_S0__C2__S0.csv`.
* D. C. Isaksen, G. Wang, Z. Xu, arXiv 2001.04511v3, Lemmas 5.46, 5.61, 5.63, 5.69, 7.23 and
  7.30, and Proposition 7.16.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-! ## The stem 68 -/

/-- The lists for the stem $`68`. All lines are lines of the table. That the class in filtration
$`7` comes from the top cell is from print. -/
def table68 : TopCellTable where
  stem := 68
  rows := [(4, .supports 3), (5, .supports 4), (6, .permanent), (7, .permanent), (7, .supports 7),
    (8, .hit 2), (8, .supports 2), (9, .supports 2), (10, .hit 2), (10, .supports 2), (11, .hit 3),
    (11, .supports 3), (12, .hit 2), (12, .supports 5), (13, .permanent), (13, .supports 2),
    (14, .supports 2), (15, .hit 4), (16, .hit 3), (19, .hit 4), (22, .supports 3), (28, .hit 4),
    (29, .hit 2), (30, .hit 2)]
  lifts := [6, 7, 13]
  doubles := []

/-- The hypotheses for the stem $`68` do not contradict each other. -/
theorem exists_model_table68 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table68.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6], 0), ([7], 0), ([13], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`68`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_68 (H : table68.Hypotheses (TwoPrimaryStem 68)) :
    Nonempty (TwoPrimaryStem 68 ≃+ (Fin 3 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`68`*, the statement of `iwx_stable_stems_20_90.k68`. -/
theorem stableStem_68 (h : HasOddPart (StableStem 68) (ZMod 3))
    (H : table68.Hypotheses (TwoPrimaryStem 68)) :
    Nonempty (StableStem 68 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × (ZMod 2 × ZMod 2)) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_68 H)) g

/-! ## The stem 69 -/

/-- The lists for the stem $`69`.
The line (9, hit 5) is from print, all others are lines of the table. -/
def table69 : TopCellTable where
  stem := 69
  rows := [(3, .permanent), (4, .permanent), (5, .hit 3), (6, .hit 3), (6, .supports 2),
    (7, .hit 3), (8, .supports 2), (8, .supports 3), (9, .hit 5), (9, .permanent),
    (10, .supports 2), (11, .permanent), (11, .supports 4), (13, .supports 3), (15, .supports 4),
    (18, .hit 4), (18, .hit 4), (19, .hit 2), (20, .hit 2), (21, .hit 2), (21, .hit 4),
    (22, .hit 2), (23, .hit 2), (24, .hit 2), (24, .supports 4), (25, .hit 2), (26, .hit 2),
    (27, .supports 2), (28, .supports 2), (29, .hit 4)]
  lifts := [3, 4, 9, 11]
  doubles := []

lemma table69_fits : table69.Fits := by decide +kernel

/-- The hypotheses for the stem $`69` do not contradict each other. -/
theorem exists_model_table69 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table69.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3], 0), ([4], 0), ([9], 0), ([11], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`69`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_69 (H : table69.Hypotheses (TwoPrimaryStem 69)) :
    Nonempty (TwoPrimaryStem 69 ≃+ (Fin 4 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil table69_fits rfl H

/-! ## The stem 73 -/

/-- The lists for the stem $`73`.
The line (7, supports 5) is from print, all others are lines of the table. -/
def table73 : TopCellTable where
  stem := 73
  rows := [(7, .permanent), (7, .permanent), (7, .supports 5), (8, .permanent), (9, .hit 3),
    (14, .permanent), (15, .hit 2), (16, .hit 2), (17, .permanent), (17, .supports 2),
    (18, .supports 2), (19, .supports 2), (20, .supports 4), (23, .supports 3), (26, .hit 4),
    (27, .hit 2), (32, .supports 2), (33, .hit 2), (34, .hit 2), (35, .hit 2), (36, .permanent),
    (37, .permanent)]
  lifts := [7, 8, 14, 17, 36, 37]
  doubles := []

lemma table73_fits : table73.Fits := by decide +kernel

/-- The hypotheses for the stem $`73` do not contradict each other. -/
theorem exists_model_table73 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table73.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([7], 0), ([7], 0), ([8], 0), ([14], 0), ([17], 0), ([36], 0), ([37], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`73`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_73 (H : table73.Hypotheses (TwoPrimaryStem 73)) :
    Nonempty (TwoPrimaryStem 73 ≃+ (Fin 7 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil table73_fits rfl H

/-! ## The stem 77 -/

/-- The lists for the stem $`77`. All are lines of the table. That the class in the filtration
$`3` comes from the top cell is from print. -/
def table77 : TopCellTable where
  stem := 77
  rows := [(3, .permanent), (4, .hit 2), (5, .permanent), (6, .hit 3), (6, .permanent),
    (7, .hit 3), (7, .permanent), (7, .permanent), (7, .supports 2), (8, .hit 2), (8, .permanent),
    (8, .supports 2), (9, .hit 2), (9, .hit 4), (10, .hit 4), (11, .hit 4), (11, .supports 3),
    (12, .hit 2), (12, .permanent), (13, .hit 2), (13, .supports 2), (14, .hit 2),
    (14, .supports 3), (15, .supports 4), (16, .hit 3), (16, .supports 2), (17, .supports 2),
    (17, .supports 3), (18, .supports 2), (19, .supports 2), (19, .supports 4), (20, .supports 2),
    (21, .hit 3), (22, .hit 4), (25, .hit 4), (28, .supports 4), (31, .supports 2),
    (32, .supports 2), (33, .hit 3)]
  lifts := [3, 5, 7, 8, 12]
  doubles := [(6, 2)]

lemma table77_fits : table77.Fits := by decide +kernel

/-- The hypotheses for the stem $`77` do not contradict each other. -/
theorem exists_model_table77 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table77.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6, 8], 0), ([3], 0), ([5], 0), ([7], 0), ([7], 0), ([12], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`77`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_77 (H : table77.Hypotheses (TwoPrimaryStem 77)) :
    Nonempty (TwoPrimaryStem 77 ≃+ (Fin 5 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower table77_fits (by decide) (by decide) (r := 5)
    (by decide +kernel) H

/-! ## The stem 80 -/

/-- The lists for the stem $`80`.
The line (5, supports 4) is from print, all others are lines of the table. -/
def table80 : TopCellTable where
  stem := 80
  rows := [(4, .permanent), (4, .supports 2), (5, .supports 2), (5, .supports 4), (6, .permanent),
    (6, .permanent), (7, .hit 2), (8, .hit 2), (9, .permanent), (9, .permanent), (10, .permanent),
    (12, .permanent), (13, .supports 2), (14, .supports 3), (14, .supports 3), (15, .hit 5),
    (16, .permanent), (16, .supports 2), (17, .supports 2), (19, .hit 4), (22, .supports 2),
    (22, .supports 4), (23, .hit 2), (24, .hit 2), (25, .hit 2), (25, .supports 4), (28, .hit 4),
    (30, .hit 3), (31, .supports 2), (32, .supports 2), (33, .supports 4), (38, .hit 2),
    (39, .permanent)]
  lifts := [4, 6, 9, 10, 12, 16, 39]
  doubles := []

lemma table80_fits : table80.Fits := by decide +kernel

/-- The hypotheses for the stem $`80` do not contradict each other. -/
theorem exists_model_table80 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table80.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4], 0), ([6], 0), ([6], 0), ([9], 0), ([9], 0), ([10], 0), ([12], 0), ([16], 0),
      ([39], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`80`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_80 (H : table80.Hypotheses (TwoPrimaryStem 80)) :
    Nonempty (TwoPrimaryStem 80 ≃+ (Fin 9 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil table80_fits rfl H

/-! ## The stem 66 -/

/-- The lists for the stem $`66`, with the rows for $`S \to S/2`.
All are lines of the table, but that nothing from the class in $`(67, 5)` hits
this stem is from print. -/
def mapTable66 : StemTable where
  stem := 66
  rows := [(2, .supports 2), (3, .supports 2), (4, .permanent), (6, .permanent), (7, .hit 2),
    (7, .supports 2), (8, .permanent), (10, .permanent), (10, .supports 2), (11, .permanent),
    (11, .permanent), (12, .hit 3), (12, .permanent), (15, .permanent), (18, .supports 4),
    (21, .supports 2), (24, .hit 4), (25, .hit 2), (26, .hit 2), (27, .supports 2),
    (28, .supports 2), (29, .supports 2), (34, .permanent)]
  image := [(4, 1), (6, 0), (8, 1), (10, 0), (11, 1), (15, 0), (34, 0)]
  doubles := [(10, 1), (11, 1)]

lemma mapTable66_fits : mapTable66.Fits := by decide +kernel

/-- The hypotheses for the stem $`66` do not contradict each other. -/
theorem exists_model_mapTable66 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (mapTable66.MapHypotheses G) :=
  ⟨_, _, StemTable.exists_map_model
    (cs := [([4], 5), ([6], 6), ([8], 9), ([10, 11, 12], 10), ([11], 12), ([15], 15), ([34], 34)])
    (pl := [(3, 0), (3, 1)])
    mapTable66_fits (by decide +kernel) (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`66`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_66 (H : mapTable66.MapHypotheses (TwoPrimaryStem 66)) :
    Nonempty (TwoPrimaryStem 66 ≃+ (Fin 6 → ZMod 2) × ZMod 8) :=
  StemTable.nonempty_addEquiv_of_isTower_of_map mapTable66_fits (by decide) (by decide) (r := 6)
    (by decide) H

/-! ## The stem 72 -/

/-- The lists for the stem $`72`, with the rows for $`S \to S/2`.
The line (12, hit 5) is from print, all others are lines of the table. That the images in the
filtrations $`13` and higher are not hit in $`S/2` is from print too. -/
def mapTable72 : StemTable where
  stem := 72
  rows := [(4, .permanent), (5, .permanent), (6, .permanent), (8, .permanent), (8, .supports 2),
    (9, .supports 4), (10, .supports 2), (11, .permanent), (12, .hit 5), (13, .permanent),
    (15, .permanent), (18, .supports 2), (18, .supports 4), (19, .hit 2), (20, .hit 2),
    (21, .hit 2), (21, .supports 4), (24, .hit 4), (26, .hit 3), (27, .supports 2),
    (28, .supports 2), (29, .supports 4), (34, .hit 2), (35, .permanent)]
  image := [(4, 0), (5, 0), (6, 0), (8, 0), (11, 1), (13, 0), (15, 0), (35, 0)]
  doubles := []

lemma mapTable72_fits : mapTable72.Fits := by decide +kernel

/-- The hypotheses for the stem $`72` do not contradict each other. -/
theorem exists_model_mapTable72 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (mapTable72.MapHypotheses G) :=
  ⟨_, _, StemTable.exists_map_model
    (cs := [([4], 4), ([5], 5), ([6], 6), ([8], 8), ([11], 12), ([13], 13), ([15], 15), ([35], 35)])
    (pl := [])
    mapTable72_fits (by decide +kernel) (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`72`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_72 (H : mapTable72.MapHypotheses (TwoPrimaryStem 72)) :
    Nonempty (TwoPrimaryStem 72 ≃+ (Fin 8 → ZMod 2)) :=
  StemTable.nonempty_addEquiv_of_nil_of_map mapTable72_fits rfl H

end AtlasOfSpheres.Conditional
