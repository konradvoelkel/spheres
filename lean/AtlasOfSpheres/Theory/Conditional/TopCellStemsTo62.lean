import AtlasOfSpheres.Theory.Conditional.TopCellStemsTo31

/-!
# Conditional: the stems 32 to 62

*Conditional.* 28 stems from the tables of Lin, Wang and Xu, with the reader of `TopCell.lean`.
The tables give the length of every differential in these stems and in the stems after them, and the
multiplications by $`2` form at most one tower. So all hypotheses are lines of the tables and
standard facts; no statement from print is added. They are not proved in Lean, so nothing here
proves a stem.

The groups of these stems are in print: up to the stem $`19` by Toda, the others in the table of
Isaksen, Wang and Xu. The theorems here say that the tables of Lin, Wang and Xu give the same
groups.

For each stem $`n` (from $`32` to $`62`; $`45` is in `TwoPrimary45.lean`, $`47` and $`51` in
`JStems.lean`):

* `table‹n›`: the lists, and `exists_model_table‹n›`: the hypotheses do not contradict each other.
* `twoPrimary_stableStem_‹n›`: the 2-primary group.
* `stableStem_‹n›`: the whole group, with the odd part as a hypothesis (`HasOddPart`). The
  conclusion is the statement of an atlas entry.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv` and `cofseq_S0__C2__S0.csv`.
* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed.: Theorems 1.1.13
  and 1.1.14, Tables A3.4 and A3.5, for the odd parts.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-! ## The stem 32 -/

/-- The lists for the stem $`32`. All lines are lines of the table. -/
def table32 : TopCellTable where
  stem := 32
  rows := [(2, .permanent), (4, .permanent), (6, .permanent), (7, .supports 2), (8, .supports 2),
    (9, .supports 4), (14, .hit 2), (15, .permanent)]
  lifts := [2, 4, 6, 15]
  doubles := []

/-- The hypotheses for the stem $`32` do not contradict each other. -/
theorem exists_model_table32 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table32.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0), ([4], 0), ([6], 0), ([15], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`32`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_32 (H : table32.Hypotheses (TwoPrimaryStem 32)) :
    Nonempty (TwoPrimaryStem 32 ≃+ (Fin 4 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`32`*, the statement of `iwx_stable_stems_20_90.k32`. -/
theorem stableStem_32 (h : HasOddPart (StableStem 32) Unit)
    (H : table32.Hypotheses (TwoPrimaryStem 32)) :
    Nonempty (StableStem 32 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ (ZMod 2 × (ZMod 2 × ZMod 2)) × ZMod 2 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_32 H)) g

/-! ## The stem 33 -/

/-- The lists for the stem $`33`. All lines are lines of the table. -/
def table33 : TopCellTable where
  stem := 33
  rows := [(3, .permanent), (4, .permanent), (5, .hit 3), (7, .permanent), (12, .supports 2),
    (13, .hit 2), (14, .hit 2), (15, .hit 2), (16, .permanent), (17, .permanent)]
  lifts := [3, 4, 7, 16, 17]
  doubles := []

/-- The hypotheses for the stem $`33` do not contradict each other. -/
theorem exists_model_table33 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table33.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3], 0), ([4], 0), ([7], 0), ([16], 0), ([17], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`33`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_33 (H : table33.Hypotheses (TwoPrimaryStem 33)) :
    Nonempty (TwoPrimaryStem 33 ≃+ (Fin 5 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`33`*, the statement of `iwx_stable_stems_20_90.k33`. -/
theorem stableStem_33 (h : HasOddPart (StableStem 33) Unit)
    (H : table33.Hypotheses (TwoPrimaryStem 33)) :
    Nonempty (StableStem 33 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2.1, x.1.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_33 H)) g

/-! ## The stem 34 -/

/-- The lists for the stem $`34`. All lines are lines of the table. -/
def table34 : TopCellTable where
  stem := 34
  rows := [(2, .supports 3), (3, .permanent), (4, .permanent), (6, .permanent), (8, .permanent),
    (9, .hit 2), (10, .hit 2), (11, .supports 2), (12, .supports 2), (13, .supports 2),
    (18, .permanent)]
  lifts := [4, 6, 8, 18]
  doubles := [(3, 1)]

/-- The hypotheses for the stem $`34` do not contradict each other. -/
theorem exists_model_table34 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table34.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3, 4], 0), ([6], 0), ([8], 0), ([18], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`34`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_34 (H : table34.Hypotheses (TwoPrimaryStem 34)) :
    Nonempty (TwoPrimaryStem 34 ≃+ (Fin 3 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 3) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`34`*, the statement of `iwx_stable_stems_20_90.k34`. -/
theorem stableStem_34 (h : HasOddPart (StableStem 34) Unit)
    (H : table34.Hypotheses (TwoPrimaryStem 34)) :
    Nonempty (StableStem 34 ≃+ ZMod 4 × (ZMod 2 × ZMod 2) × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+ ZMod 4 × ((ZMod 2 × ZMod 2) × ZMod 2) :=
    { toFun x := (x.1.2, (x.1.1.1, x.1.1.2.1), x.1.1.2.2)
      invFun x := (((x.2.1.1, x.2.1.2, x.2.2), x.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_34 H)) g

/-! ## The stem 35 -/

/-- The lists for the stem $`35`. All lines are lines of the table. -/
def table35 : TopCellTable where
  stem := 35
  rows := [(5, .permanent), (7, .supports 2), (8, .supports 2), (9, .permanent), (17, .permanent),
    (18, .permanent), (19, .permanent)]
  lifts := [5, 9, 19]
  doubles := [(17, 1), (18, 1)]

/-- The hypotheses for the stem $`35` do not contradict each other. -/
theorem exists_model_table35 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table35.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([17, 18, 19], 0), ([5], 0), ([9], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`35`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_35 (H : table35.Hypotheses (TwoPrimaryStem 35)) :
    Nonempty (TwoPrimaryStem 35 ≃+ (Fin 2 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 2) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`35`*, the statement of `iwx_stable_stems_20_90.k35`. -/
theorem stableStem_35 (h : HasOddPart (StableStem 35) (ZMod 27 × ZMod 7 × ZMod 19))
    (H : table35.Hypotheses (TwoPrimaryStem 35)) :
    Nonempty (StableStem 35 ≃+ (ZMod 2 × ZMod 2) × ZMod 8 × ZMod 27 × ZMod 7 × ZMod 19) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 8) × (ZMod 27 × ZMod 7 × ZMod 19) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 8 × (ZMod 27 × (ZMod 7 × ZMod 19))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2.1, x.2.2.1, x.2.2.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), (x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_35 H)) g

/-! ## The stem 36 -/

/-- The lists for the stem $`36`. All lines are lines of the table. -/
def table36 : TopCellTable where
  stem := 36
  rows := [(6, .permanent), (12, .hit 4), (13, .hit 2), (14, .hit 2)]
  lifts := [6]
  doubles := []

/-- The hypotheses for the stem $`36` do not contradict each other. -/
theorem exists_model_table36 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table36.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`36`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_36 (H : table36.Hypotheses (TwoPrimaryStem 36)) :
    Nonempty (TwoPrimaryStem 36 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`36`*, the statement of `iwx_stable_stems_20_90.k36`. -/
theorem stableStem_36 (h : HasOddPart (StableStem 36) (ZMod 3))
    (H : table36.Hypotheses (TwoPrimaryStem 36)) :
    Nonempty (StableStem 36 ≃+ ZMod 2 × ZMod 3) := by
  let g : ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod 3 :=
    { toFun x := (x.1, x.2)
      invFun x := (x.1, x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_36 H)) g

/-! ## The stem 37 -/

/-- The lists for the stem $`37`. All lines are lines of the table. -/
def table37 : TopCellTable where
  stem := 37
  rows := [(3, .permanent), (5, .permanent), (6, .hit 4), (7, .hit 3), (7, .hit 4), (8, .hit 2),
    (8, .supports 4), (9, .hit 2), (10, .hit 2), (11, .supports 2), (12, .supports 2),
    (13, .hit 4)]
  lifts := [3, 5]
  doubles := []

/-- The hypotheses for the stem $`37` do not contradict each other. -/
theorem exists_model_table37 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table37.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([3], 0), ([5], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`37`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_37 (H : table37.Hypotheses (TwoPrimaryStem 37)) :
    Nonempty (TwoPrimaryStem 37 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`37`*, the statement of `iwx_stable_stems_20_90.k37`. -/
theorem stableStem_37 (h : HasOddPart (StableStem 37) (ZMod 3))
    (H : table37.Hypotheses (TwoPrimaryStem 37)) :
    Nonempty (StableStem 37 ≃+ (ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × ZMod 2) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2), x.2)
      invFun x := ((x.1.1, x.1.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_37 H)) g

/-! ## The stem 38 -/

/-- The lists for the stem $`38`. All lines are lines of the table. -/
def table38 : TopCellTable where
  stem := 38
  rows := [(2, .supports 4), (3, .supports 4), (4, .permanent), (4, .supports 3), (5, .permanent),
    (6, .permanent), (6, .supports 2), (7, .supports 2), (8, .supports 2), (9, .supports 4),
    (16, .hit 4), (17, .hit 2), (18, .hit 2)]
  lifts := [5, 6]
  doubles := [(4, 1)]

/-- The hypotheses for the stem $`38` do not contradict each other. -/
theorem exists_model_table38 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table38.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4, 5], 0), ([6], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`38`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_38 (H : table38.Hypotheses (TwoPrimaryStem 38)) :
    Nonempty (TwoPrimaryStem 38 ≃+ (Fin 1 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 1) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`38`*, the statement of `iwx_stable_stems_20_90.k38`. -/
theorem stableStem_38 (h : HasOddPart (StableStem 38) (ZMod 3 × ZMod 5))
    (H : table38.Hypotheses (TwoPrimaryStem 38)) :
    Nonempty (StableStem 38 ≃+ ZMod 2 × ZMod 4 × ZMod 3 × ZMod 5) := by
  let g : (ZMod 2 × ZMod 4) × (ZMod 3 × ZMod 5) ≃+ ZMod 2 × (ZMod 4 × (ZMod 3 × ZMod 5)) :=
    { toFun x := (x.1.1, x.1.2, x.2.1, x.2.2)
      invFun x := ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_38 H)) g

/-! ## The stem 39 -/

/-- The lists for the stem $`39`. All lines are lines of the table. -/
def table39 : TopCellTable where
  stem := 39
  rows := [(3, .permanent), (4, .permanent), (5, .permanent), (7, .permanent), (9, .permanent),
    (12, .supports 4), (13, .hit 2), (14, .hit 2), (15, .supports 2), (16, .supports 2),
    (17, .hit 4), (17, .permanent), (18, .permanent), (19, .permanent), (20, .permanent)]
  lifts := [3, 4, 5, 7, 9, 20]
  doubles := [(17, 1), (18, 1), (19, 1)]

/-- The hypotheses for the stem $`39` do not contradict each other. -/
theorem exists_model_table39 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table39.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([17, 18, 19, 20], 0), ([3], 0), ([4], 0), ([5], 0), ([7], 0), ([9], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`39`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_39 (H : table39.Hypotheses (TwoPrimaryStem 39)) :
    Nonempty (TwoPrimaryStem 39 ≃+ (Fin 5 → ZMod 2) × ZMod 16) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 5) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`39`*, the statement of `iwx_stable_stems_20_90.k39`. -/
theorem stableStem_39 (h : HasOddPart (StableStem 39) (ZMod 3 × ZMod 3 × ZMod 25 × ZMod 11))
    (H : table39.Hypotheses (TwoPrimaryStem 39)) :
    Nonempty (StableStem 39 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 × ZMod 16 ×
      ZMod 3 × ZMod 25 × ZMod 11) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 16) × (ZMod 3 × ZMod 3 × ZMod 25 ×
      ZMod 11) ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × (ZMod 3 × (ZMod 16 × (ZMod 3 × (ZMod 25
        × ZMod 11)))) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.1.1.2.2.2.2), x.2.1, x.1.2,
        x.2.2.1, x.2.2.2.1, x.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), x.2.2.1), (x.2.1,
        x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_39 H)) g

/-! ## The stem 40 -/

/-- The lists for the stem $`40`. All lines are lines of the table. -/
def table40 : TopCellTable where
  stem := 40
  rows := [(4, .permanent), (4, .permanent), (5, .hit 2), (5, .permanent), (6, .hit 2),
    (6, .permanent), (8, .permanent), (10, .permanent), (11, .supports 2), (12, .supports 2),
    (13, .supports 4), (18, .hit 2), (19, .permanent)]
  lifts := [4, 5, 6, 10, 19]
  doubles := [(8, 2)]

/-- The hypotheses for the stem $`40` do not contradict each other. -/
theorem exists_model_table40 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table40.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([8, 10], 0), ([4], 0), ([4], 0), ([5], 0), ([6], 0), ([19], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`40`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_40 (H : table40.Hypotheses (TwoPrimaryStem 40)) :
    Nonempty (TwoPrimaryStem 40 ≃+ (Fin 5 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 5) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`40`*, the statement of `iwx_stable_stems_20_90.k40`. -/
theorem stableStem_40 (h : HasOddPart (StableStem 40) (ZMod 3))
    (H : table40.Hypotheses (TwoPrimaryStem 40)) :
    Nonempty (StableStem 40 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 3 × ZMod
      2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × (ZMod 4 × (ZMod 3 × ZMod 2)) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1), x.1.2, x.2, x.1.1.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.2.2), x.2.1), x.2.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_40 H)) g

/-! ## The stem 41 -/

/-- The lists for the stem $`41`. All lines are lines of the table. -/
def table41 : TopCellTable where
  stem := 41
  rows := [(3, .supports 2), (4, .supports 2), (5, .permanent), (7, .permanent), (10, .permanent),
    (11, .hit 2), (16, .supports 2), (17, .hit 2), (18, .hit 2), (19, .hit 2), (20, .permanent),
    (21, .permanent)]
  lifts := [5, 7, 10, 20, 21]
  doubles := []

/-- The hypotheses for the stem $`41` do not contradict each other. -/
theorem exists_model_table41 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table41.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([5], 0), ([7], 0), ([10], 0), ([20], 0), ([21], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`41`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_41 (H : table41.Hypotheses (TwoPrimaryStem 41)) :
    Nonempty (TwoPrimaryStem 41 ≃+ (Fin 5 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`41`*, the statement of `iwx_stable_stems_20_90.k41`. -/
theorem stableStem_41 (h : HasOddPart (StableStem 41) Unit)
    (H : table41.Hypotheses (TwoPrimaryStem 41)) :
    Nonempty (StableStem 41 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2.1, x.1.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_41 H)) g

/-! ## The stem 42 -/

/-- The lists for the stem $`42`. All lines are lines of the table. -/
def table42 : TopCellTable where
  stem := 42
  rows := [(6, .permanent), (7, .permanent), (8, .permanent), (9, .supports 2), (12, .permanent),
    (13, .hit 2), (14, .hit 2), (15, .supports 2), (16, .supports 2), (17, .supports 2),
    (22, .permanent)]
  lifts := [8, 12, 22]
  doubles := [(6, 1), (7, 1)]

/-- The hypotheses for the stem $`42` do not contradict each other. -/
theorem exists_model_table42 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table42.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6, 7, 8], 0), ([12], 0), ([22], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`42`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_42 (H : table42.Hypotheses (TwoPrimaryStem 42)) :
    Nonempty (TwoPrimaryStem 42 ≃+ (Fin 2 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 2) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`42`*, the statement of `iwx_stable_stems_20_90.k42`. -/
theorem stableStem_42 (h : HasOddPart (StableStem 42) (ZMod 3))
    (H : table42.Hypotheses (TwoPrimaryStem 42)) :
    Nonempty (StableStem 42 ≃+ ZMod 2 × ZMod 8 × ZMod 3 × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 8) × ZMod 3 ≃+ ZMod 2 × (ZMod 8 × (ZMod 3 × ZMod 2)) :=
    { toFun x := (x.1.1.1, x.1.2, x.2, x.1.1.2)
      invFun x := (((x.1, x.2.2.2), x.2.1), x.2.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_42 H)) g

/-! ## The stem 43 -/

/-- The lists for the stem $`43`. All lines are lines of the table. -/
def table43 : TopCellTable where
  stem := 43
  rows := [(11, .supports 2), (12, .supports 2), (13, .hit 3), (21, .permanent), (22, .permanent),
    (23, .permanent)]
  lifts := [23]
  doubles := [(21, 1), (22, 1)]

/-- The hypotheses for the stem $`43` do not contradict each other. -/
theorem exists_model_table43 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table43.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([21, 22, 23], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`43`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_43 (H : table43.Hypotheses (TwoPrimaryStem 43)) :
    Nonempty (TwoPrimaryStem 43 ≃+ (Fin 0 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`43`*, the statement of `iwx_stable_stems_20_90.k43`. -/
theorem stableStem_43 (h : HasOddPart (StableStem 43) (ZMod 3 × ZMod 23))
    (H : table43.Hypotheses (TwoPrimaryStem 43)) :
    Nonempty (StableStem 43 ≃+ ZMod 8 × ZMod 3 × ZMod 23) := by
  let g : (Unit × ZMod 8) × (ZMod 3 × ZMod 23) ≃+ ZMod 8 × (ZMod 3 × ZMod 23) :=
    { toFun x := (x.1.2, x.2.1, x.2.2)
      invFun x := (((), x.1), (x.2.1, x.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_43 H)) g

/-! ## The stem 44 -/

/-- The lists for the stem $`44`. All lines are lines of the table. -/
def table44 : TopCellTable where
  stem := 44
  rows := [(4, .permanent), (5, .permanent), (6, .permanent), (10, .supports 3), (16, .hit 4),
    (17, .hit 2), (18, .hit 2)]
  lifts := [6]
  doubles := [(4, 1), (5, 1)]

/-- The hypotheses for the stem $`44` do not contradict each other. -/
theorem exists_model_table44 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table44.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4, 5, 6], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`44`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_44 (H : table44.Hypotheses (TwoPrimaryStem 44)) :
    Nonempty (TwoPrimaryStem 44 ≃+ (Fin 0 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`44`*, the statement of `iwx_stable_stems_20_90.k44`. -/
theorem stableStem_44 (h : HasOddPart (StableStem 44) Unit)
    (H : table44.Hypotheses (TwoPrimaryStem 44)) :
    Nonempty (StableStem 44 ≃+ ZMod 8) := by
  let g : (Unit × ZMod 8) × Unit ≃+ ZMod 8 :=
    { toFun x := x.1.2
      invFun x := (((), x), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_44 H)) g

/-! ## The stem 46 -/

/-- The lists for the stem $`46`. All lines are lines of the table. -/
def table46 : TopCellTable where
  stem := 46
  rows := [(6, .permanent), (7, .permanent), (8, .permanent), (11, .permanent), (14, .supports 3),
    (15, .hit 2), (16, .hit 2), (17, .hit 2), (18, .hit 2), (19, .hit 2), (20, .hit 4),
    (21, .hit 3), (22, .hit 3)]
  lifts := [6, 7, 8, 11]
  doubles := []

/-- The hypotheses for the stem $`46` do not contradict each other. -/
theorem exists_model_table46 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table46.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6], 0), ([7], 0), ([8], 0), ([11], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`46`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_46 (H : table46.Hypotheses (TwoPrimaryStem 46)) :
    Nonempty (TwoPrimaryStem 46 ≃+ (Fin 4 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`46`*, the statement of `iwx_stable_stems_20_90.k46`. -/
theorem stableStem_46 (h : HasOddPart (StableStem 46) (ZMod 3))
    (H : table46.Hypotheses (TwoPrimaryStem 46)) :
    Nonempty (StableStem 46 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_46 H)) g

/-! ## The stem 48 -/

/-- The lists for the stem $`48`. All lines are lines of the table. -/
def table48 : TopCellTable where
  stem := 48
  rows := [(4, .supports 2), (5, .supports 2), (6, .permanent), (7, .hit 2), (7, .permanent),
    (8, .permanent), (9, .hit 3), (9, .permanent), (12, .permanent), (14, .hit 3),
    (15, .supports 2), (16, .supports 2), (17, .supports 4), (22, .hit 2), (23, .permanent)]
  lifts := [6, 8, 9, 12, 23]
  doubles := [(7, 1)]

/-- The hypotheses for the stem $`48` do not contradict each other. -/
theorem exists_model_table48 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table48.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([7, 8], 0), ([6], 0), ([9], 0), ([12], 0), ([23], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`48`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_48 (H : table48.Hypotheses (TwoPrimaryStem 48)) :
    Nonempty (TwoPrimaryStem 48 ≃+ (Fin 4 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 4) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`48`*, the statement of `iwx_stable_stems_20_90.k48`. -/
theorem stableStem_48 (h : HasOddPart (StableStem 48) Unit)
    (H : table48.Hypotheses (TwoPrimaryStem 48)) :
    Nonempty (StableStem 48 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 4 × ZMod 2) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1), x.1.2, x.1.1.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2, x.2.2), x.2.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_48 H)) g

/-! ## The stem 49 -/

/-- The lists for the stem $`49`. All lines are lines of the table. -/
def table49 : TopCellTable where
  stem := 49
  rows := [(5, .supports 2), (6, .supports 3), (11, .supports 3), (14, .hit 4), (15, .hit 2),
    (20, .supports 2), (21, .hit 2), (22, .hit 2), (23, .hit 2), (24, .permanent),
    (25, .permanent)]
  lifts := [24, 25]
  doubles := []

/-- The hypotheses for the stem $`49` do not contradict each other. -/
theorem exists_model_table49 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table49.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([24], 0), ([25], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`49`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_49 (H : table49.Hypotheses (TwoPrimaryStem 49)) :
    Nonempty (TwoPrimaryStem 49 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`49`*, the statement of `iwx_stable_stems_20_90.k49`. -/
theorem stableStem_49 (h : HasOddPart (StableStem 49) (ZMod 3))
    (H : table49.Hypotheses (TwoPrimaryStem 49)) :
    Nonempty (StableStem 49 ≃+ ZMod 3 × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ ZMod 3 × (ZMod 2 × ZMod 2) :=
    { toFun x := (x.2, x.1.1, x.1.2)
      invFun x := ((x.2.1, x.2.2), x.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_49 H)) g

/-! ## The stem 50 -/

/-- The lists for the stem $`50`. All lines are lines of the table. -/
def table50 : TopCellTable where
  stem := 50
  rows := [(4, .permanent), (6, .permanent), (10, .supports 4), (13, .supports 2), (16, .hit 4),
    (17, .hit 2), (18, .hit 2), (19, .supports 2), (20, .supports 2), (21, .supports 2),
    (26, .permanent)]
  lifts := [4, 6, 26]
  doubles := []

/-- The hypotheses for the stem $`50` do not contradict each other. -/
theorem exists_model_table50 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table50.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([4], 0), ([6], 0), ([26], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`50`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_50 (H : table50.Hypotheses (TwoPrimaryStem 50)) :
    Nonempty (TwoPrimaryStem 50 ≃+ (Fin 3 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`50`*, the statement of `iwx_stable_stems_20_90.k50`. -/
theorem stableStem_50 (h : HasOddPart (StableStem 50) (ZMod 3))
    (H : table50.Hypotheses (TwoPrimaryStem 50)) :
    Nonempty (StableStem 50 ≃+ (ZMod 2 × ZMod 2) × ZMod 3 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1), x.2, x.1.2.2)
      invFun x := ((x.1.1, x.1.2, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_50 H)) g

/-! ## The stem 52 -/

/-- The lists for the stem $`52`. All lines are lines of the table. -/
def table52 : TopCellTable where
  stem := 52
  rows := [(5, .supports 2), (6, .permanent), (8, .permanent), (11, .permanent), (14, .supports 3),
    (20, .hit 4), (21, .hit 2), (22, .hit 2)]
  lifts := [6, 8, 11]
  doubles := []

/-- The hypotheses for the stem $`52` do not contradict each other. -/
theorem exists_model_table52 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table52.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6], 0), ([8], 0), ([11], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`52`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_52 (H : table52.Hypotheses (TwoPrimaryStem 52)) :
    Nonempty (TwoPrimaryStem 52 ≃+ (Fin 3 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`52`*, the statement of `iwx_stable_stems_20_90.k52`. -/
theorem stableStem_52 (h : HasOddPart (StableStem 52) (ZMod 3))
    (H : table52.Hypotheses (TwoPrimaryStem 52)) :
    Nonempty (StableStem 52 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × (ZMod 2 × ZMod 2)) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_52 H)) g

/-! ## The stem 53 -/

/-- The lists for the stem $`53`. All lines are lines of the table. -/
def table53 : TopCellTable where
  stem := 53
  rows := [(5, .permanent), (7, .permanent), (9, .hit 3), (10, .permanent), (11, .hit 3),
    (12, .hit 2), (13, .hit 2), (13, .permanent), (14, .hit 2), (15, .hit 2), (16, .hit 2),
    (16, .supports 4), (17, .hit 2), (18, .hit 2), (19, .supports 2), (20, .supports 2),
    (21, .hit 4)]
  lifts := [5, 7, 10, 13]
  doubles := []

/-- The hypotheses for the stem $`53` do not contradict each other. -/
theorem exists_model_table53 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table53.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([5], 0), ([7], 0), ([10], 0), ([13], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`53`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_53 (H : table53.Hypotheses (TwoPrimaryStem 53)) :
    Nonempty (TwoPrimaryStem 53 ≃+ (Fin 4 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`53`*, the statement of `iwx_stable_stems_20_90.k53`. -/
theorem stableStem_53 (h : HasOddPart (StableStem 53) Unit)
    (H : table53.Hypotheses (TwoPrimaryStem 53)) :
    Nonempty (StableStem 53 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      invFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_53 H)) g

/-! ## The stem 54 -/

/-- The lists for the stem $`54`. All lines are lines of the table. -/
def table54 : TopCellTable where
  stem := 54
  rows := [(6, .supports 3), (8, .supports 3), (9, .permanent), (10, .hit 3), (10, .supports 2),
    (11, .permanent), (11, .supports 2), (12, .permanent), (12, .supports 2), (13, .supports 2),
    (14, .supports 2), (15, .hit 4), (15, .supports 2), (16, .supports 2), (17, .supports 4),
    (24, .hit 4), (25, .hit 2), (26, .hit 2)]
  lifts := [11, 12]
  doubles := [(9, 3)]

/-- The hypotheses for the stem $`54` do not contradict each other. -/
theorem exists_model_table54 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table54.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([9, 12], 0), ([11], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`54`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_54 (H : table54.Hypotheses (TwoPrimaryStem 54)) :
    Nonempty (TwoPrimaryStem 54 ≃+ (Fin 1 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 1) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`54`*, the statement of `iwx_stable_stems_20_90.k54`. -/
theorem stableStem_54 (h : HasOddPart (StableStem 54) Unit)
    (H : table54.Hypotheses (TwoPrimaryStem 54)) :
    Nonempty (StableStem 54 ≃+ ZMod 2 × ZMod 4) := by
  let g : (ZMod 2 × ZMod 4) × Unit ≃+ ZMod 2 × ZMod 4 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_54 H)) g

/-! ## The stem 55 -/

/-- The lists for the stem $`55`. All lines are lines of the table. -/
def table55 : TopCellTable where
  stem := 55
  rows := [(7, .supports 3), (11, .supports 4), (12, .hit 2), (14, .hit 5), (17, .hit 4),
    (20, .supports 4), (21, .hit 2), (22, .hit 2), (23, .supports 2), (24, .supports 2),
    (25, .hit 4), (25, .permanent), (26, .permanent), (27, .permanent), (28, .permanent)]
  lifts := [28]
  doubles := [(25, 1), (26, 1), (27, 1)]

/-- The hypotheses for the stem $`55` do not contradict each other. -/
theorem exists_model_table55 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table55.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([25, 26, 27, 28], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`55`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_55 (H : table55.Hypotheses (TwoPrimaryStem 55)) :
    Nonempty (TwoPrimaryStem 55 ≃+ (Fin 0 → ZMod 2) × ZMod 16) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`55`*, the statement of `iwx_stable_stems_20_90.k55`. -/
theorem stableStem_55 (h : HasOddPart (StableStem 55) (ZMod 3 × ZMod 3 × ZMod 5 × ZMod 29))
    (H : table55.Hypotheses (TwoPrimaryStem 55)) :
    Nonempty (StableStem 55 ≃+ ZMod 3 × ZMod 16 × ZMod 3 × ZMod 5 × ZMod 29) := by
  let g : (Unit × ZMod 16) × (ZMod 3 × ZMod 3 × ZMod 5 × ZMod 29) ≃+
      ZMod 3 × (ZMod 16 × (ZMod 3 × (ZMod 5 × ZMod 29))) :=
    { toFun x := (x.2.1, x.1.2, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
      invFun x := (((), x.2.1), (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_55 H)) g

/-! ## The stem 56 -/

/-- The lists for the stem $`56`. All lines are lines of the table. -/
def table56 : TopCellTable where
  stem := 56
  rows := [(9, .supports 5), (10, .hit 3), (10, .supports 2), (11, .hit 3), (12, .hit 3),
    (13, .hit 2), (13, .supports 4), (16, .hit 4), (18, .hit 3), (19, .supports 2),
    (20, .supports 2), (21, .supports 4), (26, .hit 2), (27, .permanent)]
  lifts := [27]
  doubles := []

/-- The hypotheses for the stem $`56` do not contradict each other. -/
theorem exists_model_table56 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table56.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([27], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`56`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_56 (H : table56.Hypotheses (TwoPrimaryStem 56)) :
    Nonempty (TwoPrimaryStem 56 ≃+ (Fin 1 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`56`*, the statement of `iwx_stable_stems_20_90.k56`. -/
theorem stableStem_56 (h : HasOddPart (StableStem 56) Unit)
    (H : table56.Hypotheses (TwoPrimaryStem 56)) :
    Nonempty (StableStem 56 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_56 H)) g

/-! ## The stem 57 -/

/-- The lists for the stem $`57`. All lines are lines of the table. -/
def table57 : TopCellTable where
  stem := 57
  rows := [(7, .supports 3), (8, .hit 2), (8, .supports 3), (9, .hit 2), (9, .supports 3),
    (10, .permanent), (11, .supports 2), (12, .supports 4), (15, .supports 3), (18, .hit 4),
    (19, .hit 2), (24, .supports 2), (25, .hit 2), (26, .hit 2), (27, .hit 2), (28, .permanent),
    (29, .permanent)]
  lifts := [10, 28, 29]
  doubles := []

/-- The hypotheses for the stem $`57` do not contradict each other. -/
theorem exists_model_table57 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table57.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([10], 0), ([28], 0), ([29], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`57`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_57 (H : table57.Hypotheses (TwoPrimaryStem 57)) :
    Nonempty (TwoPrimaryStem 57 ≃+ (Fin 3 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`57`*, the statement of `iwx_stable_stems_20_90.k57`. -/
theorem stableStem_57 (h : HasOddPart (StableStem 57) Unit)
    (H : table57.Hypotheses (TwoPrimaryStem 57)) :
    Nonempty (StableStem 57 ≃+ ZMod 2 × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × ZMod 2) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2)
      invFun x := ((x.1, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_57 H)) g

/-! ## The stem 58 -/

/-- The lists for the stem $`58`. All lines are lines of the table. -/
def table58 : TopCellTable where
  stem := 58
  rows := [(6, .supports 2), (7, .supports 2), (8, .permanent), (14, .supports 4),
    (17, .supports 2), (20, .hit 4), (21, .hit 2), (22, .hit 2), (23, .supports 2),
    (24, .supports 2), (25, .supports 2), (30, .permanent)]
  lifts := [8, 30]
  doubles := []

/-- The hypotheses for the stem $`58` do not contradict each other. -/
theorem exists_model_table58 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table58.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([8], 0), ([30], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`58`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_58 (H : table58.Hypotheses (TwoPrimaryStem 58)) :
    Nonempty (TwoPrimaryStem 58 ≃+ (Fin 2 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`58`*, the statement of `iwx_stable_stems_20_90.k58`. -/
theorem stableStem_58 (h : HasOddPart (StableStem 58) Unit)
    (H : table58.Hypotheses (TwoPrimaryStem 58)) :
    Nonempty (StableStem 58 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_58 H)) g

/-! ## The stem 59 -/

/-- The lists for the stem $`59`. All lines are lines of the table. -/
def table59 : TopCellTable where
  stem := 59
  rows := [(10, .permanent), (11, .hit 2), (12, .hit 2), (13, .permanent), (16, .supports 4),
    (19, .supports 2), (20, .supports 2), (21, .hit 3), (29, .permanent), (30, .permanent),
    (31, .permanent)]
  lifts := [10, 13, 31]
  doubles := [(29, 1), (30, 1)]

/-- The hypotheses for the stem $`59` do not contradict each other. -/
theorem exists_model_table59 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table59.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([29, 30, 31], 0), ([10], 0), ([13], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`59`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_59 (H : table59.Hypotheses (TwoPrimaryStem 59)) :
    Nonempty (TwoPrimaryStem 59 ≃+ (Fin 2 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 2) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`59`*, the statement of `iwx_stable_stems_20_90.k59`. -/
theorem stableStem_59 (h : HasOddPart (StableStem 59) (ZMod 9 × ZMod 7 × ZMod 11 × ZMod 31))
    (H : table59.Hypotheses (TwoPrimaryStem 59)) :
    Nonempty (StableStem 59 ≃+ (ZMod 2 × ZMod 2) × ZMod 8 × ZMod 9 × ZMod 7 × ZMod 11 × ZMod
      31) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 8) × (ZMod 9 × ZMod 7 × ZMod 11 × ZMod 31) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 8 × (ZMod 9 × (ZMod 7 × (ZMod 11 × ZMod 31)))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_59 H)) g

/-! ## The stem 60 -/

/-- The lists for the stem $`60`. All lines are lines of the table. -/
def table60 : TopCellTable where
  stem := 60
  rows := [(7, .hit 3), (8, .hit 2), (9, .hit 2), (9, .supports 2), (10, .supports 2),
    (11, .hit 2), (11, .hit 5), (12, .hit 2), (12, .permanent), (13, .hit 2), (14, .hit 2),
    (15, .permanent), (18, .supports 3), (24, .hit 4), (25, .hit 2), (26, .hit 2)]
  lifts := [15]
  doubles := [(12, 3)]

/-- The hypotheses for the stem $`60` do not contradict each other. -/
theorem exists_model_table60 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table60.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([12, 15], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`60`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_60 (H : table60.Hypotheses (TwoPrimaryStem 60)) :
    Nonempty (TwoPrimaryStem 60 ≃+ (Fin 0 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower (r := 0) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`60`*, the statement of `classical_stable_pi_60_iwx`. -/
theorem stableStem_60 (h : HasOddPart (StableStem 60) Unit)
    (H : table60.Hypotheses (TwoPrimaryStem 60)) :
    Nonempty (StableStem 60 ≃+ ZMod 4) := by
  let g : (Unit × ZMod 4) × Unit ≃+ ZMod 4 :=
    { toFun x := x.1.2
      invFun x := (((), x), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_60 H)) g

/-! ## The stem 61 -/

/-- The lists for the stem $`61`. All lines are lines of the table. -/
def table61 : TopCellTable where
  stem := 61
  rows := [(4, .supports 3), (6, .supports 2), (6, .supports 5), (7, .hit 2), (7, .supports 2),
    (8, .hit 3), (9, .supports 2), (10, .supports 2), (11, .hit 3), (11, .supports 2),
    (12, .supports 2), (13, .hit 3), (14, .hit 4), (17, .hit 4), (20, .supports 4),
    (23, .supports 2), (24, .supports 2), (25, .hit 3)]
  lifts := []
  doubles := []

/-- The hypotheses for the stem $`61` do not contradict each other. -/
theorem exists_model_table61 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table61.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`61`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_61 (H : table61.Hypotheses (TwoPrimaryStem 61)) :
    Nonempty (TwoPrimaryStem 61 ≃+ (Fin 0 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`61`*, the statement of `classical_stable_pi_61`. -/
theorem stableStem_61 (h : HasOddPart (StableStem 61) Unit)
    (H : table61.Hypotheses (TwoPrimaryStem 61)) :
    Nonempty (StableStem 61 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_61 H)) g

/-! ## The stem 62 -/

/-- The lists for the stem $`62`. All lines are lines of the table. -/
def table62 : TopCellTable where
  stem := 62
  rows := [(2, .permanent), (3, .hit 2), (4, .hit 2), (5, .hit 2), (5, .supports 2),
    (5, .supports 3), (6, .hit 2), (6, .permanent), (7, .hit 2), (8, .hit 2), (8, .permanent),
    (8, .supports 3), (9, .hit 2), (10, .permanent), (10, .supports 3), (10, .supports 4),
    (11, .hit 3), (11, .hit 4), (12, .hit 2), (12, .hit 3), (13, .hit 3), (13, .supports 4),
    (14, .hit 3), (15, .hit 3), (15, .hit 4), (16, .hit 3), (16, .hit 5), (17, .hit 3),
    (18, .hit 3), (19, .hit 3), (19, .hit 4), (20, .hit 3), (21, .hit 3), (22, .supports 3),
    (23, .hit 4), (24, .hit 4), (25, .hit 4), (26, .hit 4), (27, .hit 3), (28, .hit 5),
    (29, .hit 5), (30, .hit 5)]
  lifts := [2, 6, 8, 10]
  doubles := []

/-- The hypotheses for the stem $`62` do not contradict each other. -/
theorem exists_model_table62 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table62.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([2], 0), ([6], 0), ([8], 0), ([10], 0)])
    (by decide +kernel)⟩

/-- *Conditional*: the 2-primary stem $`62`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_62 (H : table62.Hypotheses (TwoPrimaryStem 62)) :
    Nonempty (TwoPrimaryStem 62 ≃+ (Fin 4 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil (by decide +kernel) rfl H

/-- *Conditional: the whole stem $`62`*, the statement of `classical_stable_pi_62_iwx`. -/
theorem stableStem_62 (h : HasOddPart (StableStem 62) (ZMod 3))
    (H : table62.Hypotheses (TwoPrimaryStem 62)) :
    Nonempty (StableStem 62 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_62 H)) g

end AtlasOfSpheres.Conditional
