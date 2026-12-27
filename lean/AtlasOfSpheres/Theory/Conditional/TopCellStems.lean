import AtlasOfSpheres.Theory.Conditional.TopCellModel
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the stems 70, 82, 90, 91, 92 and 97

*Conditional.* The 2-primary parts of six stems from the tables of Lin, Wang and Xu, with the reader
of `TopCell.lean`. For the stem $`97` the tables are enough; for each of the others one statement
from print is added, which the definition of the lists names. The hypotheses are not proved in Lean,
so nothing here proves a stem.

For each stem $`n`:

* `table‹n›`: the lists, and `exists_model_table‹n›`: the hypotheses do not contradict each other.
* `twoPrimary_stableStem_‹n›`: the 2-primary group.
* `stableStem_‹n›`: the whole group, with the odd part as a hypothesis (`HasOddPart`). The
  conclusion is the statement of an atlas entry.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
* D. C. Isaksen, G. Wang, Z. Xu, arXiv 2001.04511v3, Lemmas 5.61, 5.65 and 7.51.
* R. Burklund, D. C. Isaksen, Z. Xu, _Classical stable homotopy groups of spheres via
  $`\mathbb{F}_2`-synthetic methods_, Theorem 2.17.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-! ## The stem 70 -/

/-- The lists for the stem $`70`. The line (4, supports 5) is from print, all others are lines of
the table. -/
def table70 : TopCellTable where
  stem := 70
  rows := [(2, .supports 3), (3, .supports 3), (4, .supports 3), (4, .supports 5), (5, .permanent),
    (5, .permanent), (6, .permanent), (7, .permanent), (7, .permanent), (8, .hit 2),
    (9, .permanent), (10, .hit 5), (12, .permanent), (14, .permanent), (14, .supports 4),
    (14, .supports 4), (15, .hit 2), (16, .hit 2), (17, .supports 2), (17, .supports 4),
    (18, .supports 2), (19, .hit 4), (19, .supports 2), (20, .hit 4), (20, .supports 2),
    (21, .supports 2), (22, .supports 2), (23, .hit 4), (23, .supports 2), (24, .supports 2),
    (25, .supports 4), (32, .hit 4), (33, .hit 2), (34, .hit 2)]
  lifts := [5, 7, 9, 12, 14]
  doubles := [(6, 1)]

lemma table70_fits : table70.Fits := by decide +kernel

/-- The hypotheses for the stem $`70` do not contradict each other. -/
theorem exists_model_table70 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table70.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([6, 7], 0), ([5], 0), ([5], 0), ([7], 0), ([9], 0), ([12], 0), ([14], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`70`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_70 (H : table70.Hypotheses (TwoPrimaryStem 70)) :
    Nonempty (TwoPrimaryStem 70 ≃+ (Fin 6 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower table70_fits (by decide) (by decide) (r := 6)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`70`*, the statement of `classical_stable_pi_70_lwx`. -/
theorem stableStem_70 (h : HasOddPart (StableStem 70) PUnit)
    (H : table70.Hypotheses (TwoPrimaryStem 70)) :
    Nonempty (StableStem 70 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_70 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 6)
    (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (AddEquiv.prodUnique.trans (f.prodCongr (AddEquiv.refl _)))⟩

/-! ## The stem 82 -/

/-- The lists for the stem $`82`. All are lines of the table, but that the class in the filtration
$`14` is not hit is from print. -/
def table82 : TopCellTable where
  stem := 82
  rows := [(4, .permanent), (6, .permanent), (6, .supports 3), (7, .hit 2), (7, .supports 3),
    (8, .permanent), (8, .permanent), (9, .supports 2), (10, .permanent), (11, .permanent),
    (12, .permanent), (12, .supports 3), (14, .permanent), (14, .supports 4), (16, .supports 2),
    (17, .hit 2), (17, .supports 2), (17, .supports 4), (18, .hit 2), (18, .supports 2),
    (19, .hit 3), (20, .hit 3), (23, .hit 4), (26, .supports 4), (29, .supports 2), (32, .hit 4),
    (33, .hit 2), (34, .hit 2), (35, .supports 2), (36, .supports 2), (37, .supports 2),
    (42, .permanent)]
  lifts := [4, 6, 8, 12, 14, 42]
  doubles := [(10, 1), (11, 1)]

lemma table82_fits : table82.Fits := by decide +kernel

/-- The hypotheses for the stem $`82` do not contradict each other. -/
theorem exists_model_table82 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table82.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([10, 11, 12], 0), ([4], 0), ([6], 0), ([8], 0), ([8], 0), ([14], 0), ([42], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`82`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_82 (H : table82.Hypotheses (TwoPrimaryStem 82)) :
    Nonempty (TwoPrimaryStem 82 ≃+ (Fin 6 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower table82_fits (by decide) (by decide) (r := 6)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`82`*, the statement of `classical_stable_pi_82_bix`. -/
theorem stableStem_82 (h : HasOddPart (StableStem 82) (ZMod 3 × ZMod 7))
    (H : table82.Hypotheses (TwoPrimaryStem 82)) :
    Nonempty (StableStem 82 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 8 ×
      ZMod 3 × ZMod 7) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_82 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 6)
    (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc)⟩

/-! ## The stem 90 -/

/-- The lists for the stem $`90`. All are lines of the table. That the class in the filtration $`12`
comes from the top cell is from print. -/
def table90 : TopCellTable where
  stem := 90
  rows := [(10, .hit 2), (11, .hit 2), (12, .permanent), (13, .hit 2), (14, .hit 2),
    (14, .permanent), (15, .hit 2), (15, .hit 9), (15, .permanent), (16, .hit 2), (16, .permanent),
    (17, .hit 2), (17, .supports 2), (18, .hit 2), (18, .permanent), (18, .supports 4),
    (19, .hit 2), (20, .supports 2), (21, .hit 3), (21, .supports 2), (21, .supports 4),
    (22, .hit 2), (22, .supports 2), (23, .hit 4), (24, .hit 3), (27, .hit 4), (30, .supports 4),
    (33, .supports 2), (36, .hit 4), (37, .hit 2), (38, .hit 2), (39, .supports 2),
    (40, .supports 2), (41, .supports 2), (46, .permanent)]
  lifts := [12, 16, 18, 46]
  doubles := [(14, 1), (15, 1)]

lemma table90_fits : table90.Fits := by decide +kernel

/-- The hypotheses for the stem $`90` do not contradict each other. -/
theorem exists_model_table90 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table90.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([14, 15, 16], 0), ([12], 0), ([18], 0), ([46], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`90`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_90 (H : table90.Hypotheses (TwoPrimaryStem 90)) :
    Nonempty (TwoPrimaryStem 90 ≃+ (Fin 3 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower table90_fits (by decide) (by decide) (r := 3)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`90`*, the statement of `classical_stable_pi_90_lwx`. -/
theorem stableStem_90 (h : HasOddPart (StableStem 90) (ZMod 3))
    (H : table90.Hypotheses (TwoPrimaryStem 90)) :
    Nonempty (StableStem 90 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 8 × ZMod 3) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_90 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 3)
    (A := ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc)⟩

/-! ## The stem 91 -/

/-- The lists for the stem $`91`. The line (9, hit 5) is from print, all others are lines of the
table. -/
def table91 : TopCellTable where
  stem := 91
  rows := [(6, .supports 9), (8, .supports 2), (9, .hit 5), (9, .supports 2), (10, .hit 2),
    (11, .hit 2), (11, .supports 2), (12, .permanent), (12, .supports 2), (13, .permanent),
    (13, .supports 2), (14, .supports 2), (15, .supports 2), (16, .supports 2), (17, .hit 3),
    (17, .hit 8), (17, .supports 2), (18, .supports 3), (19, .supports 4), (20, .hit 2),
    (20, .supports 2), (21, .supports 3), (23, .supports 4), (26, .hit 2), (26, .hit 4),
    (27, .hit 2), (28, .hit 2), (29, .hit 4), (32, .supports 4), (35, .supports 2),
    (36, .supports 2), (37, .hit 3), (45, .permanent), (46, .permanent), (47, .permanent)]
  lifts := [12, 13, 47]
  doubles := [(45, 1), (46, 1)]

lemma table91_fits : table91.Fits := by decide +kernel

/-- The hypotheses for the stem $`91` do not contradict each other. -/
theorem exists_model_table91 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table91.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([45, 46, 47], 0), ([12], 0), ([13], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`91`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_91 (H : table91.Hypotheses (TwoPrimaryStem 91)) :
    Nonempty (TwoPrimaryStem 91 ≃+ (Fin 2 → ZMod 2) × ZMod 8) :=
  TopCellTable.nonempty_addEquiv_of_isTower table91_fits (by decide) (by decide) (r := 2)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`91`*, the statement of `classical_stable_pi_91_lwx`. -/
theorem stableStem_91 (h : HasOddPart (StableStem 91) ((ZMod 3 × ZMod 3 × ZMod 3) × ZMod 47))
    (H : table91.Hypotheses (TwoPrimaryStem 91)) :
    Nonempty (StableStem 91 ≃+ (ZMod 2 × ZMod 2) × ZMod 8 × (ZMod 3 × ZMod 3 × ZMod 3) × ZMod
      47) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_91 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 2)
    (A := ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc)⟩

/-! ## The stem 92 -/

/-- The lists for the stem $`92`. The line (4, supports 5) is from print, all others are lines of
the table. -/
def table92 : TopCellTable where
  stem := 92
  rows := [(4, .supports 5), (5, .permanent), (6, .permanent), (7, .hit 4), (7, .permanent),
    (8, .hit 4), (8, .supports 2), (9, .hit 4), (9, .supports 2), (9, .supports 8), (10, .hit 3),
    (10, .permanent), (11, .hit 3), (11, .hit 5), (12, .hit 2), (12, .permanent), (13, .hit 5),
    (14, .hit 2), (14, .hit 5), (14, .supports 3), (16, .hit 6), (18, .supports 2), (19, .hit 2),
    (19, .hit 6), (22, .hit 2), (22, .supports 4), (23, .hit 2), (24, .supports 2), (25, .hit 3),
    (25, .supports 2), (25, .supports 4), (26, .hit 2), (26, .supports 2), (27, .hit 2),
    (27, .hit 4), (28, .hit 2), (28, .hit 3), (29, .hit 2), (30, .hit 2), (31, .hit 4),
    (34, .supports 3), (40, .hit 4), (41, .hit 2), (42, .hit 2)]
  lifts := [6, 7, 10, 12]
  doubles := [(5, 1)]

lemma table92_fits : table92.Fits := by decide +kernel

/-- The hypotheses for the stem $`92` do not contradict each other. -/
theorem exists_model_table92 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table92.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([5, 6], 0), ([7], 0), ([10], 0), ([12], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`92`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_92 (H : table92.Hypotheses (TwoPrimaryStem 92)) :
    Nonempty (TwoPrimaryStem 92 ≃+ (Fin 3 → ZMod 2) × ZMod 4) :=
  TopCellTable.nonempty_addEquiv_of_isTower table92_fits (by decide) (by decide) (r := 3)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`92`*, the statement of `classical_stable_pi_92_lwx`. -/
theorem stableStem_92 (h : HasOddPart (StableStem 92) (ZMod 3 × ZMod 3))
    (H : table92.Hypotheses (TwoPrimaryStem 92)) :
    Nonempty (StableStem 92 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × (ZMod 3 × ZMod 3)) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_92 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 3)
    (A := ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc)⟩

/-! ## The stem 97 -/

/-- The lists for the stem $`97`. All are lines of the table. -/
def table97 : TopCellTable where
  stem := 97
  rows := [(7, .permanent), (7, .supports 2), (8, .supports 2), (9, .permanent), (9, .permanent),
    (10, .hit 2), (10, .supports 3), (11, .hit 2), (11, .supports 3), (12, .hit 3),
    (12, .permanent), (12, .supports 2), (13, .hit 3), (13, .permanent), (13, .supports 2),
    (14, .hit 2), (14, .supports 3), (15, .hit 2), (15, .supports 3), (16, .hit 2), (17, .hit 6),
    (19, .supports 2), (20, .hit 2), (20, .supports 3), (22, .supports 2), (23, .hit 2),
    (23, .supports 4), (26, .hit 2), (26, .hit 4), (27, .hit 2), (28, .hit 2), (29, .hit 4),
    (29, .supports 2), (30, .supports 2), (31, .supports 2), (32, .supports 4), (35, .supports 3),
    (38, .hit 4), (39, .hit 2), (44, .supports 2), (45, .hit 2), (46, .hit 2), (47, .hit 2),
    (48, .permanent), (49, .permanent)]
  lifts := [7, 9, 12, 13, 48, 49]
  doubles := []

lemma table97_fits : table97.Fits := by decide +kernel

/-- The hypotheses for the stem $`97` do not contradict each other. -/
theorem exists_model_table97 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table97.Hypotheses G) :=
  ⟨_, _, TopCellTable.exists_model
    (cs := [([7], 0), ([9], 0), ([9], 0), ([12], 0), ([13], 0), ([48], 0), ([49], 0)])
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`97`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_97 (H : table97.Hypotheses (TwoPrimaryStem 97)) :
    Nonempty (TwoPrimaryStem 97 ≃+ (Fin 7 → ZMod 2)) :=
  TopCellTable.nonempty_addEquiv_of_nil table97_fits rfl H

/-- *Conditional: the whole stem $`97`*, the statement of `classical_stable_pi_97_lwx`. -/
theorem stableStem_97 (h : HasOddPart (StableStem 97) PUnit)
    (H : table97.Hypotheses (TwoPrimaryStem 97)) :
    Nonempty (StableStem 97 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_97 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 7)
    (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (AddEquiv.prodUnique.trans f)⟩

end AtlasOfSpheres.Conditional
