import AtlasOfSpheres.Theory.Conditional.JSummandModel
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the stems 47, 51, 63, 67, 79, 83, 87 and 95

*Conditional.* The 2-primary parts of seven stems in which the image of $`J` is a second tower, with
the reader of `JSummand.lean`, and the image of $`J` in the stem $`95`. The hypotheses are not
proved in Lean, so nothing here proves a stem.

For each stem $`n` but $`95`:

* `jTable‹n›`: the lists, and `exists_model_jTable‹n›`: the hypotheses do not contradict each other.
* `twoPrimary_stableStem_‹n›`: the 2-primary group.

For the stems $`51`, $`79`, $`83` and $`87`, `stableStem_‹n›` is the whole group, with the odd part
as a hypothesis; the conclusion is the statement of an atlas entry.

For the stem $`95`, `twoPrimary_stableStem_95`: *the 2-primary group is
$`K \oplus \mathbb{Z}/64` with $`|K| = 2^{10}`.* The group $`K` is not known.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
* D. C. Isaksen, G. Wang, Z. Xu, arXiv 2001.04511v3, Lemmas 5.16, 5.46, 5.69, 5.77, 5.78,
  7.38, 7.39 and 7.49, Table 15.
* R. Burklund, D. C. Isaksen, Z. Xu, _Classical stable homotopy groups of spheres via
  $`\mathbb{F}_2`-synthetic methods_, Theorem 2.17.
* J. F. Adams, _On the groups $`J(X)`, IV_, Theorems 1.5 and 1.6.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-! ## The stem 47 -/

/-- The lists for the stem $`47`. All lines are lines of the table. -/
def jTable47 : JTable where
  stem := 47
  rows := [(5, .permanent), (6, .hit 2), (7, .hit 2), (8, .permanent), (8, .permanent),
    (10, .permanent), (13, .permanent), (13, .supports 2), (14, .supports 2), (15, .supports 2),
    (16, .supports 2), (16, .supports 4), (17, .hit 2), (17, .supports 2), (18, .hit 2),
    (18, .supports 3), (19, .supports 3), (20, .permanent), (21, .hit 4), (21, .permanent),
    (22, .permanent), (23, .permanent), (24, .permanent)]
  lifts := [5, 8, 13, 24]
  doubles := [(10, 3)]
  start := 20
  length := 5

lemma jTable47_fits : jTable47.Fits := by decide +kernel

/-- The hypotheses for the stem $`47` do not contradict each other. -/
theorem exists_model_jTable47 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable47.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([10, 13], 0), ([5], 0), ([8], 0), ([8], 0), ([20, 21, 22, 23, 24], 0)])
    (j := 4)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`47`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_47 (H : jTable47.Hypotheses (TwoPrimaryStem 47)) :
    Nonempty (TwoPrimaryStem 47 ≃+ ((Fin 3 → ZMod 2) × ZMod 4) × ZMod 32) :=
  JTable.nonempty_addEquiv jTable47_fits (by decide +kernel) (by decide) (r := 3)
    (by decide +kernel) H

/-! ## The stem 51 -/

/-- The lists for the stem $`51`. All lines are lines of the table. -/
def jTable51 : JTable where
  stem := 51
  rows := [(5, .permanent), (6, .permanent), (7, .hit 2), (8, .permanent), (9, .permanent),
    (12, .supports 4), (15, .supports 2), (16, .supports 2), (17, .hit 3), (25, .permanent),
    (26, .permanent), (27, .permanent)]
  lifts := [8, 9, 27]
  doubles := [(5, 1), (6, 3)]
  start := 25
  length := 3

lemma jTable51_fits : jTable51.Fits := by decide +kernel

/-- The hypotheses for the stem $`51` do not contradict each other. -/
theorem exists_model_jTable51 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable51.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([5, 6, 9], 0), ([8], 0), ([25, 26, 27], 0)])
    (j := 2)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`51`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_51 (H : jTable51.Hypotheses (TwoPrimaryStem 51)) :
    Nonempty (TwoPrimaryStem 51 ≃+ ((Fin 1 → ZMod 2) × ZMod 8) × ZMod 8) :=
  JTable.nonempty_addEquiv jTable51_fits (by decide +kernel) (by decide) (r := 1)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`51`*, the statement of `classical_stable_pi_51_iwx`. -/
theorem stableStem_51 (h : HasOddPart (StableStem 51) (ZMod 3))
    (H : jTable51.Hypotheses (TwoPrimaryStem 51)) :
    Nonempty (StableStem 51 ≃+ ZMod 2 × ZMod 8 × ZMod 8 × ZMod 3) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_51 H)
  let f : (Fin 1 → ZMod 2) ≃+ ZMod 2 := AddEquiv.piUnique _
  let g : ((ZMod 2 × ZMod 8) × ZMod 8) × ZMod 3 ≃+ ZMod 2 × ZMod 8 × ZMod 8 × ZMod 3 :=
    AddEquiv.prodAssoc.trans AddEquiv.prodAssoc
  exact ⟨e.trans ((((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).prodCongr
    (AddEquiv.refl _)).trans g)⟩

/-! ## The stem 63 -/

/-- The lists for the stem $`63`. All lines are lines of the table. -/
def jTable63 : JTable where
  stem := 63
  rows := [(1, .supports 2), (2, .supports 2), (3, .permanent), (3, .supports 2), (4, .supports 2),
    (5, .supports 2), (6, .permanent), (6, .supports 2), (7, .permanent), (7, .supports 2),
    (7, .supports 4), (8, .hit 2), (8, .supports 3), (9, .hit 2), (9, .permanent),
    (9, .supports 3), (10, .supports 2), (10, .supports 3), (11, .supports 3), (11, .supports 4),
    (11, .supports 5), (12, .supports 3), (13, .supports 3), (14, .supports 3), (15, .supports 3),
    (15, .supports 4), (16, .hit 2), (16, .supports 3), (17, .supports 3), (18, .hit 4),
    (18, .supports 3), (19, .supports 4), (20, .supports 4), (21, .hit 4), (21, .supports 4),
    (22, .supports 4), (23, .supports 5), (24, .supports 3), (24, .supports 5), (25, .hit 2),
    (25, .supports 5), (26, .hit 2), (26, .permanent), (27, .permanent), (28, .permanent),
    (29, .hit 4), (29, .permanent), (30, .permanent), (31, .permanent), (32, .permanent)]
  lifts := [3, 7, 9, 32]
  doubles := [(6, 3)]
  start := 26
  length := 7

lemma jTable63_fits : jTable63.Fits := by decide +kernel

/-- The hypotheses for the stem $`63` do not contradict each other. -/
theorem exists_model_jTable63 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable63.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([6, 9], 0), ([3], 0), ([7], 0), ([26, 27, 28, 29, 30, 31, 32], 0)])
    (j := 3)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`63`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_63 (H : jTable63.Hypotheses (TwoPrimaryStem 63)) :
    Nonempty (TwoPrimaryStem 63 ≃+ ((Fin 2 → ZMod 2) × ZMod 4) × ZMod 128) :=
  JTable.nonempty_addEquiv jTable63_fits (by decide +kernel) (by decide) (r := 2)
    (by decide +kernel) H

/-! ## The stem 67 -/

/-- The lists for the stem $`67`.
That a class in the filtration $`5` is permanent is from print; all other
lines are lines of the table. -/
def jTable67 : JTable where
  stem := 67
  rows := [(5, .permanent), (5, .supports 2), (6, .permanent), (6, .permanent), (7, .hit 3),
    (8, .permanent), (9, .hit 4), (9, .supports 3), (10, .hit 2), (11, .hit 2), (11, .permanent),
    (12, .hit 2), (14, .hit 3), (14, .hit 7), (15, .hit 2), (16, .hit 2), (17, .hit 5),
    (20, .supports 4), (23, .supports 2), (24, .supports 2), (25, .hit 3), (33, .permanent),
    (34, .permanent), (35, .permanent)]
  lifts := [6, 8, 11, 35]
  doubles := [(5, 1)]
  start := 33
  length := 3

lemma jTable67_fits : jTable67.Fits := by decide +kernel

/-- The hypotheses for the stem $`67` do not contradict each other. -/
theorem exists_model_jTable67 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable67.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([5, 6], 0), ([6], 0), ([8], 0), ([11], 0), ([33, 34, 35], 0)])
    (j := 4)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`67`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_67 (H : jTable67.Hypotheses (TwoPrimaryStem 67)) :
    Nonempty (TwoPrimaryStem 67 ≃+ ((Fin 3 → ZMod 2) × ZMod 4) × ZMod 8) :=
  JTable.nonempty_addEquiv jTable67_fits (by decide +kernel) (by decide) (r := 3)
    (by decide +kernel) H

/-! ## The stem 79 -/

/-- The lists for the stem $`79`.
The lines (5, supports 3) and (9, hit 4) are from print; all other lines are
lines of the table. -/
def jTable79 : JTable where
  stem := 79
  rows := [(3, .permanent), (5, .supports 3), (6, .hit 2), (7, .hit 2), (7, .permanent),
    (8, .permanent), (8, .permanent), (9, .hit 4), (10, .permanent), (11, .permanent),
    (13, .permanent), (14, .permanent), (15, .hit 2), (16, .supports 2), (17, .hit 3),
    (17, .hit 3), (17, .supports 2), (18, .hit 2), (18, .supports 2), (19, .hit 2),
    (19, .supports 4), (20, .supports 4), (23, .supports 4), (24, .hit 2), (26, .hit 4),
    (29, .hit 4), (29, .supports 2), (30, .supports 2), (31, .supports 2), (32, .supports 2),
    (32, .supports 4), (33, .hit 2), (33, .supports 2), (34, .hit 2), (34, .supports 3),
    (35, .supports 3), (36, .permanent), (37, .hit 4), (37, .permanent), (38, .permanent),
    (39, .permanent), (40, .permanent)]
  lifts := [3, 8, 10, 11, 13, 14, 40]
  doubles := [(7, 1)]
  start := 36
  length := 5

lemma jTable79_fits : jTable79.Fits := by decide +kernel

/-- The hypotheses for the stem $`79` do not contradict each other. -/
theorem exists_model_jTable79 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable79.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([7, 8], 0), ([3], 0), ([8], 0), ([10], 0), ([11], 0), ([13], 0),
      ([14], 0), ([36, 37, 38, 39, 40], 0)])
    (j := 7)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`79`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_79 (H : jTable79.Hypotheses (TwoPrimaryStem 79)) :
    Nonempty (TwoPrimaryStem 79 ≃+ ((Fin 6 → ZMod 2) × ZMod 4) × ZMod 32) :=
  JTable.nonempty_addEquiv jTable79_fits (by decide +kernel) (by decide) (r := 6)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`79`*, the statement of `iwx_stable_stems_20_90.k79`. -/
theorem stableStem_79 (h : HasOddPart (StableStem 79) (ZMod 3 × ZMod 25 × ZMod 11 × ZMod 41))
    (H : jTable79.Hypotheses (TwoPrimaryStem 79)) :
    Nonempty (StableStem 79 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 ×
      ZMod 32 × ZMod 3 × ZMod 25 × ZMod 11 × ZMod 41) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_79 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 6)
    (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans ((((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc).prodCongr (AddEquiv.refl _) |>.trans (AddEquiv.prodAssoc.trans
      ((AddEquiv.refl _).prodCongr AddEquiv.prodAssoc)))⟩

/-! ## The stem 83 -/

/-- The lists for the stem $`83`.
That the class in the filtration $`5` is permanent is from print; all other
lines are lines of the table. -/
def jTable83 : JTable where
  stem := 83
  rows := [(5, .permanent), (5, .supports 2), (6, .permanent), (7, .hit 3), (7, .permanent),
    (10, .permanent), (11, .permanent), (13, .permanent), (15, .supports 2), (16, .supports 2),
    (16, .supports 3), (17, .hit 2), (17, .supports 3), (18, .hit 2), (19, .hit 2),
    (19, .supports 4), (20, .hit 2), (22, .hit 3), (22, .hit 4), (23, .hit 2), (24, .hit 2),
    (25, .hit 4), (28, .supports 4), (31, .supports 2), (32, .supports 2), (33, .hit 3),
    (41, .permanent), (42, .permanent), (43, .permanent)]
  lifts := [7, 10, 11, 13, 43]
  doubles := [(5, 1), (6, 1)]
  start := 41
  length := 3

lemma jTable83_fits : jTable83.Fits := by decide +kernel

/-- The hypotheses for the stem $`83` do not contradict each other. -/
theorem exists_model_jTable83 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable83.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([5, 6, 7], 0), ([10], 0), ([11], 0), ([13], 0), ([41, 42, 43], 0)])
    (j := 4)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`83`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_83 (H : jTable83.Hypotheses (TwoPrimaryStem 83)) :
    Nonempty (TwoPrimaryStem 83 ≃+ ((Fin 3 → ZMod 2) × ZMod 8) × ZMod 8) :=
  JTable.nonempty_addEquiv jTable83_fits (by decide +kernel) (by decide) (r := 3)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`83`*, the statement of `classical_stable_pi_83_bix`. -/
theorem stableStem_83 (h : HasOddPart (StableStem 83) (ZMod 5 × ZMod 9 × ZMod 49 × ZMod 43))
    (H : jTable83.Hypotheses (TwoPrimaryStem 83)) :
    Nonempty (StableStem 83 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 8 × ZMod 8) × ZMod 5 × ZMod 9 ×
      ZMod 49 × ZMod 43) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_83 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 3) (A := ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans ((((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc).prodCongr (AddEquiv.refl _) |>.trans AddEquiv.prodAssoc)⟩

/-! ## The stem 87 -/

/-- The lists for the stem $`87`.
The lines (5, permanent), (7, permanent) and (10, supports 6) are from print,
and so is the double of the class in the filtration $`7`; all other lines are lines of the table. -/
def jTable87 : JTable where
  stem := 87
  rows := [(5, .permanent), (6, .permanent), (7, .permanent), (9, .permanent), (10, .supports 6),
    (11, .hit 2), (12, .permanent), (13, .permanent), (13, .supports 3), (15, .permanent),
    (15, .supports 2), (17, .supports 2), (18, .hit 2), (18, .hit 6), (19, .hit 2),
    (20, .supports 2), (21, .hit 3), (21, .hit 3), (21, .supports 2), (22, .hit 2),
    (22, .supports 2), (23, .hit 2), (23, .supports 4), (24, .supports 4), (27, .supports 4),
    (28, .hit 2), (30, .hit 4), (33, .hit 4), (36, .supports 4), (37, .hit 2), (38, .hit 2),
    (39, .supports 2), (40, .supports 2), (41, .hit 4), (41, .permanent), (42, .permanent),
    (43, .permanent), (44, .permanent)]
  lifts := [5, 6, 9, 12, 13, 15, 44]
  doubles := [(7, 2)]
  start := 41
  length := 4

lemma jTable87_fits : jTable87.Fits := by decide +kernel

/-- The hypotheses for the stem $`87` do not contradict each other. -/
theorem exists_model_jTable87 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable87.Hypotheses G) :=
  ⟨_, _, JTable.exists_model
    (cs := [([7, 9], 0), ([5], 0), ([6], 0), ([12], 0), ([13], 0), ([15], 0),
      ([41, 42, 43, 44], 0)])
    (j := 6)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }⟩

/-- *Conditional*: the 2-primary stem $`87`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_87 (H : jTable87.Hypotheses (TwoPrimaryStem 87)) :
    Nonempty (TwoPrimaryStem 87 ≃+ ((Fin 5 → ZMod 2) × ZMod 4) × ZMod 16) :=
  JTable.nonempty_addEquiv jTable87_fits (by decide +kernel) (by decide) (r := 5)
    (by decide +kernel) H

/-- *Conditional: the whole stem $`87`*, the statement of `classical_stable_pi_87_iwx_2023`. -/
theorem stableStem_87 (h : HasOddPart (StableStem 87) (ZMod 3 × ZMod 5 × ZMod 23))
    (H : jTable87.Hypotheses (TwoPrimaryStem 87)) :
    Nonempty (StableStem 87 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 ×
      ZMod 16 × ZMod 3 × ZMod 5 × ZMod 23) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_87 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 5) (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans ((((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc).prodCongr (AddEquiv.refl _) |>.trans (AddEquiv.prodAssoc.trans
      ((AddEquiv.refl _).prodCongr AddEquiv.prodAssoc)))⟩

/-! ## The stem 95 -/

/-- The lists for the stem $`95`. That the open classes in the filtrations $`5` and $`9` are
permanent is ours, and so is that nothing else is hit; all other lines are lines of the table. The
list `doubles` is that of the model. -/
def jTable95 : JTable where
  stem := 95
  rows := [(5, .permanent), (5, .permanent), (6, .permanent), (7, .permanent), (7, .supports 2),
    (8, .supports 2), (8, .supports 2), (9, .permanent), (9, .supports 2), (10, .supports 2),
    (10, .supports 4), (11, .permanent), (11, .permanent), (13, .hit 4), (14, .hit 2),
    (15, .hit 2), (16, .permanent), (16, .permanent), (16, .supports 4), (18, .supports 2),
    (19, .permanent), (19, .supports 2), (21, .supports 2), (21, .supports 2), (22, .hit 2),
    (22, .hit 4), (22, .supports 2), (23, .hit 2), (23, .supports 2), (24, .supports 2),
    (24, .supports 2), (25, .hit 3), (25, .hit 3), (25, .supports 2), (25, .supports 2),
    (26, .hit 2), (26, .supports 2), (26, .supports 2), (27, .hit 2), (27, .supports 2),
    (27, .supports 4), (28, .supports 2), (28, .supports 4), (29, .supports 2), (30, .supports 2),
    (31, .supports 2), (31, .supports 4), (32, .hit 2), (32, .supports 2), (33, .supports 2),
    (34, .hit 4), (34, .supports 2), (35, .supports 2), (36, .supports 3), (37, .hit 4),
    (37, .supports 3), (38, .supports 3), (39, .supports 3), (40, .supports 3), (40, .supports 4),
    (41, .hit 2), (41, .supports 4), (42, .hit 2), (42, .supports 4), (43, .permanent),
    (44, .permanent), (45, .hit 4), (45, .permanent), (46, .permanent), (47, .permanent),
    (48, .permanent)]
  lifts := [11, 16, 19, 48]
  doubles := [(5, 1)]
  start := 43
  length := 6

/-- The hypotheses for the stem $`95` do not contradict each other. -/
theorem exists_model_jTable95 :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (jTable95.Splitting G) :=
  ⟨_, _, (JTable.exists_model
    (cs := [([5, 6], 0), ([5], 0), ([7], 0), ([9, 11], 0), ([11], 0), ([16], 0), ([16], 0),
      ([19], 0), ([43, 44, 45, 46, 47, 48], 0)])
    (j := 8)
    { ok := by decide +kernel
      alive := by decide +kernel
      late := by decide +kernel
      perm := by decide +kernel
      split := by decide +kernel
      coord := by decide +kernel
      source := by decide +kernel
      target := by decide +kernel
      image := by decide +kernel
      below_start := by decide +kernel }).map (·.toSplitting)⟩

/-- *Conditional*: the 2-primary stem $`95` is $`K \oplus \mathbb{Z}/64` with $`|K| = 2^{10}` and
$`|2K| \leq 2^5`, if the hypotheses hold. So its order is $`2^{16}`. -/
theorem twoPrimary_stableStem_95 (H : jTable95.Splitting (TwoPrimaryStem 95)) :
    ∃ (K : Type) (_ : AddCommGroup K), Nonempty (TwoPrimaryStem 95 ≃+ K × ZMod 64) ∧
      Nat.card K = 2 ^ 10 ∧ Nat.card (multiples K 2) ≤ 2 ^ 5 :=
  JTable.exists_addEquiv (T := jTable95) (by decide +kernel) (n := 10) (m := 5)
    (by decide +kernel) (by decide +kernel) H

end AtlasOfSpheres.Conditional
