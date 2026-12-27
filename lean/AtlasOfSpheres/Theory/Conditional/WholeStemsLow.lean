import AtlasOfSpheres.Theory.Conditional.CompleteStems
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the whole stems with complete rows

*Conditional.* The 65 stems whose 2-primary group `CompleteStems.lean` gives, now with their odd
parts: the stems $`1` to $`62` without $`23`, $`45`, $`47` and $`51`, and $`64`, $`65`, $`75`,
$`76`, $`84`, $`88` and $`89`. The hypotheses are not proved in Lean, so nothing here proves a stem.

* `stableStem_‹n›`: the whole group. The conclusion is, word for word, the statement of an atlas
  entry, which the docstring names. The hypotheses are the rows of the stem
  (`StemTable.MapHypotheses`) and its odd part (`HasOddPart`).
* `nonempty_of_twoPrimary`, `nonempty_of_twoPrimary_tower`: the two steps that all proofs use.

The groups of these stems are in print: up to the stem $`19` by Toda, most of the others in the
table of Isaksen, Wang and Xu. Lean adds only that the parts fit together.

## References

* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed.: Theorems 1.1.13
  and 1.1.14, Tables A3.4 and A3.5, for the odd parts.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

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

/-! ## The stems -/

/-- *Conditional: the whole stem $`1`*, the statement of `toda_stable_stems.k1`. -/
theorem stableStem_1 (h : HasOddPart (StableStem 1) Unit)
    (H : stem1.MapHypotheses (TwoPrimaryStem 1)) :
    Nonempty (StableStem 1 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem1 H)) g

/-- *Conditional: the whole stem $`2`*, the statement of `toda_stable_stems.k2`. -/
theorem stableStem_2 (h : HasOddPart (StableStem 2) Unit)
    (H : stem2.MapHypotheses (TwoPrimaryStem 2)) :
    Nonempty (StableStem 2 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem2 H)) g

/-- *Conditional: the whole stem $`3`*, the statement of `toda_stable_stems.k3`. -/
theorem stableStem_3 (h : HasOddPart (StableStem 3) (ZMod 3))
    (H : stem3.MapHypotheses (TwoPrimaryStem 3)) :
    Nonempty (StableStem 3 ≃+ ZMod 24) := by
  let g : (Unit × ZMod 8) × ZMod 3 ≃+ ZMod 8 × ZMod 3 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem3 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 3) (by decide)).symm.toAddEquiv))

/-- *Conditional: the whole stem $`4`*, the statement of `toda_stable_stems.k4`. -/
theorem stableStem_4 (h : HasOddPart (StableStem 4) Unit)
    (H : stem4.MapHypotheses (TwoPrimaryStem 4)) :
    Nonempty (StableStem 4 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem4 H)) g

/-- *Conditional: the whole stem $`5`*, the statement of `toda_stable_stems.k5`. -/
theorem stableStem_5 (h : HasOddPart (StableStem 5) Unit)
    (H : stem5.MapHypotheses (TwoPrimaryStem 5)) :
    Nonempty (StableStem 5 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem5 H)) g

/-- *Conditional: the whole stem $`6`*, the statement of `toda_stable_stems.k6`. -/
theorem stableStem_6 (h : HasOddPart (StableStem 6) Unit)
    (H : stem6.MapHypotheses (TwoPrimaryStem 6)) :
    Nonempty (StableStem 6 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem6 H)) g

/-- *Conditional: the whole stem $`7`*, the statement of `toda_stable_stems.k7`. -/
theorem stableStem_7 (h : HasOddPart (StableStem 7) (ZMod 15))
    (H : stem7.MapHypotheses (TwoPrimaryStem 7)) :
    Nonempty (StableStem 7 ≃+ ZMod 240) := by
  let g : (Unit × ZMod 16) × ZMod 15 ≃+ ZMod 16 × ZMod 15 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem7 H))
    (g.trans ((ZMod.chineseRemainder (m := 16) (n := 15) (by decide)).symm.toAddEquiv))

/-- *Conditional: the whole stem $`8`*, the statement of `toda_stable_stems.k8`. -/
theorem stableStem_8 (h : HasOddPart (StableStem 8) Unit)
    (H : stem8.MapHypotheses (TwoPrimaryStem 8)) :
    Nonempty (StableStem 8 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem8 H)) g

/-- *Conditional: the whole stem $`9`*, the statement of `toda_stable_stems.k9`. -/
theorem stableStem_9 (h : HasOddPart (StableStem 9) Unit)
    (H : stem9.MapHypotheses (TwoPrimaryStem 9)) :
    Nonempty (StableStem 9 ≃+ ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × ZMod 2) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2)
      invFun x := ((x.1, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem9 H)) g

/-- *Conditional: the whole stem $`10`*, the statement of `toda_stable_stems.k10`. -/
theorem stableStem_10 (h : HasOddPart (StableStem 10) (ZMod 3))
    (H : stem10.MapHypotheses (TwoPrimaryStem 10)) :
    Nonempty (StableStem 10 ≃+ ZMod 6) := by
  let g : ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod 3 :=
    { toFun x := (x.1, x.2)
      invFun x := (x.1, x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem10 H))
    (g.trans ((ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).symm.toAddEquiv))

/-- *Conditional: the whole stem $`11`*, the statement of `toda_stable_stems.k11`. -/
theorem stableStem_11 (h : HasOddPart (StableStem 11) (ZMod 63))
    (H : stem11.MapHypotheses (TwoPrimaryStem 11)) :
    Nonempty (StableStem 11 ≃+ ZMod 504) := by
  let g : (Unit × ZMod 8) × ZMod 63 ≃+ ZMod 8 × ZMod 63 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem11 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 63) (by decide)).symm.toAddEquiv))

/-- *Conditional: the whole stem $`12`*, the statement of `toda_stable_stems.k12`. -/
theorem stableStem_12 (h : HasOddPart (StableStem 12) Unit)
    (H : stem12.MapHypotheses (TwoPrimaryStem 12)) :
    Nonempty (StableStem 12 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem12 H)) g

/-- *Conditional: the whole stem $`13`*, the statement of `toda_stable_stems.k13`. -/
theorem stableStem_13 (h : HasOddPart (StableStem 13) (ZMod 3))
    (H : stem13.MapHypotheses (TwoPrimaryStem 13)) :
    Nonempty (StableStem 13 ≃+ ZMod 3) := by
  let g : Unit × ZMod 3 ≃+ ZMod 3 :=
    { toFun x := x.2
      invFun x := ((), x)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem13 H)) g

/-- *Conditional: the whole stem $`14`*, the statement of `toda_stable_stems.k14`. -/
theorem stableStem_14 (h : HasOddPart (StableStem 14) Unit)
    (H : stem14.MapHypotheses (TwoPrimaryStem 14)) :
    Nonempty (StableStem 14 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem14 H)) g

/-- *Conditional: the whole stem $`15`*, the statement of `toda_stable_stems.k15`. -/
theorem stableStem_15 (h : HasOddPart (StableStem 15) (ZMod 15))
    (H : stem15.MapHypotheses (TwoPrimaryStem 15)) :
    Nonempty (StableStem 15 ≃+ ZMod 480 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 32) × ZMod 15 ≃+ (ZMod 32 × ZMod 15) × ZMod 2 :=
    { toFun x := ((x.1.2, x.2), x.1.1)
      invFun x := ((x.2, x.1.1), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem15 H))
    (g.trans ((ZMod.chineseRemainder (m := 32) (n := 15) (by decide)).symm.toAddEquiv.prodCongr
      (AddEquiv.refl _)))

/-- *Conditional: the whole stem $`16`*, the statement of `toda_stable_stems.k16`. -/
theorem stableStem_16 (h : HasOddPart (StableStem 16) Unit)
    (H : stem16.MapHypotheses (TwoPrimaryStem 16)) :
    Nonempty (StableStem 16 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem16 H)) g

/-- *Conditional: the whole stem $`17`*, the statement of `toda_stable_stems.k17`. -/
theorem stableStem_17 (h : HasOddPart (StableStem 17) Unit)
    (H : stem17.MapHypotheses (TwoPrimaryStem 17)) :
    Nonempty (StableStem 17 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      invFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem17 H)) g

/-- *Conditional: the whole stem $`18`*, the statement of `toda_stable_stems.k18`. -/
theorem stableStem_18 (h : HasOddPart (StableStem 18) Unit)
    (H : stem18.MapHypotheses (TwoPrimaryStem 18)) :
    Nonempty (StableStem 18 ≃+ ZMod 8 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 8) × Unit ≃+ ZMod 8 × ZMod 2 :=
    { toFun x := (x.1.2, x.1.1)
      invFun x := ((x.2, x.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem18 H)) g

/-- *Conditional: the whole stem $`19`*, the statement of `toda_stable_stems.k19`. -/
theorem stableStem_19 (h : HasOddPart (StableStem 19) (ZMod 33))
    (H : stem19.MapHypotheses (TwoPrimaryStem 19)) :
    Nonempty (StableStem 19 ≃+ ZMod 264 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 8) × ZMod 33 ≃+ (ZMod 8 × ZMod 33) × ZMod 2 :=
    { toFun x := ((x.1.2, x.2), x.1.1)
      invFun x := ((x.2, x.1.1), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem19 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 33) (by decide)).symm.toAddEquiv.prodCongr
      (AddEquiv.refl _)))

/-- *Conditional: the whole stem $`20`*, the statement of `iwx_stable_stems_20_21.k20`. -/
theorem stableStem_20 (h : HasOddPart (StableStem 20) (ZMod 3))
    (H : stem20.MapHypotheses (TwoPrimaryStem 20)) :
    Nonempty (StableStem 20 ≃+ ZMod 24) := by
  let g : (Unit × ZMod 8) × ZMod 3 ≃+ ZMod 8 × ZMod 3 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem20 H))
    (g.trans ((ZMod.chineseRemainder (m := 8) (n := 3) (by decide)).symm.toAddEquiv))

/-- *Conditional: the whole stem $`21`*, the statement of `iwx_stable_stems_20_21.k21`. -/
theorem stableStem_21 (h : HasOddPart (StableStem 21) Unit)
    (H : stem21.MapHypotheses (TwoPrimaryStem 21)) :
    Nonempty (StableStem 21 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem21 H)) g

/-- *Conditional: the whole stem $`22`*, the statement of `iwx_stable_stems_20_90.k22`. -/
theorem stableStem_22 (h : HasOddPart (StableStem 22) Unit)
    (H : stem22.MapHypotheses (TwoPrimaryStem 22)) :
    Nonempty (StableStem 22 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem22 H)) g

/-- *Conditional: the whole stem $`24`*, the statement of `iwx_stable_stems_20_90.k24`. -/
theorem stableStem_24 (h : HasOddPart (StableStem 24) Unit)
    (H : stem24.MapHypotheses (TwoPrimaryStem 24)) :
    Nonempty (StableStem 24 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem24 H)) g

/-- *Conditional: the whole stem $`25`*, the statement of `iwx_stable_stems_20_90.k25`. -/
theorem stableStem_25 (h : HasOddPart (StableStem 25) Unit)
    (H : stem25.MapHypotheses (TwoPrimaryStem 25)) :
    Nonempty (StableStem 25 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem25 H)) g

/-- *Conditional: the whole stem $`26`*, the statement of `iwx_stable_stems_20_90.k26`. -/
theorem stableStem_26 (h : HasOddPart (StableStem 26) (ZMod 3))
    (H : stem26.MapHypotheses (TwoPrimaryStem 26)) :
    Nonempty (StableStem 26 ≃+ ZMod 2 × ZMod 3 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ ZMod 2 × (ZMod 3 × ZMod 2) :=
    { toFun x := (x.1.1, x.2, x.1.2)
      invFun x := ((x.1, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem26 H)) g

/-- *Conditional: the whole stem $`27`*, the statement of `iwx_stable_stems_20_90.k27`. -/
theorem stableStem_27 (h : HasOddPart (StableStem 27) (ZMod 3))
    (H : stem27.MapHypotheses (TwoPrimaryStem 27)) :
    Nonempty (StableStem 27 ≃+ ZMod 8 × ZMod 3) := by
  let g : (Unit × ZMod 8) × ZMod 3 ≃+ ZMod 8 × ZMod 3 :=
    { toFun x := (x.1.2, x.2)
      invFun x := (((), x.1), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem27 H)) g

/-- *Conditional: the whole stem $`28`*, the statement of `iwx_stable_stems_20_90.k28`. -/
theorem stableStem_28 (h : HasOddPart (StableStem 28) Unit)
    (H : stem28.MapHypotheses (TwoPrimaryStem 28)) :
    Nonempty (StableStem 28 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem28 H)) g

/-- *Conditional: the whole stem $`29`*, the statement of `iwx_stable_stems_20_90.k29`. -/
theorem stableStem_29 (h : HasOddPart (StableStem 29) (ZMod 3))
    (H : stem29.MapHypotheses (TwoPrimaryStem 29)) :
    Nonempty (StableStem 29 ≃+ ZMod 3) := by
  let g : Unit × ZMod 3 ≃+ ZMod 3 :=
    { toFun x := x.2
      invFun x := ((), x)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem29 H)) g

/-- *Conditional: the whole stem $`30`*, the statement of `iwx_stable_stems_20_90.k30`. -/
theorem stableStem_30 (h : HasOddPart (StableStem 30) (ZMod 3))
    (H : stem30.MapHypotheses (TwoPrimaryStem 30)) :
    Nonempty (StableStem 30 ≃+ ZMod 2 × ZMod 3) := by
  let g : ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod 3 :=
    { toFun x := (x.1, x.2)
      invFun x := (x.1, x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem30 H)) g

/-- *Conditional: the whole stem $`31`*, the statement of `iwx_stable_stems_20_90.k31`. -/
theorem stableStem_31 (h : HasOddPart (StableStem 31) (ZMod 3 × ZMod 5 × ZMod 17))
    (H : stem31.MapHypotheses (TwoPrimaryStem 31)) :
    Nonempty (StableStem 31 ≃+ (ZMod 2 × ZMod 2) × ZMod 64 × ZMod 3 × ZMod 5 × ZMod 17) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 64) × (ZMod 3 × ZMod 5 × ZMod 17) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 64 × (ZMod 3 × (ZMod 5 × ZMod 17))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2.1, x.2.2.1, x.2.2.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), (x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem31 H)) g

/-- *Conditional: the whole stem $`32`*, the statement of `iwx_stable_stems_20_90.k32`. -/
theorem stableStem_32 (h : HasOddPart (StableStem 32) Unit)
    (H : stem32.MapHypotheses (TwoPrimaryStem 32)) :
    Nonempty (StableStem 32 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ (ZMod 2 × (ZMod 2 × ZMod 2)) × ZMod 2 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem32 H)) g

/-- *Conditional: the whole stem $`33`*, the statement of `iwx_stable_stems_20_90.k33`. -/
theorem stableStem_33 (h : HasOddPart (StableStem 33) Unit)
    (H : stem33.MapHypotheses (TwoPrimaryStem 33)) :
    Nonempty (StableStem 33 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2.1, x.1.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem33 H)) g

/-- *Conditional: the whole stem $`34`*, the statement of `iwx_stable_stems_20_90.k34`. -/
theorem stableStem_34 (h : HasOddPart (StableStem 34) Unit)
    (H : stem34.MapHypotheses (TwoPrimaryStem 34)) :
    Nonempty (StableStem 34 ≃+ ZMod 4 × (ZMod 2 × ZMod 2) × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+ ZMod 4 × ((ZMod 2 × ZMod 2) × ZMod 2) :=
    { toFun x := (x.1.2, (x.1.1.1, x.1.1.2.1), x.1.1.2.2)
      invFun x := (((x.2.1.1, x.2.1.2, x.2.2), x.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem34 H)) g

/-- *Conditional: the whole stem $`35`*, the statement of `iwx_stable_stems_20_90.k35`. -/
theorem stableStem_35 (h : HasOddPart (StableStem 35) (ZMod 27 × ZMod 7 × ZMod 19))
    (H : stem35.MapHypotheses (TwoPrimaryStem 35)) :
    Nonempty (StableStem 35 ≃+ (ZMod 2 × ZMod 2) × ZMod 8 × ZMod 27 × ZMod 7 × ZMod 19) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 8) × (ZMod 27 × ZMod 7 × ZMod 19) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 8 × (ZMod 27 × (ZMod 7 × ZMod 19))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2.1, x.2.2.1, x.2.2.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), (x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem35 H)) g

/-- *Conditional: the whole stem $`36`*, the statement of `iwx_stable_stems_20_90.k36`. -/
theorem stableStem_36 (h : HasOddPart (StableStem 36) (ZMod 3))
    (H : stem36.MapHypotheses (TwoPrimaryStem 36)) :
    Nonempty (StableStem 36 ≃+ ZMod 2 × ZMod 3) := by
  let g : ZMod 2 × ZMod 3 ≃+ ZMod 2 × ZMod 3 :=
    { toFun x := (x.1, x.2)
      invFun x := (x.1, x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem36 H)) g

/-- *Conditional: the whole stem $`37`*, the statement of `iwx_stable_stems_20_90.k37`. -/
theorem stableStem_37 (h : HasOddPart (StableStem 37) (ZMod 3))
    (H : stem37.MapHypotheses (TwoPrimaryStem 37)) :
    Nonempty (StableStem 37 ≃+ (ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × ZMod 2) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2), x.2)
      invFun x := ((x.1.1, x.1.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem37 H)) g

/-- *Conditional: the whole stem $`38`*, the statement of `iwx_stable_stems_20_90.k38`. -/
theorem stableStem_38 (h : HasOddPart (StableStem 38) (ZMod 3 × ZMod 5))
    (H : stem38.MapHypotheses (TwoPrimaryStem 38)) :
    Nonempty (StableStem 38 ≃+ ZMod 2 × ZMod 4 × ZMod 3 × ZMod 5) := by
  let g : (ZMod 2 × ZMod 4) × (ZMod 3 × ZMod 5) ≃+ ZMod 2 × (ZMod 4 × (ZMod 3 × ZMod 5)) :=
    { toFun x := (x.1.1, x.1.2, x.2.1, x.2.2)
      invFun x := ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem38 H)) g

/-- *Conditional: the whole stem $`39`*, the statement of `iwx_stable_stems_20_90.k39`. -/
theorem stableStem_39 (h : HasOddPart (StableStem 39) (ZMod 3 × ZMod 3 × ZMod 25 × ZMod 11))
    (H : stem39.MapHypotheses (TwoPrimaryStem 39)) :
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
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem39 H)) g

/-- *Conditional: the whole stem $`40`*, the statement of `iwx_stable_stems_20_90.k40`. -/
theorem stableStem_40 (h : HasOddPart (StableStem 40) (ZMod 3))
    (H : stem40.MapHypotheses (TwoPrimaryStem 40)) :
    Nonempty (StableStem 40 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 3 × ZMod
      2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × (ZMod 4 × (ZMod 3 × ZMod 2)) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1), x.1.2, x.2, x.1.1.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.2.2), x.2.1), x.2.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem40 H)) g

/-- *Conditional: the whole stem $`41`*, the statement of `iwx_stable_stems_20_90.k41`. -/
theorem stableStem_41 (h : HasOddPart (StableStem 41) Unit)
    (H : stem41.MapHypotheses (TwoPrimaryStem 41)) :
    Nonempty (StableStem 41 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2.1, x.1.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem41 H)) g

/-- *Conditional: the whole stem $`42`*, the statement of `iwx_stable_stems_20_90.k42`. -/
theorem stableStem_42 (h : HasOddPart (StableStem 42) (ZMod 3))
    (H : stem42.MapHypotheses (TwoPrimaryStem 42)) :
    Nonempty (StableStem 42 ≃+ ZMod 2 × ZMod 8 × ZMod 3 × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 8) × ZMod 3 ≃+ ZMod 2 × (ZMod 8 × (ZMod 3 × ZMod 2)) :=
    { toFun x := (x.1.1.1, x.1.2, x.2, x.1.1.2)
      invFun x := (((x.1, x.2.2.2), x.2.1), x.2.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem42 H)) g

/-- *Conditional: the whole stem $`43`*, the statement of `iwx_stable_stems_20_90.k43`. -/
theorem stableStem_43 (h : HasOddPart (StableStem 43) (ZMod 3 × ZMod 23))
    (H : stem43.MapHypotheses (TwoPrimaryStem 43)) :
    Nonempty (StableStem 43 ≃+ ZMod 8 × ZMod 3 × ZMod 23) := by
  let g : (Unit × ZMod 8) × (ZMod 3 × ZMod 23) ≃+ ZMod 8 × (ZMod 3 × ZMod 23) :=
    { toFun x := (x.1.2, x.2.1, x.2.2)
      invFun x := (((), x.1), (x.2.1, x.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem43 H)) g

/-- *Conditional: the whole stem $`44`*, the statement of `iwx_stable_stems_20_90.k44`. -/
theorem stableStem_44 (h : HasOddPart (StableStem 44) Unit)
    (H : stem44.MapHypotheses (TwoPrimaryStem 44)) :
    Nonempty (StableStem 44 ≃+ ZMod 8) := by
  let g : (Unit × ZMod 8) × Unit ≃+ ZMod 8 :=
    { toFun x := x.1.2
      invFun x := (((), x), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem44 H)) g

/-- *Conditional: the whole stem $`46`*, the statement of `iwx_stable_stems_20_90.k46`. -/
theorem stableStem_46 (h : HasOddPart (StableStem 46) (ZMod 3))
    (H : stem46.MapHypotheses (TwoPrimaryStem 46)) :
    Nonempty (StableStem 46 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem46 H)) g

/-- *Conditional: the whole stem $`48`*, the statement of `iwx_stable_stems_20_90.k48`. -/
theorem stableStem_48 (h : HasOddPart (StableStem 48) Unit)
    (H : stem48.MapHypotheses (TwoPrimaryStem 48)) :
    Nonempty (StableStem 48 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 4 × ZMod 2) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1), x.1.2, x.1.1.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2, x.2.2), x.2.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem48 H)) g

/-- *Conditional: the whole stem $`49`*, the statement of `iwx_stable_stems_20_90.k49`. -/
theorem stableStem_49 (h : HasOddPart (StableStem 49) (ZMod 3))
    (H : stem49.MapHypotheses (TwoPrimaryStem 49)) :
    Nonempty (StableStem 49 ≃+ ZMod 3 × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2) × ZMod 3 ≃+ ZMod 3 × (ZMod 2 × ZMod 2) :=
    { toFun x := (x.2, x.1.1, x.1.2)
      invFun x := ((x.2.1, x.2.2), x.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem49 H)) g

/-- *Conditional: the whole stem $`50`*, the statement of `iwx_stable_stems_20_90.k50`. -/
theorem stableStem_50 (h : HasOddPart (StableStem 50) (ZMod 3))
    (H : stem50.MapHypotheses (TwoPrimaryStem 50)) :
    Nonempty (StableStem 50 ≃+ (ZMod 2 × ZMod 2) × ZMod 3 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1), x.2, x.1.2.2)
      invFun x := ((x.1.1, x.1.2, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem50 H)) g

/-- *Conditional: the whole stem $`52`*, the statement of `iwx_stable_stems_20_90.k52`. -/
theorem stableStem_52 (h : HasOddPart (StableStem 52) (ZMod 3))
    (H : stem52.MapHypotheses (TwoPrimaryStem 52)) :
    Nonempty (StableStem 52 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+ (ZMod 2 × (ZMod 2 × ZMod 2)) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem52 H)) g

/-- *Conditional: the whole stem $`53`*, the statement of `iwx_stable_stems_20_90.k53`. -/
theorem stableStem_53 (h : HasOddPart (StableStem 53) Unit)
    (H : stem53.MapHypotheses (TwoPrimaryStem 53)) :
    Nonempty (StableStem 53 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      invFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem53 H)) g

/-- *Conditional: the whole stem $`54`*, the statement of `iwx_stable_stems_20_90.k54`. -/
theorem stableStem_54 (h : HasOddPart (StableStem 54) Unit)
    (H : stem54.MapHypotheses (TwoPrimaryStem 54)) :
    Nonempty (StableStem 54 ≃+ ZMod 2 × ZMod 4) := by
  let g : (ZMod 2 × ZMod 4) × Unit ≃+ ZMod 2 × ZMod 4 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem54 H)) g

/-- *Conditional: the whole stem $`55`*, the statement of `iwx_stable_stems_20_90.k55`. -/
theorem stableStem_55 (h : HasOddPart (StableStem 55) (ZMod 3 × ZMod 3 × ZMod 5 × ZMod 29))
    (H : stem55.MapHypotheses (TwoPrimaryStem 55)) :
    Nonempty (StableStem 55 ≃+ ZMod 3 × ZMod 16 × ZMod 3 × ZMod 5 × ZMod 29) := by
  let g : (Unit × ZMod 16) × (ZMod 3 × ZMod 3 × ZMod 5 × ZMod 29) ≃+
      ZMod 3 × (ZMod 16 × (ZMod 3 × (ZMod 5 × ZMod 29))) :=
    { toFun x := (x.2.1, x.1.2, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
      invFun x := (((), x.2.1), (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem55 H)) g

/-- *Conditional: the whole stem $`56`*, the statement of `iwx_stable_stems_20_90.k56`. -/
theorem stableStem_56 (h : HasOddPart (StableStem 56) Unit)
    (H : stem56.MapHypotheses (TwoPrimaryStem 56)) :
    Nonempty (StableStem 56 ≃+ ZMod 2) := by
  let g : ZMod 2 × Unit ≃+ ZMod 2 :=
    { toFun x := x.1
      invFun x := (x, ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem56 H)) g

/-- *Conditional: the whole stem $`57`*, the statement of `iwx_stable_stems_20_90.k57`. -/
theorem stableStem_57 (h : HasOddPart (StableStem 57) Unit)
    (H : stem57.MapHypotheses (TwoPrimaryStem 57)) :
    Nonempty (StableStem 57 ≃+ ZMod 2 × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × ZMod 2) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2)
      invFun x := ((x.1, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem57 H)) g

/-- *Conditional: the whole stem $`58`*, the statement of `iwx_stable_stems_20_90.k58`. -/
theorem stableStem_58 (h : HasOddPart (StableStem 58) Unit)
    (H : stem58.MapHypotheses (TwoPrimaryStem 58)) :
    Nonempty (StableStem 58 ≃+ ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × ZMod 2 :=
    { toFun x := (x.1.1, x.1.2)
      invFun x := ((x.1, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem58 H)) g

/-- *Conditional: the whole stem $`59`*, the statement of `iwx_stable_stems_20_90.k59`. -/
theorem stableStem_59 (h : HasOddPart (StableStem 59) (ZMod 9 × ZMod 7 × ZMod 11 × ZMod 31))
    (H : stem59.MapHypotheses (TwoPrimaryStem 59)) :
    Nonempty (StableStem 59 ≃+ (ZMod 2 × ZMod 2) × ZMod 8 × ZMod 9 × ZMod 7 × ZMod 11 × ZMod
      31) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 8) × (ZMod 9 × ZMod 7 × ZMod 11 × ZMod 31) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 8 × (ZMod 9 × (ZMod 7 × (ZMod 11 × ZMod 31)))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem59 H)) g

/-- *Conditional: the whole stem $`60`*, the statement of `classical_stable_pi_60_iwx`. -/
theorem stableStem_60 (h : HasOddPart (StableStem 60) Unit)
    (H : stem60.MapHypotheses (TwoPrimaryStem 60)) :
    Nonempty (StableStem 60 ≃+ ZMod 4) := by
  let g : (Unit × ZMod 4) × Unit ≃+ ZMod 4 :=
    { toFun x := x.1.2
      invFun x := (((), x), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem60 H)) g

/-- *Conditional: the whole stem $`61`*, the statement of `classical_stable_pi_61`. -/
theorem stableStem_61 (h : HasOddPart (StableStem 61) Unit)
    (H : stem61.MapHypotheses (TwoPrimaryStem 61)) :
    Nonempty (StableStem 61 ≃+ Unit) := by
  let g : Unit × Unit ≃+ Unit :=
    { toFun x := ()
      invFun x := ((), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem61 H)) g

/-- *Conditional: the whole stem $`62`*, the statement of `classical_stable_pi_62_iwx`. -/
theorem stableStem_62 (h : HasOddPart (StableStem 62) (ZMod 3))
    (H : stem62.MapHypotheses (TwoPrimaryStem 62)) :
    Nonempty (StableStem 62 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × ZMod 3 :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2), x.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem62 H)) g

/-- *Conditional: the whole stem $`64`*, the statement of `iwx_stable_stems_20_90.k64`. -/
theorem stableStem_64 (h : HasOddPart (StableStem 64) Unit)
    (H : stem64.MapHypotheses (TwoPrimaryStem 64)) :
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
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem64 H)) g

/-- *Conditional: the whole stem $`65`*, the statement of `iwx_stable_stems_20_90.k65`. -/
theorem stableStem_65 (h : HasOddPart (StableStem 65) (ZMod 3))
    (H : stem65.MapHypotheses (TwoPrimaryStem 65)) :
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
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem65 H)) g

/-- *Conditional: the whole stem $`75`*, the statement of `iwx_stable_stems_20_90.k75`. -/
theorem stableStem_75 (h : HasOddPart (StableStem 75) (ZMod 9 × ZMod 3))
    (H : stem75.MapHypotheses (TwoPrimaryStem 75)) :
    Nonempty (StableStem 75 ≃+ ZMod 2 × ZMod 9 × ZMod 8 × ZMod 3) := by
  let g : (ZMod 2 × ZMod 8) × (ZMod 9 × ZMod 3) ≃+ ZMod 2 × (ZMod 9 × (ZMod 8 × ZMod 3)) :=
    { toFun x := (x.1.1, x.2.1, x.1.2, x.2.2)
      invFun x := ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem75 H)) g

/-- *Conditional: the whole stem $`76`*, the statement of `iwx_stable_stems_20_90.k76`. -/
theorem stableStem_76 (h : HasOddPart (StableStem 76) (ZMod 5))
    (H : stem76.MapHypotheses (TwoPrimaryStem 76)) :
    Nonempty (StableStem 76 ≃+ (ZMod 2 × ZMod 2) × ZMod 4 × ZMod 5) := by
  let g : ((ZMod 2 × ZMod 2) × ZMod 4) × ZMod 5 ≃+ (ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 5) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2, x.2)
      invFun x := (((x.1.1, x.1.2), x.2.1), x.2.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem76 H)) g

/-- *Conditional: the whole stem $`84`*, the statement of `classical_stable_pi_84_lwx`. -/
theorem stableStem_84 (h : HasOddPart (StableStem 84) (ZMod 3 × ZMod 3))
    (H : stem84.MapHypotheses (TwoPrimaryStem 84)) :
    Nonempty (StableStem 84 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod
      3)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × (ZMod 3 × ZMod 3) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), x.2.1, x.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), (x.2.1, x.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem84 H)) g

/-- *Conditional: the whole stem $`88`*, the statement of `iwx_stable_stems_20_90.k88`. -/
theorem stableStem_88 (h : HasOddPart (StableStem 88) Unit)
    (H : stem88.MapHypotheses (TwoPrimaryStem 88)) :
    Nonempty (StableStem 88 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) × (ZMod 4 × ZMod 2) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1), x.1.2, x.1.1.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.2), x.2.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stem88 H)) g

/-- *Conditional: the whole stem $`89`*, the statement of `iwx_stable_stems_20_90.k89`. -/
theorem stableStem_89 (h : HasOddPart (StableStem 89) Unit)
    (H : stem89.MapHypotheses (TwoPrimaryStem 89)) :
    Nonempty (StableStem 89 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1), x.1.2.2.2.1, x.1.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stem89 H)) g

end AtlasOfSpheres.Conditional
