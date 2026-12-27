import AtlasOfSpheres.Theory.Conditional.JStems
import AtlasOfSpheres.Theory.Conditional.TopCellStemsLow
import AtlasOfSpheres.Theory.Conditional.TwoPrimaryTwoTowers

/-!
# Conditional: the whole stems 47, 63, 66, 67, 69, 72, 73, 77, 80 and 85

*Conditional.* The 2-primary groups of `JStems.lean`, `TopCellStemsLow.lean` and
`TwoPrimaryTwoTowers.lean`, now with the odd parts. The hypotheses are not proved in Lean, so
nothing here proves a stem.

* `stableStem_‹n›`: the whole group. The conclusion is, word for word, the statement of an atlas
  table cell, for $`85` of an entry, which the docstring names.

## References

* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed.: Theorems 1.1.13
  and 1.1.14, Tables A3.4 and A3.5, for the odd parts.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

/-- *Conditional: the whole stem $`47`*, the statement of `iwx_stable_stems_20_90.k47`. -/
theorem stableStem_47 (h : HasOddPart (StableStem 47) (ZMod 3 × ZMod 9 × ZMod 5 × ZMod 7 × ZMod 13))
    (H : jTable47.Hypotheses (TwoPrimaryStem 47)) :
    Nonempty (StableStem 47 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 3 × ZMod 32 × ZMod 9 ×
      ZMod 5 × ZMod 7 × ZMod 13) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 32)) × (ZMod 3 × ZMod 9 × ZMod 5 × ZMod 7 ×
      ZMod 13) ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 4 × (ZMod 3 × (ZMod 32 × (ZMod 9 × (ZMod 5 × (ZMod 7 ×
        ZMod 13)))))) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2), x.1.2.1, x.2.1, x.1.2.2, x.2.2.1, x.2.2.2.1,
        x.2.2.2.2.1, x.2.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2), (x.2.1, x.2.2.2.1)), (x.2.2.1, x.2.2.2.2.1,
        x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower ((h.nonempty_addEquiv (twoPrimary_stableStem_47 H)).map fun e ↦
    e.trans (AddEquiv.prodAssoc.prodCongr (AddEquiv.refl _))) g

/-- *Conditional: the whole stem $`63`*, the statement of `iwx_stable_stems_20_90.k63`. -/
theorem stableStem_63 (h : HasOddPart (StableStem 63) (ZMod 3 × ZMod 5 × ZMod 17))
    (H : jTable63.Hypotheses (TwoPrimaryStem 63)) :
    Nonempty (StableStem 63 ≃+ (ZMod 2 × ZMod 2) × ZMod 4 × ZMod 128 × ZMod 3 × ZMod 5 × ZMod
      17) := by
  let g : ((ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 128)) × (ZMod 3 × ZMod 5 × ZMod 17) ≃+
      (ZMod 2 × ZMod 2) × (ZMod 4 × (ZMod 128 × (ZMod 3 × (ZMod 5 × ZMod 17)))) :=
    { toFun x := ((x.1.1.1, x.1.1.2), x.1.2.1, x.1.2.2, x.2.1, x.2.2.1, x.2.2.2)
      invFun x := (((x.1.1, x.1.2), (x.2.1, x.2.2.1)), (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower ((h.nonempty_addEquiv (twoPrimary_stableStem_63 H)).map fun e ↦
    e.trans (AddEquiv.prodAssoc.prodCongr (AddEquiv.refl _))) g

/-- *Conditional: the whole stem $`66`*, the statement of `iwx_stable_stems_20_90.k66`. -/
theorem stableStem_66 (h : HasOddPart (StableStem 66) Unit)
    (H : mapTable66.MapHypotheses (TwoPrimaryStem 66)) :
    Nonempty (StableStem 66 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 8 × ZMod
      2) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 8) × Unit ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × (ZMod 8 × ZMod 2) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.1.1.2.2.2.2.1), x.1.2,
        x.1.1.2.2.2.2.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2, x.2.2), x.2.1), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_66 H)) g

/-- *Conditional: the whole stem $`67`*, the statement of `iwx_stable_stems_20_90.k67`. -/
theorem stableStem_67 (h : HasOddPart (StableStem 67) (ZMod 3))
    (H : jTable67.Hypotheses (TwoPrimaryStem 67)) :
    Nonempty (StableStem 67 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 8 × ZMod 3) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 8)) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × ZMod 2)) × (ZMod 4 × (ZMod 8 × ZMod 3)) :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2), x.1.2.1, x.1.2.2, x.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2), (x.2.1, x.2.2.1)), x.2.2.2)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower ((h.nonempty_addEquiv (twoPrimary_stableStem_67 H)).map fun e ↦
    e.trans (AddEquiv.prodAssoc.prodCongr (AddEquiv.refl _))) g

/-- *Conditional: the whole stem $`69`*, the statement of `iwx_stable_stems_20_90.k69`. -/
theorem stableStem_69 (h : HasOddPart (StableStem 69) Unit)
    (H : table69.Hypotheses (TwoPrimaryStem 69)) :
    Nonempty (StableStem 69 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+ ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)) :=
    { toFun x := (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      invFun x := ((x.1, x.2.1, x.2.2.1, x.2.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_69 H)) g

/-- *Conditional: the whole stem $`72`*, the statement of `iwx_stable_stems_20_90.k72`. -/
theorem stableStem_72 (h : HasOddPart (StableStem 72) (ZMod 3))
    (H : mapTable72.MapHypotheses (TwoPrimaryStem 72)) :
    Nonempty (StableStem 72 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
      ZMod 3 × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 3 ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))))) × (ZMod 3 × ZMod 2)
        :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2.1), x.2, x.1.2.2.2.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_72 H)) g

/-- *Conditional: the whole stem $`73`*, the statement of `iwx_stable_stems_20_90.k73`. -/
theorem stableStem_73 (h : HasOddPart (StableStem 73) Unit)
    (H : table73.Hypotheses (TwoPrimaryStem 73)) :
    Nonempty (StableStem 73 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod
      2)) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × (ZMod 2 × ZMod 2) :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1), x.1.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2, x.2.1, x.2.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_73 H)) g

/-- *Conditional: the whole stem $`77`*, the statement of `iwx_stable_stems_20_90.k77`. -/
theorem stableStem_77 (h : HasOddPart (StableStem 77) Unit)
    (H : table77.Hypotheses (TwoPrimaryStem 77)) :
    Nonempty (StableStem 77 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4) × Unit ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2)))) × ZMod 4 :=
    { toFun x := ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.1.1.2.2.2.2), x.1.2)
      invFun x := (((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_77 H)) g

/-- *Conditional: the whole stem $`80`*, the statement of `iwx_stable_stems_20_90.k80`. -/
theorem stableStem_80 (h : HasOddPart (StableStem 80) Unit)
    (H : table80.Hypotheses (TwoPrimaryStem 80)) :
    Nonempty (StableStem 80 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod
      2) × ZMod 2) := by
  let g : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Unit
      ≃+
      (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))))))) × ZMod 2
        :=
    { toFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2.1), x.1.2.2.2.2.2.2.2.2)
      invFun x := ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1,
        x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, x.2), ())
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact nonempty_of_twoPrimary (h.nonempty_addEquiv (twoPrimary_stableStem_80 H)) g

/-- *Conditional: the whole stem $`85`*, the statement of `classical_stable_pi_85`. -/
theorem stableStem_85 (h : HasOddPart (StableStem 85) (ZMod 3 × ZMod 3))
    (H : Stem85Two (TwoPrimaryStem 85)) :
    Nonempty (StableStem 85 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
      (ZMod 4 × ZMod 4) × (ZMod 3 × ZMod 3)) := by
  let g : ((ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (Fin 2 → ZMod (2 ^ 2))) ×
      (ZMod 3 × ZMod 3) ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
      (ZMod 4 × ZMod 4) × (ZMod 3 × ZMod 3) :=
    AddEquiv.prodAssoc.trans ((AddEquiv.refl _).prodCongr
      ((show (Fin 2 → ZMod (2 ^ 2)) ≃+ ZMod 4 × ZMod 4 from
        { piFinTwoEquiv fun _ ↦ ZMod 4 with map_add' _ _ := rfl }).prodCongr (AddEquiv.refl _)))
  exact nonempty_of_twoPrimary_tower (h.nonempty_addEquiv (twoPrimary_stableStem_85 H)) g

end AtlasOfSpheres.Conditional
