import AtlasOfSpheres.Theory.Conditional.MapModel
import AtlasOfSpheres.Theory.Conditional.Stem110

/-!
# Conditional: the stem 110 from a map of spectral sequences

*Conditional.* The theorems of `TwoPrimary110.lean` and `Stem110.lean` again, with fewer
hypotheses: how the rows for $`S \to S/2` are read is proved, from the map of the Adams spectral
sequences. Nine of the ten rows have jump $`0` and are now statements about the page $`2`. The
tenth, from filtration 17 to 18, is still a statement about homotopy (`MapRows.jump`), as are the
two multiplications by $`2` and the detection in $`\mathit{tmf}`.

* `Stem110Map`: the hypotheses at $`2`.
* `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`: the 2-primary part and the stem.
* `exists_model_stem110Map`: the hypotheses at $`2` do not contradict each other.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem

/-- *The hypotheses for the stem 110 at 2*, with a map of spectral sequences. -/
structure Stem110Map (G : Type*) [AddCommGroup G] where
  /-- The map $`S \to S/2` and its ten rows. -/
  map : CofibreMap 110 imageRows110 G
  /-- The 73 lines of the stem (table). -/
  rows : HasRows map.X.E 110 rows110
  /-- The two multiplications by $`2` (table). -/
  doubles : Doubles (convergesTo map.finite_X rows.finite)
  /-- The detection in $`\mathit{tmf}` (print). -/
  tmf : TmfDetection (convergesTo map.finite_X rows.finite)

/-- The group of the stem 110 at 2 from these hypotheses. -/
theorem Stem110Map.nonempty_addEquiv {G : Type*} [AddCommGroup G] (H : Stem110Map G) :
    Nonempty (G ≃+ (Fin 8 → ZMod 2) × (Fin 2 → ZMod 4)) :=
  (nonempty_addEquiv_twoPrimary_110 H.rows (convergesTo H.map.finite_X H.rows.finite) H.doubles
    H.map.cofibreRows H.tmf).map H.map.e.symm.trans

/-- *Conditional: the 2-primary part of $`\pi^s_{110}`*, from a map of spectral sequences. -/
theorem twoPrimary_stableStem_110_of_map (H : Stem110Map (TwoPrimaryStem 110)) :
    Nonempty (TwoPrimaryStem 110 ≃+ (Fin 8 → ZMod 2) × (Fin 2 → ZMod 4)) := H.nonempty_addEquiv

/-- *Conditional: the stem 110*, with the map of spectral sequences at $`2`. -/
theorem stableStem_110_of_map (h₀ : OnlyTwoAndThree (StableStem 110))
    (H : Stem110Map (TwoPrimaryStem 110))
    {E₃ : StemSpectralSequence} (h₃ : PageInputs E₃)
    (C₃ : ConvergesTo E₃ 110 (ThreePrimaryStem 110)) (hx : Lift110 C₃) :
    Nonempty (StableStem 110 ≃+
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
        (ZMod 4 × ZMod 4) × (ZMod 3 × ZMod 3)) :=
  stableStem_110_of_parts h₀ H.nonempty_addEquiv (threePrimary_stableStem_110 h₃ C₃ hx)

/-! ## The model -/

/-- The table of the stem 110. -/
def stem110 : StemTable where
  stem := 110
  rows := rows110
  image := imageRows110
  doubles := [(10, 1), (18, 4)]

lemma fits_stem110 : stem110.Fits := by decide +kernel

/-- The classes in chains, with the target of the row for $`i` of each. -/
def chains110 : List (List ℤ × ℤ) :=
  [([6], 6), ([8], 8), ([9], 9), ([10, 11], 10), ([10], 10), ([15], 15), ([16], 16), ([16], 16),
    ([17], 18), ([18, 22], 18)]

lemma arranged_stem110 : stem110.Arranged chains110 [(3, 0), (9, 0)] := by decide +kernel

lemma headed_stem110 : stem110.Headed chains110 := by decide +kernel

/-- *The hypotheses at 2 with a map of spectral sequences do not contradict each other.* -/
theorem exists_model_stem110Map : Nonempty (Stem110Map (StemTable.Model chains110)) := by
  have hc := arranged_stem110.1
  let K := StemTable.modelCofibreMap fits_stem110 arranged_stem110 headed_stem110
  have hrows : HasRows K.X.E 110 rows110 :=
    hasRows_realize 110 (by lia) rows110 (fun x hx ↦ (fits_stem110.1 x hx).1)
      fits_stem110.card_late _ arranged_stem110.card_gr
  have hst (s : ℤ) : (convergesTo K.finite_X hrows.finite).stage s =
      (StemTable.modelFiltration hc).stage s :=
    step_realize (b := 200) (hb := by lia) (hN := fits_stem110.card_late) s
  have hd : ∀ (c : ℕ) (s t : ℤ), (chains110.getD c ([], 0)).1[0]? = some s →
      (chains110.getD c ([], 0)).1[1]? = some t →
      ∃ z ∈ (convergesTo K.finite_X hrows.finite).stage s,
        2 • z ∈ (convergesTo K.finite_X hrows.finite).stage t ∧
          2 • z ∉ (convergesTo K.finite_X hrows.finite).stage (t + 1) := fun c s t h1 h2 ↦
    ⟨StemTable.unit chains110 (c, 0), (hst s).ge (StemTable.unit_mem hc h1),
      (hst t).ge (StemTable.two_nsmul_unit (cs := chains110) (c, 0) ▸ StemTable.unit_mem hc h2),
      fun h ↦ StemTable.unit_not_mem hc h2
        (StemTable.two_nsmul_unit (cs := chains110) (c, 0) ▸ (hst _).le h)⟩
  exact ⟨{
    map := K
    rows := hrows
    doubles := ⟨hd 3 10 11 rfl rfl, hd 9 18 22 rfl rfl⟩
    tmf :=
      { T := ZMod 4
        h := Pi.evalAddMonoidHom (fun c : Fin chains110.length ↦
          ZMod (2 ^ chains110[c].1.length)) ⟨9, by decide⟩
        four_nsmul := by decide
        detects := ⟨StemTable.unit chains110 (9, 1), (hst 22).ge (StemTable.unit_mem hc rfl),
          by decide⟩ } }⟩

end AtlasOfSpheres.Conditional
