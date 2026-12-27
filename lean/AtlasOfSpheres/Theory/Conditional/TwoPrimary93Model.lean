import AtlasOfSpheres.Theory.Conditional.TwoPrimary93
import AtlasOfSpheres.Theory.Conditional.TwoPrimary105Model

/-!
# The hypotheses for the stem 93 at 2 do not contradict each other

* `exists_model_stem93Two`: all hypotheses of `Stem93Two` hold together in a model, with the whole
  table of the stem.

The model is not the Adams spectral sequence. $`S/2` has in it only the three classes that the
argument names, and the groups of the bracket are as small as possible: $`\theta_5` is zero there.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-! ## The group -/

/-- The permanent classes, in chains for the product with $`2`. -/
def chains93 : List (List ℤ × ℤ) :=
  [([11, 13, 14, 15], 11), ([5], 5), ([10], 10), ([13], 13), ([13], 13)]

lemma chains93_ok : ∀ c ∈ chains93,
    c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2 := by decide +kernel

/-- The group of the model. -/
abbrev Model93 : Type := StemTable.Model chains93

/-- Its filtration. -/
def filtration93 : FiniteFiltration Model93 := StemTable.modelFiltration chains93_ok

/-- The lines that are not permanent. -/
def others93 : StemSpectralSequence := rowsModel 93 (otherRows rows93)

lemma card_others93 (x : ℤ × ℤ) : Nat.card (others93.group 200 x) = 1 :=
  card_rowsModel_late 93 (by lia) (otherRows rows93) (by decide +kernel) x

/-- The Adams spectral sequence of the model. -/
def sphere93 : ConvergingStem 93 := realizeIn 93 filtration93 others93 (by lia) card_others93

/-- The model has the table of the stem $`93`. -/
lemma hasRows_sphere93 : HasRows sphere93.E 93 rows93 := by
  have h1 := hasRows_rowsModel 93 (otherRows rows93) (by decide +kernel)
  have h4 := hasRows_graded 93 filtration93
    (rows93.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [filtration93, StemTable.card_gr_model, ← (show ((rows93.filter
        (·.2 = .permanent)).map (·.1)).Perm (chains93.map (·.1)).flatten by
          decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 93 filtration93) 93 (rows93.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (n := 93) (Y := fun _ ↦ AddCommGrpCat.of PUnit) filtration93 (x := (93, s)) rfl)).trans
        (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm (by decide +kernel)

/-! ## The maps -/

/-- The element $`1` in the summand number $`c`, times $`2^p`. -/
abbrev unit93 (c p : ℕ) : Model93 := StemTable.unit chains93 (c, p)

lemma two_unit93 (c : ℕ) (hc : c ∈ [1, 2, 3, 4]) : 2 • unit93 c 0 = 0 := by
  rw [two_nsmul_unit]
  revert c
  decide +kernel

/-- The homomorphism from $`\mathbb{Z}/2` to one of the four summands of order $`2`. -/
def unitHom93 (c : ℕ) (hc : c ∈ [1, 2, 3, 4]) : ZMod 2 →+ Model93 :=
  ZMod.lift 2 ⟨zmultiplesHom Model93 (unit93 c 0), by
    rw [zmultiplesHom_apply]
    exact_mod_cast two_unit93 c hc⟩

lemma unitHom93_one (c : ℕ) (hc : c ∈ [1, 2, 3, 4]) : unitHom93 c hc 1 = unit93 c 0 := by
  have h := ZMod.lift_coe 2 (⟨zmultiplesHom Model93 (unit93 c 0), by
    rw [zmultiplesHom_apply]
    exact_mod_cast two_unit93 c hc⟩ : {f : ℤ →+ Model93 // f 2 = 0}) 1
  rw [Int.cast_one] at h
  exact h.trans (by rw [zmultiplesHom_apply, one_zsmul])

lemma nonneg94M : ∀ x ∈ ([10, 13, 13] : List ℤ), 0 ≤ x := by decide

/-- $`S/2` in the stem $`94`. -/
def moore94 : ConvergingStem 94 := realizeOnly 94 (coordFiltration [10, 13, 13] nonneg94M)

/-- The map to the top cell on the groups. -/
def qHom93 : Coord [10, 13, 13] →+ Model93 :=
  (unitHom93 2 (by decide)).comp (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (0 : Fin 3)) +
    (unitHom93 3 (by decide)).comp (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (1 : Fin 3)) +
      (unitHom93 4 (by decide)).comp (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (2 : Fin 3))

lemma unitHom93_mem {c : ℕ} (hc : c ∈ [1, 2, 3, 4]) {t s : ℤ}
    (ht : (chains93.getD c ([], 0)).1[0]? = some t) {a : ZMod 2} (ha : t < s → a = 0) :
    unitHom93 c hc a ∈ filtration93.stage s := by
  by_cases h : t < s
  · rw [ha h, map_zero]
    exact zero_mem _
  · have h1 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h1 a with rfl | rfl
    · rw [map_zero]
      exact zero_mem _
    · rw [unitHom93_one]
      exact filtration93.antitone (not_lt.1 h) (StemTable.unit_mem chains93_ok (x := (c, 0)) ht)

lemma qHom93_mem (s : ℤ) (v : Coord [10, 13, 13])
    (hv : v ∈ (coordFiltration [10, 13, 13] nonneg94M).stage s) :
    qHom93 v ∈ filtration93.stage (s + 0) := by
  rw [add_zero]
  have h := (mem_coord nonneg94M).1 hv
  exact add_mem (add_mem (unitHom93_mem (c := 2) (by decide) rfl (h 0))
    (unitHom93_mem (c := 3) (by decide) rfl (h 1))) (unitHom93_mem (c := 4) (by decide) rfl (h 2))

/-- The map to the top cell. -/
def qMap93 : ShiftMap moore94 sphere93 0 :=
  (ShiftMap.ofRaises 94 93 qHom93 qHom93_mem).comp
    (intoIn 93 filtration93 others93 (by lia) card_others93)

/-- The product with $`2`. -/
def twoMapS93 : ShiftMap sphere93 sphere93 1 :=
  ((ShiftMap.ofRaises 93 93 (nsmulAddMonoidHom 2) (F := filtration93) (D := filtration93)
    fun s y hy ↦ StemTable.doubling_model chains93_ok s y hy).precomp
      (outOf 93 filtration93 others93 (by lia) card_others93 _)).comp
        (intoIn 93 filtration93 others93 (by lia) card_others93)

/-! ## Coordinates -/

lemma two_x_93 (x : Coord [10, 13, 13]) : 2 • qHom93 x = 0 := by
  rw [← map_nsmul, two_nsmul_coord, map_zero]

instance : NeZero chains93.length := ⟨by decide⟩

lemma eq_zero_of_zmultiples {n k : ℕ} (hk : n ∣ k) {a : ZMod n}
    (ha : a ∈ AddSubgroup.zmultiples ((k : ℕ) : ZMod n)) : a = 0 := by
  rw [(ZMod.natCast_eq_zero_iff k n).2 hk, AddSubgroup.zmultiples_zero_eq_bot] at ha
  exact AddSubgroup.mem_bot.1 ha

/-- In filtration $`13` the group is generated by $`2z` and two elements from $`S/2`. -/
lemma eq_of_mem_13 {y : Model93} (hy : y ∈ filtration93.stage 13) :
    ∃ k m l : ℕ, y = k • 2 • unit93 0 0 + m • unit93 3 0 + l • unit93 4 0 := by
  have h1 : y 1 = 0 := eq_zero_of_zmultiples (by decide +kernel) (hy 1 trivial)
  have h2 : y 2 = 0 := eq_zero_of_zmultiples (by decide +kernel) (hy 2 trivial)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hy 0 trivial)
  have key : ∀ a : ZMod 16, ∃ k < 16, (k : ℕ) • (2 : ZMod 16) = a * 2 := by decide +kernel
  obtain ⟨k, -, hk⟩ := key (n : ZMod 16)
  have h0 : (k : ℕ) • (2 : ZMod 16) = y 0 := by
    rw [hk, ← hn, zsmul_eq_mul]
    rfl
  have e2 : ∀ a : ZMod 2, a.val • (1 : ZMod 2) = a := by decide
  have e3 : ∀ a b : ZMod 2, a = k • (2 • (0 : ZMod 2)) + a.val • (1 : ZMod 2) +
      b.val • (0 : ZMod 2) := fun a b ↦ by
    rw [e2, nsmul_zero, nsmul_zero, nsmul_zero, zero_add, add_zero]
  have e4 : ∀ a b : ZMod 2, b = k • (2 • (0 : ZMod 2)) + a.val • (0 : ZMod 2) +
      b.val • (1 : ZMod 2) := fun a b ↦ by
    rw [e2, nsmul_zero, nsmul_zero, nsmul_zero, zero_add, zero_add]
  refine ⟨k, (y 3 : ZMod 2).val, (y 4 : ZMod 2).val, funext fun c ↦ ?_⟩
  match (c : Fin 5) with
  | 0 =>
    refine h0.symm.trans ?_
    change _ = k • (2 • (1 : ZMod 16)) + (y 3 : ZMod 2).val • (0 : ZMod 16) +
      (y 4 : ZMod 2).val • (0 : ZMod 16)
    rw [nsmul_zero, nsmul_zero, add_zero, add_zero]
    rfl
  | 1 =>
    refine h1.trans ?_
    change _ = k • (2 • (0 : ZMod 2)) + (y 3 : ZMod 2).val • (0 : ZMod 2) +
      (y 4 : ZMod 2).val • (0 : ZMod 2)
    simp only [nsmul_zero, add_zero]
    rfl
  | 2 =>
    refine h2.trans ?_
    change _ = k • (2 • (0 : ZMod 2)) + (y 3 : ZMod 2).val • (0 : ZMod 2) +
      (y 4 : ZMod 2).val • (0 : ZMod 2)
    simp only [nsmul_zero, add_zero]
    rfl
  | 3 => exact e3 (y 3) (y 4)
  | 4 => exact e4 (y 3) (y 4)

/-- In filtration $`10` one element from $`S/2` is enough, up to filtration $`11`. -/
lemma sub_mem_11 {y : Model93} (hy : y ∈ filtration93.stage 10) :
    y - unitHom93 2 (by decide) (y 2 : ZMod 2) ∈ filtration93.stage 11 := by
  have h1 : y 1 = 0 := eq_zero_of_zmultiples (by decide +kernel) (hy 1 trivial)
  have hu : ∀ a : ZMod 2, unitHom93 2 (by decide) a 2 = a ∧ unitHom93 2 (by decide) a 1 = 0 := by
    have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    intro a
    rcases this a with rfl | rfl
    · rw [map_zero]
      exact ⟨rfl, rfl⟩
    · rw [unitHom93_one]
      exact ⟨rfl, rfl⟩
  have ht : ∀ c : Fin chains93.length, below chains93[c].1 11 = 0 →
      ∀ a : ZMod (2 ^ chains93[c].1.length), a ∈ (chainFiltration chains93[c].1
        (chains93_ok _ (List.getElem_mem c.2)).2.1).stage 11 := fun c hc a ↦ by
    change a ∈ AddSubgroup.zmultiples _
    rw [hc, pow_zero, Nat.cast_one]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨a.val, by simp⟩
  have h0 : ∀ c : Fin chains93.length, (y - unitHom93 2 (by decide) (y 2 : ZMod 2)) c = 0 →
      (y - unitHom93 2 (by decide) (y 2 : ZMod 2)) c ∈ (chainFiltration chains93[c].1
        (chains93_ok _ (List.getElem_mem c.2)).2.1).stage 11 := fun c h ↦ by
    rw [h]
    exact zero_mem _
  intro c _
  match (c : Fin 5) with
  | 0 => exact ht 0 (by decide +kernel) _
  | 1 => exact h0 1 ((congrArg₂ (· - ·) h1 (hu _).2).trans (sub_zero _))
  | 2 => exact h0 2 (sub_eq_zero.2 (hu _).1.symm)
  | 3 => exact ht 3 (by decide +kernel) _
  | 4 => exact ht 4 (by decide +kernel) _

/-! ## The model -/

/-- The bracket of the model: the groups of the stems $`62` and $`63` are zero. -/
def bracket93 : ThetaBracket Model93 where
  P := PUnit
  Q := PUnit
  R := PUnit
  W := ZMod 2
  η := 0
  η' := 0
  two_eta _ := nsmul_zero 2
  θ := 0
  θ' := 0
  comm _ := rfl
  j := 0
  r := 0
  two_W := by decide
  e := unitHom93 1 (by decide)
  extend _ := map_zero _
  w := 1
  theta_mul := ⟨0, rfl⟩

lemma y_bracket93 : bracket93.y = unit93 1 0 := unitHom93_one 1 (by decide)

lemma stage_93_iff {s : ℤ} {y : Model93} :
    y ∈ (filtration (isFinite_realizeIn : sphere93.IsFinite)).stage s ↔
      y ∈ filtration93.stage s := 
  ⟨fun h ↦ (step_realizeIn s).le h, fun h ↦ (step_realizeIn s).ge h⟩

/-- Doubles of the generator $`z`. -/
lemma two_z93 : 2 • unit93 0 0 = unit93 0 1 := two_nsmul_unit _

lemma eight_z93 : 2 • 2 • 2 • unit93 0 0 = unit93 0 3 := by
  rw [two_nsmul_unit, two_nsmul_unit, two_nsmul_unit]

lemma exists_p93 : ∃ p, DetectsAt (X := sphere93) 13 p (2 • unit93 0 0) :=
  exists_detectsAt isFinite_realizeIn (stage_93_iff.2
    ((congrArg (· ∈ filtration93.stage 13) two_z93).mpr (StemTable.unit_mem chains93_ok rfl)))

lemma qHom93_basis (k : Fin 3) (c : ℕ) (hc : c ∈ [1, 2, 3, 4]) (h : c = k.1 + 2) :
    qHom93 (basis [10, 13, 13] k.1) = unit93 c 0 := by
  subst h
  change unitHom93 2 (by decide) (if 0 = k.1 then 1 else 0) +
    unitHom93 3 (by decide) (if 1 = k.1 then 1 else 0) +
    unitHom93 4 (by decide) (if 2 = k.1 then 1 else 0) = _
  match k with
  | 0 => simp [unitHom93_one]
  | 1 => simp [unitHom93_one]
  | 2 => simp [unitHom93_one]

lemma exists_c93' (k : Fin 3) (hk : k ≠ 0) :
    ∃ c, DetectsAt (X := sphere93) 13 c (qHom93 (basis [10, 13, 13] k.1)) :=
  exists_detectsAt isFinite_realizeIn (stage_93_iff.2 (by
    have h := qHom93_mem 13 (basis [10, 13, 13] k.1) (basis_mem k.1 (by revert k; decide))
    rwa [add_zero] at h))

lemma sub_eq_zero_93 {y : Model93} {k m l : ℕ}
    (h : y = k • 2 • unit93 0 0 + m • unit93 3 0 + l • unit93 4 0) :
    y - (k • 2 • unit93 0 0 + m • qHom93 (basis [10, 13, 13] 1) +
      l • qHom93 (basis [10, 13, 13] 2)) = 0 := by
  rw [h, show qHom93 (basis [10, 13, 13] 1) = unit93 3 0 from qHom93_basis 1 3 (by decide) rfl,
    show qHom93 (basis [10, 13, 13] 2) = unit93 4 0 from qHom93_basis 2 4 (by decide) rfl,
    sub_self]

/-- *The hypotheses for the stem $`93` at $`2` do not contradict each other.* -/
theorem exists_model_stem93Two : Nonempty (Stem93Two Model93) := ⟨{
  S := sphere93
  finite_S := isFinite_realizeIn
  equiv := AddEquiv.refl _
  rows := hasRows_sphere93
  bracket := bracket93
  y_not_mem := fun h ↦ by
    have h1 := (congrArg (· ∈ filtration93.stage 6) y_bracket93).mp (stage_93_iff.1 h)
    exact StemTable.unit_not_mem chains93_ok (x := (1, 0)) (t := 5) rfl h1
  M := moore94
  q := qMap93
  two_q := two_x_93
  ten := fun b hb ↦ by
    obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := sphere93) (x := (93, 10 + 0))
      (Set.mem_singleton _) hb
    have hy' : y ∈ filtration93.stage 10 :=
      stage_93_iff.1 (ConvergingStem.mem_stage isFinite_realizeIn hy)
    let v : Coord [10, 13, 13] := fun c ↦ if c = 0 then (y 2 : ZMod 2) else 0
    have hv : v ∈ (coordFiltration [10, 13, 13] nonneg94M).stage 10 :=
      (mem_coord nonneg94M).2 fun c hc ↦ absurd hc (by revert c; decide)
    obtain ⟨a, ha⟩ := exists_detectsAt (X := moore94) (isFinite_only 94 _)
      ((stage_realizeOnly 94 _ 10).ge hv)
    refine ⟨a, mem_permanentCycles ha, (mem_stage_succ_iff (X := sphere93) isFinite_realizeIn
      (Detects.sub hy (qMap93.detects ha))).1 (stage_93_iff.2 ?_)⟩
    have hq : qMap93.hom v = unitHom93 2 (by decide) (y 2 : ZMod 2) := by
      change unitHom93 2 (by decide) (y 2 : ZMod 2) + unitHom93 3 (by decide) 0 +
        unitHom93 4 (by decide) 0 = _
      rw [map_zero, map_zero, add_zero, add_zero]
    rw [hq]
    exact sub_mem_11 hy'
  z := unit93 0 0
  z_mem := stage_93_iff.2 (StemTable.unit_mem chains93_ok rfl)
  z_not_mem := fun h ↦
    StemTable.unit_not_mem chains93_ok (x := (0, 0)) (t := 11) rfl (stage_93_iff.1 h)
  p := exists_p93.choose
  detects_z := exists_p93.choose_spec
  t := twoMapS93
  t_hom := fun _ ↦ rfl
  h0_tower := fun h ↦ by
    have h1 : DetectsAt (X := sphere93) (13 + 1 + 1)
        (twoMapS93.page 14 (twoMapS93.page 13 exists_p93.choose)) (2 • 2 • 2 • unit93 0 0) :=
      twoMapS93.detects (twoMapS93.detects exists_p93.choose_spec)
    have h2 := (congrArg (· ∈ filtration93.stage 16) eight_z93).mp
      (stage_93_iff.1 ((mem_stage_succ_iff (X := sphere93) isFinite_realizeIn h1).2 h))
    exact StemTable.unit_not_mem chains93_ok (x := (0, 3)) (t := 15) rfl h2
  x := basis [10, 13, 13] 1
  c := (exists_c93' 1 (by decide)).choose
  detects_c := (exists_c93' 1 (by decide)).choose_spec
  x' := basis [10, 13, 13] 2
  f := (exists_c93' 2 (by decide)).choose
  detects_f := (exists_c93' 2 (by decide)).choose_spec
  thirteen := fun b hb ↦ by
    obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := sphere93) (x := (93, 13))
      (Set.mem_singleton _) hb
    obtain ⟨k, m, l, h⟩ := eq_of_mem_13
      (stage_93_iff.1 (ConvergingStem.mem_stage isFinite_realizeIn hy))
    refine ⟨k, m, l, ?_⟩
    have h1 := Detects.add (Detects.add (detectsAt_nsmul exists_p93.choose_spec k)
      (detectsAt_nsmul (exists_c93' 1 (by decide)).choose_spec m))
      (detectsAt_nsmul (exists_c93' 2 (by decide)).choose_spec l)
    refine (mem_stage_succ_iff (X := sphere93) isFinite_realizeIn (Detects.sub hy h1)).1 ?_
    exact (congrArg (· ∈ (filtration (isFinite_realizeIn : sphere93.IsFinite)).stage (13 + 1))
      (sub_eq_zero_93 h)).mpr (zero_mem _) }⟩

end AtlasOfSpheres.Conditional
