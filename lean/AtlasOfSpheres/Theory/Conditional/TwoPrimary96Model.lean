import AtlasOfSpheres.Theory.Conditional.TwoPrimary96
import AtlasOfSpheres.Theory.Conditional.TwoPrimary102Model

/-!
# The hypotheses for the stem 96 at 2 do not contradict each other

* `StemTable.mem_model_iff`: the filtration of a model, in coordinates that `decide` can check.
* `permanentCycles_eq_top_of_card`: if the page $`2` is no larger than what is left,
  all classes are permanent cycles.
* `exists_model_stem96Two`: all hypotheses of `Stem96Two` hold together in a model, with the whole
  table of the stem.

The model is not the Adams spectral sequence. The stem $`97` has in it only the one class that the
argument names, the group of $`S/2` is that of the elements killed by $`2`, and the multiple of
$`\eta` is the double of the element on $`ph_6`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-! ## General lemmas -/

/-- If the page $`2` has the order of what is left, every class is a permanent cycle. -/
lemma permanentCycles_eq_top_of_card {n : ℤ} {X : ConvergingStem n} (hX : X.IsFinite) {s : ℤ}
    [Finite (StemSpectralSequence.group X.E 2 (n, s))]
    (h : Nat.card (StemSpectralSequence.group X.E 2 (n, s)) = Nat.card ((filtration hX).Gr s)) :
    permanentCycles X.E (n, s) = ⊤ := by
  refine AddSubgroup.eq_top_of_card_eq _ (le_antisymm
    (Nat.card_le_card_of_injective _ Subtype.val_injective) ?_)
  rw [h]
  have : Finite (permanentCycles X.E (n, s)) :=
    inferInstanceAs (Finite (permanentCycles X.E (n, s) : Set (StemSpectralSequence.group X.E 2
      (n, s))))
  choose a ha using fun y : (filtration hX).stage s ↦ exists_detectsAt hX y.2
  refine Nat.card_le_card_of_injective (fun g ↦ (⟨a g.out, mem_permanentCycles (ha _)⟩ :
    permanentCycles X.E (n, s))) fun g g' hg ↦ ?_
  have h1 : a g.out = a g'.out := congrArg Subtype.val hg
  have h2 := (mem_stage_succ_iff hX (Detects.sub (ha g.out) (ha g'.out))).2 (by
    rw [h1, sub_self]
    exact zero_mem _)
  rw [← g.out_eq', ← g'.out_eq']
  refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
  exact h2

namespace StemTable

lemma mem_zmultiples_two_pow {n k : ℕ} (hk : k ≤ n) {a : ZMod (2 ^ n)} :
    a ∈ AddSubgroup.zmultiples ((2 ^ k : ℕ) : ZMod (2 ^ n)) ↔ 2 ^ k ∣ a.val := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k))),
      ZMod.natCast_zmod_val, map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]
  · rintro ⟨d, hd⟩
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨d, ?_⟩
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hd, ZMod.natCast_zmod_val]

/-- *The filtration of a model in coordinates.* -/
lemma mem_model_iff {cs : List (List ℤ × ℤ)}
    (hc : ∀ c ∈ cs, c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2) {t : ℤ}
    {y : Model cs} : y ∈ (modelFiltration hc).stage t ↔
      ∀ c : Fin cs.length, 2 ^ below cs[c].1 t ∣ (y c).val :=
  ⟨fun h c ↦ (mem_zmultiples_two_pow (below_le_length _ _)).1 (h c trivial),
    fun h c _ ↦ (mem_zmultiples_two_pow (below_le_length _ _)).2 (h c)⟩

end StemTable

/-! ## The group -/

/-- The permanent classes, in chains for the product with $`2`. -/
def chains96 : List (List ℤ × ℤ) :=
  [([8, 15, 16], 0), ([5, 6], 0), ([12, 13], 0), ([8], 0), ([17], 0), ([47], 0)]

lemma chains96_ok : ∀ c ∈ chains96,
    c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2 := by decide +kernel

/-- The group of the model. -/
abbrev Model96 : Type := StemTable.Model chains96

/-- Its filtration. -/
def filtration96 : FiniteFiltration Model96 := StemTable.modelFiltration chains96_ok

lemma mem_96 {t : ℤ} {y : Model96} : y ∈ filtration96.stage t ↔
    ∀ c : Fin chains96.length, 2 ^ below chains96[c].1 t ∣ (y c).val :=
  mem_model_iff chains96_ok

/-- The lines that are not permanent. -/
def others96 : StemSpectralSequence := rowsModel 96 (otherRows rows96)

lemma card_others96 (x : ℤ × ℤ) : Nat.card (others96.group 200 x) = 1 :=
  card_rowsModel_late 96 (by lia) (otherRows rows96) (by decide +kernel) x

/-- The Adams spectral sequence of the model. -/
def sphere96 : ConvergingStem 96 := realizeIn 96 filtration96 others96 (by lia) card_others96

/-- The model has the table of the stem $`96`. -/
lemma hasRows_sphere96 : HasRows sphere96.E 96 rows96 := by
  have h1 := hasRows_rowsModel 96 (otherRows rows96) (by decide +kernel)
  have h4 := hasRows_graded 96 filtration96
    (rows96.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [filtration96, StemTable.card_gr_model, ← (show ((rows96.filter
        (·.2 = .permanent)).map (·.1)).Perm (chains96.map (·.1)).flatten by
          decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 96 filtration96) 96 (rows96.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (n := 96) (Y := fun _ ↦ AddCommGrpCat.of PUnit) filtration96 (x := (96, s)) rfl)).trans
        (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm (by decide +kernel)

lemma stage_96_iff {s : ℤ} {y : Model96} :
    y ∈ (filtration (isFinite_realizeIn : sphere96.IsFinite)).stage s ↔
      y ∈ filtration96.stage s :=
  ⟨fun h ↦ (step_realizeIn s).le h, fun h ↦ (step_realizeIn s).ge h⟩

/-- Where the table has only permanent lines, all classes of the model are permanent cycles. -/
lemma permanentCycles_96 {s : ℤ}
    (hs : rows96.countP (·.1 = s) = rows96.count (s, .permanent)) :
    permanentCycles sphere96.E (96, s) = ⊤ := by
  have h1 := hasRows_sphere96.card_two s
  have : Finite (StemSpectralSequence.group sphere96.E 2 (96, s)) := Nat.finite_of_card_ne_zero (by
    rw [h1]
    positivity)
  refine permanentCycles_eq_top_of_card (X := sphere96) isFinite_realizeIn (h1.trans ?_)
  rw [hs]
  exact (hasRows_sphere96.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo isFinite_realizeIn hasRows_sphere96.finite) s).symm

/-! ## The maps -/

/-- $`S/2` in the stem $`97` of the model. -/
def moore97 : ConvergingStem 97 := realizeOnly 97 (killedFiltration filtration96)

/-- The map to the top cell. -/
def qMap96 : ShiftMap moore97 sphere96 0 :=
  (ShiftMap.ofRaises 97 96 (killedBy Model96 2).subtype (D := filtration96) fun s y hy ↦ by
    rw [add_zero]
    exact hy).comp (intoIn 96 filtration96 others96 (by lia) card_others96)

lemma nonneg97 : ∀ x ∈ ([13] : List ℤ), 0 ≤ x := by decide

/-- The stem $`97` of the model: one class in filtration $`13`. -/
def stem97 : ConvergingStem 97 := realizeOnly 97 (coordFiltration [13] nonneg97)

/-- The product with $`\eta` on the groups. -/
def ηHom96 : Model96 →+ Coord [13] :=
  AddMonoidHom.pi fun _ ↦ (ZMod.castHom (by decide +kernel :
    2 ∣ 2 ^ chains96[(2 : Fin 6)].1.length) (ZMod 2)).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom (fun c : Fin chains96.length ↦ ZMod (2 ^ chains96[c].1.length))
        (2 : Fin 6))

/-- The value is zero if and only if the coordinate is even. -/
lemma ηHom96_eq_zero {y : Model96} (c : Fin 1) :
    ηHom96 y c = 0 ↔ 2 ∣ (y (2 : Fin 6)).val := by
  have : NeZero (2 ^ chains96[(2 : Fin 6)].1.length) := ⟨by positivity⟩
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (by decide +kernel :
    2 ∣ 2 ^ chains96[(2 : Fin 6)].1.length) (ZMod 2)), ZMod.natCast_zmod_val]
  rfl

lemma ηHom96_mem (s : ℤ) (y : Model96) (hy : y ∈ filtration96.stage s) :
    ηHom96 y ∈ (coordFiltration [13] nonneg97).stage (s + 1) := by
  refine (mem_coord nonneg97).2 fun c hc ↦ (ηHom96_eq_zero c).2 ?_
  have hc' : 13 ≤ s := by
    have h0 : c.1 < 1 := c.2
    obtain rfl : c = ⟨0, by decide⟩ := Fin.ext (by lia)
    change (13 : ℤ) < s + 1 at hc
    lia
  exact mem_96.1 (filtration96.antitone hc' hy) (2 : Fin 6)

/-- The product with $`\eta`. -/
def ηMap96 : ShiftMap sphere96 stem97 1 :=
  (ShiftMap.ofRaises 96 97 ηHom96 ηHom96_mem).precomp
    (outOf 96 filtration96 others96 (by lia) card_others96 _)

/-! ## Coordinates -/

/-- The element $`2^p` in the summand number $`c`. -/
abbrev unit96 (c p : ℕ) : Model96 := StemTable.unit chains96 (c, p)

lemma two_twelve_coord : ∀ (c : Fin chains96.length) (a : ZMod (2 ^ chains96[c].1.length)),
    2 ^ below chains96[c].1 12 ∣ a.val → 2 ^ below chains96[c].1 14 ∣ (2 • a).val →
      2 ^ below chains96[c].1 13 ∣ a.val := by decide +kernel

lemma eta_twelve_coord : ∀ (c : Fin chains96.length) (a : ZMod (2 ^ chains96[c].1.length)),
    2 ^ below chains96[c].1 12 ∣ a.val → (c.1 = 2 → 2 ∣ a.val) →
      2 ^ below chains96[c].1 13 ∣ a.val := by decide +kernel

lemma four_delta_coord : ∀ (c : Fin chains96.length) (a : ZMod (2 ^ chains96[c].1.length)),
    c.1 = 0 → 2 ^ below chains96[c].1 9 ∣ a.val →
      ¬ 2 ^ below chains96[c].1 17 ∣ (2 • 2 • (((2 ^ 0 : ℕ) : ZMod _) + a)).val := by
  decide +kernel

lemma lines_coord : ∀ s ∈ [(6 : ℤ), 13, 17, 47], ∀ (c : Fin chains96.length)
    (a : ZMod (2 ^ chains96[c].1.length)), 2 ^ below chains96[c].1 s ∣ a.val →
      ∃ w : ZMod (2 ^ chains96[c].1.length), 2 • w = 0 ∧ 2 ^ below chains96[c].1 s ∣ w.val ∧
        2 ^ below chains96[c].1 (s + 1) ∣ (a - w).val := by decide +kernel

lemma span_coord : ∀ (c : Fin chains96.length) (a : ZMod (2 ^ chains96[c].1.length)),
    2 ^ below chains96[c].1 8 ∣ a.val → ∀ k : Fin 8, ∀ l : Fin 2, (c.1 = 0 → k.1 = a.val) →
      (c.1 = 3 → l.1 = a.val) → 2 ^ below chains96[c].1 9 ∣
        (a - (k.1 • (if c.1 = 0 then ((2 ^ 0 : ℕ) : ZMod _) else 0) +
          l.1 • (if c.1 = 3 then ((2 ^ 0 : ℕ) : ZMod _) else 0))).val := by decide +kernel

lemma two_unit96 : 2 • unit96 3 0 = 0 := by
  rw [two_nsmul_unit]
  decide +kernel

lemma four_unit96 : 2 • 2 • unit96 1 0 = 0 := by
  rw [two_nsmul_unit, two_nsmul_unit]
  decide +kernel

lemma mem_zero_96 : unit96 0 0 ∈ filtration96.stage 8 := StemTable.unit_mem chains96_ok rfl

lemma exists_d96 : ∃ d, DetectsAt (X := sphere96) 8 d (unit96 0 0) :=
  exists_detectsAt isFinite_realizeIn (stage_96_iff.2 mem_zero_96)

lemma exists_f96 : ∃ f, DetectsAt (X := sphere96) 8 f (unit96 3 0) :=
  exists_detectsAt isFinite_realizeIn (stage_96_iff.2 (StemTable.unit_mem chains96_ok rfl))

lemma ηHom96_not_mem {z : Model96} (hz : z ∈ filtration96.stage 12)
    (h : ηHom96 z ∈ (coordFiltration [13] nonneg97).stage 14) : z ∈ filtration96.stage 13 :=
  mem_96.2 fun c ↦ eta_twelve_coord c (z c) (mem_96.1 hz c) fun hc ↦ by
    obtain rfl : c = (2 : Fin 6) := Fin.ext hc
    exact (ηHom96_eq_zero 0).1 ((mem_coord nonneg97).1 h 0 (by decide))

/-! ## The model -/

/-- *The hypotheses for the stem $`96` at $`2` do not contradict each other.* -/
theorem exists_model_stem96Two : Nonempty (Stem96Two Model96) := ⟨{
  S := sphere96
  finite_S := isFinite_realizeIn
  equiv := AddEquiv.refl _
  raises := fun s x hx ↦
    stage_96_iff.2 (StemTable.doubling_model chains96_ok s x (stage_96_iff.1 hx))
  card_two := hasRows_sphere96.card_two
  card_out := fun r hr s _ ↦ hasRows_sphere96.card_out r hr s
  card_in := hasRows_sphere96.card_in
  five := permanentCycles_96 (by decide +kernel)
  eight := permanentCycles_96 (by decide +kernel)
  M := moore97
  q := qMap96
  two_q := fun x ↦ x.2
  lines := fun s hs ↦ exists_page_of_hom (isFinite_only 97 _) isFinite_realizeIn qMap96
    fun (y : Model96) hy ↦ by
      choose w h2 h3 h4 using fun c ↦ lines_coord s hs c (y c) (mem_96.1 (stage_96_iff.1 hy) c)
      let w' : killedBy Model96 2 := ⟨w, funext h2⟩
      have hw : w' ∈ (killedFiltration filtration96).stage s := mem_96.2 h3
      exact ⟨w', (stage_realizeOnly 97 _ s).ge hw, stage_96_iff.2 (mem_96.2 h4)⟩
  w := ⟨unit96 0 2, by
    change 2 • unit96 0 2 = 0
    rw [two_nsmul_unit]
    decide +kernel⟩
  w_mem := stage_96_iff.2 (StemTable.unit_mem chains96_ok (x := (0, 2)) rfl)
  w_not_mem := fun h ↦ StemTable.unit_not_mem chains96_ok (x := (0, 2)) (t := 16) rfl
    (stage_96_iff.1 h)
  δ := unit96 0 0
  d := exists_d96.choose
  detects_d := exists_d96.choose_spec
  four_delta := fun (y : Model96) hy h ↦ four_delta_coord (0 : Fin 6) (y (0 : Fin 6)) rfl
    (mem_96.1 (stage_96_iff.1 hy) _) (mem_96.1 (stage_96_iff.1 h) (0 : Fin 6))
  v := ⟨unit96 3 0, two_unit96⟩
  f := exists_f96.choose
  detects_f := exists_f96.choose_spec
  f_not_mem := fun h ↦ StemTable.unit_not_mem chains96_ok (x := (3, 0)) (t := 8) rfl
    (stage_96_iff.1 ((mem_stage_succ_iff (X := sphere96) isFinite_realizeIn
      exists_f96.choose_spec).2 h))
  span := fun b hb ↦ by
    obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := sphere96) (x := (96, 8))
      (Set.mem_singleton _) hb
    let y' : Model96 := y
    refine ⟨(y' (0 : Fin 6)).val, (y' (3 : Fin 6)).val,
      (mem_stage_succ_iff (X := sphere96) isFinite_realizeIn (Detects.sub hy
        (Detects.add (detectsAt_nsmul exists_d96.choose_spec _)
          (detectsAt_nsmul exists_f96.choose_spec _)))).1 (stage_96_iff.2 (mem_96.2 fun c ↦ ?_))⟩
    refine span_coord c (y' c)
      (mem_96.1 (stage_96_iff.1 (ConvergingStem.mem_stage isFinite_realizeIn hy)) c)
      ⟨_, ZMod.val_lt (y' (0 : Fin 6))⟩ ⟨_, ZMod.val_lt (y' (3 : Fin 6))⟩ (fun h ↦ ?_) fun h ↦ ?_
    · obtain rfl : c = (0 : Fin 6) := Fin.ext h
      rfl
    · obtain rfl : c = (3 : Fin 6) := Fin.ext h
      rfl
  two_twelve := fun (z : Model96) hz hz' h ↦ hz' (stage_96_iff.2 (mem_96.2 fun c ↦
    two_twelve_coord c (z c) (mem_96.1 (stage_96_iff.1 hz) c) (mem_96.1 (stage_96_iff.1 h) c)))
  T := stem97
  finite_T := isFinite_only 97 _
  η := ηMap96
  two_eta := fun x ↦ two_nsmul_coord (l := [13]) (ηHom96 x)
  eta_twelve := fun (z : Model96) hz hz' h ↦ hz' (stage_96_iff.2
    (ηHom96_not_mem (stage_96_iff.1 hz) ((stage_realizeOnly 97 _ 14).le h)))
  x := unit96 1 0
  x_mem := stage_96_iff.2 (StemTable.unit_mem chains96_ok (x := (1, 0)) rfl)
  x_not_mem := fun h ↦ StemTable.unit_not_mem chains96_ok (x := (1, 0)) (t := 5) rfl
    (stage_96_iff.1 h)
  two_x := fun h ↦ StemTable.unit_not_mem chains96_ok (x := (1, 1)) (t := 6) rfl
    ((congrArg (· ∈ filtration96.stage 7) (two_nsmul_unit (1, 0))).mp (stage_96_iff.1 h))
  a := 2 • unit96 1 0
  two_a := four_unit96
  two_x_sub := (congrArg (· ∈ (filtration (isFinite_realizeIn : sphere96.IsFinite)).stage 12)
    (sub_self (2 • unit96 1 0))).mpr (zero_mem _)
  eta_a := (congrArg (· ∈ (filtration (isFinite_only 97 (coordFiltration [13] nonneg97))).stage 14)
    ((map_nsmul ηHom96 2 (unit96 1 0)).trans (two_nsmul_coord (l := [13]) _))).mpr
      (zero_mem _) }⟩

end AtlasOfSpheres.Conditional
