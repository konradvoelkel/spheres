import AtlasOfSpheres.Theory.Conditional.TwoPrimary86
import AtlasOfSpheres.Theory.Conditional.TwoPrimary96Model

/-!
# The hypotheses for the stem 86 at 2 do not contradict each other

* `exists_model_stem86Two`: all hypotheses of `Stem86Two` hold together in a model, with the whole
  table of the stem.

The model is not the Adams spectral sequence. The stem $`87` has in it only the sources of the
table, and the group of $`S/2` is that of the elements killed by $`2`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-! ## The group -/

/-- The permanent classes, in chains for the product with $`2`. -/
def chains86 : List (List ℤ × ℤ) :=
  [([6, 7, 10], 0), ([11, 12, 13], 0), ([5], 0), ([6], 0), ([7], 0), ([14], 0)]

lemma chains86_ok : ∀ c ∈ chains86,
    c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2 := by decide +kernel

/-- The group of the model. -/
abbrev Model86 : Type := StemTable.Model chains86

/-- Its filtration. -/
def filtration86 : FiniteFiltration Model86 := StemTable.modelFiltration chains86_ok

lemma mem_86 {t : ℤ} {y : Model86} : y ∈ filtration86.stage t ↔
    ∀ c : Fin chains86.length, 2 ^ below chains86[c].1 t ∣ (y c).val :=
  mem_model_iff chains86_ok

/-- The lines that are not permanent. -/
def others86 : StemSpectralSequence := rowsModel 86 (otherRows rows86)

lemma card_others86 (x : ℤ × ℤ) : Nat.card (others86.group 200 x) = 1 :=
  card_rowsModel_late 86 (by lia) (otherRows rows86) (by decide +kernel) x

/-- The Adams spectral sequence of the model. -/
def sphere86 : ConvergingStem 86 := realizeIn 86 filtration86 others86 (by lia) card_others86

/-- The model has the table of the stem $`86`. -/
lemma hasRows_sphere86 : HasRows sphere86.E 86 rows86 := by
  have h1 := hasRows_rowsModel 86 (otherRows rows86) (by decide +kernel)
  have h4 := hasRows_graded 86 filtration86
    (rows86.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [filtration86, StemTable.card_gr_model, ← (show ((rows86.filter
        (·.2 = .permanent)).map (·.1)).Perm (chains86.map (·.1)).flatten by
          decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 86 filtration86) 86 (rows86.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (n := 86) (Y := fun _ ↦ AddCommGrpCat.of PUnit) filtration86 (x := (86, s)) rfl)).trans
        (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm (by decide +kernel)

lemma stage_86_iff {s : ℤ} {y : Model86} :
    y ∈ (filtration (isFinite_realizeIn : sphere86.IsFinite)).stage s ↔
      y ∈ filtration86.stage s :=
  ⟨fun h ↦ (step_realizeIn s).le h, fun h ↦ (step_realizeIn s).ge h⟩

/-- In the stem $`87` the model has only the sources of the table. -/
lemma permanentCycles_87 {s : ℤ}
    (hs : aliveCount ((otherRows rows86).filterMap above) 2 s = 0) :
    permanentCycles sphere86.E (87, s) = ⊤ := by
  have h1 : Nat.card (StemSpectralSequence.group sphere86.E 2 (87, s)) = 1 := by
    refine (card_add others86 (gradedIn 86 filtration86) le_rfl _).trans ?_
    refine (congrArg₂ (· * ·) ?_ (card_gradedInX filtration86 (x := (87, s))
      (by decide : (87 : ℤ) ≠ 86))).trans (one_mul 1)
    exact ((hasRows_above 86 (otherRows rows86) (by decide +kernel)).card_page
      (by decide +kernel) le_rfl s).trans (by rw [hs, pow_zero])
  exact (AddSubgroup.eq_top_iff' _).2 fun a ↦ by
    rw [eq_zero_of_card_one h1 a]
    exact zero_mem _

/-! ## The map -/

/-- $`S/2` in the stem $`87` of the model. -/
def moore87 : ConvergingStem 87 := realizeOnly 87 (killedFiltration filtration86)

/-- The map to the top cell. -/
def qMap86 : ShiftMap moore87 sphere86 0 :=
  (ShiftMap.ofRaises 87 86 (killedBy Model86 2).subtype (D := filtration86) fun s y hy ↦ by
    rw [add_zero]
    exact hy).comp (intoIn 86 filtration86 others86 (by lia) card_others86)

/-- The element $`2^p` in the summand number $`c`. -/
abbrev unit86 (c p : ℕ) : Model86 := StemTable.unit chains86 (c, p)

/-- An element of order $`2` gives a class of $`S/2` with an image that is not hit. -/
lemma line_86 {c p : ℕ} {s : ℤ} (h0 : 2 • unit86 c p = 0)
    (h : (chains86.getD c ([], 0)).1[p]? = some s) :
    ∃ a ∈ permanentCycles moore87.E (87, s),
      qMap86.page s a ∉ boundaries sphere86.E (86, s + 0) := by
  let w : killedBy Model86 2 := ⟨unit86 c p, h0⟩
  have hw : w ∈ (killedFiltration filtration86).stage s :=
    StemTable.unit_mem chains86_ok (x := (c, p)) h
  obtain ⟨a, ha⟩ := exists_detectsAt (X := moore87) (isFinite_only 87 _)
    ((stage_realizeOnly 87 _ s).ge hw)
  refine ⟨a, mem_permanentCycles ha, fun hb ↦ ?_⟩
  have h1 := stage_86_iff.1 ((mem_stage_succ_iff (X := sphere86) isFinite_realizeIn
    (qMap86.detects ha)).2 hb)
  rw [add_zero] at h1
  exact StemTable.unit_not_mem chains86_ok (x := (c, p)) h h1

lemma mem_unit86 {c p : ℕ} {s : ℤ} (h : (chains86.getD c ([], 0)).1[p]? = some s) {y : Model86}
    (hy : y = unit86 c p) :
    y ∈ (filtration (isFinite_realizeIn : sphere86.IsFinite)).stage s ∧
      y ∉ (filtration (isFinite_realizeIn : sphere86.IsFinite)).stage (s + 1) := by
  subst hy
  exact ⟨stage_86_iff.2 (StemTable.unit_mem chains86_ok (x := (c, p)) h),
    fun h1 ↦ StemTable.unit_not_mem chains86_ok (x := (c, p)) h (stage_86_iff.1 h1)⟩

lemma two_unit86 (c : ℕ) : 2 • unit86 c 0 = unit86 c 1 := two_nsmul_unit (c, 0)

lemma two_unit86_four : 2 • unit86 4 0 = 0 := (two_nsmul_unit _).trans (by decide +kernel)

lemma four_unit86 (c : ℕ) : 2 • 2 • unit86 c 0 = unit86 c 2 := by
  rw [two_nsmul_unit, two_nsmul_unit]

lemma eight_coord : ∀ (c : Fin chains86.length) (a : ZMod (2 ^ chains86[c].1.length)),
    2 • 2 • 2 • a = 0 := by decide +kernel

/-! ## The model -/

/-- *The hypotheses for the stem $`86` at $`2` do not contradict each other.* -/
theorem exists_model_stem86Two : Nonempty (Stem86Two Model86) := ⟨{
  S := sphere86
  finite_S := isFinite_realizeIn
  equiv := AddEquiv.refl _
  card_two := hasRows_sphere86.card_two
  card_out := hasRows_sphere86.card_out
  card_in := fun r hr s _ ↦ hasRows_sphere86.card_in r hr s
  five := permanentCycles_87 (by decide +kernel)
  seven := permanentCycles_87 (by decide +kernel)
  ten := fun r hr s _ _ ↦ hasRows_sphere86.card_in r hr s
  M := moore87
  q := qMap86
  two_q := fun x ↦ x.2
  lines := fun s hs ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact line_86 (c := 2) (p := 0) ((two_nsmul_unit _).trans (by decide +kernel)) rfl
    · exact line_86 (c := 3) (p := 0) ((two_nsmul_unit _).trans (by decide +kernel)) rfl
    · exact line_86 (c := 0) (p := 2) ((two_nsmul_unit _).trans (by decide +kernel)) rfl
    · exact line_86 (c := 1) (p := 2) ((two_nsmul_unit _).trans (by decide +kernel)) rfl
    · exact line_86 (c := 5) (p := 0) ((two_nsmul_unit _).trans (by decide +kernel)) rfl
  α := unit86 4 0
  alpha_mem := (mem_unit86 (c := 4) (p := 0) rfl rfl).1
  alpha_not_mem := (mem_unit86 (c := 4) (p := 0) rfl rfl).2
  two_alpha := two_unit86_four
  δ := unit86 0 0
  two_delta := (mem_unit86 (c := 0) (p := 1) rfl (two_unit86 0)).1
  two_delta_not_mem := (mem_unit86 (c := 0) (p := 1) rfl (two_unit86 0)).2
  four_delta := (mem_unit86 (c := 0) (p := 2) rfl (four_unit86 0)).1
  four_delta_not_mem := (mem_unit86 (c := 0) (p := 2) rfl (four_unit86 0)).2
  ε := unit86 1 0
  two_eps := (mem_unit86 (c := 1) (p := 1) rfl (two_unit86 1)).1
  two_eps_not_mem := (mem_unit86 (c := 1) (p := 1) rfl (two_unit86 1)).2
  four_eps := (mem_unit86 (c := 1) (p := 2) rfl (four_unit86 1)).1
  four_eps_not_mem := (mem_unit86 (c := 1) (p := 2) rfl (four_unit86 1)).2
  eight := fun (x : Model86) ↦ funext fun c ↦ eight_coord c (x c) }⟩

end AtlasOfSpheres.Conditional
