import AtlasOfSpheres.Theory.Conditional.TwoPrimary102
import AtlasOfSpheres.Theory.Conditional.TwoPrimary106Model

/-!
# The hypotheses for the stem 102 at 2 do not contradict each other

* `exists_page_of_hom`: a map of filtered groups that reaches everything in one filtration does so
  on the pages.
* `exists_model_stem102Two`: all hypotheses of `Stem102Two` hold together in a model, with the whole
  table of the stem.

The model is not the Adams spectral sequence. $`S/2` and the stems $`95` and $`105` have in it only
the classes that the argument names, and the two open classes of the stem $`103` are missing.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-- *From the groups to the pages.* If in filtration $`s` every element is an image from filtration
$`s`, up to filtration $`s + 1`, then every permanent cycle is the image of one, up to classes that
are hit. -/
lemma exists_page_of_hom {m n : ℤ} {X : ConvergingStem m} {Y : ConvergingStem n} (hX : X.IsFinite)
    (hY : Y.IsFinite) (q : ShiftMap X Y 0) {s : ℤ}
    (h : ∀ y ∈ (filtration hY).stage s, ∃ w ∈ (filtration hX).stage s,
      y - q.hom w ∈ (filtration hY).stage (s + 1)) :
    ∀ b ∈ permanentCycles Y.E (n, s + 0), ∃ a ∈ permanentCycles X.E (m, s),
      b - q.page s a ∈ boundaries Y.E (n, s + 0) := fun b hb ↦ by
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := Y) (x := (n, s + 0)) (Set.mem_singleton _) hb
  have hy' := ConvergingStem.mem_stage hY hy
  rw [add_zero] at hy'
  obtain ⟨w, hw, hyw⟩ := h y hy'
  obtain ⟨a, ha⟩ := exists_detectsAt hX hw
  refine ⟨a, mem_permanentCycles ha, (mem_stage_succ_iff hY (Detects.sub hy (q.detects ha))).1 ?_⟩
  rwa [add_zero]

/-! ## The groups -/

/-- The filtrations of the classes with elements of order $`2`. -/
def list102 : List ℤ := [6, 8, 8, 10, 13, 13, 17]

/-- The classes of $`S/2` in the model. -/
def listM102 : List ℤ := [6, 8, 8, 10, 12]

lemma nonneg102 : ∀ x ∈ list102, 0 ≤ x := by decide
lemma nonnegM102 : ∀ x ∈ listM102, 0 ≤ x := by decide
lemma nonneg105N : ∀ x ∈ ([18] : List ℤ), 0 ≤ x := by decide

/-- The group of the stem $`102`, with $`\mathbb{Z}/4` in the filtrations $`10` and $`12`. -/
def filtration102 : FiniteFiltration (ZMod 4 × Coord list102) :=
  (twoStep twoFour (by lia : (0 : ℤ) ≤ 10) (by lia : (10 : ℤ) < 12)).prod
    (coordFiltration list102 nonneg102)

lemma mem_102 {s : ℤ} {x : ZMod 4 × Coord list102} : x ∈ filtration102.stage s ↔
    (x.1 ∈ if s ≤ 10 then (⊤ : AddSubgroup (ZMod 4)) else if s ≤ 12 then twoFour else ⊥) ∧
      x.2 ∈ (coordFiltration list102 nonneg102).stage s := Iff.rfl

lemma card_gr_102 (s : ℤ) :
    Nat.card (filtration102.Gr s) = 2 ^ ([6, 8, 8, 10, 13, 13, 17, 10, 12] : List ℤ).count s := by
  rw [filtration102, FiniteFiltration.card_gr_prod, card_gr_twoStep, card_gr_coord, card_twoFour,
    index_twoFour]
  by_cases h : s = 10
  · subst h
    decide
  by_cases h' : s = 12
  · subst h'
    decide
  · rw [ite_eq_right h, ite_eq_right h', one_mul]
    simp [list102, List.count_cons, Ne.symm h, Ne.symm h']

/-! ## The sphere in the stem 102 -/

/-- The lines that are not permanent. -/
def others102 : StemSpectralSequence := rowsModel 102 (otherRows rows102)

lemma card_others102 (x : ℤ × ℤ) : Nat.card (others102.group 200 x) = 1 :=
  card_rowsModel_late 102 (by lia) (otherRows rows102) (by decide +kernel) x

/-- The sphere, converging in the stem $`102`. -/
def sphere102 : ConvergingStem 102 := realizeIn 102 filtration102 others102 (by lia) card_others102

/-- The model has the table of the stem $`102`. -/
lemma hasRows_sphere102 : HasRows sphere102.E 102 rows102 := by
  have h1 := hasRows_rowsModel 102 (otherRows rows102) (by decide +kernel)
  have h4 := hasRows_graded 102 filtration102
    (rows102.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [card_gr_102, ← (show ((rows102.filter (·.2 = .permanent)).map (·.1)).Perm
        [6, 8, 8, 10, 13, 13, 17, 10, 12] by decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 102 filtration102) 102 (rows102.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (n := 102) (Y := fun _ ↦ AddCommGrpCat.of PUnit) filtration102 (x := (102, s)) rfl)).trans
          (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm (by decide +kernel)

/-- In the stem $`103` the model has only the sources of the table. -/
lemma permanentCycles_103 {s : ℤ}
    (hs : aliveCount ((otherRows rows102).filterMap above) 2 s = 0) :
    permanentCycles sphere102.E (103, s) = ⊤ := by
  have h1 : Nat.card (StemSpectralSequence.group sphere102.E 2 (103, s)) = 1 := by
    refine (card_add others102 (gradedIn 102 filtration102) le_rfl _).trans ?_
    refine (congrArg₂ (· * ·) ?_ (card_gradedInX filtration102 (x := (103, s))
      (by decide : (103 : ℤ) ≠ 102))).trans (one_mul 1)
    exact ((hasRows_above 102 (otherRows rows102) (by decide +kernel)).card_page
      (by decide +kernel) le_rfl s).trans (by rw [hs, pow_zero])
  exact (AddSubgroup.eq_top_iff' _).2 fun a ↦ by
    rw [eq_zero_of_card_one h1 a]
    exact zero_mem _

lemma stage_102_iff {s : ℤ} {y : ZMod 4 × Coord list102} :
    y ∈ (filtration (isFinite_realizeIn : sphere102.IsFinite)).stage s ↔
      y ∈ filtration102.stage s :=
  ⟨fun h ↦ (step_realizeIn s).le h, fun h ↦ (step_realizeIn s).ge h⟩

/-! ## The maps -/

/-- $`S/2` in the stem $`103`. -/
def moore103 : ConvergingStem 103 := realizeOnly 103 (coordFiltration listM102 nonnegM102)

/-- The map to the top cell on the groups. -/
def qHom102 : Coord listM102 →+ ZMod 4 × Coord list102 :=
  (double4.comp (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (⟨4, by decide⟩ : Fin listM102.length))).prod
    (coordMap (pick listM102 list102 [some 0, some 1, some 2, some 3, .none, .none, .none]))

lemma qHom102_mem (s : ℤ) (v : Coord listM102)
    (hv : v ∈ (coordFiltration listM102 nonnegM102).stage s) :
    qHom102 v ∈ filtration102.stage (s + 0) := by
  refine mem_102.2 ⟨?_, coordMap_mem (h := nonnegM102) (by decide +kernel) s v hv⟩
  change double4 (v ⟨4, by decide⟩) ∈ _
  split_ifs with h1 h2
  · trivial
  · exact double4_mem _
  · rw [(mem_coord nonnegM102).1 hv ⟨4, by decide⟩ (by change (12 : ℤ) < s; lia), map_zero]
    exact zero_mem _

/-- The map to the top cell. -/
def qMap102 : ShiftMap moore103 sphere102 0 :=
  (ShiftMap.ofRaises 103 102 qHom102 qHom102_mem).comp
    (intoIn 102 filtration102 others102 (by lia) card_others102)

/-- The stem $`95` of the model: $`\mathbb{Z}/4` in the filtrations $`9` and $`11`. -/
def filtration95 : FiniteFiltration (ZMod 4) :=
  twoStep twoFour (by lia : (0 : ℤ) ≤ 9) (by lia : (9 : ℤ) < 11)

/-- The stem $`95` of the model. -/
def sphere95' : ConvergingStem 95 := realizeOnly 95 filtration95

lemma inl_mem_102 (s : ℤ) (a : ZMod 4) (ha : a ∈ filtration95.stage s) :
    AddMonoidHom.inl (ZMod 4) (Coord list102) a ∈ filtration102.stage (s + 1) := by
  refine mem_102.2 ⟨?_, zero_mem _⟩
  change a ∈ if s ≤ 9 then (⊤ : AddSubgroup (ZMod 4)) else if s ≤ 11 then twoFour else ⊥ at ha
  change a ∈ _
  split_ifs at ha ⊢ <;> first | trivial | lia

/-- The product with $`\sigma`. -/
def σMap102 : ShiftMap sphere95' sphere102 1 :=
  (ShiftMap.ofRaises 95 102 (AddMonoidHom.inl (ZMod 4) (Coord list102)) inl_mem_102).comp
    (intoIn 102 filtration102 others102 (by lia) card_others102)

/-- The stem $`105` of the model: one class in filtration $`18`. -/
def stem105N : ConvergingStem 105 := realizeOnly 105 (coordFiltration [18] nonneg105N)

/-- The product with $`\nu` on the groups. -/
def νHom102 : ZMod 4 × Coord list102 →+ Coord [18] :=
  (coordMap (pick list102 [18] [some 6])).comp (AddMonoidHom.snd _ _)

lemma νHom102_mem (s : ℤ) (y : ZMod 4 × Coord list102) (hy : y ∈ filtration102.stage s) :
    νHom102 y ∈ (coordFiltration [18] nonneg105N).stage (s + 1) :=
  coordMap_mem (h := nonneg102) (by decide +kernel) s y.2 (mem_102.1 hy).2

/-- The product with $`\nu`. -/
def νMap102 : ShiftMap sphere102 stem105N 1 :=
  (ShiftMap.ofRaises 102 105 νHom102 νHom102_mem).precomp
    (outOf 102 filtration102 others102 (by lia) card_others102 _)

/-! ## What the maps reach -/

lemma back_and_forth : ∀ (v : Coord list102) (c : Fin list102.length), list102[c] ≤ 10 →
    v c - coordMap (pick listM102 list102 [some 0, some 1, some 2, some 3, .none, .none, .none])
      (coordMap (pick list102 listM102 [some 0, some 1, some 2, some 3, .none]) v) c = 0 := by
  decide +kernel

lemma coord_10 : ∀ (v : Coord list102) (k : Fin 4) (c : Fin list102.length), list102[c] < 10 + 1 →
    (list102[c] < 10 → v c = 0) →
      v c - (k.1 • (0 : ZMod 2) + (v ⟨3, by decide⟩).val •
        coordMap (pick listM102 list102 [some 0, some 1, some 2, some 3, .none, .none, .none])
          (basis listM102 3) c) = 0 := by decide +kernel

lemma last_102 : ∀ c : Fin list102.length, list102[c] < 17 ∨ c = ⟨6, by decide⟩ := by
  decide +kernel

/-- In the filtrations $`6` and $`8` the first four coordinates come from $`S/2`. -/
lemma reach_low {s : ℤ} (hs : s = 6 ∨ s = 8) {y : ZMod 4 × Coord list102}
    (hy : y ∈ filtration102.stage s) :
    ∃ w ∈ (coordFiltration listM102 nonnegM102).stage s,
      y - qHom102 w ∈ filtration102.stage (s + 1) := by
  refine ⟨coordMap (pick list102 listM102 [some 0, some 1, some 2, some 3, .none]) y.2, ?_, ?_⟩
  · have h := coordMap_mem (h := nonneg102) (h' := nonnegM102) (j := 0) (by decide +kernel :
      ∀ c, ∀ d ∈ pick list102 listM102 [some 0, some 1, some 2, some 3, .none] c,
        list102[d] + 0 ≤ listM102[c]) s y.2 (mem_102.1 hy).2
    rwa [add_zero] at h
  · refine mem_102.2 ⟨?_, (mem_coord nonneg102).2 fun c hc ↦ ?_⟩
    · rw [ite_eq_left (by lia)]
      trivial
    · exact back_and_forth y.2 c (by lia)

/-- In filtration $`12` everything comes from $`S/2`. -/
lemma reach_12 {y : ZMod 4 × Coord list102} (hy : y ∈ filtration102.stage 12) :
    ∃ w ∈ (coordFiltration listM102 nonnegM102).stage 12,
      y - qHom102 w ∈ filtration102.stage (12 + 1) := by
  obtain ⟨h1, h2⟩ := mem_102.1 hy
  have h3 : ∀ a : ZMod 4, (∃ k : ℤ, k • (2 : ZMod 4) = a) → 2 • a = 0 := by
    rintro _ ⟨k, rfl⟩
    rw [smul_comm, show 2 • (2 : ZMod 4) = 0 by decide, smul_zero]
  obtain ⟨b, hb⟩ := exists_double4 y.1 (h3 _ h1)
  refine ⟨fun c ↦ if c.1 = 4 then b else 0, (mem_coord nonnegM102).2 fun c hc ↦ ?_, ?_⟩
  · refine ite_eq_right fun h4 ↦ ?_
    revert hc
    revert c
    decide +kernel
  · refine mem_102.2 ⟨?_, ?_⟩
    · change y.1 - double4 b ∈ _
      rw [hb, sub_self]
      exact zero_mem _
    · have h4 : ∀ b : ZMod 2, coordMap
          (pick listM102 list102 [some 0, some 1, some 2, some 3, .none, .none, .none])
          (fun c ↦ if c.1 = 4 then b else 0) = 0 := by decide +kernel
      change y.2 - coordMap _ _ ∈ _
      rw [h4, sub_zero]
      refine (mem_coord nonneg102).2 fun c hc ↦ (mem_coord nonneg102).1 h2 c ?_
      revert hc
      revert c
      decide +kernel

/-- In filtration $`10` two elements are enough. -/
lemma reach_10 {y : ZMod 4 × Coord list102} (hy : y ∈ filtration102.stage 10) :
    y - (y.1.val • ((1, 0) : ZMod 4 × Coord list102) +
      (y.2 ⟨3, by decide⟩).val • qHom102 (basis listM102 3)) ∈ filtration102.stage (10 + 1) := by
  have h1 : ∀ (a : ZMod 4) (n : ZMod 2), a - (a.val • 1 + n.val • double4 0) = 0 := by
    decide +kernel
  refine mem_102.2 ⟨?_, (mem_coord nonneg102).2 fun c hc ↦ ?_⟩
  · refine (congrArg (· ∈ _) (h1 y.1 (y.2 ⟨3, by decide⟩))).mpr (zero_mem _)
  · exact coord_10 y.2 ⟨y.1.val, ZMod.val_lt _⟩ c hc ((mem_coord nonneg102).1 (mem_102.1 hy).2 c)

lemma νHom102_not_mem {y : ZMod 4 × Coord list102} (hy : y ∈ filtration102.stage 17)
    (h : νHom102 y ∈ (coordFiltration [18] nonneg105N).stage 19) :
    y ∈ filtration102.stage 18 := by
  obtain ⟨h1, h2⟩ := mem_102.1 hy
  refine mem_102.2 ⟨h1, (mem_coord nonneg102).2 fun c hc ↦ ?_⟩
  have h3 : y.2 ⟨6, by decide⟩ = 0 := (mem_coord nonneg105N).1 h 0 (by decide)
  rcases last_102 c with h5 | rfl
  · exact (mem_coord nonneg102).1 h2 c h5
  · exact h3

/-! ## The model -/

lemma two_mem_102 (x : ZMod 4 × Coord list102) : 2 • x ∈ filtration102.stage 12 := by
  refine mem_102.2 ⟨?_, ?_⟩
  · exact ⟨(x.1.val : ℤ),
      (by decide +kernel : ∀ a : ZMod 4, (a.val : ℤ) • (2 : ZMod 4) = 2 • a) x.1⟩
  · have h : (2 • x).2 = 0 := two_nsmul_coord x.2
    rw [h]
    exact zero_mem _

/-- $`2` raises the filtration of the model. -/
lemma raises_102 (s : ℤ) (x : ZMod 4 × Coord list102) (hx : x ∈ filtration102.stage s) :
    2 • x ∈ filtration102.stage (s + 1) := by
  by_cases h : s + 1 ≤ 12
  · exact filtration102.antitone h (two_mem_102 x)
  · have h1 := (mem_102.1 hx).1
    rw [ite_eq_right (by lia)] at h1
    have h2 : 2 • x.1 = 0 := by
      split_ifs at h1
      · obtain ⟨k, hk⟩ := h1
        rw [← hk]
        change 2 • (k • (2 : ZMod 4)) = 0
        rw [smul_comm, show 2 • (2 : ZMod 4) = 0 by decide, smul_zero]
      · rw [AddSubgroup.mem_bot.1 h1, nsmul_zero]
    have h3 : 2 • x = 0 := Prod.ext h2 (two_nsmul_coord x.2)
    rw [h3]
    exact zero_mem _

lemma exists_B102 : ∃ B, DetectsAt (X := sphere95') 11 B (2 • (1 : ZMod 4)) :=
  exists_detectsAt (isFinite_only 95 _) ((stage_realizeOnly 95 filtration95 11).ge
    (AddSubgroup.mem_zmultiples (2 : ZMod 4)))

lemma exists_c102 : ∃ c, DetectsAt (X := sphere102) 10 c ((1, 0) : ZMod 4 × Coord list102) :=
  exists_detectsAt isFinite_realizeIn (stage_102_iff.2 (mem_102.2 ⟨trivial, zero_mem _⟩))

lemma exists_f102 : ∃ f, DetectsAt (X := sphere102) 10 f (qHom102 (basis listM102 3)) :=
  exists_detectsAt isFinite_realizeIn (stage_102_iff.2 (by
    have h := qHom102_mem 10 (basis listM102 3) (basis_mem 3 (by decide +kernel))
    rwa [add_zero] at h))

lemma card_page_105N {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group stem105N.E r (105, s)) = 2 ^ [(18 : ℤ)].count s :=
  (card_realizeOnly_page hr s).trans (card_gr_coord _ s)

/-- *The hypotheses for the stem $`102` at $`2` do not contradict each other.* -/
theorem exists_model_stem102Two : Nonempty (Stem102Two (ZMod 4 × Coord list102)) := ⟨{
  S := sphere102
  finite_S := isFinite_realizeIn
  equiv := AddEquiv.refl _
  raises := fun s x hx ↦ stage_102_iff.2 (raises_102 s x (stage_102_iff.1 hx))
  card_two := hasRows_sphere102.card_two
  card_out := hasRows_sphere102.card_out
  card_in := fun r hr s _ ↦ hasRows_sphere102.card_in r hr s
  seven := permanentCycles_103 (by decide +kernel)
  nine := permanentCycles_103 (by decide +kernel)
  M := moore103
  q := qMap102
  two_q := fun x ↦ Prod.ext (two_double4 _) (two_nsmul_coord (l := list102) _)
  lines := fun s hs ↦ exists_page_of_hom (isFinite_only 103 _) isFinite_realizeIn qMap102
    fun (y : ZMod 4 × Coord list102) hy ↦ by
      have h : ∃ w ∈ (coordFiltration listM102 nonnegM102).stage s,
          y - qHom102 w ∈ filtration102.stage (s + 1) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact reach_low (.inl rfl) (stage_102_iff.1 hy)
        · exact reach_low (.inr rfl) (stage_102_iff.1 hy)
        · exact reach_12 (stage_102_iff.1 hy)
      obtain ⟨w, hw, hyw⟩ := h
      exact ⟨w, (stage_realizeOnly 103 _ s).ge hw, stage_102_iff.2 hyw⟩
  A := sphere95'
  finite_A := isFinite_only 95 _
  σ := σMap102
  β := (1 : ZMod 4)
  B := exists_B102.choose
  detects_B := exists_B102.choose_spec
  h3_B := fun h ↦ by
    have h1 := stage_102_iff.1 ((mem_stage_succ_iff (X := sphere102) isFinite_realizeIn
      (σMap102.detects exists_B102.choose_spec)).2 h)
    have h2 := (mem_102.1 h1).1
    exact absurd (AddSubgroup.mem_bot.1 h2) (by decide +kernel : (2 • 1 : ZMod 4) ≠ 0)
  c := exists_c102.choose
  detects_c := exists_c102.choose_spec
  x := basis listM102 3
  f := exists_f102.choose
  detects_f := exists_f102.choose_spec
  ten := fun b hb ↦ by
    obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := sphere102) (x := (102, 10))
      (Set.mem_singleton _) hb
    refine ⟨(y : ZMod 4 × Coord list102).1.val,
      ((y : ZMod 4 × Coord list102).2 ⟨3, by decide⟩).val,
      (mem_stage_succ_iff (X := sphere102) isFinite_realizeIn (Detects.sub hy
        (Detects.add (detectsAt_nsmul exists_c102.choose_spec _)
          (detectsAt_nsmul exists_f102.choose_spec _)))).1 (stage_102_iff.2 ?_)⟩
    exact reach_10 (stage_102_iff.1 (ConvergingStem.mem_stage isFinite_realizeIn hy))
  N := stem105N
  finite_N := isFinite_only 105 _
  finite_105 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_page_105N le_rfl]
    positivity)
  raises_N := fun s x _ ↦ by
    have h : 2 • x = 0 := two_nsmul_coord (l := [18]) x
    rw [h]
    exact zero_mem _
  gone_105 := fun s h1 h2 ↦ by
    rw [card_page_105N (by lia), List.count_eq_zero.2, pow_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    lia
  ν := νMap102
  nu_17 := fun y hy hy' h ↦ hy' (stage_102_iff.2
    (νHom102_not_mem (stage_102_iff.1 hy) ((stage_realizeOnly 105 _ 19).le h))) }⟩

end AtlasOfSpheres.Conditional
