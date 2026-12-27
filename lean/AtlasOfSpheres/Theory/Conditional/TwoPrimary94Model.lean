import AtlasOfSpheres.Theory.Conditional.TwoPrimary106Model
import AtlasOfSpheres.Theory.Conditional.TwoPrimary94

/-!
# The hypotheses for the stem 94 at 2 do not contradict each other

* `exists_model_stem94Two`: all hypotheses of `Stem94Two` hold together in a model. One spectral
  sequence has the table of the stem $`94` and the two open classes of the stem $`95`, and converges
  in both stems.

The model is not the Adams spectral sequence. The stems $`92` and $`93` have in it only the classes
$`u` and $`\eta u`, and the summand $`\mathbb{Z}/4` is put on the class in filtration $`11`; the
hypotheses do not say on which class it lies.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-! ## The groups -/

/-- The filtrations of the classes of the stem $`94` with elements of order $`2`. -/
def list94 : List ℤ := [4, 6, 6, 9, 10]

lemma nonneg94 : ∀ x ∈ list94, 0 ≤ x := by decide
lemma nonneg94T : ∀ x ∈ (11 :: list94), 0 ≤ x := by decide
lemma nonneg93 : ∀ x ∈ ([13] : List ℤ), 0 ≤ x := by decide
lemma nonneg92 : ∀ x ∈ ([12] : List ℤ), 0 ≤ x := by decide

/-- The group of the stem $`94`, with $`\mathbb{Z}/4` in the filtrations $`11` and $`16`. -/
def filtration94 : FiniteFiltration (ZMod 4 × Coord list94) :=
  (twoStep twoFour (by lia : (0 : ℤ) ≤ 11) (by lia : (11 : ℤ) < 16)).prod
    (coordFiltration list94 nonneg94)

lemma mem_94 {s : ℤ} {x : ZMod 4 × Coord list94} : x ∈ filtration94.stage s ↔
    (x.1 ∈ if s ≤ 11 then (⊤ : AddSubgroup (ZMod 4)) else if s ≤ 16 then twoFour else ⊥) ∧
      x.2 ∈ (coordFiltration list94 nonneg94).stage s := Iff.rfl

lemma card_gr_94 (s : ℤ) :
    Nat.card (filtration94.Gr s) = 2 ^ ([4, 6, 6, 9, 10, 11, 16] : List ℤ).count s := by
  rw [filtration94, FiniteFiltration.card_gr_prod, card_gr_twoStep, card_gr_coord, card_twoFour,
    index_twoFour]
  by_cases h : s = 11
  · subst h
    decide
  by_cases h' : s = 16
  · subst h'
    decide
  · rw [ite_eq_right h, ite_eq_right h', one_mul]
    simp [list94, List.count_cons, Ne.symm h, Ne.symm h']

/-! ## The sphere in the stems 94 and 95 -/

/-- The lines that are not permanent. -/
def others94 : StemSpectralSequence := rowsModel 94 (otherRows rows94)

lemma card_others94 (x : ℤ × ℤ) : Nat.card (others94.group 200 x) = 1 :=
  card_rowsModel_late 94 (by lia) (otherRows rows94) (by decide +kernel) x

/-- The sphere, converging in the stem $`94`. -/
def sphere94 : ConvergingStem 94 :=
  realizeIn 94 filtration94 others94 (by lia) card_others94
    (otherStem 95 (coordFiltration [5, 9] nonneg95))

/-- The same, converging in the stem $`95`. -/
def sphere95 : ConvergingStem 95 :=
  realizeIn 95 (coordFiltration [5, 9] nonneg95) others94 (by lia) card_others94
    (otherStem 94 filtration94)

lemma sphere94_E_eq : sphere95.E = sphere94.E :=
  (realizeIn_E_eq _ _ (by lia) others94 (by lia) card_others94).symm

/-- The model has the table of the stem $`94`. -/
lemma hasRows_sphere94 : HasRows sphere94.E 94 rows94 := by
  have h1 := hasRows_rowsModel 94 (otherRows rows94) (by decide +kernel)
  have h4 := hasRows_graded 94 filtration94
    (rows94.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [card_gr_94, ← (show ((rows94.filter (·.2 = .permanent)).map (·.1)).Perm
        [4, 6, 6, 9, 10, 11, 16] by decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 94 filtration94
      (otherStem 95 (coordFiltration [5, 9] nonneg95))) 94
      (rows94.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (Y := otherStem 95 (coordFiltration [5, 9] nonneg95)) filtration94
          (x := (94, s)) rfl)).trans (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm (by decide +kernel)

/-- The orders on the page $`r` in the stem $`95`. -/
lemma card_sphere95 {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group sphere95.E r (95, s)) =
      2 ^ aliveCount ((otherRows rows94).filterMap above) r s * 2 ^ [(5 : ℤ), 9].count s := by
  refine (card_realizeIn hr s).trans (congrArg₂ (· * ·) ?_ (card_gr_coord nonneg95 s))
  exact (hasRows_above 94 (otherRows rows94) (by decide +kernel)).card_page
    (by decide +kernel) hr s

lemma y95_mem (k : Fin 2) : basis [5, 9] k.1 ∈ (filtration (isFinite_realizeIn :
    sphere95.IsFinite)).stage [(5 : ℤ), 9][k] :=
  (step_realizeIn _).ge (basis_mem _ (by revert k; decide))

lemma y95_not_mem (k : Fin 2) : basis [5, 9] k.1 ∉ (filtration (isFinite_realizeIn :
    sphere95.IsFinite)).stage ([(5 : ℤ), 9][k] + 1) := fun h ↦
  basis_not_mem (h := nonneg95) k (lt_add_one _) ((step_realizeIn _).le h)

/-! ## The cofibre of η and the stems 92 and 93 -/

/-- The cofibre of $`\eta` in the stem $`94`: without the class in filtration $`16`. -/
def cEta94 : ConvergingStem 94 := realizeOnly 94 (coordFiltration (11 :: list94) nonneg94T)

/-- The map $`S \to C\eta` on the groups. -/
def iHom94 : ZMod 4 × Coord list94 →+ Coord (11 :: list94) where
  toFun x := Fin.cons (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.1) x.2
  map_zero' := funext fun c ↦ Fin.cases (map_zero _) (fun _ ↦ rfl) c
  map_add' _ _ := funext fun c ↦ Fin.cases (map_add _ _ _) (fun _ ↦ rfl) c

lemma iHom94_mem (s : ℤ) (x : ZMod 4 × Coord list94) (hx : x ∈ filtration94.stage s) :
    iHom94 x ∈ (coordFiltration (11 :: list94) nonneg94T).stage s := by
  obtain ⟨h1, h2⟩ := mem_94.1 hx
  refine (mem_coord _).2 fun c ↦ Fin.cases (fun hc ↦ ?_) (fun c hc ↦ ?_) c
  · have h11 : ¬ s ≤ 11 := not_le.2 hc
    rw [ite_eq_right h11] at h1
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.1 = 0
    refine cast_twoFour _ ?_
    split_ifs at h1
    · exact h1
    · rw [AddSubgroup.mem_bot.1 h1]
      exact zero_mem _
  · exact (mem_coord nonneg94).1 h2 c hc

/-- The map $`S \to C\eta`. -/
def iMap94 : sphere94 ⟶ cEta94 :=
  outOf 94 _ others94 (by lia) card_others94 _ ≫
    modelHom (N := none) 94 le_rfl (card_none 2 le_rfl) iHom94 iHom94_mem

/-- The stem $`93` of the model: the class of $`\eta u`. -/
def stem93 : ConvergingStem 93 := realizeOnly 93 (coordFiltration [13] nonneg93)

/-- The stem $`92` of the model: the class of $`u`. -/
def stem92 : ConvergingStem 92 := realizeOnly 92 (coordFiltration [12] nonneg92)

/-- The product with $`\eta` from the stem $`93`, on the groups. -/
def etaHom94 : Coord [13] →+ ZMod 4 × Coord list94 :=
  (AddMonoidHom.inl _ _).comp (double4.comp (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (0 : Fin 1)))

lemma etaHom94_mem (s : ℤ) (z : Coord [13])
    (hz : z ∈ (coordFiltration [13] nonneg93).stage s) :
    etaHom94 z ∈ filtration94.stage (s + 1) := by
  refine mem_94.2 ⟨?_, zero_mem _⟩
  change double4 (z 0) ∈ _
  split_ifs with h1 h2
  · trivial
  · exact double4_mem _
  · rw [(mem_coord nonneg93).1 hz 0 (by change (13 : ℤ) < s; lia), map_zero]
    exact zero_mem _

/-- The product with $`\eta` from the stem $`93`. -/
def etaMap94 : ShiftMap stem93 sphere94 1 :=
  (ShiftMap.ofRaises 93 94 etaHom94 etaHom94_mem).comp
    (intoIn 94 _ others94 (by lia) card_others94 _)

/-- The product with $`2` in the stem $`93`. -/
def twoMap93 : ShiftMap stem93 stem93 1 :=
  ShiftMap.ofRaises 93 93 (nsmulAddMonoidHom 2) fun s z _ ↦ by
    have h : nsmulAddMonoidHom 2 z = 0 := two_nsmul_coord z
    rw [h]
    exact zero_mem _

/-- The cofibre of $`\eta` in the stem $`95`: nothing. -/
def cEta95 : ConvergingStem 95 := realizeOnly 95 (coordFiltration [] (by simp))

/-- The map to the top cell: zero. -/
def qMap95 : ShiftMap cEta95 stem93 0 :=
  ShiftMap.ofRaises 95 93 0 fun _ _ _ ↦ zero_mem _

/-! ## The model -/

/-- Every permanent cycle of a position without a class is zero. -/
lemma mem_boundaries_93 {s : ℤ} (hs : s ≠ 13) (b : (stem93.E.page 2 le_rfl).X (93, s)) :
    b ∈ boundaries stem93.E (93, s) := by
  rw [page_eq_zero (h := nonneg93) (List.count_eq_zero.2 (by simpa using hs)) b]
  exact zero_mem _

lemma detects_zero_93 {y : stem93.Group} (hy : y = 0) : DetectsAt (X := stem93) 13 0 y := by
  subst hy
  exact Detects.zero_of_mem_next (X := stem93) (x := (93, 13)) (Set.mem_singleton _) (zero_mem _)

lemma exists_c93 : ∃ c, DetectsAt (X := stem93) 13 c (basis [13] 0) :=
  exists_detectsAt isFinite_realize ((stage_realizeOnly 93 _ 13).ge (basis_mem 0 (by decide)))

lemma card_page_93 {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group stem93.E r (93, s)) = 2 ^ [(13 : ℤ)].count s :=
  (card_realizeOnly_page hr s).trans (card_gr_coord _ s)

lemma card_page_92 {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group stem92.E r (92, s)) = 2 ^ [(12 : ℤ)].count s :=
  (card_realizeOnly_page hr s).trans (card_gr_coord _ s)

lemma card_page_T {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group cEta94.E r (94, s)) = 2 ^ (11 :: list94).count s :=
  (card_realizeOnly_page hr s).trans (card_gr_coord _ s)

/-- Twice an element of the model lies in filtration $`16`. -/
lemma two_mem_94 (x : ZMod 4 × Coord list94) : 2 • x ∈ filtration94.stage 16 := by
  refine mem_94.2 ⟨?_, ?_⟩
  · change 2 • x.1 ∈ twoFour
    exact ⟨(x.1.val : ℤ), by
      change (x.1.val : ℤ) • (2 : ZMod 4) = 2 • x.1
      revert x
      exact fun x ↦ (by decide +kernel : ∀ a : ZMod 4, (a.val : ℤ) • (2 : ZMod 4) = 2 • a) x.1⟩
  · have h : (2 • x).2 = 0 := two_nsmul_coord x.2
    rw [h]
    exact zero_mem _

/-- $`2` raises the filtration of the model. -/
lemma raises_94 (s : ℤ) (x : ZMod 4 × Coord list94) (hx : x ∈ filtration94.stage s) :
    2 • x ∈ filtration94.stage (s + 1) := by
  by_cases h : s + 1 ≤ 16
  · exact filtration94.antitone h (two_mem_94 x)
  · have h1 := (mem_94.1 hx).1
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

/-- *The hypotheses for the stem $`94` at $`2` do not contradict each other.* -/
theorem exists_model_stem94Two : Nonempty (Stem94Two (ZMod 4 × Coord list94)) := ⟨{
  S := sphere94
  A := sphere95
  E_eq := sphere94_E_eq
  finite_S := isFinite_realizeIn
  finite_A := isFinite_realizeIn
  equiv := AddEquiv.refl _
  raises := fun s x hx ↦ (step_realizeIn _).ge (raises_94 s x ((step_realizeIn s).le hx))
  card_two := hasRows_sphere94.card_two
  card_out := hasRows_sphere94.card_out
  card_in := fun r hr s _ ↦ hasRows_sphere94.card_in r hr s
  finite_95 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_sphere95 le_rfl]
    positivity)
  five := permanentCycles_eq_top_of_mem (X := sphere95) isFinite_realizeIn
    ((card_sphere95 le_rfl 5).trans (by decide +kernel)) (y95_mem 0) (y95_not_mem 0)
  card_95_9 := (card_sphere95 (by lia) 9).trans (by decide +kernel)
  y := basis [5, 9] 1
  y_mem := y95_mem 1
  y_not_mem := y95_not_mem 1
  double := fun s _ x hx ↦ ⟨x, hx, by rw [sub_self]; exact zero_mem _,
    (step_realizeIn _).ge (two_mem_94 x)⟩
  T := cEta94
  finite_T := isFinite_only 94 _
  finite_T_94 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_page_T le_rfl]
    positivity)
  gone_T := fun s hs ↦ by
    rw [card_page_T (by lia), List.count_eq_zero.2, pow_zero]
    simp only [list94, List.mem_cons, List.not_mem_nil, or_false]
    lia
  i := iMap94
  N := stem93
  finite_N := isFinite_only 93 _
  finite_93 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_page_93 le_rfl]
    positivity)
  gone_93 := fun s hs ↦ by
    rw [card_page_93 (by lia), List.count_eq_zero.2, pow_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    lia
  η' := etaMap94
  exact := (by decide +kernel : ∀ x : ZMod 4 × Coord list94, iHom94 x = 0 → ∃ z, etaHom94 z = x)
  two_eta := (by decide +kernel : ∀ z : Coord [13], 2 • etaHom94 z = 0)
  eta_five := fun z _ hz ↦ absurd ((stage_realizeOnly 93 _ 6).ge ((mem_coord nonneg93).2
    fun c hc ↦ absurd hc (by revert c; decide))) hz
  U := cEta95
  q := qMap95
  eta_q := fun x ↦ map_zero etaHom94
  lines := fun s hs b _ ↦ ⟨0, zero_mem _, mem_boundaries_93 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    lia) _⟩
  L := stem92
  finite_L := isFinite_only 92 _
  finite_92 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_page_92 le_rfl]
    positivity)
  raises_L := fun s x _ ↦ by
    have h : 2 • x = 0 := two_nsmul_coord (l := [12]) x
    rw [h]
    exact zero_mem _
  gone_92 := fun s hs ↦ by
    rw [card_page_92 (by lia), List.count_eq_zero.2, pow_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    lia
  η := coordMap (pick [12] [13] [some 0])
  u := basis [12] 0
  u_mem := (stage_realizeOnly 92 _ 12).ge (basis_mem 0 (by decide))
  c := exists_c93.choose
  detects_c := (congrArg (DetectsAt (X := stem93) 13 exists_c93.choose) (by decide +kernel :
    coordMap (pick [12] [13] [some 0]) (basis [12] 0) = basis [13] 0)).mpr exists_c93.choose_spec
  x := 0
  f := 0
  detects_f := detects_zero_93 rfl
  g := 0
  p := 0
  detects_g := detects_zero_93 (nsmul_zero 2)
  thirteen := fun b _ ↦ by
    have hc : exists_c93.choose ≠ 0 := fun h0 ↦ by
      have h := exists_c93.choose_spec
      rw [h0] at h
      exact basis_not_mem (h := nonneg93) (s := 13 + 1) (0 : Fin 1) (by decide)
        ((stage_realizeOnly 93 _ _).le
          ((mem_stage_succ_iff (X := stem93) (isFinite_only 93 _) h).2 (zero_mem _)))
    by_cases hb : b = 0
    · refine ⟨0, 0, 0, ?_⟩
      rw [hb]
      simp only [zero_nsmul, add_zero, sub_zero]
      exact zero_mem _
    · refine ⟨0, 1, 0, ?_⟩
      have h2 : Nat.card (StemSpectralSequence.group stem93.E 2 (93, 13)) = 2 :=
        (card_page_93 le_rfl 13).trans (by decide)
      rw [((Nat.card_eq_two_iff' (0 : StemSpectralSequence.group stem93.E 2 (93, 13)
        le_rfl)).1 h2).unique hb hc]
      simp only [zero_nsmul, one_nsmul, add_zero, zero_add, sub_self]
      exact zero_mem _
  t := twoMap93
  t_hom := fun _ ↦ rfl
  h0_lines := fun s hs b _ ↦ ⟨0, zero_mem _, mem_boundaries_93 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    lia) _⟩
  W := ZMod 4
  j := double4.comp (Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (0 : Fin 1))
  r := (AddMonoidHom.pi fun _ ↦ (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom :
    ZMod 4 →+ Coord [12])
  e := AddMonoidHom.inl _ _
  exact_W := fun x _ ↦ by
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) (x 0)
    exact ⟨a, funext fun c ↦ by
      obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
      exact ha⟩
  two_W := (by decide +kernel : ∀ w : ZMod 4, 2 • w = double4 (coordMap (pick [12] [13] [some 0])
    (fun _ ↦ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) w) 0))
  extend := fun _ ↦ rfl }⟩

end AtlasOfSpheres.Conditional
