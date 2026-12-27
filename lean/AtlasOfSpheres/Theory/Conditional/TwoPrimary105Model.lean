import AtlasOfSpheres.Theory.Conditional.CoordinateModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary105
import AtlasOfSpheres.Theory.Conditional.TwoPrimary108Model

/-!
# The hypotheses for the stem 105 at 2 do not contradict each other

* `exists_model_stem105Two`: all hypotheses of `Stem105Two` hold together in a model. One spectral
  sequence has the table of the stem $`105` and the class $`C_1`, and converges in both stems.

The model is not the Adams spectral sequence. The stems $`95`, $`98` and $`101` have in it only the
classes that the argument names, and $`S/2` has no differentials.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-! ## The groups -/

/-- The filtrations of the six classes of the stem $`105`. -/
def list105 : List ℤ := [10, 18, 18, 21, 52, 53]

/-- The class $`C_1`. -/
def list106 : List ℤ := [6]

/-- The stem $`106` of $`S/2`: the class of $`C_1`, and a lift of each class of the stem $`105`; the
first one lies in filtration $`9`. -/
def listM : List ℤ := [6, 9, 18, 18, 21, 52, 53]

lemma nonneg105 : ∀ x ∈ list105, 0 ≤ x := by decide
lemma nonneg106 : ∀ x ∈ list106, 0 ≤ x := by decide
lemma nonnegM : ∀ x ∈ listM, 0 ≤ x := by decide
lemma nonneg95 : ∀ x ∈ ([5, 9] : List ℤ), 0 ≤ x := by decide
lemma nonnegT : ∀ x ∈ ([6, 11] : List ℤ), 0 ≤ x := by decide
lemma nonneg98 : ∀ x ∈ ([8, 11] : List ℤ), 0 ≤ x := by decide
lemma nonneg101 : ∀ x ∈ ([12] : List ℤ), 0 ≤ x := by decide

/-! ## The sphere in the stems 105 and 106 -/

/-- The lines that are not permanent. -/
def others105 : StemSpectralSequence := rowsModel 105 (otherRows rows105)

lemma card_others105 (x : ℤ × ℤ) : Nat.card (others105.group 200 x) = 1 :=
  card_rowsModel_late 105 (by lia) (otherRows rows105) (by decide +kernel) x

/-- The sphere, converging in the stem $`105`. -/
def sphere105 : ConvergingStem 105 :=
  realizeIn 105 (coordFiltration list105 nonneg105) others105 (by lia) card_others105
    (otherStem 106 (coordFiltration list106 nonneg106))

/-- The same, converging in the stem $`106`. -/
def sphere105' : ConvergingStem 106 :=
  realizeIn 106 (coordFiltration list106 nonneg106) others105 (by lia) card_others105
    (otherStem 105 (coordFiltration list105 nonneg105))

lemma sphere105_E_eq : sphere105'.E = sphere105.E :=
  (realizeIn_E_eq _ _ (by lia) others105 (by lia) card_others105).symm

/-- The model has the table of the stem $`105`. -/
lemma hasRows_sphere105 : HasRows sphere105.E 105 rows105 := by
  have h1 := hasRows_rowsModel 105 (otherRows rows105) (by decide +kernel)
  have h4 := hasRows_graded 105 (coordFiltration list105 nonneg105)
    (rows105.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [card_gr_coord, ← (show ((rows105.filter (·.2 = .permanent)).map (·.1)).Perm list105 by
        decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 105 (coordFiltration list105 nonneg105)
      (otherStem 106 (coordFiltration list106 nonneg106))) 105
      (rows105.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (Y := otherStem 106 (coordFiltration list106 nonneg106))
          (coordFiltration list105 nonneg105) (x := (105, s)) rfl)).trans (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm (by decide +kernel)

/-- The orders of the page $`2` in the stem $`106`: the sources of the differentials, and
$`C_1`. -/
lemma card_sphere105' (s : ℤ) : Nat.card (StemSpectralSequence.group sphere105'.E 2 (106, s)) =
    2 ^ ((otherRows rows105).filterMap above).countP (·.1 = s) * 2 ^ list106.count s := by
  refine (card_realizeIn le_rfl s).trans (congrArg₂ (· * ·) ?_ (card_gr_coord nonneg106 s))
  exact (hasRows_above 105 (otherRows rows105) (by decide +kernel)).card_two s

/-! ## The cofibre of 2 -/

/-- $`S/2` in the stem $`105`: as the sphere, without differentials. -/
def moore105 : ConvergingStem 105 :=
  realizeIn 105 (coordFiltration list105 nonneg105) none le_rfl (card_none 2 le_rfl)
    (otherStem 106 (coordFiltration listM nonnegM))

/-- The same, converging in the stem $`106`. -/
def moore105' : ConvergingStem 106 :=
  realizeIn 106 (coordFiltration listM nonnegM) none le_rfl (card_none 2 le_rfl)
    (otherStem 105 (coordFiltration list105 nonneg105))

lemma card_moore105' {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group moore105'.E r (106, s)) = 2 ^ listM.count s := by
  refine (card_realizeIn hr s).trans ?_
  rw [card_none r hr, one_mul, card_gr_coord]

/-- The map $`i` in the stem $`105`: the identity on the groups. -/
def iMap105 : sphere105 ⟶ moore105 :=
  outOf 105 _ others105 (by lia) card_others105 _ ≫
    intoIn 105 _ none le_rfl (card_none 2 le_rfl) _

/-- The map $`i` in the stem $`106`, on the groups: $`C_1` goes to the first class. -/
def iHom106 : Coord list106 →+ Coord listM :=
  coordMap (pick list106 listM [some 0])

lemma iHom106_mem (s : ℤ) (v : Coord list106)
    (hv : v ∈ (coordFiltration list106 nonneg106).stage s) :
    iHom106 v ∈ (coordFiltration listM nonnegM).stage s := by
  have h := coordMap_mem (j := 0) (h' := nonnegM)
    (f := pick list106 listM [some 0]) (by decide +kernel) s v hv
  rwa [add_zero] at h

/-- The map $`i` in the stem $`106`. -/
def iMap106 : sphere105' ⟶ moore105' :=
  outOf 106 _ others105 (by lia) card_others105 _ ≫
    modelHom (N := none) 106 le_rfl (card_none 2 le_rfl) iHom106 iHom106_mem ≫
    intoIn 106 _ none le_rfl (card_none 2 le_rfl) _

/-- The map to the top cell, on the groups. -/
def qHom105 : Coord listM →+ Coord list105 :=
  coordMap (pick listM list105 [some 1, some 2, some 3, some 4, some 5, some 6])

/-- The map to the top cell. -/
def qMap105 : ShiftMap moore105' sphere105 0 :=
  ((ShiftMap.ofRaises 106 105 qHom105 (F := coordFiltration listM nonnegM)
    (D := coordFiltration list105 nonneg105)
    (coordMap_mem (by decide +kernel))).precomp
      (outOf 106 _ none le_rfl (card_none 2 le_rfl) _)).comp
        (intoIn 105 _ others105 (by lia) card_others105 _)

/-! ## The stems 95, 98 and 101 -/

/-- The stem $`98` of the model, with the classes in $`8` and $`11`. -/
def stem98 : Stem98 where
  B := realizeOnly 98 (coordFiltration [8, 11] nonneg98)
  finite_B := isFinite_realize
  finite_two s := Nat.finite_of_card_ne_zero (by
    rw [card_realizeOnly_page le_rfl, card_gr_coord]
    positivity)
  gap s hs := by
    rw [card_realizeOnly_page (by lia), card_gr_coord, List.count_eq_zero.2, pow_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    lia

/-- The product with $`\sigma`: the class in filtration $`8` goes to the one in $`10`. -/
def σ105 : Coord [8, 11] →+ Coord list105 :=
  coordMap (pick [8, 11] list105 [some 0])

/-- The stage of a model is that of its group. -/
lemma stage_realizeOnly {G : Type} [AddCommGroup G] (n : ℤ) (F : FiniteFiltration G) (s : ℤ) :
    (filtration (isFinite_realize (n := n) (hb := le_rfl) (hN := card_none 2 le_rfl)
      (F := F))).stage s = F.stage s := step_realize s

/-- The filtration of a model is finite. -/
lemma isFinite_only {G : Type} [AddCommGroup G] (n : ℤ) (F : FiniteFiltration G) :
    (realizeOnly n F).IsFinite := isFinite_realize

/-- A group of order $`1` has only zero. -/
lemma eq_zero_of_card_one {A : Type*} [AddCommGroup A] (h : Nat.card A = 1) (a : A) : a = 0 :=
  have := (Nat.card_eq_one_iff_unique.1 h).1
  Subsingleton.elim a 0

lemma page_eq_zero {n : ℤ} {l : List ℤ} {h : ∀ x ∈ l, 0 ≤ x} {s : ℤ} (hs : l.count s = 0)
    (a : ((realizeOnly n (coordFiltration l h)).E.page 2 le_rfl).X (n, s)) : a = 0 :=
  eq_zero_of_card_one ((card_realizeOnly_page le_rfl s).trans (by
    rw [card_gr_coord, hs, pow_zero])) a

/-- The stem $`95` with classes in $`5` and $`9`. -/
def stem95 : ConvergingStem 95 := realizeOnly 95 (coordFiltration [5, 9] nonneg95)

/-- The stem $`106` of $`C\sigma`, with classes in $`6` and $`11`. -/
def cSigma106 : ConvergingStem 106 := realizeOnly 106 (coordFiltration [6, 11] nonnegT)

/-- The product with $`\tilde\nu`. -/
def nuTilde105 : ShiftMap stem95 cSigma106 1 :=
  ShiftMap.ofRaises 95 106 (coordMap (pick [5, 9] [6, 11] [some 0, some 1]))
    (coordMap_mem (by decide +kernel))

/-- The map from $`C\sigma` to the top cell. -/
def qSigma105 : ShiftMap cSigma106 stem98.B 0 :=
  ShiftMap.ofRaises 106 98 (coordMap (pick [6, 11] [8, 11] [.none, some 1]))
    (coordMap_mem (by decide +kernel))

lemma iSigma_mem (s : ℤ) (v : Coord list106)
    (hv : v ∈ (coordFiltration list106 nonneg106).stage s) :
    coordMap (pick list106 [6, 11] [some 0]) v ∈
      (coordFiltration [6, 11] nonnegT).stage s := by
  have h := coordMap_mem (j := 0) (h' := nonnegT) (f := pick list106 [6, 11] [some 0])
    (by decide +kernel) s v hv
  rwa [add_zero] at h

/-- The map $`S \to C\sigma`. -/
def iSigma105 : sphere105' ⟶ cSigma106 :=
  outOf 106 _ others105 (by lia) card_others105 _ ≫
    modelHom (N := none) 106 le_rfl (card_none 2 le_rfl) _ iSigma_mem

/-- The element in filtration $`5`. -/
def y95 : Coord [5, 9] := basis [5, 9] 0

lemma exists_g95 : ∃ g, DetectsAt (X := stem95) 5 g y95 :=
  exists_detectsAt isFinite_realize ((stage_realizeOnly 95 _ 5).ge
    (basis_mem 0 (by decide)))

lemma stage98_eq_zero {s : ℤ} (hs : 12 ≤ s) {x : Coord [8, 11]} (hx : x ∈ stem98.F.stage s) :
    x = 0 := by
  have h1 := (mem_coord nonneg98).1 ((stage_realizeOnly 98 _ s).le hx)
  funext c
  refine h1 c (lt_of_lt_of_le ?_ hs)
  revert c
  decide

lemma nuTilde_y95 : coordMap (pick [5, 9] [6, 11] [some 0, some 1]) (basis [5, 9] 0) =
    basis [6, 11] 0 := by decide +kernel

lemma nu_y95 : qSigma105.hom (nuTilde105.hom (basis [5, 9] 1)) = basis [8, 11] 1 :=
  (by decide +kernel : coordMap (pick [6, 11] [8, 11] [.none, some 1])
    (coordMap (pick [5, 9] [6, 11] [some 0, some 1]) (basis [5, 9] 1)) = basis [8, 11] 1)

lemma nu_y_mem105 : qSigma105.hom (nuTilde105.hom (basis [5, 9] 1)) ∈ stem98.F.stage 11 :=
  (congrArg (· ∈ stem98.F.stage 11) nu_y95).mpr ((stage_realizeOnly 98 _ 11).ge
    (basis_mem (l := [8, 11]) (h := nonneg98) (s := 11) 1 (by decide)))

/-- The facts for $`C_1` hold in the model, for each spectral sequence `S` with a map to that of
$`C\sigma` that is exact. -/
def liftModel {S : ConvergingStem 106} (i : S ⟶ cSigma106)
    (hi : ∀ y, qSigma105.hom y = 0 → ∃ z, onGroups i z = y) :
    CSigmaLift S stem98 (D := Coord list105) σ105 where
  A := stem95
  T := cSigma106
  finite_A := isFinite_only 95 _
  finite_T := isFinite_only 106 _
  i := i
  q := qSigma105
  nuTilde := nuTilde105
  exact := hi
  σ_q := (by decide +kernel : ∀ y : Coord [6, 11],
    σ105 (coordMap (pick [6, 11] [8, 11] [.none, some 1]) y) = 0)
  N := ZMod 2
  j := Pi.evalAddMonoidHom (fun _ ↦ ZMod 2) (0 : Fin 2)
  j_nu _ := rfl
  j_eight x _ hx' h0 := hx' ((stage_realizeOnly 98 _ 9).ge ((mem_coord nonneg98).2
    fun c hc ↦ by
      obtain rfl : c = 0 := by
        revert c
        decide
      exact h0))
  g := exists_g95.choose
  g_mem := mem_permanentCycles exists_g95.choose_spec
  h2_g := page_eq_zero (h := nonneg98) (by decide) _
  g_not_hit h := by
    have h1 := (mem_stage_succ_iff (X := cSigma106) (isFinite_only 106 _)
      (nuTilde105.detects exists_g95.choose_spec)).2 h
    have h2 : nuTilde105.hom y95 = basis [6, 11] 0 := nuTilde_y95
    rw [h2] at h1
    exact basis_not_mem (h := nonnegT) (s := 5 + 1 + 1) (0 : Fin 2) (by decide)
      ((stage_realizeOnly 106 _ _).le h1)
  y := basis [5, 9] 1
  y_mem := (stage_realizeOnly 95 _ 9).ge (basis_mem 1 (by decide))
  nu_y_mem := nu_y_mem105
  nu_y_not_mem h := basis_not_mem (h := nonneg98) (s := 12) (1 : Fin 2) (by decide)
    ((stage_realizeOnly 98 _ 12).le ((congrArg (· ∈ stem98.F.stage 12) nu_y95).mp h))
  card_eleven r hr _ := (card_realizeOnly_page hr 11).trans (by
    rw [card_gr_coord]
    decide)
  fourteen x hx := by
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, stage98_eq_zero (by lia) hx]
    exact Detects.zero_of_mem_next (X := stem98.B) (x := (98, 14 + 0)) (Set.mem_singleton _)
      (zero_mem _)
  fifteen b _ := ⟨0, zero_mem _, (map_zero _).trans
    (page_eq_zero (h := nonneg98) (by decide) b).symm⟩
  fifty x hx _ := stage98_eq_zero (by lia) hx

/-- The facts for $`C_1`, for the sphere of this model. -/
def lift105 : CSigmaLift sphere105' stem98 (D := Coord list105) σ105 :=
  liftModel iSigma105 (by decide +kernel : ∀ y : Coord [6, 11],
    coordMap (pick [6, 11] [8, 11] [.none, some 1]) y = 0 →
      ∃ z : Coord list106, coordMap (pick list106 [6, 11] [some 0]) z = y)

lemma nu_eleven105 : ∀ b : Coord [8, 11], coordMap (pick [8, 11] [12] [some 1]) b = 0 → b 0 = 0 →
    ∀ c, b c = 0 := by decide +kernel

/-- The facts for $`2\sigma u = 0` hold in the model. -/
def double105 : SigmaMultiple stem98 (D := Coord list105) σ105 where
  C := realizeOnly 101 (coordFiltration [12] nonneg101)
  ν := ShiftMap.ofRaises 98 101 (coordMap (pick [8, 11] [12] [some 1]))
    (coordMap_mem (by decide +kernel))
  u := basis [8, 11] 0
  two_u_mem := by
    have h : 2 • basis [8, 11] 0 = 0 := two_nsmul_coord _
    exact (congrArg (· ∈ stem98.F.stage 10) h).mpr (zero_mem _)
  nu_u := two_nsmul_coord (l := [12]) _
  nu_eleven b hb hb' h0 := hb' ((stage_realizeOnly 98 _ 12).ge ((mem_coord nonneg98).2 (by
    have h1 := (mem_coord nonneg98).1 ((stage_realizeOnly 98 _ 11).le hb)
    exact fun c _ ↦ nu_eleven105 b h0 (h1 0 (by decide)) c)))
  c := 0
  e := 0
  detects_e := Detects.zero_of_mem_next (X := stem98.B) (x := (98, 14)) (Set.mem_singleton _)
    (zero_mem _)
  nu_fourteen b _ _ := .inl (by
    rw [page_eq_zero (h := nonneg98) (by decide) b]
    exact zero_mem _)
  K := ⊤
  u_mem := trivial
  e_mem := trivial
  σ_e := map_zero _
  σ_K b _ hb := by
    rw [stage98_eq_zero (by lia) hb]
    exact map_zero _

/-! ## The model -/

lemma sigma_u_105 : σ105 double105.u = basis list105 0 :=
  (by decide +kernel : coordMap (pick [8, 11] list105 [some 0]) (basis [8, 11] 0) = basis list105 0)

lemma exists_c105 : ∃ c, DetectsAt (X := sphere105) 10 c (σ105 double105.u) :=
  exists_detectsAt isFinite_realizeIn ((step_realizeIn 10).ge
    (sigma_u_105 ▸ basis_mem 0 (by decide)))

lemma i_injective105 : Function.Injective (onPageTwo iMap106 6) := by
  have h2 : Nat.card (StemSpectralSequence.group sphere105'.E 2 (106, 6)) = 2 :=
    (card_sphere105' 6).trans (by decide +kernel)
  -- the element on the first class
  obtain ⟨a₀, h0⟩ := exists_detectsAt (X := sphere105') (s := 6) (y := basis list106 0)
    isFinite_realizeIn ((step_realizeIn 6).ge (basis_mem 0 (by decide)))
  have h1 : DetectsAt (X := moore105') 6 (onPageTwo iMap106 6 a₀) (basis listM 0) :=
    (by decide +kernel : iHom106 (basis list106 0) = basis listM 0) ▸ h0.map iMap106
  have h3 : onPageTwo iMap106 6 a₀ ≠ 0 := fun hz ↦ by
    rw [hz] at h1
    have h4 := (mem_stage_succ_iff (X := moore105') isFinite_realizeIn h1).2 (zero_mem _)
    exact basis_not_mem (h := nonnegM) (s := 6 + 1) (0 : Fin 7) (by decide)
      ((step_realizeIn _).le h4)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have h5 : a = a₀ := ((Nat.card_eq_two_iff' (0 : StemSpectralSequence.group sphere105'.E 2
    (106, 6) le_rfl)).1 h2).unique hne fun hz ↦ h3 (hz ▸ map_zero _)
  exact h3 (h5 ▸ ha)

/-- *The hypotheses for the stem $`105` at $`2` do not contradict each other.* -/
theorem exists_model_stem105Two : Nonempty (Stem105Two (Coord list105)) := ⟨{
  S := sphere105
  S' := sphere105'
  E_eq := sphere105_E_eq
  finite_S := isFinite_realizeIn
  finite_S' := isFinite_realizeIn
  equiv := AddEquiv.refl _
  raises := fun s x _ ↦ by
    have h : 2 • x = 0 := two_nsmul_coord (l := list105) x
    rw [h]
    exact zero_mem _
  card_two := hasRows_sphere105.card_two
  card_out := hasRows_sphere105.card_out
  card_in := fun r hr s _ ↦ hasRows_sphere105.card_in r hr s
  finite_106 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_sphere105']
    positivity)
  card_106_low := fun s h0 h6 ↦ (card_sphere105' s).trans (by
    interval_cases s <;> decide +kernel)
  card_106_6 := (card_sphere105' 6).trans (by decide +kernel)
  P := stem98
  σ := σ105
  lift := lift105
  double := double105
  finite_C := isFinite_only 101 _
  c := exists_c105.choose
  detects_c := exists_c105.choose_spec
  M := moore105
  M' := moore105'
  EM_eq := (realizeIn_E_eq _ _ (by lia) none le_rfl (card_none 2 le_rfl)).symm
  finite_M' := isFinite_realizeIn
  i := iMap105
  i' := iMap106
  q := qMap105
  i_two := fun y ↦ (congrArg (onGroups iMap105) (two_nsmul_coord (l := list105) y)).trans
    (map_zero _)
  exact := fun y _ ↦ (by decide +kernel : ∀ y : Coord list105, ∃ x, qHom105 x = y) y
  q_i := (by decide +kernel : ∀ z : Coord list106, qHom105 (iHom106 z) = 0)
  not_over := fun a h ↦ by
    have h0 : a = 0 := eq_zero_of_card_one ((card_moore105' le_rfl 10).trans (by decide)) a
    have h1 : exists_c105.choose = 0 := h.symm.trans (h0 ▸ map_zero _)
    have h2 := exists_c105.choose_spec
    rw [h1] at h2
    have h3 := (mem_stage_succ_iff (X := sphere105) isFinite_realizeIn h2).2 (zero_mem _)
    rw [sigma_u_105] at h3
    exact basis_not_mem (h := nonneg105) (s := 10 + 1) (0 : Fin 6) (by decide)
      ((step_realizeIn _).le h3)
  i_injective := i_injective105
  finite_M_106 := fun s ↦ Nat.finite_of_card_ne_zero (by
    rw [card_moore105' le_rfl]
    positivity)
  card_M_low := fun s h8 h6 ↦ (card_moore105' le_rfl s).trans (by
    rw [List.count_eq_zero.2, pow_zero]
    simp only [listM, List.mem_cons, List.not_mem_nil, or_false]
    lia)
  card_M_6 := (card_moore105' le_rfl 6).trans (by decide)
  card_M_8 := (card_moore105' (by lia) 8).trans (by decide)
  card_M_9 := (card_moore105' le_rfl 9).trans (by decide)
  K := ⊥
  two_mem := two_nsmul_coord (l := list105)
  K_inf := fun y hy _ ↦ hy
  not_hit := fun b hb hb' h ↦ by
    obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := sphere105) (x := (105, 21))
      (Set.mem_singleton _) hb
    have h1 : DetectsAt (X := moore105) 21 (onPageTwo iMap105 21 b) y := hy.map iMap105
    have h2 := (mem_stage_succ_iff (X := moore105) isFinite_realizeIn h1).2
      ((mem_boundaries_iff _).2 ⟨12, by lia, h⟩)
    exact hb' ((mem_stage_succ_iff (X := sphere105) isFinite_realizeIn hy).1
      ((step_realizeIn _).ge ((step_realizeIn _).le h2))) }⟩

end AtlasOfSpheres.Conditional
