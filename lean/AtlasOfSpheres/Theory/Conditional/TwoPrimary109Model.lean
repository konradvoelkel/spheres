import AtlasOfSpheres.Theory.Conditional.MapModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary109

/-!
# The hypotheses for the stem 109 at 2 do not contradict each other

* `realizeIn`: as `realize` in `MapModel.lean`, but with the graded group in one stem only, because
  the hypotheses for $`109` also speak of the stem $`108`.
* `exists_model_stem109Two`: all hypotheses of `Stem109Two` hold together in a model.
* `exists_hasRowsExcept_diff_eq_zero`: the table alone allows $`d_5(D_{11}) = 0`, and then the order
  is not $`2^6`. So the facts over $`\mathbb{C}` are needed.

The model is not the Adams spectral sequence.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits Opposite TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

variable {G P : Type} [AddCommGroup G] [AddCommGroup P]

section In

/-- The graded group of a filtration in the stem $`n`, and in the other stems the groups $`Y`, by
default zero. -/
def gradedInX (n : ℤ) (F : FiniteFiltration G)
    (Y : ℤ × ℤ → AddCommGrpCat.{0} := fun _ ↦ AddCommGrpCat.of PUnit)
    (x : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if x.1 = n then (FilteredObject.gr x.2).obj (filteredObject F) else Y x

/-- The same as a spectral sequence without differentials. -/
def gradedIn (n : ℤ) (F : FiniteFiltration G)
    (Y : ℤ × ℤ → AddCommGrpCat.{0} := fun _ ↦ AddCommGrpCat.of PUnit) :
    StemSpectralSequence := constant (gradedInX n F Y)

variable {Y : ℤ × ℤ → AddCommGrpCat.{0}}

lemma gradedInX_eq {n : ℤ} (F : FiniteFiltration G) {x : ℤ × ℤ} (h : x.1 = n) :
    gradedInX n F Y x = (FilteredObject.gr x.2).obj (filteredObject F) := ite_eq_left h

lemma card_gradedInX {n : ℤ} (F : FiniteFiltration G) {x : ℤ × ℤ} (h : x.1 ≠ n) :
    Nat.card (gradedInX n F (x := x)) = 1 := by
  rw [gradedInX, ite_eq_right h]
  exact Nat.card_unique (α := PUnit)

/-- The projection to the stem $`n`, at one position. -/
def toInX (n : ℤ) (F : FiniteFiltration G) (Y : ℤ × ℤ → AddCommGrpCat.{0}) (x : ℤ × ℤ) :
    (FilteredObject.gr x.2).obj (filteredObject F) ⟶ gradedInX n F Y x :=
  if h : x.1 = n then eqToHom (gradedInX_eq F h).symm else 0

/-- The inclusion of the stem $`n`, at one position. -/
def ofInX (n : ℤ) (F : FiniteFiltration G) (Y : ℤ × ℤ → AddCommGrpCat.{0}) (x : ℤ × ℤ) :
    gradedInX n F Y x ⟶ (FilteredObject.gr x.2).obj (filteredObject F) :=
  if h : x.1 = n then eqToHom (gradedInX_eq F h) else 0

lemma toInX_eq {n : ℤ} (F : FiniteFiltration G) {x : ℤ × ℤ} (h : x.1 = n) :
    toInX n F Y x = eqToHom (gradedInX_eq F h).symm := dite_eq_left h

lemma ofInX_eq {n : ℤ} (F : FiniteFiltration G) {x : ℤ × ℤ} (h : x.1 = n) :
    ofInX n F Y x = eqToHom (gradedInX_eq F h) := dite_eq_left h

/-- The projection to the stem $`n`. -/
def toIn (n : ℤ) (F : FiniteFiltration G) (Y : ℤ × ℤ → AddCommGrpCat.{0}) :
    graded F ⟶ gradedIn n F Y := constantMap (toInX n F Y)

/-- The inclusion of the stem $`n`. -/
def ofIn (n : ℤ) (F : FiniteFiltration G) (Y : ℤ × ℤ → AddCommGrpCat.{0}) :
    gradedIn n F Y ⟶ graded F := constantMap (ofInX n F Y)

variable {n : ℤ} {F : FiniteFiltration G}

lemma isIso_ofIn {x : ℤ × ℤ} (h : x.1 = n) : IsIso ((ofIn n F Y).limitPageMap x) := by
  have h1 := SpectralSequence.Hom.limitPageMap_comp_limitPageIsoPageX_hom (ofIn n F Y) x 2 le_rfl
    (stabilisesAt_constant _ x) (stabilisesAt_constant _ x)
  have h2 : IsIso (((ofIn n F Y).hom 2 le_rfl).f x) := by
    change IsIso (ofInX n F Y x)
    rw [ofInX_eq F h]
    infer_instance
  exact IsIso.of_isIso_fac_right (h1.trans rfl)

lemma toIn_ofIn {x : ℤ × ℤ} (h : x.1 = n) :
    (toIn n F Y).limitPageMap x ≫ (ofIn n F Y).limitPageMap x = 𝟙 _ := by
  have h1 := SpectralSequence.Hom.limitPageMap_comp_limitPageIsoPageX_hom
    (toIn n F Y ≫ ofIn n F Y) x 2 le_rfl (stabilisesAt_constant _ x) (stabilisesAt_constant _ x)
  have h2 : ((toIn n F Y ≫ ofIn n F Y).hom 2 le_rfl).f x = 𝟙 _ := by
    change toInX n F Y x ≫ ofInX n F Y x = 𝟙 _
    rw [toInX_eq F h, ofInX_eq F h, eqToHom_trans, eqToHom_refl]
  rw [h2] at h1
  rw [← SpectralSequence.limitPageMap_comp]
  exact (cancel_mono _).1 (h1.trans ((Category.comp_id _).trans (Category.id_comp _).symm))

variable (n F)

/-- *The group with this filtration is a limit*, with its graded group in the stem $`n` only. -/
def realizeIn (N : StemSpectralSequence) {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1)
    (Y : ℤ × ℤ → AddCommGrpCat.{0} := fun _ ↦ AddCommGrpCat.of PUnit) : ConvergingStem n where
  E := N.add (gradedIn n F Y)
  H _ := filteredObject F
  V :=
    { hasLimitPageAt := fun _ _ ↦ inferInstance
      comparison := fun x hx ↦
        have := isIso_sndHom N (gradedIn n F Y) hb hN x
        have := isIso_ofIn (Y := Y) (F := F) (neg_inj.1 (Set.mem_singleton_iff.1 hx))
        asIso ((sndHom N (gradedIn n F Y)).limitPageMap x) ≪≫ asIso ((ofIn n F Y).limitPageMap x) ≪≫
          (graded F).limitPageIsoPageX x 2 le_rfl (stabilisesAt_constant _ x)
      isZero_gr := fun _ hm s h ↦ (h ⟨(n, s), rfl, (Set.mem_singleton_iff.1 hm).symm⟩).elim }

/-- The map from the graded group alone. -/
def intoIn (N : StemSpectralSequence) {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1)
    (Y : ℤ × ℤ → AddCommGrpCat.{0} := fun _ ↦ AddCommGrpCat.of PUnit) :
    realizeOnly n F ⟶ realizeIn n F N hb hN Y where
  f := sndHom none (graded F) ≫ toIn n F Y ≫ inrHom N (gradedIn n F Y)
  h _ := 𝟙 _
  comm x hx := by
    have h3 : (sndHom none (graded F) ≫ toIn n F Y ≫ inrHom N (gradedIn n F Y)).limitPageMap x ≫
        (sndHom N (gradedIn n F Y)).limitPageMap x ≫ (ofIn n F Y).limitPageMap x =
          (sndHom none (graded F)).limitPageMap x := by
      rw [← Category.assoc, ← SpectralSequence.limitPageMap_comp, Category.assoc, Category.assoc,
        inrHom_sndHom, Category.comp_id, SpectralSequence.limitPageMap_comp, Category.assoc,
        toIn_ofIn (neg_inj.1 (Set.mem_singleton_iff.1 hx)), Category.comp_id]
    have h4 : (FilteredObject.gr (stemDegrees.fil x)).map (𝟙 (filteredObject F)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) h4).trans (Category.comp_id _)).symm
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h3))

variable {n F} {N : StemSpectralSequence} {b : ℤ} {hb : 2 ≤ b}
  {hN : ∀ x, Nat.card (N.group b x) = 1}

lemma step_realizeIn (s : ℤ) : step (realizeIn n F N hb hN Y) (-n) s = F.stage s :=
  step_realize (n := n) (hb := le_rfl) (hN := card_none 2 le_rfl) s

lemma isFinite_realizeIn : (realizeIn n F N hb hN Y).IsFinite where
  zero := (step_realizeIn 0).trans F.stage_zero
  exists_eq_bot := by
    obtain ⟨M, hM⟩ := F.exists_stage_eq_bot
    exact ⟨M, (step_realizeIn M).trans hM⟩

/-- A class from the graded group that detects something of higher filtration is zero. -/
lemma eq_zero_of_detects_intoIn {t : ℤ} {a : ((realizeOnly n F).E.page 2 le_rfl).X (n, t)} {p : G}
    (h : DetectsAt (X := realizeIn n F N hb hN Y) t (onPageTwo (intoIn n F N hb hN Y) t a) p)
    (hp : p ∈ F.stage (t + 1)) : a = 0 := by
  obtain ⟨p', -, hp'⟩ := exists_detects_realizeOnly t a
  have h1 : DetectsAt (X := realizeIn n F N hb hN Y) t (onPageTwo (intoIn n F N hb hN Y) t a) p' :=
    hp'.map (intoIn n F N hb hN Y)
  have h2 : DetectsAt (X := realizeIn n F N hb hN Y) t 0 (p' - p) := by
    have := Detects.sub h1 h
    rwa [sub_self] at this
  have h3 := (step_realizeIn (hN := hN) (t + 1)).le
    ((Detects.mem_next_iff (X := realizeIn n F N hb hN Y) (x := (n, t)) h2).2 (zero_mem _))
  refine eq_zero_of_detects_realizeOnly hp' ?_
  exact (congrArg (· ∈ F.stage (t + 1)) (sub_add_cancel (G := G) p' p)).mp (add_mem h3 hp)

open Classical in
/-- *The rows of a filtered map*, all with jump $`0`, in the model. -/
def modelLiftRows {D : FiniteFiltration P} (i : P →+ G) (hi : ∀ s, ∀ y ∈ D.stage s, i y ∈ F.stage s)
    (L : List (ℤ × ℤ)) (t : ℕ) (hcard : targets L t ≠ 0 → Nat.card (F.Gr t) = 2 ^ targets L t)
    (h0 : targets L t ≠ 0 →
      ∀ p ∈ F.stage t, ∃ y ∈ D.stage t, p - i y ∈ F.stage (t + 1)) :
    MapRows (modelHom (N := none) n le_rfl (card_none 2 le_rfl) i hi ≫
      intoIn n F N hb hN Y) L t where
  R := if targets L t = 0 then ⊥ else (onPageTwo (intoIn n F N hb hN Y) t).range
  card_R := by
    split_ifs with h
    · rw [h, pow_zero, AddSubgroup.card_bot]
    · rw [← hcard h, ← card_realizeOnly (n := n) (t : ℤ)]
      refine (Nat.card_congr (AddMonoidHom.ofInjective
        ((injective_iff_map_eq_zero _).2 fun a ha ↦ ?_)).toEquiv).symm
      refine eq_zero_of_detects_intoIn (hb := hb) (hN := hN) (Y := Y) (p := 0) ?_ (zero_mem _)
      rw [ha]
      exact Detects.zero_of_mem_next (X := realizeIn n F N hb hN Y) (x := (n, (t : ℤ)))
        (Set.mem_singleton _) (zero_mem _)
  J := ⊥
  J_eq_bot _ := rfl
  row b hb' := by
    split_ifs at hb' with h
    · rw [(AddSubgroup.mem_bot).1 hb']
      exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
    · obtain ⟨a, rfl⟩ := hb'
      obtain ⟨p, hp, ha⟩ := exists_detects_realizeOnly (t : ℤ) a
      obtain ⟨y, hy, hpy⟩ := h0 h p hp
      obtain ⟨c, hc⟩ := Detects.exists_of_mem_step (X := realizeOnly n D) (x := (n, (t : ℤ)))
        (Set.mem_singleton _) ((step_realize (t : ℤ)).ge hy)
      have h1 : DetectsAt (X := realizeOnly n F) t
          (onPageTwo (modelHom (N := none) n le_rfl (card_none 2 le_rfl) i hi) t c) (i y) :=
        hc.map (modelHom (N := none) n le_rfl (card_none 2 le_rfl) i hi)
      have h2 := sub_eq_zero.1 (eq_zero_of_detects_realizeOnly (Detects.sub ha h1) hpy)
      refine ⟨c, mem_permanentCycles hc, (AddSubgroup.mem_bot).2 (sub_eq_zero.2 ?_)⟩
      exact congrArg (onPageTwo (intoIn n F N hb hN Y) t) h2
  jump b hb' := ⟨0, by
    rw [(AddSubgroup.mem_bot).1 hb', map_zero]
    exact Detects.zero_of_mem_next (X := realizeIn n F N hb hN Y) (x := (n, (t : ℤ)))
      (Set.mem_singleton _) (zero_mem _)⟩
  not_hit b hb' hb0 := by
    split_ifs at hb' with h
    · exact (AddSubgroup.mem_bot).1 hb'
    · obtain ⟨a, rfl⟩ := hb'
      obtain ⟨p, -, ha⟩ := exists_detects_realizeOnly (t : ℤ) a
      have h1 : DetectsAt (X := realizeIn n F N hb hN Y) t
          (onPageTwo (intoIn n F N hb hN Y) t a) p :=
        ha.map (intoIn n F N hb hN Y)
      have h2 := (step_realizeIn (hN := hN) (t + 1 : ℤ)).le
        ((Detects.mem_next_iff (X := realizeIn n F N hb hN Y) (x := (n, (t : ℤ))) h1).2 hb0)
      rw [eq_zero_of_detects_realizeOnly ha h2, map_zero]

end In

section Inclusion

variable {r r' : ℤ} {K K' : HomologicalComplex AddCommGrpCat.{0} (stemShape r)}
  {L L' : HomologicalComplex AddCommGrpCat.{0} (stemShape r')} (x : ℤ × ℤ)
  (e : K.homology x ≅ L.X x) (e' : K'.homology x ≅ L'.X x)

lemma inl_comm : HomologicalComplex.homologyMap (biprod.inl : K ⟶ K ⊞ K') x ≫
    (addIso x e e').hom = e.hom ≫ (biprod.inl : L ⟶ L ⊞ L').f x := by
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (HomologicalComplex.homologyFunctor AddCommGrpCat (stemShape r) x) K K'
  have h1 : biprod.inl ≫ ((HomologicalComplex.eval _ _ x).mapBiprod L L').inv =
      (biprod.inl : L ⟶ L ⊞ L').f x := biprod.inl_desc _ _
  have h2 : HomologicalComplex.homologyMap (biprod.inl : K ⟶ K ⊞ K') x ≫
      ((HomologicalComplex.homologyFunctor _ _ x).mapBiprod K K').hom = biprod.inl := by
    rw [← Iso.eq_comp_inv]
    exact (biprod.inl_desc _ _).symm
  rw [← h1, addIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h2,
    biprod.mapIso_hom, ← Category.assoc, biprod.inl_map, Category.assoc]
  rfl

/-- The inclusion of the first summand. -/
def inlHom (E E' : StemSpectralSequence) : E ⟶ E.add E' where
  hom _ _ := biprod.inl
  comm r r' x h hr := inl_comm x (E.iso r r' x h hr) (E'.iso r r' x h hr)

lemma injective_inlHom (E E' : StemSpectralSequence) {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Function.Injective (mapAt (inlHom E E') r x) := by
  have h : (biprod.inl : E.page r hr ⟶ E.page r hr ⊞ E'.page r hr).f x ≫
      (biprod.fst : E.page r hr ⊞ E'.page r hr ⟶ _).f x = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, biprod.inl_fst, HomologicalComplex.id_f]
  exact Function.LeftInverse.injective
    (g := ((biprod.fst : E.page r hr ⊞ E'.page r hr ⟶ _).f x).hom) fun a ↦
      ConcreteCategory.congr_hom h a

end Inclusion

/-- A model is trivial where all its pieces are. -/
lemma card_rowsModel_eq_one (n : ℤ) {r : ℤ} (hr : 2 ≤ r) (L : List Row) (k : ℤ × ℤ)
    (h : ∀ x ∈ L, Nat.card ((rowPiece n x).group r k) = 1) :
    Nat.card ((rowsModel n L).group r k) = 1 := by
  induction L with
  | nil => exact Nat.card_unique (α := PUnit)
  | cons x L ih =>
    refine (card_add _ _ hr k).trans ?_
    refine (congrArg₂ (· * ·) (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))).trans (one_mul _)

/-- The filtration of the elements killed by $`2`. -/
def killedFiltration (F : FiniteFiltration G) : FiniteFiltration (killedBy G 2) where
  stage s := (F.stage s).addSubgroupOf _
  antitone _ _ h _ hx := F.antitone h hx
  stage_zero := by rw [F.stage_zero]; rfl
  exists_stage_eq_bot := by
    obtain ⟨N, hN⟩ := F.exists_stage_eq_bot
    exact ⟨N, by rw [hN]; exact AddSubgroup.addSubgroupOf_eq_bot.2 disjoint_bot_left⟩

/-! ## The model for 109 -/

/-- The six permanent classes; the last two are joined by the multiplication by $`2`. -/
def chains109 : List (List ℤ × ℤ) :=
  [([8], 8), ([9], 9), ([10], 10), ([10], 10), ([13, 15], 13)]

lemma chains109_ok : ∀ c ∈ chains109,
    c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2 := by decide +kernel

/-- The group of the model. -/
abbrev Model109 : Type := StemTable.Model chains109

/-- Its filtration. -/
def filtration109 : FiniteFiltration Model109 := StemTable.modelFiltration chains109_ok

/-- The rows that are not permanent, without the open one. -/
def rest109 : List Row := (otherRows rows109).tail

/-- The class $`D_{11}` with its $`d_5`. -/
def openPair : StemSpectralSequence := rowPiece 109 (5, .supports 5)

/-- The class in $`(108, 9)` with its $`d_2`. -/
def pair108 : StemSpectralSequence := rowPiece 108 (9, .supports 2)

/-- Everything that is gone on late pages. -/
def others109 : StemSpectralSequence := (openPair.add (rowsModel 109 rest109)).add pair108

lemma card_others109 (x : ℤ × ℤ) : Nat.card (others109.group 200 x) = 1 := by
  refine (card_add _ _ (by lia) x).trans ?_
  refine (congrArg₂ (· * ·) (card_rowsModel_late 109 (by lia) ((5, .supports 5) :: rest109)
    (by decide +kernel) x) (card_pair_of_lt _ _ (by lia) (by lia) x)).trans (one_mul 1)

/-- The Adams spectral sequence of the model. -/
def sphere109 : ConvergingStem 109 :=
  realizeIn 109 filtration109 others109 (by lia) card_others109

lemma card_pair108 {r : ℤ} (hr : 2 ≤ r) {k : ℤ × ℤ} (h : k.1 ≠ 108 ∧ k.1 ≠ 107) :
    Nat.card (pair108.group r k) = 1 := by
  rcases le_or_gt r 2 with h2 | h2
  · refine (card_pair Z2 (108, 9) hr h2 k).trans (ite_eq_right ?_)
    rintro (rfl | rfl)
    · exact h.1 rfl
    · exact h.2 rfl
  · exact card_pair_of_lt Z2 (108, 9) hr h2 k

lemma hasRows_sphere109 : HasRows sphere109.E 109 rows109 := by
  have h1 : HasRows (openPair.add (rowsModel 109 rest109)) 109 ((5, .supports 5) :: rest109) :=
    hasRows_rowsModel 109 ((5, .supports 5) :: rest109) (by decide +kernel)
  have h2 : HasRows pair108 109 [] :=
    ⟨fun s ↦ card_pair108 le_rfl (by simp),
      fun r hr s ↦ card_range_eq_one hr (.inl (card_pair108 hr (by simp))),
      fun r hr s ↦ card_range_eq_one hr (.inr (card_pair108 hr (by simp)))⟩
  have h3 := hasRows_graded 109 filtration109 (rows109.filter (·.2 = .permanent))
    (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2) fun s ↦ by
      rw [filtration109, StemTable.card_gr_model, ← (show ((rows109.filter
        (·.2 = .permanent)).map (·.1)).Perm (chains109.map (·.1)).flatten by
          decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h4 : HasRows (gradedIn 109 filtration109) 109 (rows109.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A)
        (gradedInX_eq (Y := fun _ ↦ AddCommGrpCat.of PUnit) filtration109 (x := (109, s)) rfl)).trans
          (h3.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h3.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h3.card_in r hr s))⟩
  exact ((h1.add h2).add h4).perm (by decide +kernel)

/-- The $`d_2` out of $`(108, 9)`. -/
lemma injective_diff_108 :
    Function.Injective (StemSpectralSequence.diff sphere109.E 2 (108, 9) (107, 11)) := by
  have h1 : Nat.card ((openPair.add (rowsModel 109 rest109)).group 2 (108, 9)) = 1 := by
    refine card_rowsModel_eq_one 109 le_rfl ((5, .supports 5) :: rest109) (108, 9) fun x hx ↦ ?_
    have h0 : ∀ x ∈ ((5, .supports 5) :: rest109 : List Row), x.2 ≠ .permanent ∧
        (∀ u, x.2 = .hit u → 2 ≤ u) ∧ (∀ u, x.2 = .supports u → 2 ≤ u ∧ x.1 + u ≠ 9) := by
      have h : ∀ x ∈ ((5, .supports 5) :: rest109 : List Row), (match x.2 with
          | .permanent => false
          | .hit u => decide (2 ≤ u)
          | .supports u => decide (2 ≤ u ∧ x.1 + u ≠ 9)) = true := by decide +kernel
      intro x hx
      have := h x hx
      obtain ⟨s, f⟩ := x
      rcases f with _ | u | u <;> simp_all
    obtain ⟨h2, h3, h4⟩ := h0 x hx
    obtain ⟨s, f⟩ := x
    rcases f with _ | u | u
    · exact absurd rfl h2
    · refine (card_pair Z2 _ le_rfl (h3 u rfl) _).trans (ite_eq_right ?_)
      simp [Prod.ext_iff]
    · refine (card_pair Z2 _ le_rfl (h4 u rfl).1 _).trans (ite_eq_right ?_)
      have := (h4 u rfl).2
      simp [Prod.ext_iff]
      lia
  have h2 : Nat.card (pair108.group 2 (108, 9)) = 2 :=
    (card_pair Z2 (108, 9) le_rfl le_rfl (108, 9)).trans
      ((ite_eq_left (.inl rfl)).trans (Nat.card_zmod 2))
  have h3 : Nat.card ((gradedIn 109 filtration109).group 2 (108, 9)) = 1 :=
    card_gradedInX filtration109 (by decide)
  have h4 : Nat.card (StemSpectralSequence.group sphere109.E 2 (108, 9)) = 2 := by
    refine (card_add _ _ le_rfl _).trans ?_
    rw [h3, mul_one]
    refine (card_add _ _ le_rfl _).trans ?_
    rw [h1, h2]
  have h5 : Nat.card (StemSpectralSequence.diff sphere109.E 2 (108, 9) (107, 11)).range = 2 := by
    refine (card_range_add _ _ le_rfl _ _).trans ?_
    rw [card_range_eq_one le_rfl (.inl h3), mul_one]
    refine (card_range_add _ _ le_rfl _ _).trans ?_
    rw [card_range_eq_one le_rfl (.inl h1), one_mul]
    exact (card_range_pair Z2 (108, 9) le_rfl rfl).trans
      ((ite_eq_left ⟨rfl, rfl⟩).trans (Nat.card_zmod 2))
  have h6 := card_ker_mul_card_range (StemSpectralSequence.diff sphere109.E 2 (108, 9) (107, 11))
  rw [h4, h5] at h6
  exact (AddMonoidHom.ker_eq_bot_iff _).1 (AddSubgroup.card_eq_one.1 (by lia))

/-- The facts over $`\mathbb{C}`: all three sequences have the pair. -/
def overC109 : OverC sphere109.E where
  M := openPair
  T := openPair
  ρ := inlHom _ _ ≫ inlHom _ _ ≫ inlHom _ _
  q := 𝟙 _
  card_M := (card_pair Z2 (109, 5) le_rfl (by lia) (109, 5)).trans
    ((ite_eq_left (.inl rfl)).trans (Nat.card_zmod 2))
  card_M_108_8 := (card_pair Z2 (109, 5) le_rfl (by lia) (108, 8)).trans
    (ite_eq_right (by decide))
  ρ_injective x _ := (injective_inlHom _ _ le_rfl x).comp
    ((injective_inlHom _ _ le_rfl x).comp (injective_inlHom _ _ le_rfl x))
  q_injective := fun _ _ h ↦ h
  card_T := (card_pair Z2 (109, 5) le_rfl (by lia) (109, 5)).trans
    ((ite_eq_left (.inl rfl)).trans (Nat.card_zmod 2))
  diff_T := pair_diff_ne_zero Z2 (109, 5) (by lia)

/-- An element of the model minus its part killed by $`2` begins in filtration $`13`. -/
lemma exists_killed_sub_mem {t : ℤ} (ht : t ≤ 12) (p : Model109)
    (hp : p ∈ filtration109.stage t) :
    ∃ y ∈ (killedFiltration filtration109).stage t,
      p - (killedBy Model109 2).subtype y ∈ filtration109.stage (t + 1) := by
  let y : Model109 := fun c ↦ if c.1 = 4 then 0 else p c
  have hy : 2 • y = 0 := by
    funext c
    fin_cases c
    on_goal 5 => exact nsmul_zero (M := ZMod 4) 2
    all_goals exact ZModModule.char_nsmul_eq_zero 2 (_ : ZMod 2)
  refine ⟨⟨y, hy⟩, fun c hu ↦ ?_, fun c hu ↦ ?_⟩
  · change (if c.1 = 4 then 0 else p c) ∈ _
    split_ifs
    · exact AddSubgroup.zero_mem ((chainFiltration _ _).stage t)
    · exact hp c hu
  · change p c - (if c.1 = 4 then 0 else p c) ∈ _
    split_ifs with h
    · obtain rfl : c = ⟨4, by decide⟩ := Fin.ext h
      change _ ∈ AddSubgroup.zmultiples ((2 ^ below [13, 15] (t + 1) : ℕ) : ZMod 4)
      have hb : below [13, 15] (t + 1) = 0 := by simp [below]; lia
      rw [hb, pow_zero, Nat.cast_one]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨(ZMod.val (p ⟨4, by decide⟩ : ZMod 4)),
        (zsmul_one _).trans ((Int.cast_natCast _).trans
          ((ZMod.natCast_zmod_val (n := 4) _).trans (sub_zero _).symm))⟩
    · rw [sub_self]
      exact AddSubgroup.zero_mem ((chainFiltration _ _).stage (t + 1))

/-- *The hypotheses for the stem $`109` at $`2` do not contradict each other.* -/
theorem exists_model_stem109Two : Nonempty (Stem109Two Model109) := by
  have hst (s : ℤ) : (filtration (isFinite_realizeIn (n := 109) (F := filtration109)
      (Y := fun _ ↦ AddCommGrpCat.of PUnit) (hN := card_others109) (hb := by lia))).stage s =
        filtration109.stage s := step_realizeIn s
  have ht : ∀ t : ℕ, targets lifts109 t ≠ 0 → t = 8 ∨ t = 9 ∨ t = 10 := by
    intro t h
    obtain ⟨x, hx, h1⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h)
    simp only [lifts109, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hx h1
    rcases hx with rfl | rfl | rfl | rfl <;> simp at h1 <;> lia
  exact ⟨{
    map := {
      X := realizeOnly 109 (killedFiltration filtration109)
      Y := sphere109
      φ := modelHom (N := none) 109 le_rfl (card_none 2 le_rfl) (killedBy Model109 2).subtype
        (fun _ _ h ↦ h) ≫ intoIn 109 filtration109 others109 (by lia) card_others109
      finite_Y := isFinite_realizeIn
      e := AddEquiv.refl _
      exact := fun y ↦ ⟨fun h ↦ ⟨⟨y, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
      rows := fun t ↦ modelLiftRows _ _ _ t (fun h ↦ by
          rw [filtration109, StemTable.card_gr_model]
          rcases ht t h with rfl | rfl | rfl <;> decide +kernel)
        fun h p hp ↦ exists_killed_sub_mem (by have := ht t h; lia) p hp }
    rows := ⟨hasRows_sphere109.card_two, fun r hr s _ ↦ hasRows_sphere109.card_out r hr s,
      hasRows_sphere109.card_in⟩
    diff_108 := injective_diff_108
    overC := overC109
    tower := {
      z := fun _ ↦ StemTable.unit chains109 (4, 0)
      mem := fun k hk ↦ (hst _).ge (by
        obtain rfl : k = 0 := by simpa using hk
        exact StemTable.unit_mem chains109_ok rfl)
      double_mem := fun k hk ↦ (hst _).ge (by
        obtain rfl : k = 0 := by simpa using hk
        exact StemTable.two_nsmul_unit (cs := chains109) (4, 0) ▸
          StemTable.unit_mem chains109_ok rfl)
      double_not_mem := fun k hk h ↦ by
        obtain rfl : k = 0 := by simpa using hk
        exact StemTable.unit_not_mem chains109_ok (x := (4, 1)) rfl
          (StemTable.two_nsmul_unit (cs := chains109) (4, 0) ▸ (hst _).le h)
      next := fun k hk hl ↦ absurd hk (by simp) } }⟩

/-- The rows with $`D_{11}` as a permanent class. -/
def rows109Permanent : List Row := (5, .permanent) :: rows109.tail

/-- *The table does not decide the open differential.* There is a spectral sequence with the table
of the stem $`109` in which $`d_5` is zero on the class of filtration $`5`. In a group to which it
converges, $`F^5/F^6` would have order $`2`. -/
theorem exists_hasRowsExcept_diff_eq_zero : ∃ E : StemSpectralSequence,
    HasRowsExcept E 109 rows109 5 5 ∧ E.diff 5 (109, 5) (108, 10) = 0 := by
  have h := hasRows_rowsModel 109 rows109Permanent (by decide +kernel)
  have he : rows109 = (5, .supports 5) :: rows109.tail := rfl
  refine ⟨_, h.hasRowsExcept (fun s ↦ ?_) (fun r s ↦ ?_) (fun r s hs ↦ ?_), ?_⟩
  · rw [he, rows109Permanent, List.countP_cons, List.countP_cons]
  · rw [he, rows109Permanent, List.count_cons, List.count_cons]
    simp
  · rw [he, rows109Permanent, List.count_cons, List.count_cons]
    have : ¬ ((5, Fate.supports 5) : Row) = (s, .supports r) := fun h ↦ by
      simp only [Prod.mk.injEq, Fate.supports.injEq] at h
      exact absurd (hs h.1.symm) (by lia)
    simp [this]
  · by_contra hd
    refine card_range_ne_one hd ((h.card_out 5 (by lia) 5).trans ?_)
    rw [show rows109Permanent.count (5, .supports 5) = 0 by decide +kernel, pow_zero]

end AtlasOfSpheres.Conditional
