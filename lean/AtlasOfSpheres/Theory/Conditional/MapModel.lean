import AtlasOfSpheres.Theory.Conditional.MapOfStems
import AtlasOfSpheres.Theory.Conditional.ReaderModel

/-!
# Filtered maps come from maps of converging spectral sequences

The models for `MapOfStems.lean`.

* `filteredObject`: a finite filtration by subgroups as a filtered object of TauCeti.
* `realize`: for a finite filtration and a spectral sequence $`N` that vanishes on late pages, the
  direct sum of $`N` and the graded group, without differentials there, converges to the group.
* `realizeMap`: a filtered map is the limit of a map of such spectral sequences.
* `StemTable.exists_map_model`: the hypotheses `StemTable.MapHypotheses` do not contradict each
  other, for every table with an arrangement in chains that begin at the rows for $`i`.

## Generality

The first three hold for all finite filtrations of abelian groups.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits Opposite TauCeti StemSpectralSequence WeaklyConverging

variable {G P : Type} [AddCommGroup G] [AddCommGroup P]

/-- The stage of a filtration, as a monomorphism. -/
def stageOver (F : FiniteFiltration G) (s : ℤ) : MonoOver (AddCommGrpCat.of G) :=
  have : Mono (AddCommGrpCat.ofHom (F.stage s).subtype) :=
    (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  MonoOver.mk (AddCommGrpCat.ofHom (F.stage s).subtype)

/-- A finite filtration by subgroups, as a filtered object. -/
def filteredObject (F : FiniteFiltration G) : FilteredObject AddCommGrpCat.{0} ℤᵒᵖ where
  X := AddCommGrpCat.of G
  filtration :=
    { toMonoOver :=
        { obj := fun s ↦ stageOver F s.unop
          map := fun {s t} f ↦ MonoOver.homMk
            (AddCommGrpCat.ofHom (AddSubgroup.inclusion (F.antitone (leOfHom f.unop)))) rfl } }

/-- A filtered map, as a morphism of filtered objects. -/
def filteredMap {F : FiniteFiltration G} {D : FiniteFiltration P} (i : G →+ P)
    (hi : ∀ s, ∀ y ∈ F.stage s, i y ∈ D.stage s) : filteredObject F ⟶ filteredObject D :=
  FilteredObject.homMk (AddCommGrpCat.ofHom i)
    (fun s ↦ AddCommGrpCat.ofHom ((i.comp (F.stage s.unop).subtype).codRestrict
      (D.stage s.unop) fun y ↦ hi _ y y.2)) fun _ ↦ rfl

/-- The morphism of sequences without differentials that is given on the groups. -/
def constantMap {X Y : ℤ × ℤ → AddCommGrpCat.{0}} (f : ∀ x, X x ⟶ Y x) :
    constant X ⟶ constant Y where
  hom r _ := { f := f, comm' := fun _ _ _ ↦ by simp [constant, zeroPage] }
  comm r r' x h hr :=
    (ShortComplex.LeftHomologyMapData.ofZeros
      ((HomologicalComplex.shortComplexFunctor _ _ x).map
        ({ f := f, comm' := fun _ _ _ ↦ by simp [zeroPage] } : zeroPage X r ⟶ zeroPage Y r))
      rfl rfl rfl rfl).homologyMap_comm

section Biproduct

variable {r r' : ℤ} {K K' : HomologicalComplex AddCommGrpCat.{0} (stemShape r)}
  {L L' : HomologicalComplex AddCommGrpCat.{0} (stemShape r')} (x : ℤ × ℤ)
  (e : K.homology x ≅ L.X x) (e' : K'.homology x ≅ L'.X x)

/-- The isomorphism from a page to the next, in a direct sum: as in `add`. -/
def addIso : (K ⊞ K').homology x ≅ (L ⊞ L').X x :=
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (HomologicalComplex.homologyFunctor AddCommGrpCat (stemShape r) x) K K'
  (HomologicalComplex.homologyFunctor _ _ x).mapBiprod _ _ ≪≫ biprod.mapIso e e' ≪≫
    ((HomologicalComplex.eval _ _ x).mapBiprod _ _).symm

lemma snd_comm : HomologicalComplex.homologyMap (biprod.snd : K ⊞ K' ⟶ K') x ≫ e'.hom =
    (addIso x e e').hom ≫ (biprod.snd : L ⊞ L' ⟶ L').f x := by
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (HomologicalComplex.homologyFunctor AddCommGrpCat (stemShape r) x) K K'
  have h1 : ((HomologicalComplex.eval _ _ x).mapBiprod L L').inv ≫
      (biprod.snd : L ⊞ L' ⟶ _).f x = biprod.snd := by
    rw [Iso.inv_comp_eq]
    exact (biprod.lift_snd _ _).symm
  have h2 : ((HomologicalComplex.homologyFunctor _ _ x).mapBiprod K K').hom ≫ biprod.snd =
      HomologicalComplex.homologyMap (biprod.snd : K ⊞ K' ⟶ _) x := biprod.lift_snd _ _
  rw [← h2, addIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Category.assoc, h1, biprod.mapIso_hom]
  exact congrArg _ (biprod.map_snd _ _).symm

lemma inr_comm : HomologicalComplex.homologyMap (biprod.inr : K' ⟶ K ⊞ K') x ≫
    (addIso x e e').hom = e'.hom ≫ (biprod.inr : L' ⟶ L ⊞ L').f x := by
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (HomologicalComplex.homologyFunctor AddCommGrpCat (stemShape r) x) K K'
  have h1 : biprod.inr ≫ ((HomologicalComplex.eval _ _ x).mapBiprod L L').inv =
      (biprod.inr : L' ⟶ L ⊞ L').f x := biprod.inr_desc _ _
  have h2 : HomologicalComplex.homologyMap (biprod.inr : K' ⟶ K ⊞ K') x ≫
      ((HomologicalComplex.homologyFunctor _ _ x).mapBiprod K K').hom = biprod.inr := by
    rw [← Iso.eq_comp_inv]
    exact (biprod.inr_desc _ _).symm
  rw [← h1, addIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h2,
    biprod.mapIso_hom, ← Category.assoc, biprod.inr_map, Category.assoc]
  rfl

end Biproduct

/-- The projection of a direct sum to the second summand. -/
def sndHom (E E' : StemSpectralSequence) : E.add E' ⟶ E' where
  hom _ _ := biprod.snd
  comm r r' x h hr := snd_comm x (E.iso r r' x h hr) (E'.iso r r' x h hr)

/-- The inclusion of the second summand. -/
def inrHom (E E' : StemSpectralSequence) : E' ⟶ E.add E' where
  hom _ _ := biprod.inr
  comm r r' x h hr := inr_comm x (E.iso r r' x h hr) (E'.iso r r' x h hr)

lemma inrHom_sndHom (E E' : StemSpectralSequence) : inrHom E E' ≫ sndHom E E' = 𝟙 E' :=
  SpectralSequence.hom_ext fun _ _ ↦ biprod.inr_snd

lemma stabilisesAt_constant (X : ℤ × ℤ → AddCommGrpCat.{0}) (x : ℤ × ℤ) :
    (constant X).StabilisesAt x 2 le_rfl :=
  ((constant X).stabilisesAt_iff_forall_d_eq_zero x 2 le_rfl).2 fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- The graded group of a filtration, in every stem, without differentials. -/
def graded (F : FiniteFiltration G) : StemSpectralSequence :=
  constant fun x ↦ (FilteredObject.gr x.2).obj (filteredObject F)

/-- The map of the graded groups. -/
def gradedMap {F : FiniteFiltration G} {D : FiniteFiltration P} (i : G →+ P)
    (hi : ∀ s, ∀ y ∈ F.stage s, i y ∈ D.stage s) : graded F ⟶ graded D :=
  constantMap fun x ↦ (FilteredObject.gr x.2).map (filteredMap i hi)

/-- If the first sequence vanishes on late pages, the projection is an isomorphism there. -/
lemma isIso_sndHom (N E : StemSpectralSequence) {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1) (x : ℤ × ℤ) :
    IsIso ((sndHom N E).limitPageMap x) := by
  refine SpectralSequence.Hom.isIso_limitPageMap_of_isIso_hom_f _ b hb (fun y ↦ ?_) x
  have hz : IsZero ((N.page b hb).X y) :=
    have := (Nat.card_eq_one_iff_unique.1 (hN y)).1
    AddCommGrpCat.isZero_of_subsingleton _
  refine ⟨(biprod.inr : E.page b hb ⟶ N.page b hb ⊞ E.page b hb).f y, ?_, ?_⟩
  · have h1 : (biprod.fst : N.page b hb ⊞ E.page b hb ⟶ _).f y = 0 := hz.eq_of_tgt _ _
    have h2 := congrArg (fun f ↦ HomologicalComplex.Hom.f f y)
      (biprod.total (X := N.page b hb) (Y := E.page b hb))
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, h1, zero_comp, zero_add,
      HomologicalComplex.id_f] at h2
    exact h2
  · change (biprod.inr : E.page b hb ⟶ N.page b hb ⊞ E.page b hb).f y ≫
      (biprod.snd : N.page b hb ⊞ E.page b hb ⟶ _).f y = 𝟙 _
    rw [← HomologicalComplex.comp_f, biprod.inr_snd, HomologicalComplex.id_f]

/-- *The group with this filtration is a limit*, of the direct sum of the graded group and a
sequence that vanishes on late pages. -/
def realize (n : ℤ) (N : StemSpectralSequence) {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1) (F : FiniteFiltration G) : ConvergingStem n where
  E := N.add (graded F)
  H _ := filteredObject F
  V :=
    { hasLimitPageAt := fun _ _ ↦ inferInstance
      comparison := fun x _ ↦
        have := isIso_sndHom N (graded F) hb hN x
        asIso ((sndHom N (graded F)).limitPageMap x) ≪≫
          (graded F).limitPageIsoPageX x 2 le_rfl (stabilisesAt_constant _ x)
      isZero_gr := fun _ hm s h ↦ (h ⟨(n, s), rfl, (Set.mem_singleton_iff.1 hm).symm⟩).elim }

/-- *Filtered maps are limits of maps of spectral sequences.* -/
def realizeMap (n : ℤ) {N N' : StemSpectralSequence} {b b' : ℤ} (hb : 2 ≤ b) (hb' : 2 ≤ b')
    (hN : ∀ x, Nat.card (N.group b x) = 1) (hN' : ∀ x, Nat.card (N'.group b' x) = 1)
    {F : FiniteFiltration G} {D : FiniteFiltration P} (i : G →+ P)
    (hi : ∀ s, ∀ y ∈ F.stage s, i y ∈ D.stage s) :
    realize n N hb hN F ⟶ realize n N' hb' hN' D where
  f := sndHom N (graded F) ≫ gradedMap i hi ≫ inrHom N' (graded D)
  h _ := filteredMap i hi
  comm x hx := by
    have h1 : (gradedMap i hi).limitPageMap x ≫
        ((graded D).limitPageIsoPageX x 2 le_rfl (stabilisesAt_constant _ x)).hom =
        ((graded F).limitPageIsoPageX x 2 le_rfl (stabilisesAt_constant _ x)).hom ≫
          (FilteredObject.gr x.2).map (filteredMap i hi) :=
      SpectralSequence.Hom.limitPageMap_comp_limitPageIsoPageX_hom (gradedMap i hi) x 2 le_rfl
        (stabilisesAt_constant _ x) (stabilisesAt_constant _ x)
    have h3 : (sndHom N (graded F) ≫ gradedMap i hi ≫ inrHom N' (graded D)).limitPageMap x ≫
        (sndHom N' (graded D)).limitPageMap x =
          (sndHom N (graded F)).limitPageMap x ≫ (gradedMap i hi).limitPageMap x := by
      rw [← SpectralSequence.limitPageMap_comp, ← SpectralSequence.limitPageMap_comp,
        Category.assoc, Category.assoc, inrHom_sndHom, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg _ h1).trans (Category.assoc _ _ _).symm)

section Realize

variable {n : ℤ} {N : StemSpectralSequence} {b : ℤ} {hb : 2 ≤ b}
  {hN : ∀ x, Nat.card (N.group b x) = 1} {F : FiniteFiltration G} {D : FiniteFiltration P}

lemma step_realize (s : ℤ) : step (realize n N hb hN F) (-n) s = F.stage s := by
  have h : (filteredObject F).stepι (op s) = AddCommGrpCat.ofHom (F.stage s).subtype :=
    ((filteredObject F).filtration_ι_app (op s)).symm
  change ((filteredObject F).stepι (op s)).hom.range = _
  rw [h]
  exact AddSubgroup.range_subtype _

lemma isFinite_realize : (realize n N hb hN F).IsFinite where
  zero := (step_realize 0).trans F.stage_zero
  exists_eq_bot := by
    obtain ⟨M, hM⟩ := F.exists_stage_eq_bot
    exact ⟨M, (step_realize M).trans hM⟩

/-- The sequence that is zero everywhere. -/
def none : StemSpectralSequence := constant fun _ ↦ AddCommGrpCat.of PUnit

lemma card_none (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) : Nat.card (none.group r x) = 1 :=
  Nat.card_unique (α := PUnit)

/-- The limit for a group without other classes. -/
abbrev realizeOnly (n : ℤ) (D : FiniteFiltration P) : ConvergingStem n :=
  realize n none le_rfl (card_none 2 le_rfl) D

lemma d_realizeOnly (r : ℤ) (hr : 2 ≤ r) (x y : ℤ × ℤ) :
    ((realizeOnly n D).E.page r hr).d x y = 0 :=
  AddCommGrpCat.hom_ext (add_diff_eq_zero (E := none) (E' := graded D) hr rfl rfl)

lemma stabilisesAt_realizeOnly (x : ℤ × ℤ) : (realizeOnly n D).E.StabilisesAt x 2 le_rfl :=
  ((realizeOnly n D).E.stabilisesAt_iff_forall_d_eq_zero x 2 le_rfl).2 fun s hs y ↦
    ⟨d_realizeOnly s hs x y, d_realizeOnly s hs y x⟩

lemma boundaries_realizeOnly (x : ℤ × ℤ) : boundaries (realizeOnly n D).E x = ⊥ := by
  have h : (realizeOnly n D).E.infiniteBoundaries x = ⊥ :=
    ((realizeOnly n D).E.infiniteBoundaries_eq_of_stabilisesAt x le_rfl
      (stabilisesAt_realizeOnly x)).trans ((realizeOnly n D).E.boundariesSubobject_self x)
  rw [boundaries, h, carrier, Subobject.bot_arrow]
  exact AddMonoidHom.range_zero

lemma permanentCycles_realizeOnly (x : ℤ × ℤ) : permanentCycles (realizeOnly n D).E x = ⊤ := by
  have h : (realizeOnly n D).E.infiniteCycles x = ⊤ :=
    ((realizeOnly n D).E.infiniteCycles_eq_of_stabilisesAt x le_rfl
      (stabilisesAt_realizeOnly x)).trans ((realizeOnly n D).E.cyclesSubobject_self x)
  rw [permanentCycles, h, carrier]
  exact AddMonoidHom.range_eq_top.2 ((AddCommGrpCat.epi_iff_surjective _).1 inferInstance)

lemma filtration_realize :
    ConvergingStem.filtration (isFinite_realize (n := n) (hb := hb) (hN := hN) (F := F)) = F :=
  FiniteFiltration.ext (funext step_realize)

lemma card_realizeOnly (s : ℤ) :
    Nat.card (((realizeOnly n D).E.page 2 le_rfl).X (n, s)) = Nat.card (D.Gr s) := by
  have h1 := card_add none (graded D) le_rfl (n, s)
  rw [card_none 2 le_rfl, one_mul] at h1
  have h2 := Nat.card_congr
    (ConvergingStem.grEquiv (isFinite_realize (n := n) (hb := le_rfl) (hN := card_none 2 le_rfl)
      (F := D)) s).toEquiv
  rw [filtration_realize] at h2
  exact h1.trans h2.symm

open ConvergingStem

/-- The map of the model: the source has the other classes $`N`, the target has none. -/
abbrev modelHom (n : ℤ) {N : StemSpectralSequence} {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1) (i : G →+ P)
    (hi : ∀ s, ∀ y ∈ F.stage s, i y ∈ D.stage s) : realize n N hb hN F ⟶ realizeOnly n D :=
  realizeMap n hb le_rfl hN (card_none 2 le_rfl) i hi

/-- In the target of the model every class detects something. -/
lemma exists_detects_realizeOnly (t : ℤ) (a : ((realizeOnly n D).E.page 2 le_rfl).X (n, t)) :
    ∃ p : P, p ∈ D.stage t ∧ DetectsAt (X := realizeOnly n D) t a p := by
  obtain ⟨p, hp⟩ := Detects.exists_of_mem (X := realizeOnly n D) (x := (n, t)) (a := a)
    (Set.mem_singleton _) (by rw [permanentCycles_realizeOnly]; trivial)
  exact ⟨p, (step_realize t).le hp.mem_step, hp⟩

/-- In the target of the model a class that detects something of higher filtration is zero. -/
lemma eq_zero_of_detects_realizeOnly {t : ℤ} {a : ((realizeOnly n D).E.page 2 le_rfl).X (n, t)}
    {p : P} (h : DetectsAt (X := realizeOnly n D) t a p) (hp : p ∈ D.stage (t + 1)) : a = 0 := by
  have h1 := (Detects.mem_next_iff (X := realizeOnly n D) (x := (n, t)) h).1
    ((step_realize (t + 1)).ge hp)
  rw [boundaries_realizeOnly] at h1
  exact h1

open Classical in
/-- *The rows for a filtered map* that is onto, in the model: the only condition is on the
filtrations without a row with a jump, where $`D^t = i(F^t) + D^{t+1}`. -/
def modelMapRows (i : G →+ P) (hi : ∀ s, ∀ y ∈ F.stage s, i y ∈ D.stage s)
    (hs : Function.Surjective i) (L : List (ℤ × ℤ)) (t : ℕ)
    (hcard : Nat.card (D.Gr t) = 2 ^ targets L t)
    (h0 : (∀ x ∈ L, x.1 + x.2 = t → x.2 = 0) →
      ∀ p ∈ D.stage t, ∃ y ∈ F.stage t, p - i y ∈ D.stage (t + 1)) :
    MapRows (modelHom n hb hN i hi) L t where
  R := ⊤
  card_R := by rw [AddSubgroup.card_top]; exact (card_realizeOnly (t : ℤ)).trans hcard
  J := if ∀ x ∈ L, x.1 + x.2 = t → x.2 = 0 then ⊥ else ⊤
  J_eq_bot h := ite_eq_left h
  row b _ := by
    split_ifs with h
    · obtain ⟨p, hp, hb'⟩ := exists_detects_realizeOnly (t : ℤ) b
      obtain ⟨y, hy, hpy⟩ := h0 h p hp
      obtain ⟨a, ha⟩ := Detects.exists_of_mem_step (X := realize n N hb hN F) (x := (n, (t : ℤ)))
        (Set.mem_singleton _) ((step_realize (t : ℤ)).ge hy)
      have h1 : DetectsAt (X := realizeOnly n D) t (onPageTwo (modelHom n hb hN i hi) t a) (i y) :=
        ha.map (modelHom n hb hN i hi)
      exact ⟨a, mem_permanentCycles ha, eq_zero_of_detects_realizeOnly (Detects.sub hb' h1) hpy⟩
    · exact ⟨0, zero_mem _, trivial⟩
  jump b _ := by
    obtain ⟨p, -, hp⟩ := exists_detects_realizeOnly (t : ℤ) b
    obtain ⟨y, rfl⟩ := hs p
    exact ⟨y, hp⟩
  not_hit b _ hb' := by
    rw [boundaries_realizeOnly] at hb'
    exact hb'

end Realize

/-! ## The other rows -/

/-- The rows of a table that are not permanent. -/
def otherRows (L : List Row) : List Row := L.filter (·.2 ≠ .permanent)

/-- A list without permanent rows gives nothing on late pages. -/
lemma card_rowsModel_late (n : ℤ) {b : ℤ} (hb : 2 ≤ b) (L : List Row)
    (h : ∀ x ∈ L, ¬ x.2.Alive b) (x : ℤ × ℤ) : Nat.card ((rowsModel n L).group b x) = 1 := by
  induction L with
  | nil => exact Nat.card_unique (α := PUnit)
  | cons y L ih =>
    refine (card_add _ _ hb x).trans ?_
    refine (congrArg (_ * ·) (ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz))).trans ?_
    rw [mul_one]
    have hy := h y List.mem_cons_self
    obtain ⟨t, f⟩ := y
    rcases f with _ | u | u
    · simp [Fate.Alive, Fate.length?] at hy
    all_goals
      refine card_pair_of_lt _ _ hb ?_ _
      simpa [Fate.Alive, Fate.length?] using hy

/-- The rows of the graded group: one permanent row for each class. -/
lemma hasRows_graded (n : ℤ) (F : FiniteFiltration G) (L : List Row)
    (hL : ∀ x ∈ L, x.2 = .permanent) (h : ∀ s, Nat.card (F.Gr s) = 2 ^ L.countP (·.1 = s)) :
    HasRows (graded F) n L where
  card_two s := by
    have h1 := card_realizeOnly (n := n) (D := F) s
    have h2 := card_add none (graded F) le_rfl (n, s)
    rw [card_none 2 le_rfl, one_mul] at h2
    exact h2.symm.trans (h1.trans (h s))
  card_out r hr s := by
    rw [List.count_eq_zero.2 fun hx ↦ by simpa using hL _ hx]
    exact card_range_constant _ hr _ _
  card_in r hr s := by
    rw [List.count_eq_zero.2 fun hx ↦ by simpa using hL _ hx]
    exact card_range_constant _ hr _ _

/-- The order of the rows does not matter. -/
lemma HasRows.perm {E : StemSpectralSequence} {n : ℤ} {L L' : List Row} (h : HasRows E n L)
    (hp : L.Perm L') : HasRows E n L' where
  card_two s := (h.card_two s).trans (by rw [hp.countP_eq])
  card_out r hr s := (h.card_out r hr s).trans (by rw [hp.count_eq])
  card_in r hr s := (h.card_in r hr s).trans (by rw [hp.count_eq])

/-- *The model with all rows of a table.* -/
lemma hasRows_realize (n : ℤ) {b : ℤ} (hb : 2 ≤ b) (L : List Row) (h2 : ∀ x ∈ L, x.2.Alive 2)
    (hN : ∀ x, Nat.card ((rowsModel n (otherRows L)).group b x) = 1) (F : FiniteFiltration G)
    (h : ∀ s, Nat.card (F.Gr s) = 2 ^ L.count (s, .permanent)) :
    HasRows (realize n (rowsModel n (otherRows L)) hb hN F).E n L := by
  refine ((hasRows_rowsModel n (otherRows L) fun x hx ↦ h2 x (List.mem_of_mem_filter hx)).add
    (hasRows_graded n F (L.filter (·.2 = .permanent)) (fun x hx ↦ by
      simpa using (List.mem_filter.1 hx).2) fun s ↦ ?_)).perm ?_
  · rw [h, List.countP_filter, List.count]
    refine congrArg _ (List.countP_congr fun x _ ↦ ?_)
    obtain ⟨a, f⟩ := x
    simp
  · refine List.perm_append_comm.trans ?_
    simpa [otherRows] using List.filter_append_perm (fun x : Row ↦ decide (x.2 = .permanent)) L

namespace StemTable

open FiniteFiltration ConvergingStem

/-- *Chains that begin at the rows for $`i`*: the class of a row is the first of its chain, and no
row lowers the filtration. -/
def Headed (T : StemTable) (cs : List (List ℤ × ℤ)) : Prop :=
  T.image.map (·.1) = cs.map (fun c ↦ c.1.headD 0) ∧ ∀ x ∈ T.image, 0 ≤ x.2

instance (T : StemTable) (cs : List (List ℤ × ℤ)) : Decidable (T.Headed cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Chains

variable {T : StemTable} {cs : List (List ℤ × ℤ)}
  (hc : ∀ c ∈ cs, c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2)

/-- The row for $`i` of a chain. -/
lemma Headed.exists_row (hh : T.Headed cs)
    (him : T.image.map (fun x ↦ x.1 + x.2) = cs.map (·.2)) (c : Fin cs.length) :
    ∃ x ∈ T.image, cs[c].1.headD 0 = x.1 ∧ cs[c].2 = x.1 + x.2 := by
  have hl : T.image.length = cs.length := by simpa using congrArg List.length him
  have hc' : c.1 < T.image.length := c.2.trans_eq hl.symm
  refine ⟨T.image[c.1], List.getElem_mem hc', ?_, ?_⟩
  · have h1 := List.getElem_of_eq hh.1 (i := c.1) (by simpa using hc')
    simpa using h1.symm
  · have h1 := List.getElem_of_eq him (i := c.1) (by simpa using hc')
    simpa using h1.symm

/-- The head of an increasing list is the smallest entry. -/
lemma headD_le {l : List ℤ} (hl : l.Pairwise (· < ·)) {x : ℤ} (hx : x ∈ l) : l.headD 0 ≤ x := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hl).1 x hx).le

/-- The model map does not lower the filtration. -/
lemma modelMap_mem (hh : T.Headed cs)
    (him : T.image.map (fun x ↦ x.1 + x.2) = cs.map (·.2)) (s : ℤ) (y : Model cs)
    (hy : y ∈ (modelFiltration hc).stage s) : modelMap hc y ∈ (modelCofibre hc).stage s := by
  intro c hu
  obtain ⟨x, hx, h1, h2⟩ := hh.exists_row him c
  have h3 := hh.2 x hx
  have hcc := hc _ (List.getElem_mem c.2)
  by_cases hs : s ≤ cs[c].2
  · change _ ∈ if s ≤ cs[c].2 then (⊤ : AddSubgroup (ZMod 2)) else _
    rw [ite_eq_left hs]
    trivial
  · have h4 : 1 ≤ below cs[c].1 s := by
      refine List.countP_pos_iff.2 ⟨cs[c].1.headD 0, ?_, by simp only [decide_eq_true_eq]; lia⟩
      cases h : cs[c].1 with
      | nil => exact absurd h hcc.2.2.1
      | cons a l => simp
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hy c hu)
    have h5 : modelMap hc y c = 0 := by
      change ZMod.castHom (dvd_pow_self 2 (List.length_pos_iff.2 hcc.2.2.1).ne') (ZMod 2) (y c) = 0
      rw [← hk, map_zsmul, map_natCast, Nat.cast_pow]
      rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_pow (by lia), smul_zero]
    change modelMap hc y c ∈ _
    rw [h5]
    exact AddSubgroup.zero_mem ((oneStep _).stage s)

/-- Without a row with a jump into $`t` the classes there come from the same filtration. -/
lemma exists_modelMap_sub_mem (hh : T.Headed cs)
    (him : T.image.map (fun x ↦ x.1 + x.2) = cs.map (·.2)) (t : ℤ)
    (h0 : ∀ x ∈ T.image, x.1 + x.2 = t → x.2 = 0) (p : Fin cs.length → ZMod 2)
    (hp : p ∈ (modelCofibre hc).stage t) :
    ∃ y ∈ (modelFiltration hc).stage t, p - modelMap hc y ∈ (modelCofibre hc).stage (t + 1) := by
  obtain ⟨y, rfl⟩ := modelMap_surjective hc p
  refine ⟨fun c ↦ if cs[c].2 = t then y c else 0, fun c _ ↦ ?_, fun c hu ↦ ?_⟩
  · change (if cs[c].2 = t then y c else 0) ∈ _
    split_ifs with h
    · obtain ⟨x, hx, h1, h2⟩ := hh.exists_row him c
      have h3 := h0 x hx (h2.symm.trans h)
      have h4 : below cs[c].1 t = 0 := List.countP_eq_zero.2 fun z hz ↦ by
        have h5 : cs[c].1.headD 0 ≤ z := headD_le (hc _ (List.getElem_mem c.2)).1 hz
        simp only [decide_eq_true_eq]
        lia
      change y c ∈ AddSubgroup.zmultiples _
      rw [h4, pow_zero, Nat.cast_one]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨(y c).val, by simp⟩
    · exact AddSubgroup.zero_mem ((chainFiltration _ _).stage t)
  · have h1 : (modelMap hc y - modelMap hc fun c ↦ if cs[c].2 = t then y c else 0) c =
        if cs[c].2 = t then 0 else modelMap hc y c := by
      have hd : 2 ∣ 2 ^ cs[c].1.length :=
        dvd_pow_self 2 (List.length_pos_iff.2 (hc _ (List.getElem_mem c.2)).2.2.1).ne'
      change ZMod.castHom hd (ZMod 2) (y c) -
        ZMod.castHom hd (ZMod 2) (if cs[c].2 = t then y c else 0) = _
      split_ifs
      · exact sub_self _
      · rw [map_zero, sub_zero]
        rfl
    change _ ∈ (oneStep _).stage (t + 1)
    rw [h1]
    split_ifs with h
    · exact zero_mem _
    · have h2 : modelMap hc y c ∈ (oneStep (hc _ (List.getElem_mem c.2)).2.2.2).stage t := hp c hu
      by_cases ht : t ≤ cs[c].2
      · change _ ∈ if t + 1 ≤ cs[c].2 then (⊤ : AddSubgroup (ZMod 2)) else _
        rw [ite_eq_left (by lia)]
        trivial
      · change _ ∈ if t ≤ cs[c].2 then (⊤ : AddSubgroup (ZMod 2)) else
          if t ≤ cs[c].2 + 1 then ⊥ else ⊥ at h2
        rw [ite_eq_right ht, ite_self] at h2
        rw [(AddSubgroup.mem_bot).1 h2]
        exact zero_mem _

/-- The orders of the graded group of the target. -/
lemma card_gr_modelCofibre (him : T.image.map (fun x ↦ x.1 + x.2) = cs.map (·.2)) (t : ℕ) :
    Nat.card ((modelCofibre hc).Gr t) = 2 ^ targets T.image t := by
  rw [modelCofibre, card_gr_pi]
  simp only [card_gr_oneStep]
  refine (prod_ite_eq_two_pow cs (·.2) t).trans (congrArg _ ?_)
  have h1 := congrArg (List.countP (· = (t : ℤ))) him
  rw [List.countP_map, List.countP_map] at h1
  exact h1.symm

end Chains

/-- The other rows of a table vanish on late pages. -/
lemma Fits.card_late {T : StemTable} (h : T.Fits) (x : ℤ × ℤ) :
    Nat.card ((rowsModel T.stem (otherRows T.rows)).group 200 x) = 1 :=
  card_rowsModel_late _ (by lia) _ (fun y hy ha ↦ by
    have h1 := List.mem_filter.1 hy
    simpa using absurd ((h.1 y h1.1).2.1 ha) (by simpa using h1.2)) x

/-- The orders of the graded group of the source. -/
lemma Arranged.card_gr {T : StemTable} {cs : List (List ℤ × ℤ)} {pl : List (ℕ × ℕ)}
    (ha : T.Arranged cs pl) (s : ℤ) :
    Nat.card ((modelFiltration ha.1).Gr s) = 2 ^ T.rows.count (s, .permanent) := by
  rw [card_gr_model, ← ha.2.2.1.count_eq, List.count, List.countP_map, List.countP_filter,
    List.count]
  refine congrArg _ (List.countP_congr fun x _ ↦ ?_)
  obtain ⟨a, b⟩ := x
  simp

/-- *The map $`S \to S/2` of the model*, with all rows of the table in the source. -/
def modelCofibreMap {T : StemTable} (h : T.Fits) {cs : List (List ℤ × ℤ)} {pl : List (ℕ × ℕ)}
    (ha : T.Arranged cs pl) (hh : T.Headed cs) : CofibreMap T.stem T.image (Model cs) where
  X := realize T.stem (rowsModel T.stem (otherRows T.rows)) (by lia) h.card_late
    (modelFiltration ha.1)
  Y := realizeOnly T.stem (modelCofibre ha.1)
  φ := modelHom T.stem (by lia) h.card_late (modelMap ha.1) (modelMap_mem ha.1 hh ha.2.1)
  finite_X := isFinite_realize
  finite_Y := isFinite_realize
  e := AddEquiv.refl _
  exact := modelMap_eq_zero ha.1
  rows t := modelMapRows _ _ (modelMap_surjective ha.1) _ t (card_gr_modelCofibre ha.1 ha.2.1 t)
    (exists_modelMap_sub_mem ha.1 hh ha.2.1 t)

/-- *The hypotheses with a map of spectral sequences do not contradict each other*, for every table
with an arrangement in chains that begin at the rows for $`i`. -/
theorem exists_map_model {T : StemTable} (h : T.Fits) {cs : List (List ℤ × ℤ)}
    {pl : List (ℕ × ℕ)} (ha : T.Arranged cs pl) (hh : T.Headed cs) :
    Nonempty (T.MapHypotheses (Model cs)) := by
  have hrows : HasRows (modelCofibreMap h ha hh).X.E T.stem T.rows :=
    hasRows_realize T.stem (by lia) T.rows (fun x hx ↦ (h.1 x hx).1) h.card_late _ ha.card_gr
  have hst (s : ℤ) : (filtration (modelCofibreMap h ha hh).finite_X).stage s =
      (modelFiltration ha.1).stage s :=
    step_realize (b := 200) (hb := by lia) (hN := h.card_late) s
  refine ⟨{
    map := modelCofibreMap h ha hh
    rows := hrows
    tower := {
      z := fun k ↦ unit cs (pl.getD k (0, 0))
      mem := fun k hk ↦ (hst _).ge ?_
      double_mem := fun k hk ↦ (hst _).ge ?_
      double_not_mem := fun k hk h1 ↦ ?_
      next := fun k hk hl ↦ (hst _).ge ?_ }
    two_nsmul := fun s x hx ↦ (hst _).ge (doubling_model ha.1 s x ((hst s).le hx)) }⟩
  · have := (ha.2.2.2.1 k hk).1
    rw [List.getD_eq_getElem T.doubles _ hk] at this
    exact unit_mem ha.1 this
  · have := (ha.2.2.2.1 k hk).2
    rw [List.getD_eq_getElem T.doubles _ hk] at this
    exact two_nsmul_unit (cs := cs) _ ▸ unit_mem ha.1 this
  · have := (ha.2.2.2.1 k hk).2
    rw [List.getD_eq_getElem T.doubles _ hk] at this
    exact unit_not_mem ha.1 this (two_nsmul_unit (cs := cs) _ ▸ (hst _).le h1)
  · have := ha.2.2.2.2 k (by lia)
    rw [List.getD_eq_getElem T.doubles _ hk, List.getD_eq_getElem T.doubles _ (by lia)] at this
    have h1 : 2 • unit cs (pl.getD k (0, 0)) - unit cs (pl.getD (k + 1) (0, 0)) = 0 := by
      rw [two_nsmul_unit, this hl, sub_self]
    exact h1 ▸ zero_mem _

end StemTable

end AtlasOfSpheres.Conditional
