import AtlasOfSpheres.Theory.Conditional.CofibreImage
import AtlasOfSpheres.Theory.Conditional.Detection
import AtlasOfSpheres.Theory.Conditional.Reader

/-!
# Conditional: rows for a map, read through a map of spectral sequences

*Conditional.* In `Reader.lean` the statement "this row says that in homotopy" is a hypothesis
(`Reading.row`, `Reading.not_hit`). Here it is a theorem, for the rows of jump $`0`: from a map of
converging spectral sequences in TauCeti's sense and facts about its page $`2` only.

* `stemDegrees`: the indexing by stem and filtration as a bidegree assignment of TauCeti.
* `ConvergingStem.convergesTo`: TauCeti's weak convergence, with a finite filtration and finite
  groups on the page $`2`, gives `ConvergesTo`. So that notion is a special case, as its file says.
* `MapRows`: the rows for a map with target in one filtration. A row of jump $`0` is a statement on
  the page $`2`; a row with a jump is still a statement about homotopy, and it is kept apart.
* `MapRows.reading`: the reading of the rows, proved.
* `not_two_dvd`: *the rule of the stem 86* for spectral sequences. If $`a` detects $`y` and
  $`i_*(a)` is not hit, then $`y` is not twice another element.
* `CofibreMap.position`: the position of `CofibreImage.lean` from such a map.
* `StemTable.MapHypotheses`: hypotheses for a stem with a map of spectral sequences; they give
  `StemTable.Hypotheses`, so the reader applies.

## Generality

Any stem and any prime for the first part; `CofibreRows` and `StemTable` are about the prime $`2`.
That a map of spectra gives a map of converging spectral sequences is a hypothesis.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits Opposite TauCeti

/-- The position $`(n, s)` has the filtration $`s` and the total degree $`-n`, because TauCeti's
differentials raise the total degree. -/
@[reducible]
def stemDegrees : BidegreeAssignment stemShape 2 where
  fil x := x.2
  deg x := -x.1
  e := 0
  injective := fun ⟨n, s⟩ ⟨n', s'⟩ h ↦ by
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.2 h.1
  deg_rel := by
    rintro r - ⟨n, s⟩ ⟨n', s'⟩ h
    simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at h
    lia
  fil_rel := by
    rintro r - ⟨n, s⟩ ⟨n', s'⟩ h
    simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq] at h
    lia

/-- A spectral sequence that converges in the stem $`n`, in TauCeti's sense. -/
abbrev ConvergingStem (n : ℤ) : Type 1 :=
  WeaklyConvergingSpectralSequence AddCommGrpCat.{0} stemDegrees {-n}

namespace ConvergingStem

open WeaklyConverging

variable {n : ℤ} (X Y : ConvergingStem n)

/-- The group to which the spectral sequence converges. -/
abbrev Group : Type := (X.H (-n)).X

/-- The filtration begins with the whole group and ends with zero. -/
structure IsFinite : Prop where
  /-- The step $`F^0` is the whole group. -/
  zero : step X (-n) 0 = ⊤
  /-- Some step is zero. -/
  exists_eq_bot : ∃ N, step X (-n) N = ⊥

variable {X Y}

/-- The filtration by subgroups. -/
def filtration (h : X.IsFinite) : FiniteFiltration X.Group where
  stage := step X (-n)
  antitone := step_antitone _
  stage_zero := h.zero
  exists_stage_eq_bot := h.exists_eq_bot

/-- The graded piece $`F^s/F^{s+1}` of TauCeti. -/
abbrev Piece (X : ConvergingStem n) (s : ℤ) : AddCommGrpCat.{0} :=
  (FilteredObject.gr s).obj (X.H (-n))

/-- The projection $`F^s \to F^s/F^{s+1}`, from the subgroup $`F^s`. -/
def stageToGr (h : X.IsFinite) (s : ℤ) :
    (filtration h).stage s →+ Piece X s :=
  (toGr (X.H (-n)) s).hom.comp
    (AddMonoidHom.ofInjective (stepι_injective (X.H (-n)) s)).symm.toAddMonoidHom

lemma stageToGr_apply (h : X.IsFinite) (s : ℤ) (w : (X.H (-n)).filtration.obj (op s)) :
    stageToGr h s ⟨(X.H (-n)).stepι (op s) w, w, rfl⟩ = toGr (X.H (-n)) s w :=
  congrArg (toGr (X.H (-n)) s)
    ((AddMonoidHom.ofInjective (stepι_injective (X.H (-n)) s)).symm_apply_apply w)

lemma ker_stageToGr (h : X.IsFinite) (s : ℤ) :
    (stageToGr h s).ker =
      ((filtration h).stage (s + 1)).addSubgroupOf ((filtration h).stage s) := by
  ext ⟨_, w, rfl⟩
  rw [AddMonoidHom.mem_ker, stageToGr_apply h s w, toGr_eq_zero_iff]
  rfl

/-- The quotients of the filtration by subgroups are TauCeti's graded pieces. -/
def grEquiv (h : X.IsFinite) (s : ℤ) :
    (filtration h).Gr s ≃+ Piece X s :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_stageToGr h s).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ fun g ↦ by
      obtain ⟨w, rfl⟩ := toGr_surjective _ _ g
      exact ⟨_, stageToGr_apply h s w⟩)

lemma grEquiv_mk (h : X.IsFinite) (s : ℤ) (w : (X.H (-n)).filtration.obj (op s)) :
    grEquiv h s (QuotientAddGroup.mk ⟨(X.H (-n)).stepι (op s) w, w, rfl⟩) =
      toGr (X.H (-n)) s w := stageToGr_apply h s w

/-- *Finite groups on the page $`2` make the spectral sequence stop* at each position. -/
theorem exists_stabilisesAt (E : StemSpectralSequence) (x : ℤ × ℤ) (hx : Finite (E.group 2 x)) :
    ∃ (r : ℤ) (hr : 2 ≤ r), E.StabilisesAt x r hr := by
  -- take the page `r` with the smallest order at `x`
  let f : {r : ℤ // 2 ≤ r} → ℕ := fun r ↦ Nat.card (E.group r.1 x r.2)
  have : Nonempty {r : ℤ // 2 ≤ r} := ⟨⟨2, le_rfl⟩⟩
  obtain ⟨⟨r, hr⟩, hmin⟩ : ∃ r, ∀ t, f r ≤ f t :=
    ⟨Function.argmin f, fun t ↦ Function.argmin_le f t⟩
  have h2 : Nat.card (E.group 2 x) ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, hx⟩
  have hp : ∀ s (hs : 2 ≤ s), Nat.card (E.group s x hs) ≠ 0 := fun s hs h ↦
    h2 (Nat.eq_zero_of_zero_dvd (h ▸ StemSpectralSequence.card_dvd le_rfl hs x))
  refine ⟨r, hr, (E.stabilisesAt_iff_forall_d_eq_zero x r hr).2 fun s hs y ↦ ?_⟩
  have hs2 : 2 ≤ s := hr.trans hs
  have h0 := hp s hs2
  have h1 : Nat.card (E.group (s + 1) x) = Nat.card (E.group s x) := by
    refine Nat.dvd_antisymm (StemSpectralSequence.card_succ_dvd hs2 x) ?_
    have hle : Nat.card (E.group s x) ≤ Nat.card (E.group (s + 1) x) :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hp r hr))
        (StemSpectralSequence.card_dvd hr hs x)).trans (hmin ⟨s + 1, by lia⟩)
    exact (Nat.le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
      (StemSpectralSequence.card_succ_dvd hs2 x))).dvd
  -- then the differentials in and out have trivial images
  have hc := StemSpectralSequence.card_next (E := E) hs2 (w := x - (-1, s)) (x := x)
    (sub_add_cancel _ _) rfl
  have hk := StemSpectralSequence.card_ker_mul_card_range (E.diff s x (x + (-1, s)))
  rw [← hc, h1, mul_assoc] at hk
  have h3 := mul_eq_one.1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0)
    (hk.trans (mul_one _).symm))
  constructor
  · by_cases hy : (stemShape s).Rel x y
    · obtain rfl : x + (-1, s) = y := hy
      exact AddCommGrpCat.hom_ext (by_contra fun h ↦ StemSpectralSequence.card_range_ne_one h h3.2)
    · exact HomologicalComplex.shape _ _ _ hy
  · by_cases hy : (stemShape s).Rel y x
    · obtain rfl : y = x - (-1, s) := eq_sub_of_add_eq hy
      exact AddCommGrpCat.hom_ext (by_contra fun h ↦ StemSpectralSequence.card_range_ne_one h h3.1)
    · exact HomologicalComplex.shape _ _ _ hy

/-- *TauCeti's convergence gives `ConvergesTo`*, if the filtration is finite and the groups on the
page $`2` in this stem are. -/
def convergesTo (h : X.IsFinite) (h2 : ∀ s, Finite (StemSpectralSequence.group X.E 2 (n, s))) :
    ConvergesTo X.E n X.Group where
  toFiniteFiltration := filtration h
  gr_equiv s := by
    obtain ⟨r₀, hr₀, hs⟩ := exists_stabilisesAt X.E (n, s) (h2 s)
    refine ⟨r₀, fun r hr hr' ↦ ⟨(grEquiv h s).trans ?_⟩⟩
    exact ((X.V.comparison (n, s) rfl).symm ≪≫
      X.E.limitPageIsoPageX (n, s) r hr (hs.of_le hr')).addCommGroupIsoToAddEquiv

/-- The map on the groups. -/
abbrev onGroups (φ : X ⟶ Y) : X.Group →+ Y.Group := (φ.h (-n)).hom.hom

/-- The map on the page $`2`. -/
abbrev onPageTwo (φ : X ⟶ Y) (s : ℤ) : (X.E.page 2).X (n, s) →+ (Y.E.page 2).X (n, s) :=
  ((φ.f.hom 2).f (n, s)).hom

/-- "The class $`a` in filtration $`s` detects $`y`." -/
abbrev DetectsAt (s : ℤ) (a : (X.E.page 2).X (n, s)) (y : X.Group) : Prop :=
  Detects (X := X) (x := (n, s)) (Set.mem_singleton _) a y

/-- *The rows for a map with target in the filtration $`t`*, on the page $`2`. -/
structure MapRows (φ : X ⟶ Y) (L : List (ℤ × ℤ)) (t : ℕ) where
  /-- The span of the targets of the rows. -/
  R : AddSubgroup ((Y.E.page 2).X (n, (t : ℤ)))
  /-- The targets are independent, one for each row. -/
  card_R : Nat.card R = 2 ^ targets L t
  /-- The span of the targets of the rows with a jump. -/
  J : AddSubgroup ((Y.E.page 2).X (n, (t : ℤ)))
  /-- Without such a row it is zero. No proof uses this; it keeps the rows of jump $`0` from being
  entered as statements about homotopy. -/
  J_eq_bot : (∀ x ∈ L, x.1 + x.2 = t → x.2 = 0) → J = ⊥
  /-- *The rows of jump $`0`*: up to rows with a jump, a target is $`f_*(a)` on the page $`2`, for a
  permanent cycle $`a`. -/
  row : ∀ b ∈ R, ∃ a ∈ permanentCycles X.E (n, (t : ℤ)), b - onPageTwo φ t a ∈ J
  /-- *The rows with a jump*: a target detects some $`f(y)`. This is about homotopy. -/
  jump : ∀ b ∈ J, ∃ y, DetectsAt t b (onGroups φ y)
  /-- *The table of the target*: no target but zero is hit. -/
  not_hit : ∀ b ∈ R, b ∈ boundaries Y.E (n, (t : ℤ)) → b = 0

/-- The class of a permanent cycle in $`F^s/F^{s+1}`. -/
def cycleClass (h : X.IsFinite) (s : ℤ) :
    permanentCycles X.E (n, s) →+ (filtration h).Gr s :=
  ((grEquiv h s).symm.toAddMonoidHom.comp (symbol X (n, s) (Set.mem_singleton _)).hom).comp
    ((AddMonoidHom.ofInjective (f := (X.E.limitPagePresentation (n, s)).Z.arrow.hom)
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)).symm.toAddMonoidHom.comp
      (AddSubgroup.inclusion (by rw [X.E.limitPagePresentation_Z]; exact le_rfl)))

/-- The class of a permanent cycle is the class of each element that it detects. -/
lemma cycleClass_eq (h : X.IsFinite) {s : ℤ} {a : permanentCycles X.E (n, s)} {y : X.Group}
    (ha : DetectsAt s a.1 y) (hy : y ∈ (filtration h).stage s) :
    cycleClass h s a = QuotientAddGroup.mk ⟨y, hy⟩ := by
  obtain ⟨a, ha'⟩ := a
  obtain ⟨z, w, rfl, rfl, h1⟩ := ha
  refine (AddEquiv.symm_apply_eq _).2 (Eq.trans ?_ (h1.trans (grEquiv_mk h s w).symm))
  exact congrArg (symbol X (n, s) (Set.mem_singleton _))
    ((AddMonoidHom.ofInjective (f := (X.E.limitPagePresentation (n, s)).Z.arrow.hom)
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)).symm_apply_apply z)

/-- A class that detects something is a permanent cycle. -/
lemma mem_permanentCycles {s : ℤ} {a : (X.E.page 2 le_rfl).X (n, s)} {y : X.Group}
    (h : DetectsAt s a y) : a ∈ permanentCycles X.E (n, s) := by
  obtain ⟨z, -, hz, -⟩ := h
  have he : (X.E.limitPagePresentation (n, s)).Z = X.E.infiniteCycles (n, s) :=
    X.E.limitPagePresentation_Z (n, s)
  exact carrier_mono he.le ⟨z, hz⟩

lemma mem_stage (h : X.IsFinite) {s : ℤ} {a : (X.E.page 2).X (n, s)} {y : X.Group}
    (ha : DetectsAt s a y) : y ∈ (filtration h).stage s :=
  Detects.mem_step (X := X) (x := (n, s)) (hx := Set.mem_singleton _) ha

/-- *The class of a permanent cycle is zero if and only if the cycle is hit.* -/
lemma cycleClass_eq_zero_iff (h : X.IsFinite) {s : ℤ} (a : permanentCycles X.E (n, s)) :
    cycleClass h s a = 0 ↔ a.1 ∈ boundaries X.E (n, s) := by
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := X) (x := (n, s))
    (Set.mem_singleton _) a.2
  rw [cycleClass_eq h hy (mem_stage h hy), QuotientAddGroup.eq_zero_iff]
  exact Detects.mem_next_iff (X := X) (x := (n, s)) (hx := Set.mem_singleton _) hy

/-- Every target of the rows detects some $`f(y)`. -/
lemma MapRows.exists_detects {φ : X ⟶ Y} {L : List (ℤ × ℤ)} {t : ℕ} (M : MapRows φ L t)
    {b : (Y.E.page 2 le_rfl).X (n, (t : ℤ))} (hb : b ∈ M.R) :
    ∃ y, DetectsAt (X := Y) t b (onGroups φ y) := by
  obtain ⟨a, ha, hJ⟩ := M.row b hb
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := X) (x := (n, (t : ℤ))) (Set.mem_singleton _) ha
  obtain ⟨y', hy'⟩ := M.jump _ hJ
  have h1 : DetectsAt (X := Y) t (onPageTwo φ t a) (onGroups φ y) := hy.map φ
  have h2 : DetectsAt (X := Y) t (onPageTwo φ t a + (b - onPageTwo φ t a))
      (onGroups φ y + onGroups φ y') := Detects.add h1 hy'
  rw [add_sub_cancel, ← map_add] at h2
  exact ⟨_, h2⟩

/-- The class of a target of the rows is the class of some $`f(y)`. -/
lemma cycleClass_mem_classes (h : X.IsFinite) (K : AddSubgroup X.Group) {s : ℤ}
    (a : permanentCycles X.E (n, s)) {y : X.Group} (hy : DetectsAt s a.1 y) (hK : y ∈ K) :
    cycleClass h s a ∈ (filtration h).classes K s :=
  ⟨⟨y, mem_stage h hy⟩, hK, (cycleClass_eq h hy (mem_stage h hy)).symm⟩

/-- *The rows are read*: facts on the page $`2` (and the rows with a jump) give the classes of
elements $`f(y)`. -/
def MapRows.reading {φ : X ⟶ Y} {L : List (ℤ × ℤ)} {t : ℕ} (M : MapRows φ L t)
    (h : Y.IsFinite) : Reading (filtration h) (onGroups φ).range (t : ℤ) (targets L t) where
  Z := permanentCycles Y.E (n, (t : ℤ))
  symbol := cycleClass h t
  R := M.R.addSubgroupOf _
  card_R := (Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe fun _ hb ↦
    mem_permanentCycles (M.exists_detects hb).choose_spec).toEquiv).trans M.card_R
  row b hb := cycleClass_mem_classes h _ b (M.exists_detects hb).choose_spec ⟨_, rfl⟩
  not_hit b hb h0 := Subtype.ext (M.not_hit _ hb ((cycleClass_eq_zero_iff h b).1 h0))

/-- *The rule of the stem 86.* Let $`i` be a map with $`i(2z) = 0`. If $`a` detects $`y` and
$`i_*(a)` is not hit by a differential of the target, then $`y` is not twice another element. That
$`i_*(a) \neq 0` is not enough: `exists_two_dvd_of_algebraicImage`. -/
theorem not_two_dvd (φ : X ⟶ Y) (hi : ∀ z, onGroups φ (2 • z) = 0) {s : ℤ}
    {a : (X.E.page 2).X (n, s)} {y : X.Group} (h : DetectsAt s a y)
    (ha : onPageTwo φ s a ∉ boundaries Y.E (n, s)) : ¬ ∃ z, 2 • z = y := by
  rintro ⟨z, rfl⟩
  exact Detects.map_ne_zero (X := X) (Y := Y) (x := (n, s)) h φ ha (hi z)

/-- *The cofibre of $`2`, as a map of converging spectral sequences.* The group $`G` is the limit
for $`S`; the fields are the hypotheses. -/
structure CofibreMap (n : ℤ) (L : List (ℤ × ℤ)) (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`n`. -/
  X : ConvergingStem n
  /-- The one of $`S/2` (standard). -/
  Y : ConvergingStem n
  /-- The map $`i`, as a map of converging spectral sequences (standard). -/
  φ : X ⟶ Y
  /-- Finiteness of the filtration for $`S` (standard). -/
  finite_X : X.IsFinite
  /-- Finiteness of the filtration for $`S/2` (standard). -/
  finite_Y : Y.IsFinite
  /-- The limit is $`G`. -/
  e : X.Group ≃+ G
  /-- *Exactness* (standard). -/
  exact : ∀ y, onGroups φ y = 0 ↔ ∃ z, 2 • z = y
  /-- *The rows for $`i`* (two tables), on the page $`2` except for those with a jump. -/
  rows : ∀ t : ℕ, MapRows φ L t

/-- The rows for $`i` in the form that the reader uses, with their reading proved. -/
def CofibreMap.cofibreRows {L : List (ℤ × ℤ)} {G : Type*} [AddCommGroup G]
    (K : CofibreMap n L G) : CofibreRows L K.X.Group where
  P := K.Y.Group
  D := filtration K.finite_Y
  i := onGroups K.φ
  exact := K.exact
  reading t := ⟨(K.rows t).reading K.finite_Y⟩

/-- *The position of `CofibreImage.lean`, from a map of spectral sequences.* The rules that are
fields there (`detects_map`, `ne_zero_of_detects`) are theorems here. -/
def CofibreMap.position {L : List (ℤ × ℤ)} {G : Type*} [AddCommGroup G] (K : CofibreMap n L G)
    (s : ℤ) : CofibrePosition where
  S := K.X.Group
  C := K.Y.Group
  A := (K.X.E.page 2 le_rfl).X (n, s)
  A' := (K.Y.E.page 2 le_rfl).X (n, s)
  i := onGroups K.φ
  i_eq_zero_iff := K.exact
  alg := onPageTwo K.φ s
  hit := boundaries K.X.E (n, s)
  hit' := boundaries K.Y.E (n, s)
  Detects := DetectsAt (X := K.X) s
  Detects' := DetectsAt (X := K.Y) s
  detects_map _ _ h _ := Detects.map h K.φ
  ne_zero_of_detects _ _ ha h := Detects.ne_zero h ha
  ne_zero_of_detects' _ _ ha h := Detects.ne_zero h ha

end ConvergingStem

/-- The groups on the page $`2` of a stem with a table are finite. -/
lemma HasRows.finite {E : StemSpectralSequence} {n : ℤ} {L : List Row} (h : HasRows E n L) (s : ℤ) :
    Finite (E.group 2 (n, s)) :=
  Nat.finite_of_card_ne_zero (by rw [h.card_two]; positivity)

namespace StemTable

open ConvergingStem

/-- *The lists are right*, with the reading of the rows of jump $`0` proved: compare
`StemTable.Hypotheses`, where it is a hypothesis. -/
structure MapHypotheses (T : StemTable) (G : Type*) [AddCommGroup G] where
  /-- The map $`S \to S/2` and its rows. -/
  map : CofibreMap T.stem T.image G
  /-- The lines of the stem (table). -/
  rows : HasRows map.X.E T.stem T.rows
  /-- The multiplications by $`2` (table). -/
  tower : (convergesTo map.finite_X rows.finite).Tower T.doubles
  /-- $`2` raises the filtration (standard). -/
  two_nsmul : ∀ s, ∀ x ∈ (filtration map.finite_X).stage s,
    2 • x ∈ (filtration map.finite_X).stage (s + 1)

variable {T : StemTable} {G : Type*} [AddCommGroup G]

/-- The hypotheses of the reader follow. -/
def MapHypotheses.hypotheses (H : T.MapHypotheses G) : T.Hypotheses H.map.X.E H.map.X.Group where
  rows := H.rows
  conv := convergesTo H.map.finite_X H.rows.finite
  cofibre := H.map.cofibreRows
  tower := H.tower
  two_nsmul := H.two_nsmul

/-- *The order*, from a map of spectral sequences. -/
theorem card_eq_of_map (h : T.Fits) (H : T.MapHypotheses G) : Nat.card G = 2 ^ T.permanents :=
  (Nat.card_congr H.map.e.toEquiv).symm.trans (card_eq h H.hypotheses)

/-- *The bound for the multiples of $`2`*, from a map of spectral sequences. -/
theorem card_multiples_le_of_map (h : T.Fits) (H : T.MapHypotheses G) :
    Nat.card (multiples G 2) ≤ 2 ^ T.doubles.length := by
  refine le_of_eq_of_le ?_ (card_multiples_le h H.hypotheses)
  refine (Nat.card_congr (H.map.e.toEquiv.subtypeEquiv fun y ↦ ?_)).symm
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨H.map.e z, (map_nsmul H.map.e 2 z).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨H.map.e.symm z, H.map.e.injective ((map_nsmul H.map.e 2 _).trans
      ((congrArg (2 • ·) (H.map.e.apply_symm_apply z)).trans hz))⟩

/-- *The reader for one tower, from a map of spectral sequences.* -/
theorem nonempty_addEquiv_of_isTower_of_map (h : T.Fits)
    (ht : FiniteFiltration.IsTower T.doubles) (h0 : T.doubles ≠ []) {r : ℕ}
    (hr : T.image.length = r + 1) (H : T.MapHypotheses G) :
    Nonempty (G ≃+ (Fin r → ZMod 2) × ZMod (2 ^ (T.doubles.length + 1))) :=
  (nonempty_addEquiv_of_isTower h ht h0 hr H.hypotheses).map H.map.e.symm.trans

/-- *The reader without doubles, from a map of spectral sequences.* -/
theorem nonempty_addEquiv_of_nil_of_map (h : T.Fits) (h0 : T.doubles = [])
    (H : T.MapHypotheses G) : Nonempty (G ≃+ (Fin T.image.length → ZMod 2)) :=
  (nonempty_addEquiv_of_nil h h0 H.hypotheses).map H.map.e.symm.trans

end StemTable

end AtlasOfSpheres.Conditional
