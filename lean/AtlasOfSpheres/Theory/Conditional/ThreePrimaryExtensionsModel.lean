import AtlasOfSpheres.Theory.Conditional.MapModel
import AtlasOfSpheres.Theory.Conditional.ThreePrimaryExtensions
import AtlasOfSpheres.Theory.Conditional.ThreePrimaryModel

/-!
# The hypotheses of the one rule do not contradict each other

A model for `ThreePrimaryExtensions.lean`: in the stems 110 and 109 there are a converging spectral
sequence with `PageInputs` and maps whose image $`3` kills, with the classes that the theorems ask
for (`exists_killedMap_110`, `exists_killedMaps_109`). The spectral sequence is that of
`ThreePrimaryModel.lean`, not the Adams–Novikov spectral sequence, and the maps are made up; nothing
here says that the hypotheses are true.

* `ofConvergesTo`: a spectral sequence that converges in the sense of `ConvergesTo` and stops is a
  converging spectral sequence in TauCeti's sense.
* `killedMapOfElement`: an element of order $`3` in a filtration is the image of a map from a
  spectral sequence with one class.

## Generality

`ofConvergesTo` holds for every spectral sequence with this indexing.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits Opposite TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-! ## From orders to a converging spectral sequence -/

section OfConvergesTo

variable {G : Type} [AddCommGroup G] {n : ℤ}

/-- The graded pieces of a filtration are those of the filtered object. -/
def grFilteredObject (F : FiniteFiltration G) (n s : ℤ) :
    F.Gr s ≃+ (FilteredObject.gr (C := AddCommGrpCat.{0}) s).obj (filteredObject F) := by
  have key : ∀ D : FiniteFiltration G, ConvergingStem.filtration (isFinite_realize (n := n)
      (hb := le_rfl) (hN := card_none 2 le_rfl) (F := F)) = D →
      D.Gr s ≃+ (FilteredObject.gr (C := AddCommGrpCat.{0}) s).obj (filteredObject F) := by
    rintro D rfl
    exact ConvergingStem.grEquiv (isFinite_realize (n := n) (hb := le_rfl)
      (hN := card_none 2 le_rfl) (F := F)) s
  exact key F filtration_realize

/-- *A spectral sequence that stops and has the right orders converges in TauCeti's sense.* -/
def ofConvergesTo (E : StemSpectralSequence) (C : ConvergesTo E n G) {r : ℤ} (hr : 2 ≤ r)
    (hst : ∀ s, E.StabilisesAt (n, s) r hr) : ConvergingStem n where
  E := E
  H _ := filteredObject C.toFiniteFiltration
  V :=
    { hasLimitPageAt := fun _ _ ↦ inferInstance
      comparison := fun x hx ↦ by
        obtain ⟨m, s⟩ := x
        obtain rfl : m = n := neg_inj.1 (Set.mem_singleton_iff.1 hx)
        let r₁ := max (C.gr_equiv s).choose r
        have h1 : r ≤ r₁ := le_max_right _ _
        have e := ((C.gr_equiv s).choose_spec r₁ (hr.trans h1) (le_max_left _ _)).some
        exact E.limitPageIsoPageX (m, s) r₁ (hr.trans h1) ((hst s).of_le h1) ≪≫
          (e.symm.trans (grFilteredObject C.toFiniteFiltration m s)).toAddCommGrpIso
      isZero_gr := fun _ hm s h ↦ (h ⟨(n, s), rfl, (Set.mem_singleton_iff.1 hm).symm⟩).elim }

variable {E : StemSpectralSequence} {C : ConvergesTo E n G} {r : ℤ} {hr : 2 ≤ r}
  {hst : ∀ s, E.StabilisesAt (n, s) r hr}

lemma step_ofConvergesTo (s : ℤ) : step (ofConvergesTo E C hr hst) (-n) s = C.stage s := by
  have h : (filteredObject C.toFiniteFiltration).stepι (op s) =
      AddCommGrpCat.ofHom (C.stage s).subtype :=
    ((filteredObject C.toFiniteFiltration).filtration_ι_app (op s)).symm
  change ((filteredObject C.toFiniteFiltration).stepι (op s)).hom.range = _
  rw [h]
  exact AddSubgroup.range_subtype _

lemma isFinite_ofConvergesTo : (ofConvergesTo E C hr hst).IsFinite where
  zero := (step_ofConvergesTo 0).trans C.stage_zero
  exists_eq_bot := by
    obtain ⟨M, hM⟩ := C.exists_stage_eq_bot
    exact ⟨M, (step_ofConvergesTo M).trans hM⟩

lemma filtration_ofConvergesTo (s : ℤ) :
    (ConvergingStem.filtration (isFinite_ofConvergesTo (C := C) (hr := hr) (hst := hst))).stage s =
      C.stage s := step_ofConvergesTo s

end OfConvergesTo

/-! ## A map from one class -/

/-- The filtration of $`\mathbb{Z}/3` that lies in filtration $`t`. -/
def atFiltration (t : ℤ) (ht : 0 ≤ t) : FiniteFiltration (ZMod 3) :=
  twoStep ⊥ (a := t) (b := t + 1) ht (by lia)

lemma atFiltration_stage_le {t s : ℤ} {ht : 0 ≤ t} (h : s ≤ t) :
    (atFiltration t ht).stage s = ⊤ := ite_eq_left h

lemma atFiltration_stage_lt {t s : ℤ} {ht : 0 ≤ t} (h : t < s) :
    (atFiltration t ht).stage s = ⊥ := by
  change (if s ≤ t then ⊤ else if s ≤ t + 1 then ⊥ else ⊥) = (⊥ : AddSubgroup (ZMod 3))
  rw [ite_eq_right (by lia), ite_self]

lemma card_gr_atFiltration (t : ℤ) (ht : 0 ≤ t) (s : ℤ) :
    Nat.card ((atFiltration t ht).Gr s) = if s = t then 3 else 1 := by
  rw [atFiltration, card_gr_twoStep, AddSubgroup.index_bot, Nat.card_zmod, AddSubgroup.card_bot,
    ite_self]

/-- *An element of order $`3` in $`F^{t+j}` is the image of a map from a spectral sequence with one
class* in filtration $`t`, if $`3` kills the page $`2` of the target. -/
theorem exists_killedMap {n : ℤ} {X : ConvergingStem n} (hX : X.IsFinite)
    (h3 : ∀ x (b : (X.E.page 2 le_rfl).X x), 3 • b = 0) (m t j : ℤ) (ht : 0 ≤ t) {x : X.Group}
    (hx : x ∈ (ConvergingStem.filtration hX).stage (t + j)) (hk : 3 • x = 0) :
    ∃ f : KilledMap 3 X j, ∃ a ∈ permanentCycles f.source.E (f.stem, t),
      DetectsAt (X := X) (t + j) (f.map.page t a) x := by
  let D := atFiltration t ht
  let Y : ConvergingStem m := realizeOnly m D
  have hY : Y.IsFinite := isFinite_realize
  have hD : ∀ s, (ConvergingStem.filtration hY).stage s = D.stage s := step_realize
  -- the class of the source that detects `1`
  have h1 : (1 : ZMod 3) ∈ D.stage t := by
    rw [atFiltration_stage_le le_rfl]; exact AddSubgroup.mem_top _
  obtain ⟨a₀, ha₀⟩ := exists_detectsAt hY ((hD t).ge h1)
  have ha0 : a₀ ≠ 0 := fun h ↦ by
    have h2 := (mem_stage_succ_iff hY ha₀).2 (h ▸ zero_mem _)
    have h4 : (1 : ZMod 3) ∈ D.stage (t + 1) := (hD (t + 1)).le h2
    rw [atFiltration_stage_lt (by lia), AddSubgroup.mem_bot] at h4
    exact one_ne_zero h4
  have hcard : Nat.card ((Y.E.page 2 le_rfl).X (m, t)) = 3 :=
    (card_realizeOnly (n := m) (D := D) t).trans
      ((card_gr_atFiltration t ht t).trans (ite_eq_left rfl))
  have : Finite ((Y.E.page 2 le_rfl).X (m, t)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have h3a : (3 : ℕ) • a₀ = 0 := hcard ▸ card_nsmul_eq_zero'
  let ψ : ZMod 3 →+ (Y.E.page 2 le_rfl).X (m, t) :=
    ZMod.lift 3 ⟨zmultiplesHom _ a₀, (natCast_zsmul _ 3).trans h3a⟩
  have hψ : ∀ k : ℤ, ψ k = k • a₀ := fun k ↦ ZMod.lift_coe 3 _ k
  have hψi : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun z hz ↦ ?_
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    by_contra hz0
    refine ha0 ?_
    have h5 : ψ ((z⁻¹ * z : ZMod 3)) = 0 := by
      obtain ⟨k, hk'⟩ := ZMod.intCast_surjective (z⁻¹ : ZMod 3)
      rw [← hk', ← zsmul_eq_mul, map_zsmul, hz, smul_zero]
    rw [inv_mul_cancel₀ hz0] at h5
    have h6 := hψ 1
    rw [Int.cast_one, one_zsmul] at h6
    rw [← h6, h5]
  have hψs : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).2 ⟨hψi, by rw [Nat.card_zmod, hcard]⟩
  -- the class of the target that detects `x`
  obtain ⟨b₀, hb₀⟩ := exists_detectsAt hX hx
  let χ : ZMod 3 →+ (X.E.page 2 le_rfl).X (n, t + j) :=
    ZMod.lift 3 ⟨zmultiplesHom _ b₀, (natCast_zsmul _ 3).trans (h3 _ b₀)⟩
  have hχ : ∀ k : ℤ, χ k = k • b₀ := fun k ↦ ZMod.lift_coe 3 _ k
  let h : ZMod 3 →+ X.Group := ZMod.lift 3 ⟨zmultiplesHom _ x, (natCast_zsmul _ 3).trans hk⟩
  have hh : ∀ k : ℤ, h k = k • x := fun k ↦ ZMod.lift_coe 3 _ k
  let φ : (Y.E.page 2 le_rfl).X (m, t) →+ (X.E.page 2 le_rfl).X (n, t + j) :=
    χ.comp (AddEquiv.ofBijective ψ hψs).symm.toAddMonoidHom
  have hφ : ∀ z, φ (ψ z) = χ z := fun z ↦
    congrArg χ ((AddEquiv.ofBijective ψ hψs).symm_apply_apply z)
  have key : ∀ (s : ℤ) (a : (Y.E.page 2 le_rfl).X (m, s)) (y : ZMod 3),
      DetectsAt (X := Y) s a y → (hs : s = t) →
      DetectsAt (X := X) (t + j) (φ (hs ▸ a)) (h y) := by
    rintro s a y hd rfl
    obtain ⟨z, rfl⟩ := hψs.2 a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    have h7 : DetectsAt (X := Y) s (ψ k) (k : ZMod 3) := by
      have h8 := (Y.detections s).zsmul_mem (x := (a₀, (1 : ZMod 3))) ha₀ k
      have h9 : DetectsAt (X := Y) s (k • a₀) (k • (1 : ZMod 3)) := h8
      rwa [← hψ, zsmul_one] at h9
    have h10 := Detects.sub hd h7
    rw [sub_self] at h10
    have h11 := (mem_stage_succ_iff hY h10).2 (zero_mem _)
    have h12 : y - (k : ZMod 3) ∈ D.stage (s + 1) := (hD (s + 1)).le h11
    rw [atFiltration_stage_lt (by lia), AddSubgroup.mem_bot, sub_eq_zero] at h12
    rw [h12, hφ, hχ, hh]
    exact (X.detections (s + j)).zsmul_mem (x := (b₀, x)) hb₀ k
  let page : ∀ s, (Y.E.page 2).X (m, s) →+ (X.E.page 2).X (n, s + j) := fun s ↦
    if hs : s = t then hs ▸ φ else 0
  have hpage : page t = φ := dite_eq_left rfl
  refine ⟨⟨m, Y, ⟨h, page, fun {s a y} hd ↦ ?_⟩, fun y ↦ ?_⟩, a₀, mem_permanentCycles ha₀, ?_⟩
  · by_cases hs : s = t
    · subst hs
      rw [hpage]
      exact key s a y hd rfl
    · have h0 : page s = 0 := dite_eq_right hs
      rw [h0]
      have hy : y ∈ D.stage s := (hD s).le (ConvergingStem.mem_stage hY hd)
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · refine Detects.zero_of_mem_next (X := X) (x := (n, s + j)) (Set.mem_singleton _)
          ((ConvergingStem.filtration hX).antitone (show s + j + 1 ≤ t + j by lia) ?_)
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (show ZMod 3 from y)
        change h k ∈ _
        rw [hh]
        exact zsmul_mem hx k
      · have hy0 : y = 0 := AddSubgroup.mem_bot.1 ((atFiltration_stage_lt hgt).le hy)
        subst hy0
        change DetectsAt (X := X) (s + j) 0 (h 0)
        rw [map_zero]
        exact Detects.zero_of_mem_next (X := X) (x := (n, s + j)) (Set.mem_singleton _)
          (zero_mem _)
  · exact (map_nsmul h 3 (show ZMod 3 from y)).symm.trans
      ((congrArg h (ZModModule.char_nsmul_eq_zero 3 _)).trans (map_zero h))
  · change DetectsAt (X := X) (t + j) (page t a₀) x
    rw [hpage]
    have h13 := key t a₀ 1 ha₀ rfl
    have h14 := hh 1
    rw [Int.cast_one, one_zsmul] at h14
    rwa [h14] at h13

/-! ## The stems 110 and 109 -/

/-- The model of `ThreePrimaryModel.lean` has no differential from the page $`10` on. -/
lemma model_diff_eq_zero {r : ℤ} (hr : 2 ≤ r) (h : 10 ≤ r) (x y : ℤ × ℤ) :
    model.diff r x y hr = 0 := by
  refine add_diff_eq_zero hr (add_diff_eq_zero hr (add_diff_eq_zero hr
    (add_diff_eq_zero hr rfl ?_) ?_) ?_) ?_
  all_goals
    exact eq_zero_of_card_eq_one _ (.inl (card_pair_of_lt Z3 _ hr (by lia) _))

lemma model_stabilisesAt (x : ℤ × ℤ) : model.StabilisesAt x 10 (by lia) :=
  (model.stabilisesAt_iff_forall_d_eq_zero x 10 (by lia)).2 fun s hs y ↦
    ⟨AddCommGrpCat.hom_ext (model_diff_eq_zero (by lia) hs x y),
      AddCommGrpCat.hom_ext (model_diff_eq_zero (by lia) hs y x)⟩

/-- *The stem 110*: the hypotheses of `threePrimary_stableStem_110_of_boundary` about the spectral
sequence, the map and its class hold together. -/
theorem exists_killedMap_110 : ∃ X : ConvergingStem 110, PageInputs X.E ∧ X.IsFinite ∧
    ∃ f : KilledMap 3 X 1, ∃ a ∈ permanentCycles f.source.E (f.stem, 1), f.map.page 1 a ≠ 0 := by
  let C : ConvergesTo model 110 (ZMod 3 × ZMod 3) :=
    convergesToProd (a := 2) (b := 6) (by decide) (by lia) (by lia) fun s ↦ by
      rw [(exponent_eq s).2, Nat.card_zmod]
      split_ifs <;> rfl
  let X := ofConvergesTo model C (by lia) fun s ↦ model_stabilisesAt (110, s)
  have hX : X.IsFinite := isFinite_ofConvergesTo
  have hF : ∀ s, (ConvergingStem.filtration hX).stage s = C.stage s := filtration_ofConvergesTo
  let x : ZMod 3 × ZMod 3 := (1, 0)
  have hx2 : x ∈ C.stage 2 := AddSubgroup.mem_top _
  have hx3 : x ∉ C.stage 3 := by
    change x ∉ secondFactor (ZMod 3)
    rw [AddSubgroup.mem_prod]
    exact fun h ↦ absurd (AddSubgroup.mem_bot.1 h.1) (by decide)
  obtain ⟨f, a, ha, hd⟩ := exists_killedMap hX (fun y b ↦ killedBy_model 2 le_rfl y b) 111 1 1
    (by lia) (x := x) ((hF 2).ge hx2) (by change (3 : ℕ) • x = 0; decide)
  refine ⟨X, pageInputs_model, hX, f, a, ha, fun h0 ↦ hx3 ((hF 3).le ?_)⟩
  exact (mem_stage_succ_iff hX hd).2 (h0 ▸ zero_mem _)

/-- *The stem 109*: the same for `threePrimary_stableStem_109_of_boundary`. -/
theorem exists_killedMaps_109 : ∃ X : ConvergingStem 109, PageInputs X.E ∧ X.IsFinite ∧
    ∃ (f : KilledMap 3 X 1) (g : KilledMap 3 X 2),
      ∃ a ∈ permanentCycles f.source.E (f.stem, 2),
      ∃ c ∈ permanentCycles g.source.E (g.stem, 1), f.map.page 2 a ≠ 0 ∧
        (g.map.page 1 c : (X.E.page 2 le_rfl).X (109, 3)) ∉
          AddSubgroup.zmultiples (f.map.page 2 a : (X.E.page 2 le_rfl).X (109, 3)) := by
  let C : ConvergesTo model 109 ((ZMod 3 × ZMod 3) × ZMod 3) :=
    convergesToProd (a := 3) (b := 7) (by decide) (by lia) (by lia) fun s ↦ by
      rw [(exponent_eq s).1, Nat.card_prod, Nat.card_zmod]
      split_ifs <;> rfl
  let X := ofConvergesTo model C (by lia) fun s ↦ model_stabilisesAt (109, s)
  have hX : X.IsFinite := isFinite_ofConvergesTo
  have hF : ∀ s, (ConvergingStem.filtration hX).stage s = C.stage s := filtration_ofConvergesTo
  let x : (ZMod 3 × ZMod 3) × ZMod 3 := ((1, 0), 0)
  let y : (ZMod 3 × ZMod 3) × ZMod 3 := ((0, 1), 0)
  have hx3 : x ∈ C.stage 3 := AddSubgroup.mem_top _
  have hy3 : y ∈ C.stage 3 := AddSubgroup.mem_top _
  have hx4 : x ∉ C.stage 4 := by
    change x ∉ secondFactor (ZMod 3 × ZMod 3)
    rw [AddSubgroup.mem_prod]
    exact fun h ↦ absurd (AddSubgroup.mem_bot.1 h.1) (by decide)
  have hy4 : ∀ k : ℤ, y - k • x ∉ C.stage 4 := fun k h ↦ by
    change _ ∈ secondFactor (ZMod 3 × ZMod 3) at h
    rw [AddSubgroup.mem_prod] at h
    have h1 := congrArg Prod.snd (AddSubgroup.mem_bot.1 h.1)
    simp [x, y] at h1
  have h3 := fun y b ↦ killedBy_model 2 le_rfl y b
  obtain ⟨f, a, ha, hd⟩ := exists_killedMap hX h3 106 2 1 (by lia) (x := x) ((hF 3).ge hx3)
    (by change (3 : ℕ) • x = 0; decide)
  obtain ⟨g, c, hc, he⟩ := exists_killedMap hX h3 119 1 2 (by lia) (x := y) ((hF 3).ge hy3)
    (by change (3 : ℕ) • y = 0; decide)
  have hd' : DetectsAt (X := X) 3 (f.map.page 2 a) x := hd
  have he' : DetectsAt (X := X) 3 (g.map.page 1 c) y := he
  refine ⟨X, pageInputs_model, hX, f, g, a, ha, c, hc, fun h0 ↦ hx4 ((hF 4).le ?_), fun h0 ↦ ?_⟩
  · exact (mem_stage_succ_iff hX hd').2 (h0 ▸ zero_mem _)
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h0
    have h4 : DetectsAt (X := X) 3 0 (y - k • x) := by
      have h5 := (X.detections 3).sub_mem (x := (_, y)) (y := k • (_, x)) he'
        ((X.detections 3).zsmul_mem hd' k)
      have h6 := hk.symm
      exact (show DetectsAt (X := X) 3 (_ - k • _) (y - k • x) from h5) |> fun h7 ↦ by
        rwa [h6, sub_self] at h7
    exact hy4 k ((hF 4).le ((mem_stage_succ_iff hX h4).2 (zero_mem _)))

end AtlasOfSpheres.Conditional
