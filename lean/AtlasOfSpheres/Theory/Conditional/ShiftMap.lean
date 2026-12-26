import AtlasOfSpheres.Theory.Conditional.DoublingLemma

/-!
# Maps between stems, and a class that is permanent because an element exists

*Conditional.* Two tools for stems with an open differential.

* `ShiftMap`: a homomorphism from the limit in the stem $`m` to the limit in the stem $`n` that
  raises the filtration by $`j`, with its effect on the page $`2`: the product with a fixed element,
  or the map to the top cell of a cofibre. Its one rule is that $`f_*(a)` detects $`f(y)` if $`a`
  detects $`y`.
* `ShiftMap.apply_ne_zero`: if $`a` detects $`y` and $`f_*(a)` is not hit, then $`f(y) \neq 0`.
* `permanentCycles_eq_top`: *an element makes a class permanent*. In a position of order $`2`, one
  element of exactly this filtration is enough.
* `diff_eq_zero_of_permanentCycles`: then no differential leaves the position.
* `boundaries_eq`: if no differential arrives from some page on, the classes that are hit are those
  hit before.
* `stage_eq_of_page`: empty positions on a late page give equal steps of the filtration.

## Generality

Any stems, any shift. That products and maps of spectra have this property is a hypothesis wherever
it is used. The position in `permanentCycles_eq_top` has order $`2`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti WeaklyConverging StemSpectralSequence

/-! ## Positions of a spectral sequence -/

namespace StemSpectralSequence

variable {E : StemSpectralSequence}

/-- *One permanent cycle that is not zero is enough* in a position of order $`2`. -/
theorem permanentCycles_eq_top {x : ℤ × ℤ} (h2 : Nat.card (E.group 2 x) = 2)
    {a : (E.page 2 le_rfl).X x} (ha : a ∈ permanentCycles E x) (h0 : a ≠ 0) :
    permanentCycles E x = ⊤ := by
  have : Finite (E.group 2 x) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  refine AddSubgroup.eq_top_of_card_eq _ ?_
  have h1 := AddSubgroup.card_addSubgroup_dvd_card (permanentCycles E x)
  rw [h2] at h1
  refine (((Nat.dvd_prime Nat.prime_two).1 h1).resolve_left fun h3 ↦ h0 ?_).trans h2.symm
  exact (AddSubgroup.mem_bot).1 (AddSubgroup.card_eq_one.1 h3 ▸ ha)

/-- *If all classes are permanent cycles, no differential leaves the position.* -/
theorem diff_eq_zero_of_permanentCycles {x : ℤ × ℤ} (h : permanentCycles E x = ⊤) {r : ℤ}
    (hr : 2 ≤ r) : E.diff r x (x + (-1, r)) = 0 := by
  have hs : Function.Surjective (E.infiniteCycles x).arrow.hom := fun y ↦
    (h.ge (AddSubgroup.mem_top y) : y ∈ permanentCycles E x)
  have : Epi (E.infiniteCycles x).arrow := (AddCommGrpCat.epi_iff_surjective _).2 hs
  have : IsIso (E.infiniteCycles x).arrow := isIso_of_mono_of_epi _
  have hi : E.infiniteCycles x = ⊤ := Subobject.eq_top_of_isIso_arrow _
  have hc : ∀ t (ht : 2 ≤ t), E.cyclesSubobject x t ht = ⊤ := fun t ht ↦
    top_unique (hi ▸ E.infiniteCycles_le_cyclesSubobject x t ht)
  refine (dFrom_eq_zero_iff hr x).1 ((E.cyclesSubobject_add_one_eq_iff x r hr).1 ?_)
  rw [hc, hc]

/-- The differential into a position is zero if the one of TauCeti is. -/
lemma dTo_eq_zero {r : ℤ} (hr : 2 ≤ r) {x : ℤ × ℤ} (h : E.diff r (x - (-1, r)) x = 0) :
    (E.page r hr).dTo x = 0 := by
  have h1 : (stemShape r).Rel (x - (-1, r)) x := sub_add_cancel x (-1, r)
  rw [(E.page r hr).dTo_eq h1]
  have h2 : (E.page r hr).d (x - (-1, r)) x = 0 := AddCommGrpCat.hom_ext h
  rw [h2, Limits.comp_zero]

/-- *If nothing arrives from the page $`r_1` on*, the classes that are hit are those that are hit by
shorter differentials. -/
theorem boundaries_eq {x : ℤ × ℤ} {r₁ : ℤ} (h₁ : 2 ≤ r₁)
    (h : ∀ r (hr : 2 ≤ r), r₁ ≤ r → E.diff r (x - (-1, r)) x = 0) :
    boundaries E x = boundariesAt E x r₁ h₁ := by
  rw [boundaries, boundariesAt, E.infiniteBoundaries_eq_of_forall_dTo_eq_zero x h₁
    fun r hr ↦ dTo_eq_zero (h₁.trans hr) (h r (h₁.trans hr) hr)]

/-- *If nothing arrives at all*, no class but zero is hit. -/
theorem eq_zero_of_mem_boundaries {x : ℤ × ℤ}
    (h : ∀ r (hr : 2 ≤ r), E.diff r (x - (-1, r)) x = 0) {a : (E.page 2 le_rfl).X x}
    (ha : a ∈ boundaries E x) : a = 0 := by
  rw [boundaries, E.infiniteBoundaries_eq_bot_of_forall_dTo_eq_zero x
    fun r hr ↦ dTo_eq_zero hr (h r hr), carrier, Subobject.bot_arrow] at ha
  exact (AddMonoidHom.range_zero.le ha : a ∈ (⊥ : AddSubgroup _))

end StemSpectralSequence

/-! ## Elements and their filtration -/

/-- *In a quotient $`F^s/F^{s+1}` of order $`2` two elements outside $`F^{s+1}` differ by one of
$`F^{s+1}`.* -/
theorem FiniteFiltration.sub_mem_of_card_eq_two {G : Type*} [AddCommGroup G]
    (F : FiniteFiltration G) {s : ℤ} (h2 : Nat.card (F.Gr s) = 2) {x y : G} (hx : x ∈ F.stage s)
    (hx' : x ∉ F.stage (s + 1)) (hy : y ∈ F.stage s) (hy' : y ∉ F.stage (s + 1)) :
    x - y ∈ F.stage (s + 1) := by
  let π := QuotientAddGroup.mk' ((F.stage (s + 1)).addSubgroupOf (F.stage s))
  have h : ∀ z : F.stage s, π z = 0 ↔ z.1 ∈ F.stage (s + 1) := fun z ↦
    (QuotientAddGroup.eq_zero_iff z).trans AddSubgroup.mem_addSubgroupOf
  have h1 : π ⟨x, hx⟩ = π ⟨y, hy⟩ := ((Nat.card_eq_two_iff' (0 : F.Gr s)).1 h2).unique
    (fun h0 ↦ hx' ((h _).1 h0)) (fun h0 ↦ hy' ((h _).1 h0))
  exact (h (⟨x, hx⟩ - ⟨y, hy⟩)).1 (by rw [map_sub, h1, sub_self])

namespace ConvergingStem

variable {m n : ℤ} {X : ConvergingStem m} {Y : ConvergingStem n}

/-- Every element of $`F^s` is detected by a class in filtration $`s`. -/
lemma exists_detectsAt (h : X.IsFinite) {s : ℤ} {y : X.Group} (hy : y ∈ (filtration h).stage s) :
    ∃ a, DetectsAt s a y :=
  Detects.exists_of_mem_step (X := X) (x := (m, s)) (Set.mem_singleton _) hy

/-- The class is hit if and only if the element lies in $`F^{s+1}`. -/
lemma mem_stage_succ_iff (h : X.IsFinite) {s : ℤ} {a : (X.E.page 2 le_rfl).X (m, s)} {y : X.Group}
    (ha : DetectsAt s a y) :
    y ∈ (filtration h).stage (s + 1) ↔ a ∈ boundaries X.E (m, s) :=
  Detects.mem_next_iff (X := X) (x := (m, s)) (hx := Set.mem_singleton _) ha

/-- *An element makes a class permanent.* If an element lies in $`F^s` but not in $`F^{s+1}`, and
the position has order $`2`, then its class is a permanent cycle. -/
theorem permanentCycles_eq_top_of_mem (h : X.IsFinite) {s : ℤ}
    (h2 : Nat.card (StemSpectralSequence.group X.E 2 (m, s)) = 2) {y : X.Group}
    (hy : y ∈ (filtration h).stage s) (hy' : y ∉ (filtration h).stage (s + 1)) :
    permanentCycles X.E (m, s) = ⊤ := by
  obtain ⟨a, ha⟩ := exists_detectsAt h hy
  exact permanentCycles_eq_top h2 (mem_permanentCycles ha) fun h0 ↦
    hy' ((mem_stage_succ_iff h ha).2 (h0 ▸ zero_mem _))

/-- *Empty positions*: if from $`a` to $`b - 1` nothing is left on some page, then
$`F^a = F^b`. -/
theorem stage_eq_of_page (h : X.IsFinite)
    (hf : ∀ s, Finite (StemSpectralSequence.group X.E 2 (m, s))) {a b : ℤ} (hab : a ≤ b)
    (h1 : ∀ s, a ≤ s → s < b →
      ∃ (r : ℤ) (hr : 2 ≤ r), Nat.card (StemSpectralSequence.group X.E r (m, s) hr) = 1) :
    (filtration h).stage a = (filtration h).stage b :=
  (filtration h).stage_eq hab fun s hs hs' ↦ by
    obtain ⟨r, hr, h1⟩ := h1 s hs hs'
    exact (convergesTo h hf).card_gr (r₁ := r) fun t ht hrt ↦ card_eq_one_of_le hr hrt h1

/-! ## Maps between stems -/

/-- *A homomorphism between stems that raises the filtration by $`j`*, and its effect on the page
$`2`. The rule `detects` is a hypothesis wherever such a map is used. -/
structure ShiftMap (X : ConvergingStem m) (Y : ConvergingStem n) (j : ℤ) where
  /-- The homomorphism. -/
  hom : X.Group →+ Y.Group
  /-- The map on the page $`2`. -/
  page : ∀ s, (X.E.page 2).X (m, s) →+ (Y.E.page 2).X (n, s + j)
  /-- *If $`a` detects $`y`, then $`f_*(a)` detects $`f(y)`.* -/
  detects : ∀ {s a y}, DetectsAt s a y → DetectsAt (s + j) (page s a) (hom y)

namespace ShiftMap

variable {j : ℤ} (f : ShiftMap X Y j)

/-- The filtration goes up by $`j`. -/
lemma mem_stage (hX : X.IsFinite) (hY : Y.IsFinite) {s : ℤ} {y : X.Group}
    (hy : y ∈ (filtration hX).stage s) : f.hom y ∈ (filtration hY).stage (s + j) := by
  obtain ⟨a, ha⟩ := exists_detectsAt hX hy
  exact ConvergingStem.mem_stage hY (f.detects ha)

/-- If the class goes to zero, the filtration goes up by one more. -/
lemma mem_stage_succ (hY : Y.IsFinite) {s : ℤ} {a : (X.E.page 2 le_rfl).X (m, s)} {y : X.Group}
    (ha : DetectsAt s a y) (h0 : f.page s a = 0) : f.hom y ∈ (filtration hY).stage (s + j + 1) :=
  (mem_stage_succ_iff hY (f.detects ha)).2 (h0 ▸ zero_mem _)

/-- *If $`f_*(a)` is not hit, then $`f(y) \neq 0`.* -/
theorem apply_ne_zero {s : ℤ} {a : (X.E.page 2 le_rfl).X (m, s)} {y : X.Group}
    (ha : DetectsAt s a y) (h : f.page s a ∉ boundaries Y.E (n, s + j)) : f.hom y ≠ 0 :=
  Detects.ne_zero (f.detects ha) h

/-- *Correction by the image*: if the class of $`x` is $`f_*(a)` for a permanent cycle $`a`, then
$`x - f(y)` lies in the next step, for some $`y` in $`F^s`. -/
theorem exists_sub_mem (f : ShiftMap X Y 0) (hX : X.IsFinite) (hY : Y.IsFinite) {s : ℤ}
    {b : (Y.E.page 2 le_rfl).X (n, s + 0)} {x : Y.Group} (hb : DetectsAt (s + 0) b x)
    (h : ∃ a ∈ permanentCycles X.E (m, s), f.page s a = b) :
    ∃ y ∈ (filtration hX).stage s, x - f.hom y ∈ (filtration hY).stage (s + 1) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := X) (x := (m, s)) (Set.mem_singleton _) ha
  refine ⟨y, ConvergingStem.mem_stage hX hy, ?_⟩
  have h1 : DetectsAt (s + 0) 0 (x - f.hom y) := by
    have := Detects.sub hb (f.detects hy)
    rwa [sub_self] at this
  have h2 := (mem_stage_succ_iff hY h1).2 (zero_mem _)
  rwa [add_zero] at h2

/-- The same, if every permanent cycle of the position is the image of one. -/
theorem exists_sub_mem_of_forall (f : ShiftMap X Y 0) (hX : X.IsFinite) (hY : Y.IsFinite) {s : ℤ}
    {x : Y.Group} (hx : x ∈ (filtration hY).stage s)
    (h : ∀ b ∈ permanentCycles Y.E (n, s + 0), ∃ a ∈ permanentCycles X.E (m, s), f.page s a = b) :
    ∃ y ∈ (filtration hX).stage s, x - f.hom y ∈ (filtration hY).stage (s + 1) := by
  rw [← add_zero s] at hx
  obtain ⟨b, hb⟩ := exists_detectsAt hY hx
  exact f.exists_sub_mem hX hY hb (h b (mem_permanentCycles hb))

end ShiftMap

end ConvergingStem

end AtlasOfSpheres.Conditional
