import AtlasOfSpheres.Theory.Conditional.Rows

/-!
# Carrying a differential along maps of spectral sequences

A differential that is not zero in one spectral sequence gives one in another, along maps
$`T \xleftarrow{q} M \xrightarrow{\rho} E`. The use is $`M` over $`\mathbb{C}`, $`T` for the cofibre
of $`\tau` and $`E` the classical Adams spectral sequence.

* `injective_succ`: a map that is injective at a position on the page $`r` is so on the page
  $`r + 1`, if nothing hits this position in the target.
* `Carries`: what is known on a page $`r` about the source $`a` and the target $`b` of the
  differential; `Carries.succ` goes to the next page.
* `Carries.diff_ne_zero`: if the $`d_r` of $`T` at $`a` is not zero, then neither is that of $`E`.
* `HasRowsExcept`: a table in which one differential is open, and `HasRowsExcept.hasRows`: the
  table is complete once that differential is known not to be zero.

## Generality

Any spectral sequences with this indexing. The groups at $`a` have order $`2` in $`M` and $`T`.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory

namespace StemSpectralSequence

variable {E F : StemSpectralSequence}

/-- A map of spectral sequences at one position of a page. -/
abbrev mapAt (φ : E ⟶ F) (r : ℤ) (x : ℤ × ℤ) (hr : 2 ≤ r := by lia) :
    E.group r x →+ F.group r x :=
  ((φ.hom r hr).f x).hom

/-- A map commutes with the differentials. -/
lemma mapAt_diff (φ : E ⟶ F) {r : ℤ} (hr : 2 ≤ r) (x y : ℤ × ℤ) (z : E.group r x) :
    mapAt φ r y hr (E.diff r x y hr z) = F.diff r x y hr (mapAt φ r x hr z) :=
  (ConcreteCategory.congr_hom ((φ.hom r hr).comm x y) z).symm

/-- If $`f` is injective at the target, a differential that is zero in $`F` is zero in $`E`. -/
lemma diff_eq_zero_of_injective (φ : E ⟶ F) {r : ℤ} (hr : 2 ≤ r) {x y : ℤ × ℤ}
    (hi : Function.Injective (mapAt φ r y)) (h : F.diff r x y = 0) : E.diff r x y = 0 :=
  AddMonoidHom.ext fun z ↦ hi (by rw [mapAt_diff φ hr, h]; exact (map_zero _).symm)

/-- *Injectivity on the next page.* If a map is injective at $`x` on the page $`r`, and the
differential of the target into $`x` is zero, then the map is injective at $`x` on the next page. -/
theorem injective_succ (φ : E ⟶ F) {r : ℤ} (hr : 2 ≤ r) {w x : ℤ × ℤ} (hw : w + (-1, r) = x)
    (hi : Function.Injective (mapAt φ r x)) (h : F.diff r w x = 0) :
    Function.Injective (mapAt φ (r + 1) x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  -- `u` is the class of a cycle `c`
  obtain ⟨v, rfl⟩ := ((E.iso r (r + 1) x).addCommGroupIsoToAddEquiv).surjective u
  obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((E.page r hr).homologyπ x)).1
    inferInstance v
  have h1 : (HomologicalComplex.homologyMap (φ.hom r hr) x).hom
      (((E.page r hr).homologyπ x).hom c) = 0 := by
    apply ((F.iso r (r + 1) x).addCommGroupIsoToAddEquiv).injective
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (φ.comm r (r + 1) x rfl hr) _).trans hu
  have h2 : ((F.page r hr).homologyπ x).hom
      ((HomologicalComplex.cyclesMap (φ.hom r hr) x).hom c) = 0 :=
    (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (φ.hom r hr) x) c).symm.trans h1
  -- nothing is hit in the target, so the cycle goes to zero
  have hd : (F.page r hr).d w x = 0 := AddCommGrpCat.hom_ext h
  have hm : Mono ((F.page r hr).homologyπ x) :=
    ((F.page r hr).isIso_homologyπ w x (ComplexShape.prev_eq' _ hw) hd).mono_of_iso
  have h3 := (AddCommGrpCat.mono_iff_injective _).1 hm (h2.trans (map_zero _).symm)
  have h4 : ((E.page r hr).iCycles x).hom c = 0 := by
    apply hi
    rw [map_zero]
    refine (ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (φ.hom r hr) x) c).symm.trans ?_
    exact (congrArg ((F.page r hr).iCycles x).hom h3).trans (map_zero _)
  have h5 : c = 0 := (AddCommGrpCat.mono_iff_injective ((E.page r hr).iCycles x)).1 inferInstance
    (h4.trans (map_zero _).symm)
  rw [h5, map_zero, map_zero]

/-- If the kernel of the differential out of $`x` is trivial, so is $`x` on the next page. -/
lemma card_succ_eq_one {r : ℤ} (hr : 2 ≤ r) {x y : ℤ × ℤ} (hy : x + (-1, r) = y)
    (h : Function.Injective (E.diff r x y)) : Nat.card (E.group (r + 1) x) = 1 := by
  have h1 := card_next hr (E := E) (w := x - (-1, r)) (sub_add_cancel _ _) hy
  rw [(AddMonoidHom.ker_eq_bot_iff _).2 h, AddSubgroup.card_bot] at h1
  exact (mul_eq_one.1 h1).1

/-- If the order at $`x` does not change to the next page, nothing hits $`x`. -/
lemma diff_eq_zero_of_card_eq {r : ℤ} (hr : 2 ≤ r) {w x : ℤ × ℤ} (hw : w + (-1, r) = x)
    (h0 : Nat.card (E.group r x) ≠ 0)
    (h : Nat.card (E.group (r + 1) x) = Nat.card (E.group r x)) : E.diff r w x = 0 := by
  have h1 := card_next hr (E := E) hw rfl
  have h2 := card_ker_mul_card_range (E.diff r x (x + (-1, r)))
  rw [← h1, h, mul_assoc] at h2
  exact by_contra fun hd ↦ card_range_ne_one hd (mul_eq_one.1
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) (h2.trans (mul_one _).symm))).1

/-- What is known on the page $`r` for carrying a differential from $`a` to $`b`. -/
structure Carries {M T : StemSpectralSequence} (ρ : M ⟶ E) (q : M ⟶ T) (a b : ℤ × ℤ) (r : ℤ)
    (hr : 2 ≤ r) : Prop where
  card_a : Nat.card (M.group r a) = 2
  q_a : Function.Injective (mapAt q r a)
  ρ_a : Function.Injective (mapAt ρ r a)
  ρ_b : Function.Injective (mapAt ρ r b)

namespace Carries

variable {M T : StemSpectralSequence} {ρ : M ⟶ E} {q : M ⟶ T} {a b : ℤ × ℤ} {r : ℤ} {hr : 2 ≤ r}

/-- *To the next page*: the class at $`a` supports no $`d_r` in $`M`, and nothing hits $`a` in
$`E` and $`T` and $`b` in $`E`. -/
theorem succ (h : Carries ρ q a b r hr) (hE : E.diff r (a - (-1, r)) a = 0)
    (hEb : E.diff r (b - (-1, r)) b = 0) (hT : T.diff r (a - (-1, r)) a = 0)
    (hM : M.diff r a (a + (-1, r)) = 0) : Carries ρ q a b (r + 1) (by lia) where
  card_a := (card_succ_eq hr (sub_add_cancel _ _) rfl
    (diff_eq_zero_of_injective ρ hr h.ρ_a hE) hM).trans h.card_a
  q_a := injective_succ q hr (sub_add_cancel _ _) h.q_a hT
  ρ_a := injective_succ ρ hr (sub_add_cancel _ _) h.ρ_a hE
  ρ_b := injective_succ ρ hr (sub_add_cancel _ _) h.ρ_b hEb

/-- *The differential is carried over.* -/
theorem diff_ne_zero (h : Carries ρ q a b r hr) (hT : Nat.card (T.group r a) = 2)
    (hd : T.diff r a b ≠ 0) : E.diff r a b ≠ 0 := by
  have : Finite (T.group r a) := Nat.finite_of_card_ne_zero (by rw [hT]; decide)
  have hs : Function.Surjective (mapAt q r a) :=
    ((Nat.bijective_iff_injective_and_card _).2 ⟨h.q_a, h.card_a.trans hT.symm⟩).2
  intro h0
  refine hd (AddMonoidHom.ext fun t ↦ ?_)
  obtain ⟨x, rfl⟩ := hs t
  have hx : M.diff r a b hr x = 0 :=
    DFunLike.congr_fun (diff_eq_zero_of_injective ρ hr h.ρ_b h0) x
  rw [← mapAt_diff q hr, hx, map_zero]
  rfl

end Carries

end StemSpectralSequence

open StemSpectralSequence

/-- *A table with one open differential.* As `HasRows`, but nothing is said about the $`d_r` out of
the filtration $`s_0` for $`r \geq r_0`. -/
structure HasRowsExcept (E : StemSpectralSequence) (n : ℤ) (L : List Row) (s₀ r₀ : ℤ) :
    Prop where
  /-- The basis of the page $`2`. -/
  card_two : ∀ s, Nat.card (E.group 2 (n, s)) = 2 ^ L.countP (·.1 = s)
  /-- The differentials out of the stem that are known. -/
  card_out : ∀ r (hr : 2 ≤ r) s, (s = s₀ → r < r₀) →
    Nat.card (E.diff r (n, s) (n - 1, s + r)).range = 2 ^ L.count (s, .supports r)
  /-- The differentials into the stem. -/
  card_in : ∀ r (hr : 2 ≤ r) s,
    Nat.card (E.diff r (n + 1, s - r) (n, s)).range = 2 ^ L.count (s, .hit r)

namespace HasRowsExcept

variable {E : StemSpectralSequence} {n s₀ r₀ : ℤ} {L : List Row}

/-- A known differential for which the table has no line is zero. -/
lemma diff_out_eq_zero (h : HasRowsExcept E n L s₀ r₀) {r : ℤ} (hr : 2 ≤ r) {s : ℤ}
    (hs : s = s₀ → r < r₀) (h0 : (s, Fate.supports r) ∉ L) :
    E.diff r (n, s) (n - 1, s + r) = 0 :=
  by_contra fun hd ↦ card_range_ne_one hd (by
    rw [h.card_out r hr s hs, List.count_eq_zero.2 h0, pow_zero])

/-- The same for the differentials into the stem. -/
lemma diff_in_eq_zero (h : HasRowsExcept E n L s₀ r₀) {r : ℤ} (hr : 2 ≤ r) {s : ℤ}
    (h0 : (s, Fate.hit r) ∉ L) : E.diff r (n + 1, s - r) (n, s) = 0 :=
  by_contra fun hd ↦ card_range_ne_one hd (by
    rw [h.card_in r hr s, List.count_eq_zero.2 h0, pow_zero])

/-- *The open differential decides the table.* If the only class in the filtration $`s_0` has a
$`d_{r_0}` that is not zero, the table with this line is complete. -/
theorem hasRows (h : HasRowsExcept E n L s₀ r₀) (hr₀ : 2 ≤ r₀) (h1 : L.countP (·.1 = s₀) = 1)
    (hL : (s₀, Fate.supports r₀) ∈ L) (hd : E.diff r₀ (n, s₀) (n - 1, s₀ + r₀) ≠ 0) :
    HasRows E n L where
  card_two := h.card_two
  card_in := h.card_in
  card_out r hr s := by
    by_cases hs : s = s₀ → r < r₀
    · exact h.card_out r hr s hs
    push Not at hs
    obtain ⟨rfl, hle⟩ := hs
    have hc : ∀ r, L.count (s, .supports r) ≤ 1 := fun r ↦ by
      rw [← h1, List.count]
      exact List.countP_mono_left fun x _ hx ↦ by simp_all
    have hk := card_ker_mul_card_range (E.diff r₀ (n, s) (n - 1, s + r₀))
    have h2 : Nat.card (E.group r₀ (n, s)) ∣ 2 := by
      have := card_dvd (E := E) le_rfl hr₀ (n, s)
      rwa [h.card_two, h1, pow_one] at this
    have hr2 : Nat.card (E.diff r₀ (n, s) (n - 1, s + r₀)).range = 2 :=
      ((Nat.dvd_prime Nat.prime_two).1 ((Dvd.intro_left _ hk).trans h2)).resolve_left
        (card_range_ne_one hd)
    rcases hle.eq_or_lt with rfl | hlt
    · rw [hr2, le_antisymm (hc r₀) (List.count_pos_iff.2 hL), pow_one]
    · -- the class is gone after the page `r₀`
      have hker : Nat.card (E.diff r₀ (n, s) (n - 1, s + r₀)).ker = 1 := by
        rw [hr2] at hk
        have := Nat.le_of_dvd two_pos h2
        have h0 : Nat.card (E.group r₀ (n, s)) ≠ 0 := fun h0 ↦ by simp [h0] at h2
        lia
      have hn := card_next (E := E) hr₀ (w := (n, s) - (-1, r₀)) (x := (n, s))
        (y := (n - 1, s + r₀)) (sub_add_cancel _ _) (by ext <;> simp [sub_eq_add_neg])
      rw [hker] at hn
      have hz := eq_zero_of_card_eq_one (E.diff r (n, s) (n - 1, s + r))
        (.inl (card_eq_one_of_le (by lia) (by lia) (mul_eq_one.1 hn).1))
      have h0 : (s, Fate.supports r) ∉ L := fun hm ↦ by
        have : ([(s, Fate.supports r₀), (s, Fate.supports r)] : List Row).Subperm L :=
          List.subperm_of_subset (by simp [hlt.ne]) (by simp [hL, hm])
        have := this.countP_le (fun x : Row ↦ decide (x.1 = s))
        rw [h1] at this
        simp at this
      rw [hz, AddMonoidHom.range_zero, AddSubgroup.card_bot, List.count_eq_zero.2 h0, pow_zero]

end HasRowsExcept

/-- *The control: the rows do not decide the open differential.* A table in which the class is
permanent also fits the table with the open line. -/
theorem HasRows.hasRowsExcept {E : StemSpectralSequence} {n s₀ r₀ : ℤ} {L L' : List Row}
    (h : HasRows E n L') (h2 : ∀ s, L'.countP (·.1 = s) = L.countP (·.1 = s))
    (hi : ∀ r s, L'.count (s, .hit r) = L.count (s, .hit r))
    (ho : ∀ r s, (s = s₀ → r < r₀) → L'.count (s, .supports r) = L.count (s, .supports r)) :
    HasRowsExcept E n L s₀ r₀ where
  card_two s := (h.card_two s).trans (by rw [h2])
  card_out r hr s hs := (h.card_out r hr s).trans (by rw [ho r s hs])
  card_in r hr s := (h.card_in r hr s).trans (by rw [hi])

end AtlasOfSpheres.Conditional
