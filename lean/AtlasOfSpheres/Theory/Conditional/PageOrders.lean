import AtlasOfSpheres.Theory.Conditional.FilteredGroups
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Orders of groups on the pages of a spectral sequence

The bookkeeping of a stable stem, for a spectral sequence in mathlib's sense
(`CategoryTheory.SpectralSequence`) of abelian groups, indexed as in the Adams and the Adams–Novikov
spectral sequence: positions are pairs $`(n, s)` of a stem and a filtration, and
$`d_r \colon E_r^{n,s} \to E_r^{n-1,s+r}`.

* `StemSpectralSequence.card_next`: *the count*,
  $`|E_{r+1}| \cdot |\operatorname{im} d_r| = |\ker d_r|` at each position, for the differential
  that comes in and the one that goes out.
* `StemSpectralSequence.card_eq_one_of_le`: a trivial position stays trivial.
* `StemSpectralSequence.card_eq_of_le`: the order stays the same as long as sources and targets are
  trivial.
* `ConvergesTo`: the limit page gives the quotients of a finite filtration.

## Generality

Any spectral sequence of abelian groups with this indexing, that begins on page $`2`. Only orders
are followed, so nothing is said about names of classes or products. TauCeti has a general notion of
convergence (`CategoryTheory.SpectralSequence.Convergence`) with filtered objects of an abelian
category; `ConvergesTo` is the special case that is needed, with subgroups, so that it can be read
without that theory. That TauCeti's notion gives this one is `ConvergingStem.convergesTo` in
`MapOfStems.lean`.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory

/-- The shape of the page $`r`: the differential goes from $`(n, s)` to $`(n - 1, s + r)`. -/
abbrev stemShape (r : ℤ) : ComplexShape (ℤ × ℤ) := ComplexShape.up' (-1, r)

/-- A spectral sequence of abelian groups from page $`2` on, indexed by stem and filtration. -/
abbrev StemSpectralSequence : Type 1 := SpectralSequence AddCommGrpCat.{0} stemShape 2

namespace StemSpectralSequence

variable (E : StemSpectralSequence)

/-- The group $`E_r^{n,s}` at the position $`x = (n, s)`. -/
abbrev group (r : ℤ) (x : ℤ × ℤ) (hr : 2 ≤ r := by lia) : Type := (E.page r hr).X x

/-- The differential $`d_r` from the position $`x` to the position $`y`; it is zero unless
$`y = x + (-1, r)`. -/
abbrev diff (r : ℤ) (x y : ℤ × ℤ) (hr : 2 ≤ r := by lia) : E.group r x →+ E.group r y :=
  ((E.page r hr).d x y).hom

variable {E}

/-- *The count.* For $`d_r` from $`w` to $`x` and from $`x` to $`y`, the order of the group at $`x`
on the next page, times the order of the image that comes in, is the order of the kernel. -/
theorem card_next {r : ℤ} (hr : 2 ≤ r) {w x y : ℤ × ℤ} (hw : w + (-1, r) = x)
    (hy : x + (-1, r) = y) :
    Nat.card (E.group (r + 1) x) * Nat.card (E.diff r w x).range =
      Nat.card (E.diff r x y).ker := by
  let K := E.page r hr
  let S := K.sc' w x y
  have e : S.homology ≅ (E.page (r + 1) (by lia)).X x :=
    (ShortComplex.homologyMapIso
      (K.isoSc' w x y (ComplexShape.prev_eq' _ hw) (ComplexShape.next_eq' _ hy))).symm ≪≫
      E.iso r (r + 1) x
  have h1 : Nat.card (E.group (r + 1) x) = Nat.card (S.g.hom.ker ⧸ S.abToCycles.range) :=
    Nat.card_congr (e.symm ≪≫ S.abHomologyIso).addCommGroupIsoToAddEquiv.toEquiv
  have h2 : Nat.card (E.diff r w x).range = Nat.card S.abToCycles.range := by
    refine (Nat.card_congr (AddSubgroup.equivMapOfInjective S.abToCycles.range
      S.g.hom.ker.subtype Subtype.val_injective).toEquiv).symm ▸ ?_
    rw [← AddMonoidHom.range_comp]
    rfl
  rw [h1, h2]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm

/-- The kernel and the image of a differential: $`|\ker d| \cdot |\operatorname{im} d| = |E_r|`. -/
lemma card_ker_mul_card_range {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

/-- A map that is not zero has an image of order $`\neq 1`. -/
lemma card_range_ne_one {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : f ≠ 0) : Nat.card f.range ≠ 1 := fun h ↦
  hf (AddMonoidHom.range_eq_bot_iff.1 (AddSubgroup.card_eq_one.1 h))

/-- A map from or to a trivial group is zero. -/
lemma eq_zero_of_card_eq_one {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (h : Nat.card A = 1 ∨ Nat.card B = 1) : f = 0 := by
  rcases h with h | h
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    exact AddMonoidHom.ext fun a ↦ by rw [Subsingleton.elim a 0, map_zero, map_zero]
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    exact AddMonoidHom.ext fun a ↦ Subsingleton.elim _ _

/-- The order on the next page divides the order on this page. -/
theorem card_succ_dvd {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Nat.card (E.group (r + 1) x) ∣ Nat.card (E.group r x) :=
  (Dvd.intro _ (card_next hr (w := x - (-1, r)) (sub_add_cancel _ _) rfl)).trans
    (Dvd.intro _ (card_ker_mul_card_range (E.diff r x (x + (-1, r)))))

/-- *The order on a later page divides the order on an earlier page.* -/
theorem card_dvd {r r' : ℤ} (hr : 2 ≤ r) (h : r ≤ r') (x : ℤ × ℤ) :
    Nat.card (E.group r' x) ∣ Nat.card (E.group r x) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r' = r + k := ⟨(r' - r).toNat, by lia⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := card_succ_dvd (E := E) (r := r + k) (by lia) x
    simp only [Nat.cast_succ, ← add_assoc]
    exact h1.trans (ih (by lia))

/-- *A trivial position stays trivial.* -/
theorem card_eq_one_of_le {r r' : ℤ} (hr : 2 ≤ r) (h : r ≤ r') {x : ℤ × ℤ}
    (h1 : Nat.card (E.group r x) = 1) : Nat.card (E.group r' x) = 1 :=
  Nat.dvd_one.1 (h1 ▸ card_dvd hr h x)

/-- If the differential into $`x` and the one out of $`x` are zero, the order stays the same. -/
theorem card_succ_eq {r : ℤ} (hr : 2 ≤ r) {w x y : ℤ × ℤ} (hw : w + (-1, r) = x)
    (hy : x + (-1, r) = y) (h1 : E.diff r w x = 0) (h2 : E.diff r x y = 0) :
    Nat.card (E.group (r + 1) x) = Nat.card (E.group r x) := by
  have h := card_next hr hw hy (E := E)
  rw [h1, h2, AddMonoidHom.range_zero, AddSubgroup.card_bot, mul_one, AddMonoidHom.ker_zero,
    AddSubgroup.card_top] at h
  exact h

/-- *The order at $`(n, s)` stays the same from page $`r` to page $`r'`* if on each page between
them the differential in from $`(n + 1, s - t)` and the one out to $`(n - 1, s + t)` are zero. -/
theorem card_eq_of_le {r r' : ℤ} (hr : 2 ≤ r) (h : r ≤ r') {n s : ℤ}
    (h0 : ∀ t (ht : 2 ≤ t), r ≤ t → t < r' →
      E.diff t (n + 1, s - t) (n, s) = 0 ∧ E.diff t (n, s) (n - 1, s + t) = 0) :
    Nat.card (E.group r' (n, s)) = Nat.card (E.group r (n, s)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r' = r + k := ⟨(r' - r).toNat, by lia⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := h0 (r + k) (by lia) (by lia) (by lia)
    simp only [Nat.cast_succ, ← add_assoc]
    rw [card_succ_eq (by lia) (by ext <;> simp) (by ext <;> simp [sub_eq_add_neg]) h1 h2]
    exact ih (by lia) fun t ht h3 h4 ↦ h0 t ht h3 (by lia)

end StemSpectralSequence

/-- The spectral sequence $`E` *converges to* the group $`G` in the stem $`n`: $`G` has a finite
filtration, and for each $`s` the quotient $`F^s/F^{s+1}` is $`E_r^{n,s}` for all large $`r`. -/
structure ConvergesTo (E : StemSpectralSequence) (n : ℤ) (G : Type*) [AddCommGroup G]
    extends FiniteFiltration G where
  /-- The quotients of the filtration are the groups on all late pages. -/
  gr_equiv : ∀ s, ∃ r₀, ∀ r (hr : 2 ≤ r), r₀ ≤ r →
    Nonempty (toFiniteFiltration.Gr s ≃+ E.group r (n, s))

/-- The order of a quotient is the order of the group on the pages from $`r₁` on, if that does not
change any more. -/
theorem ConvergesTo.card_gr {E : StemSpectralSequence} {n : ℤ} {G : Type*} [AddCommGroup G]
    (C : ConvergesTo E n G) {s r₁ : ℤ} {m : ℕ}
    (h : ∀ r (_ : 2 ≤ r), r₁ ≤ r → Nat.card (E.group r (n, s)) = m) : Nat.card (C.Gr s) = m := by
  obtain ⟨r₀, h0⟩ := C.gr_equiv s
  obtain ⟨e⟩ := h0 (max 2 (max r₀ r₁)) (le_max_left _ _) (by lia)
  rw [Nat.card_congr e.toEquiv, h _ (le_max_left _ _) (by lia)]

end AtlasOfSpheres.Conditional
