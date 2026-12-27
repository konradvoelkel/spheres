import AtlasOfSpheres.Theory.Conditional.MapOfStems
import AtlasOfSpheres.Theory.Conditional.Transfer

/-!
# Classes of the page 2 on a later page, under a map

A map of spectral sequences can send a class to one that is hit, without a statement about any later
page in a table. This file draws the conclusion for the later pages.

* `exists_π_of_permanentCycles`: a permanent cycle gives an element of the page $`r` whose $`d_r` is
  zero.
* `range_diff_two_le`: the image of a $`d_2` is zero from the page $`3` on.
* `mapAt_diff_eq_zero`: *if every class at $`x` is, up to a permanent cycle, one whose image is
  zero on the page $`r`, then the image of every $`d_r` out of $`x` is zero.*
* `diff_eq_zero_of_page_two`: so $`d_r = 0` at $`x`, if the map is injective at the target.

## Generality

Any spectral sequences with this indexing.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits TauCeti

namespace StemSpectralSequence

variable {E F : StemSpectralSequence} {x y : ℤ × ℤ}

/-- *A permanent cycle has no differential.* -/
theorem exists_π_of_permanentCycles {r : ℤ} (hr : 2 ≤ r) {a : (E.page 2 le_rfl).X x}
    (ha : a ∈ permanentCycles E x) (y : ℤ × ℤ) :
    ∃ z, (E.pagePresentation x r hr).Z.arrow z = a ∧
      E.diff r x y hr ((E.pagePresentation x r hr).π z) = 0 := by
  obtain ⟨w, rfl⟩ := ha
  let P := E.pagePresentation x r hr
  have hle : E.infiniteCycles x ≤ P.Z := E.infiniteCycles_le_cyclesSubobject x r hr
  let j := Subobject.ofLE _ _ hle
  have h1 : (P.preimage (kernelSubobject ((E.page r hr).dFrom x))).Factors (j ≫ P.Z.arrow) := by
    have h2 : E.infiniteCycles x ≤ P.preimage (kernelSubobject ((E.page r hr).dFrom x)) :=
      (E.infiniteCycles_le_cyclesSubobject x (r + 1) (by lia)).trans_eq
        (E.cyclesSubobject_add_one x r hr)
    rw [Subobject.ofLE_arrow]
    exact Subobject.factors_of_le _ h2 (Subobject.factors_self _)
  have h3 : (j ≫ P.π) ≫ (E.page r hr).dFrom x = 0 :=
    (kernelSubobject_factors_iff _ _).1 ((P.factors_preimage_iff _ _).1 h1)
  have h4 : (j ≫ P.π) ≫ (E.page r hr).d x y = 0 := by
    by_cases h : (stemShape r).Rel x y
    · rw [← (E.page r hr).dFrom_comp_xNextIso h, ← Category.assoc, h3, zero_comp]
    · rw [(E.page r hr).shape _ _ h, comp_zero]
  exact ⟨j w, ofLE_arrow_apply hle w, ConcreteCategory.congr_hom h4 w⟩

/-- *What a $`d_2` hits is zero on all later pages.* -/
theorem range_diff_two_le {w : ℤ × ℤ} {r : ℤ} (hr : 3 ≤ r) :
    (E.diff 2 w x).range ≤ boundariesAt E x r (by lia) := by
  rintro _ ⟨c, rfl⟩
  have hB : E.boundariesSubobject x (2 + 1) (by lia) ≤ E.boundariesSubobject x r (by lia) :=
    E.boundariesSubobject_mono x (by lia) hr
  refine carrier_mono hB ?_
  let P := E.pagePresentation x 2 le_rfl
  have hZ : P.Z = ⊤ := E.cyclesSubobject_self x
  have hf : P.Z.Factors ((E.page 2 le_rfl).d w x) := by rw [hZ]; exact Subobject.top_factors _
  have hπ : P.π = P.Z.arrow := by
    have h : ∀ P' : SubquotientPresentation ((E.page 2 le_rfl).X x) ((E.page 2 le_rfl).X x),
        P' = SubquotientPresentation.refl _ → P'.π = P'.Z.arrow := by
      rintro _ rfl
      exact SubquotientPresentation.π_refl
    exact h P (E.pagePresentation_self x)
  have h1 : (imageSubobject ((E.page 2 le_rfl).dTo x)).Factors
      (P.Z.factorThru _ hf ≫ P.π) := by
    rw [hπ, Subobject.factorThru_arrow]
    by_cases h : (stemShape 2).Rel w x
    · have h0 : (E.page 2 le_rfl).d w x =
          ((E.page 2 le_rfl).xPrevIso h).inv ≫ (E.page 2 le_rfl).dTo x := by
        rw [(E.page 2 le_rfl).dTo_eq h, Iso.inv_hom_id_assoc]
      rw [h0]
      exact imageSubobject_factors_comp_self _ _
    · rw [(E.page 2 le_rfl).shape _ _ h]
      exact Subobject.factors_zero
  have h2 := (P.factors_preimage_iff _ _).2 h1
  rw [Subobject.factorThru_arrow, ← E.boundariesSubobject_add_one x 2 le_rfl] at h2
  exact ⟨Subobject.factorThru _ _ h2 c,
    ConcreteCategory.congr_hom (Subobject.factorThru_arrow _ _ h2) c⟩

/-- *Classes that go to zero.* If every class at $`x` on the page $`2` is the sum of a permanent
cycle and of a class whose image is zero on the page $`r`, then the image of every $`d_r` out of
$`x` is zero. -/
theorem mapAt_diff_eq_zero (φ : E ⟶ F) {r : ℤ} (hr : 2 ≤ r)
    (h : ∀ a, ∃ p ∈ permanentCycles E x, mapAt φ 2 x le_rfl (a - p) ∈ boundariesAt F x r hr)
    (u : E.group r x) : mapAt φ r y hr (E.diff r x y hr u) = 0 := by
  let P := E.pagePresentation x r hr
  let Q := F.pagePresentation x r hr
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective P.π).1 inferInstance u
  obtain ⟨p, hp, hb⟩ := h (P.Z.arrow z)
  obtain ⟨z', rfl, hz'⟩ := exists_π_of_permanentCycles hr hp y
  obtain ⟨g, hg, hg'⟩ := SubquotientPresentation.mapsTo_iff.1
    (SpectralSequence.pagePresentation_mapsTo x φ r hr)
  have h1 : mapAt φ r x hr (P.π (z - z')) = 0 := by
    have h2 : mapAt φ r x hr (P.π (z - z')) = Q.π (g (z - z')) :=
      (ConcreteCategory.congr_hom hg' (z - z')).symm
    rw [h2]
    refine (π_eq_zero_iff Q _).2 ?_
    obtain ⟨b, hb⟩ := hb
    refine ⟨b, hb.trans ?_⟩
    rw [← map_sub]
    exact (ConcreteCategory.congr_hom hg (z - z')).symm
  have h3 : E.diff r x y hr (P.π z) = E.diff r x y hr (P.π (z - z')) := by
    rw [map_sub, map_sub]
    exact ((congrArg (_ - ·) hz').trans (sub_zero _)).symm
  exact (congrArg _ h3).trans ((mapAt_diff φ hr x y _).trans ((congrArg _ h1).trans (map_zero _)))

/-- *The differential is zero*, if the map is injective at its target. -/
theorem diff_eq_zero_of_page_two (φ : E ⟶ F) {r : ℤ} (hr : 2 ≤ r)
    (hi : Function.Injective (mapAt φ r y))
    (h : ∀ a, ∃ p ∈ permanentCycles E x, mapAt φ 2 x le_rfl (a - p) ∈ boundariesAt F x r hr) :
    E.diff r x y = 0 :=
  AddMonoidHom.ext fun u ↦ hi ((mapAt_diff_eq_zero φ hr h u).trans (map_zero _).symm)

end StemSpectralSequence

end AtlasOfSpheres.Conditional
