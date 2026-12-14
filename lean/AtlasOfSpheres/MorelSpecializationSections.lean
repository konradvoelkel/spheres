import AtlasOfSpheres.MorelSpecializationDatum
import AtlasOfSpheres.MilnorSpecialization

/-!
# Specialization of unramified sections in codimension one

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first step of Morel's Lemma 1.12 (*`𝔸¹`-algebraic topology over a field*, manuscript,
p. 26) for any `SpecializationTheory`: the sections of its unramified sheaf have values at the
points of codimension one. It is what `MilnorSpecialization.lean` does for Milnor K-theory; that
file is not yet rewritten as an instance of this one, and its lemmas on schemes are used here.

At a point `y` of a scheme whose local ring is a discrete valuation ring, with generization `η`:

* `SpecializationTheory.specializationAt hy h hne`: the specialization, with values in
  `M(κ(y))`.
* `specializationAt_map_residueFieldMap`, `specializationAt_map_residueFieldMap_of_eq`:
  (A3) (i) and (A3) (ii) along a morphism of schemes.

On sections:

* `valueAt y hy`: the value of a section at a point of codimension at most one; it commutes with
  the restriction of `UnramifiedSheaf.lean` (`valueAt_sectionsMap`).
* `restrictionToGenericPoints i hi`: for `i : Z ⟶ X` sending generic points to points of
  codimension at most one, the family of the pulled back values over the generic points of `Z`;
  along a morphism that keeps the points of codimension at most one it is `sectionsMap`
  (`restrictionToGenericPoints_eq_sectionsMap`), and it commutes with such a morphism of the
  target (`restrictionToGenericPoints_comp`).

Not here: that for a closed immersion of codimension one this family is a section over `Z`
((A4) (i) in its scheme form), and the restriction along closed immersions.
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti IsLocalRing

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

namespace SpecializationTheory

variable (S : SpecializationTheory.{u})

/-! ### At a point with a discrete valuation ring -/

section Point

variable {X : Scheme.{u}} {η y : X} (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y)

/-- The reduction `𝒪_v → κ(y)` of the valuation of `κ(η)` at `y`. -/
def pointReduction : (generizationValuation hy h hne).valuationSubring →+* X.residueField y :=
  (valuationResidueFieldEquiv hy h hne).toRingHom.comp (IsLocalRing.residue _)

instance : IsLocalHom (pointReduction hy h hne) :=
  inferInstanceAs (IsLocalHom ((valuationResidueFieldEquiv hy h hne).toRingHom.comp
    (IsLocalRing.residue (generizationValuation hy h hne).valuationSubring)))

theorem pointReduction_stalk (b : X.presheaf.stalk y) :
    pointReduction hy h hne (stalkToValuationSubring hy h hne b) = X.residue y b :=
  valuationResidueFieldEquiv_residue hy h hne b

/-- **The specialization at `y`** of the classes of `M(κ(η))` unramified at `y`, with values in
`M(κ(y))`. -/
def specializationAt :
    S.unramified (generizationValuation hy h hne) →+ S.obj (X.residueField y) :=
  S.specializeTo _ (exists_ord_generizationValuation_eq_one hy h hne) (pointReduction hy h hne)

variable {Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Specialization commutes with pullback, discrete valuation ring over discrete valuation
ring** ((A3) (i) at points of schemes). -/
theorem specializationAt_map_residueFieldMap (hy' : IsDVRPoint Y (f y)) (hne' : f η ≠ f y)
    {α : S.obj (Y.residueField (f η))}
    (hα : α ∈ S.unramified (generizationValuation hy' (f.base.hom.map_specializes h) hne'))
    (hα' : S.map (f.residueFieldMap η).hom α ∈
      S.unramified (generizationValuation hy h hne)) :
    S.specializationAt hy h hne ⟨S.map (f.residueFieldMap η).hom α, hα'⟩ =
      S.map (f.residueFieldMap y).hom
        (S.specializationAt hy' (f.base.hom.map_specializes h) hne' ⟨α, hα⟩) := by
  let := (f.residueFieldMap η).hom.toAlgebra
  have := hasExtension_generizationValuation hy h hne f hy' hne'
  have hf : f η ⤳ f y := f.base.hom.map_specializes h
  refine S.specializeTo_map_algebraMap (generizationValuation hy' hf hne') _
    (pointReduction hy' hf hne') (generizationValuation hy h hne) _ (pointReduction hy h hne)
    (f.residueFieldMap y).hom (fun c d hcd ↦ ?_) ⟨α, hα⟩ hα'
  obtain ⟨b, rfl⟩ := (stalkToValuationSubring_bijective hy' hf hne').2 c
  obtain rfl : d = stalkToValuationSubring hy h hne (f.stalkMap y b) :=
    Subtype.ext (hcd.trans (residueFieldMap_generizationHom f h b))
  rw [pointReduction_stalk, pointReduction_stalk]
  exact congr($(Scheme.residue_residueFieldMap f y).hom b).symm

/-- **Specialization of a class from the residue field of the image**, where `y` and `η` have the
same image: it is the pullback along `κ(f y) → κ(y)` ((A3) (ii) at points of schemes). -/
theorem specializationAt_map_residueFieldMap_of_eq (e : f η = f y)
    (α : S.obj (Y.residueField (f η)))
    (hα' : S.map (f.residueFieldMap η).hom α ∈
      S.unramified (generizationValuation hy h hne)) :
    S.specializationAt hy h hne ⟨S.map (f.residueFieldMap η).hom α, hα'⟩ =
      S.map ((f.residueFieldMap y).hom.comp (Y.residueFieldCongr e).hom.hom) α := by
  have hf : f η ⤳ f y := f.base.hom.map_specializes h
  have hle : ∀ r, generizationValuation hy h hne ((f.residueFieldMap η).hom r) ≤ 1 := fun r ↦ by
    obtain ⟨b, rfl⟩ := generizationHom_surjective_of_eq hf e r
    rw [residueFieldMap_generizationHom f h b]
    exact (generizationValuation_le_one_iff hy h hne _).2 ⟨_, rfl⟩
  refine (S.specializeTo_map_of_trivial (generizationValuation hy h hne) _
    (pointReduction hy h hne)
    (toValuationSubring _ (f.residueFieldMap η).hom hle) α hα').trans ?_
  refine congrArg (fun φ ↦ S.map φ α) (RingHom.ext fun r ↦ ?_)
  obtain ⟨b, rfl⟩ := generizationHom_surjective_of_eq hf e r
  have hb : toValuationSubring _ (f.residueFieldMap η).hom hle (generizationHom hf b) =
      stalkToValuationSubring hy h hne (f.stalkMap y b) :=
    Subtype.ext (residueFieldMap_generizationHom f h b)
  change pointReduction hy h hne
      (toValuationSubring _ (f.residueFieldMap η).hom hle (generizationHom hf b)) =
    (f.residueFieldMap y).hom ((Y.residueFieldCongr e).hom.hom (generizationHom hf b))
  rw [hb, pointReduction_stalk, residueFieldCongr_generizationHom hf e b]
  exact congr($(Scheme.residue_residueFieldMap f y).hom b).symm

end Point

/-! ### The value of a section at a point of codimension at most one -/

section Value

variable {X Y Z : Scheme.{u}}

/-- The member of a section at a generic point, as a class unramified at a point below it. -/
def sectionAt (η : MinimalPoint X) {y : X} (hy : IsDVRPoint X y) (h : (η : X) ⤳ y)
    (hne : (η : X) ≠ y) :
    S.sections X →+ S.unramified (generizationValuation hy h hne) where
  toFun α := ⟨α.1 η, α.2 η y hy h hne⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The specialization does not depend on the generization: there is only one. -/
theorem specializationAt_sectionAt_eq {y : X} (hy : IsDVRPoint X y) (η η' : MinimalPoint X)
    (h : (η : X) ⤳ y) (hne : (η : X) ≠ y) (h' : (η' : X) ⤳ y) (hne' : (η' : X) ≠ y)
    (α : S.sections X) :
    S.specializationAt hy h hne (S.sectionAt η hy h hne α) =
      S.specializationAt hy h' hne' (S.sectionAt η' hy h' hne' α) := by
  obtain rfl : η = η' := Subtype.ext (hy.generization_unique h hne h' hne')
  rfl

/-- **The specialization of a section at a point with a discrete valuation ring.** -/
def specializeAtPoint (y : X) (hy : IsDVRPoint X y) :
    S.sections X →+ S.obj (X.residueField y) :=
  (S.specializationAt hy hy.exists_generization.choose_spec.2.1
    hy.exists_generization.choose_spec.2.2).comp
    (S.sectionAt ⟨_, hy.exists_generization.choose_spec.1⟩ hy _ _)

theorem specializeAtPoint_apply {y : X} (hy : IsDVRPoint X y) (η : MinimalPoint X)
    (h : (η : X) ⤳ y) (hne : (η : X) ≠ y) (α : S.sections X) :
    S.specializeAtPoint y hy α = S.specializationAt hy h hne (S.sectionAt η hy h hne α) := by
  rw [specializeAtPoint, AddMonoidHom.comp_apply]
  exact S.specializationAt_sectionAt_eq hy ⟨_, hy.exists_generization.choose_spec.1⟩ η
    hy.exists_generization.choose_spec.2.1 hy.exists_generization.choose_spec.2.2 h hne α

open Classical in
/-- **The value of a section at a point of codimension at most one**: the member of the family
at a generic point, the specialization at a point with a discrete valuation ring. -/
def valueAt (y : X) (hy : Order.coheight y = 0 ∨ IsDVRPoint X y) :
    S.sections X →+ S.obj (X.residueField y) :=
  if h0 : Order.coheight y = 0 then
    (Pi.evalAddMonoidHom (fun η : MinimalPoint X ↦ S.obj (X.residueField η)) ⟨y, h0⟩).comp
      (S.sections X).subtype
  else S.specializeAtPoint y (hy.resolve_left h0)

theorem valueAt_of_coheight_eq_zero {y : X} (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (h0 : Order.coheight y = 0) (α : S.sections X) : S.valueAt y hy α = α.1 ⟨y, h0⟩ := by
  simp [valueAt, h0]

theorem valueAt_of_isDVRPoint {y : X} (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (hy' : IsDVRPoint X y) (α : S.sections X) :
    S.valueAt y hy α = S.specializeAtPoint y hy' α := by
  simp [valueAt, hy'.coheight_ne_zero]

/-- The members of a section at equal points agree along the identification of the residue
fields. -/
theorem map_residueFieldCongr_apply (α : S.sections Y) {a b : Y} (e : a = b)
    (ha : Order.coheight a = 0) (hb : Order.coheight b = 0) :
    S.map (Y.residueFieldCongr e).hom.hom (α.1 ⟨a, ha⟩) = α.1 ⟨b, hb⟩ := by
  subst e
  exact S.toUnramifiedTheory.map_id_apply (α.1 ⟨a, ha⟩)

/-- **The value at a point commutes with the restriction** along a morphism that keeps the points
of codimension at most one. -/
theorem valueAt_sectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f) (y : X)
    (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (hy' : Order.coheight (f y) = 0 ∨ IsDVRPoint Y (f y)) (α : S.sections Y) :
    S.valueAt y hy (S.sectionsMap f hf α) =
      S.map (f.residueFieldMap y).hom (S.valueAt (f y) hy' α) := by
  by_cases h0 : Order.coheight y = 0
  · rw [S.valueAt_of_coheight_eq_zero hy h0, S.valueAt_of_coheight_eq_zero hy' (hf.minimal y h0)]
    rfl
  · have hd := hy.resolve_left h0
    obtain ⟨η, hη, h, hne⟩ := hd.exists_generization
    have hfs : f η ⤳ f y := f.base.hom.map_specializes h
    rw [S.valueAt_of_isDVRPoint hy hd, S.specializeAtPoint_apply hd ⟨η, hη⟩ h hne]
    by_cases h0' : Order.coheight (f y) = 0
    · have e : f η = f y := eq_of_specializes_of_coheight_eq_zero hfs h0'
      rw [S.valueAt_of_coheight_eq_zero hy' h0',
        ← S.map_residueFieldCongr_apply α e (hf.minimal η hη) h0', S.toUnramifiedTheory.map_map]
      exact S.specializationAt_map_residueFieldMap_of_eq hd h hne f e _ _
    · have hd' := hy'.resolve_left h0'
      have hne' : f η ≠ f y := fun e ↦ h0' (e ▸ hf.minimal η hη)
      rw [S.valueAt_of_isDVRPoint hy' hd',
        S.specializeAtPoint_apply hd' ⟨f η, hf.minimal η hη⟩ hfs hne']
      exact S.specializationAt_map_residueFieldMap hd h hne f hd' hne'
        (α.2 ⟨f η, hf.minimal η hη⟩ (f y) hd' hfs hne') _

/-! ### Restriction to the generic points -/

/-- **The restriction of a section to the generic points** of a scheme that maps into the points
of codimension at most one: the pullback of the values at the images. For a closed immersion of
codimension one this is the candidate for Morel's `s(i)` of Lemma 1.12. -/
def restrictionToGenericPoints (i : Z ⟶ X) (hi : MapsGenericToCodimLEOne i) :
    S.sections X →+ ∀ ζ : MinimalPoint Z, S.obj (Z.residueField ζ) :=
  AddMonoidHom.pi fun ζ ↦ (S.map (i.residueFieldMap ζ).hom).comp (S.valueAt (i ζ) (hi ζ ζ.2))

@[simp]
theorem restrictionToGenericPoints_apply (i : Z ⟶ X) (hi : MapsGenericToCodimLEOne i)
    (α : S.sections X) (ζ : MinimalPoint Z) :
    S.restrictionToGenericPoints i hi α ζ =
      S.map (i.residueFieldMap ζ).hom (S.valueAt (i ζ) (hi ζ ζ.2) α) :=
  rfl

/-- Along a morphism that keeps the points of codimension at most one it is the restriction of
`UnramifiedSheaf.lean`. -/
theorem restrictionToGenericPoints_eq_sectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f)
    (α : S.sections Y) :
    S.restrictionToGenericPoints f hf.mapsGenericToCodimLEOne α = (S.sectionsMap f hf α).1 := by
  funext η
  rw [S.restrictionToGenericPoints_apply, S.valueAt_of_coheight_eq_zero _ (hf.minimal η η.2)]
  rfl

/-- **The restriction commutes with the pullback** along a morphism of the target that keeps the
points of codimension at most one. -/
theorem restrictionToGenericPoints_comp (i : Z ⟶ X) (hi : MapsGenericToCodimLEOne i) (p : X ⟶ Y)
    (hp : KeepsCodimLEOnePoints p) (α : S.sections Y) :
    S.restrictionToGenericPoints (i ≫ p) (hi.comp hp) α =
      S.restrictionToGenericPoints i hi (S.sectionsMap p hp α) := by
  funext ζ
  have e : ((i ≫ p).residueFieldMap ζ).hom =
      (i.residueFieldMap ζ).hom.comp (p.residueFieldMap (i ζ)).hom :=
    congr($(Scheme.residueFieldMap_comp i p ζ).hom)
  rw [S.restrictionToGenericPoints_apply, S.restrictionToGenericPoints_apply,
    S.valueAt_sectionsMap p hp (i ζ) (hi ζ ζ.2) ((hi.comp hp) ζ ζ.2) α,
    S.toUnramifiedTheory.map_map, ← e]
  rfl

end Value

end SpecializationTheory

end AtlasOfSpheres

end
