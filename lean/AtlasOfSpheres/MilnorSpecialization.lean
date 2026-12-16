import AtlasOfSpheres.MilnorNisnevich

/-!
# Specialization of unramified Milnor K-theory in codimension one

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's datum (D3) and axiom (A3) for Milnor K-theory (*`𝔸¹`-algebraic topology over a field*,
Definition 1.9), and the first step of his Lemma 1.12: the restriction of an unramified section
to a point of codimension one. The restriction along closed immersions is not in this file: it needs
his axiom (A4), which is proved later, over a perfect field, for all theories at once; the sheaf on
all morphisms is `KMSm` of `SmKTheory.lean` (`KM` itself is defined on the flat morphisms,
`MilnorKM.lean`).

At a valuation:

* `milnorUnramifiedSpecialization v t ht n`: the specialization `s_v : S(𝒪_v) → S(κ(v))` of the
  classes unramified at `v`, TauCeti's `λ_t` restricted to them. It does not depend on `t`
  (`milnorUnramifiedSpecialization_eq`, from `MilnorUnramified.lean`).
* `milnorSpecialization_map_of_forall_le_one`: on the classes that come from a ring of elements of
  valuation at most one, `λ_t` is the reduction to the residue field. For a subfield on which the
  valuation is trivial this is (A3)(ii).
* `milnorSpecialization_map_algebraMap_of_mem_milnorUnramified`: specialization commutes with an
  extension of valuations, for every ramification index ((A3)(i); TauCeti's formula for `λ` along
  an extension, whose correction term is a multiple of the residue).

At a point `y` of a scheme whose local ring is a discrete valuation ring, with generization `η`:

* `valuationResidueFieldEquiv`: the residue field of the valuation of `κ(η)` is `κ(y)`.
* `specializationAt hy h hne n`: the specialization, with values in `K^M_n(κ(y))`; on the classes
  of the local ring it is the reduction (`specializationAt_degreeMap_generizationHom`).
* `specializationAt_degreeMap_residueFieldMap`, `specializationAt_degreeMap_residueFieldMap_of_eq`:
  (A3)(i) and (A3)(ii) along a morphism of schemes.

On sections:

* `valueAt y hy`: the value of a section at a point of codimension at most one, in `K^M_n(κ(y))`:
  its member at a generic point, its specialization at a point with a discrete valuation ring. On
  the symbols of global units it is the evaluation (`valueAt_symbolToSections`), and it commutes
  with the restriction of `MilnorSections.lean` (`valueAt_unramifiedMilnorSectionsMap`).
* `restrictionToGenericPoints i hi n`: for a morphism `i : Z ⟶ X` that sends the generic points
  of `Z` to points of codimension at most one (`MapsGenericToCodimLEOne`), the family of the
  pulled back values over the generic points of `Z`. On symbols it is the pullback of the symbols
  (`restrictionToGenericPoints_symbolToSections`); along a morphism that keeps the points of
  codimension at most one it is the restriction of `MilnorSections.lean`; and it commutes with
  such a morphism of the target (`restrictionToGenericPoints_comp`, the square in the proof of
  Lemma 1.12).

Not in this file: that for a closed immersion of codimension one of smooth schemes this family is
unramified, that is a section over `Z` (Morel's axiom (A4)(i)); the independence of the flag
((A4)(ii), Lemma 1.13); hence the restriction along closed immersions and the sheaf on all morphisms
(`KMSm`). See `MorelSheafSmKTheory.lean` and `MorelTransversalModel.lean`. Morel proves (A4) from Milnor's exact sequence for `F(T)` (his (HA)), his axioms (B4)
and (B5) and Gabber's presentation lemma (Theorem 1.46).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti IsLocalRing

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### The specialization of unramified classes at a valuation -/

section Field

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- A ring homomorphism with values of valuation at most one, to the valuation ring. -/
def toValuationSubring {R : Type*} [CommRing R] (φ : R →+* F) (h : ∀ r, v (φ r) ≤ 1) :
    R →+* v.valuationSubring where
  toFun r := ⟨φ r, h r⟩
  map_one' := Subtype.ext φ.map_one
  map_mul' a b := Subtype.ext (φ.map_mul a b)
  map_zero' := Subtype.ext φ.map_zero
  map_add' a b := Subtype.ext (φ.map_add a b)

/-- **The specialization of classes that come from a ring of integral elements** is the map to
the residue field: `λ_t` sends the image of `K^M_*(R)` by reduction, whatever `t`. -/
theorem milnorSpecialization_map_of_forall_le_one {R : Type*} [CommRing R] (φ : R →+* F)
    (h : ∀ r, v (φ r) ≤ 1) (t : Fˣ) (ht : v.ord (t : F) = 1) (x : MilnorK R) :
    v.milnorSpecialization t ht (MilnorK.map φ x) =
      MilnorK.map ((IsLocalRing.residue v.valuationSubring).comp (toValuationSubring v φ h)) x := by
  suffices H : (v.milnorSpecialization t ht).comp (MilnorK.map φ) =
      MilnorK.map ((IsLocalRing.residue v.valuationSubring).comp (toValuationSubring v φ h)) from
    RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun a ↦ ?_
  rw [RingHom.comp_apply, MilnorK.map_ofUnit, MilnorK.map_ofUnit, v.milnorSpecialization_ofUnit]
  congr 1
  apply Units.ext
  refine v.coe_unitPartResidue_eq_residue t ht (x := toValuationSubring v φ h a) ?_
  have h0 : v.ord (φ a) = 0 := ord_eq_zero_of_forall_le_one v φ h a
  rw [Valuation.coe_unitPart]
  simp [toValuationSubring, h0]

variable (t : Fˣ) (ht : v.ord (t : F) = 1) (n : ℕ)

/-- **The specialization of unramified classes** `s_v : S(𝒪_v) → S(κ(v))` for Milnor K-theory,
Morel's datum (D3). It does not depend on `t` (`milnorUnramifiedSpecialization_eq`). -/
def milnorUnramifiedSpecialization :
    milnorUnramified v n →+ MilnorK.degree (ResidueField v.valuationSubring) n where
  toFun α := ⟨v.milnorSpecialization t ht (α : MilnorK F),
    v.milnorSpecialization_mem_degree t ht α.1.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' α β := Subtype.ext (by simp)

@[simp]
theorem coe_milnorUnramifiedSpecialization (α : milnorUnramified v n) :
    (milnorUnramifiedSpecialization v t ht n α : MilnorK (ResidueField v.valuationSubring)) =
      v.milnorSpecialization t ht (α : MilnorK F) :=
  rfl

theorem milnorUnramifiedSpecialization_eq (t' : Fˣ) (ht' : v.ord (t' : F) = 1) :
    milnorUnramifiedSpecialization v t' ht' n = milnorUnramifiedSpecialization v t ht n :=
  AddMonoidHom.ext fun α ↦ Subtype.ext
    (milnorSpecialization_eq_of_mem_milnorUnramified v t t' ht ht' α.2)

/-- **Specialization commutes with extensions** (Morel's axiom (A3)(i) for Milnor K-theory), for
every ramification index. -/
theorem milnorSpecialization_map_algebraMap_of_mem_milnorUnramified {E : Type*} [Field E]
    [Algebra F E] (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (s : Eˣ) (hs : w.ord (s : E) = 1)
    {α : MilnorK.degree F n} (hα : α ∈ milnorUnramified v n) :
    w.milnorSpecialization s hs (MilnorK.map (algebraMap F E) (α : MilnorK F)) =
      MilnorK.map (algebraMap (ResidueField v.valuationSubring)
        (ResidueField w.valuationSubring)) (v.milnorSpecialization t ht α) := by
  rw [v.milnorSpecialization_map_algebraMap w t ht s hs, hα t ht, map_zero, zero_mul, add_zero]

end Field

/-! ### At a point with a discrete valuation ring -/

section Point

variable {X : Scheme.{u}} {η y : X} (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y)

/-- The local ring of `y` is the valuation ring of the valuation of `κ(η)`. -/
def stalkToValuationSubring :
    X.presheaf.stalk y →+* (generizationValuation hy h hne).valuationSubring :=
  toValuationSubring _ (generizationHom h)
    fun r ↦ (generizationValuation_le_one_iff hy h hne _).2 ⟨r, rfl⟩

@[simp]
theorem coe_stalkToValuationSubring (b : X.presheaf.stalk y) :
    (stalkToValuationSubring hy h hne b : X.residueField η) = generizationHom h b :=
  rfl

theorem stalkToValuationSubring_bijective :
    Function.Bijective (stalkToValuationSubring hy h hne) :=
  ⟨fun a b e ↦ generizationHom_injective hy h hne congr(($e : X.residueField η)), fun c ↦ by
    obtain ⟨b, hb⟩ := (generizationValuation_le_one_iff hy h hne (c : X.residueField η)).1 c.2
    exact ⟨b, Subtype.ext hb⟩⟩

/-- The residue field of the valuation of `κ(η)` at `y` is the residue field of `y`. -/
def valuationResidueFieldEquiv :
    ResidueField (generizationValuation hy h hne).valuationSubring ≃+* X.residueField y :=
  (ResidueField.mapEquiv (RingEquiv.ofBijective _
    (stalkToValuationSubring_bijective hy h hne))).symm

@[simp]
theorem valuationResidueFieldEquiv_residue (b : X.presheaf.stalk y) :
    valuationResidueFieldEquiv hy h hne
        (IsLocalRing.residue _ (stalkToValuationSubring hy h hne b)) = X.residue y b :=
  (ResidueField.mapEquiv (RingEquiv.ofBijective _
    (stalkToValuationSubring_bijective hy h hne))).symm_apply_apply (IsLocalRing.residue _ b)

variable (n : ℕ)

/-- **The specialization at `y`** of the classes of `K^M_n(κ(η))` unramified at `y`, with values
in `K^M_n(κ(y))`. -/
def specializationAt :
    milnorUnramified (generizationValuation hy h hne) n →+ MilnorK.degree (X.residueField y) n :=
  (MilnorK.degreeMap (valuationResidueFieldEquiv hy h hne).toRingHom n).toAddMonoidHom.comp
    (milnorUnramifiedSpecialization _ (exists_ord_generizationValuation_eq_one hy h hne).choose
      (exists_ord_generizationValuation_eq_one hy h hne).choose_spec n)

variable {n}

theorem coe_specializationAt (t : (X.residueField η)ˣ)
    (ht : (generizationValuation hy h hne).ord (t : X.residueField η) = 1)
    (α : milnorUnramified (generizationValuation hy h hne) n) :
    (specializationAt hy h hne n α : MilnorK (X.residueField y)) =
      MilnorK.map (valuationResidueFieldEquiv hy h hne).toRingHom
        ((generizationValuation hy h hne).milnorSpecialization t ht
          ((α : MilnorK.degree (X.residueField η) n) : MilnorK (X.residueField η))) := by
  rw [specializationAt, milnorUnramifiedSpecialization_eq _ t ht n]
  rfl

/-- **On the classes of the local ring the specialization is the reduction** to the residue
field. -/
theorem specializationAt_degreeMap_generizationHom (x : MilnorK.degree (X.presheaf.stalk y) n) :
    specializationAt hy h hne n ⟨MilnorK.degreeMap (generizationHom h) n x,
      degreeMap_mem_milnorUnramified _ _ (fun u ↦ ord_generizationValuation_unit hy h hne u) x⟩ =
      MilnorK.degreeMap (X.residue y).hom n x := by
  obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one hy h hne
  apply Subtype.ext
  rw [coe_specializationAt hy h hne t ht, MilnorK.coe_degreeMap, MilnorK.coe_degreeMap,
    milnorSpecialization_map_of_forall_le_one _ (generizationHom h)
      (fun r ↦ (generizationValuation_le_one_iff hy h hne _).2 ⟨r, rfl⟩) t ht, MilnorK.map_map]
  have e : (valuationResidueFieldEquiv hy h hne).toRingHom.comp
      ((IsLocalRing.residue _).comp (stalkToValuationSubring hy h hne)) = (X.residue y).hom :=
    RingHom.ext fun b ↦ valuationResidueFieldEquiv_residue hy h hne b
  exact congrArg (fun φ ↦ MilnorK.map φ (x : MilnorK (X.presheaf.stalk y))) e

end Point

/-! ### The value of a section at a point of codimension at most one -/

section Value

variable {X Y : Scheme.{u}} {n : ℕ}

/-- The member of a section at a generic point, as a class unramified at a point below it. -/
def sectionAt (η : MinimalPoint X) {y : X} (hy : IsDVRPoint X y) (h : (η : X) ⤳ y)
    (hne : (η : X) ≠ y) :
    unramifiedMilnorSections X n →+ milnorUnramified (generizationValuation hy h hne) n where
  toFun α := ⟨α.1 η, α.2 η y hy h hne⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The specialization does not depend on the generization: there is only one. -/
theorem specializationAt_sectionAt_eq {y : X} (hy : IsDVRPoint X y) (η η' : MinimalPoint X)
    (h : (η : X) ⤳ y) (hne : (η : X) ≠ y) (h' : (η' : X) ⤳ y) (hne' : (η' : X) ≠ y)
    (α : unramifiedMilnorSections X n) :
    specializationAt hy h hne n (sectionAt η hy h hne α) =
      specializationAt hy h' hne' n (sectionAt η' hy h' hne' α) := by
  obtain rfl : η = η' := Subtype.ext (hy.generization_unique h hne h' hne')
  rfl

/-- **The specialization of a section at a point with a discrete valuation ring.** -/
def specializeAtPoint (y : X) (hy : IsDVRPoint X y) :
    unramifiedMilnorSections X n →+ MilnorK.degree (X.residueField y) n :=
  (specializationAt hy hy.exists_generization.choose_spec.2.1
    hy.exists_generization.choose_spec.2.2 n).comp
    (sectionAt ⟨_, hy.exists_generization.choose_spec.1⟩ hy _ _)

theorem specializeAtPoint_apply {y : X} (hy : IsDVRPoint X y) (η : MinimalPoint X)
    (h : (η : X) ⤳ y) (hne : (η : X) ≠ y) (α : unramifiedMilnorSections X n) :
    specializeAtPoint y hy α = specializationAt hy h hne n (sectionAt η hy h hne α) := by
  rw [specializeAtPoint, AddMonoidHom.comp_apply]
  exact specializationAt_sectionAt_eq hy ⟨_, hy.exists_generization.choose_spec.1⟩ η
    hy.exists_generization.choose_spec.2.1 hy.exists_generization.choose_spec.2.2 h hne α

/-- A point with a discrete valuation ring is not a generic point. -/
theorem IsDVRPoint.coheight_ne_zero {y : X} (hy : IsDVRPoint X y) : Order.coheight y ≠ 0 := by
  obtain ⟨η, -, h, hne⟩ := hy.exists_generization
  exact fun h0 ↦ hne (eq_of_specializes_of_coheight_eq_zero h h0)

open Classical in
/-- **The value of a section at a point of codimension at most one**: the member of the family
at a generic point, the specialization at a point with a discrete valuation ring. -/
def valueAt (y : X) (hy : Order.coheight y = 0 ∨ IsDVRPoint X y) :
    unramifiedMilnorSections X n →+ MilnorK.degree (X.residueField y) n :=
  if h0 : Order.coheight y = 0 then
    (Pi.evalAddMonoidHom (fun η : MinimalPoint X ↦ MilnorK.degree (X.residueField η) n)
      ⟨y, h0⟩).comp (unramifiedMilnorSections X n).subtype
  else specializeAtPoint y (hy.resolve_left h0)

theorem valueAt_of_coheight_eq_zero {y : X} (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (h0 : Order.coheight y = 0) (α : unramifiedMilnorSections X n) :
    valueAt y hy α = α.1 ⟨y, h0⟩ := by
  simp [valueAt, h0]

theorem valueAt_of_isDVRPoint {y : X} (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (hy' : IsDVRPoint X y) (α : unramifiedMilnorSections X n) :
    valueAt y hy α = specializeAtPoint y hy' α := by
  simp [valueAt, hy'.coheight_ne_zero]

/-- **The value of a symbol is the symbol of the values**: on the classes of global units the
value at a point is the evaluation at the point. -/
theorem valueAt_symbolToSections (y : X) (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (a : MilnorK.degree Γ(X, ⊤) n) :
    valueAt y hy (symbolToSections X n a) = MilnorK.degreeMap (X.Γevaluation y).hom n a := by
  by_cases h0 : Order.coheight y = 0
  · rw [valueAt_of_coheight_eq_zero hy h0]
    rfl
  · have hy' := hy.resolve_left h0
    obtain ⟨η, hη, h, hne⟩ := hy'.exists_generization
    rw [valueAt_of_isDVRPoint hy hy', specializeAtPoint_apply hy' ⟨η, hη⟩ h hne]
    have e : (X.Γevaluation η).hom =
        (generizationHom h).comp (X.presheaf.germ ⊤ y trivial).hom :=
      RingHom.ext fun u ↦ congr($(X.presheaf.germ_stalkSpecializes (U := ⊤) (hy := trivial) h).hom u
        |> (X.residue η).hom).symm
    have key : sectionAt ⟨η, hη⟩ hy' h hne (symbolToSections X n a) =
        ⟨MilnorK.degreeMap (generizationHom h) n
          (MilnorK.degreeMap (X.presheaf.germ ⊤ y trivial).hom n a),
          degreeMap_mem_milnorUnramified _ _
            (fun u ↦ ord_generizationValuation_unit hy' h hne u) _⟩ := by
      apply Subtype.ext
      change MilnorK.degreeMap (X.Γevaluation η).hom n a = _
      rw [e, MilnorK.degreeMap_comp]
      rfl
    rw [key, specializationAt_degreeMap_generizationHom, ← LinearMap.comp_apply,
      ← MilnorK.degreeMap_comp]
    rfl

end Value


/-! ### Specialization and morphisms -/

section Naturality

variable {X Y Z : Scheme.{u}} {n : ℕ}

/-- For `η = y` the map from the local ring of `y` to `κ(η)` is the residue map. -/
theorem residueFieldCongr_generizationHom {η y : X} (h : η ⤳ y) (e : η = y)
    (b : X.presheaf.stalk y) :
    (X.residueFieldCongr e).hom.hom (generizationHom h b) = X.residue y b := by
  subst e
  simp [generizationHom]

section Point

variable {η y : X} (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y) (f : X ⟶ Y)

/-- **Specialization commutes with pullback, discrete valuation ring over discrete valuation
ring** (Morel's (A3)(i) for Milnor K-theory, at points of schemes). -/
theorem specializationAt_degreeMap_residueFieldMap (hy' : IsDVRPoint Y (f y)) (hne' : f η ≠ f y)
    {α : MilnorK.degree (Y.residueField (f η)) n}
    (hα : α ∈ milnorUnramified
      (generizationValuation hy' (f.base.hom.map_specializes h) hne') n) :
    specializationAt hy h hne n ⟨MilnorK.degreeMap (f.residueFieldMap η).hom n α,
        degreeMap_residueFieldMap_mem_milnorUnramified hy h hne f (Or.inr ⟨hy', hne', hα⟩)⟩ =
      MilnorK.degreeMap (f.residueFieldMap y).hom n
        (specializationAt hy' (f.base.hom.map_specializes h) hne' n ⟨α, hα⟩) := by
  let := (f.residueFieldMap η).hom.toAlgebra
  have := hasExtension_generizationValuation hy h hne f hy' hne'
  have hf : f η ⤳ f y := f.base.hom.map_specializes h
  obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one hy' hf hne'
  obtain ⟨s, hs⟩ := exists_ord_generizationValuation_eq_one hy h hne
  have e : (valuationResidueFieldEquiv hy h hne).toRingHom.comp
      (algebraMap (ResidueField (generizationValuation hy' hf hne').valuationSubring)
        (ResidueField (generizationValuation hy h hne).valuationSubring)) =
      (f.residueFieldMap y).hom.comp (valuationResidueFieldEquiv hy' hf hne').toRingHom := by
    refine RingHom.ext fun c ↦ ?_
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
    obtain ⟨b, rfl⟩ := (stalkToValuationSubring_bijective hy' hf hne').2 c
    have hb : algebraMap (generizationValuation hy' hf hne').valuationSubring
        (generizationValuation hy h hne).valuationSubring (stalkToValuationSubring hy' hf hne' b) =
        stalkToValuationSubring hy h hne (f.stalkMap y b) :=
      Subtype.ext (residueFieldMap_generizationHom f h b)
    change valuationResidueFieldEquiv hy h hne (algebraMap _ _ (IsLocalRing.residue _
        (stalkToValuationSubring hy' hf hne' b))) =
      (f.residueFieldMap y).hom (valuationResidueFieldEquiv hy' hf hne'
        (IsLocalRing.residue _ (stalkToValuationSubring hy' hf hne' b)))
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap, hb,
      valuationResidueFieldEquiv_residue, valuationResidueFieldEquiv_residue]
    exact congr($(Scheme.residue_residueFieldMap f y).hom b).symm
  apply Subtype.ext
  rw [coe_specializationAt hy h hne s hs, MilnorK.coe_degreeMap, MilnorK.coe_degreeMap,
    coe_specializationAt hy' hf hne' t ht]
  change MilnorK.map _ ((generizationValuation hy h hne).milnorSpecialization s hs
    (MilnorK.map (algebraMap (Y.residueField (f η)) (X.residueField η))
      (α : MilnorK (Y.residueField (f η))))) = _
  rw [milnorSpecialization_map_algebraMap_of_mem_milnorUnramified
      (generizationValuation hy' hf hne') t ht n (generizationValuation hy h hne) s hs hα,
    MilnorK.map_map, MilnorK.map_map, e]

/-- **Specialization of a class from the residue field of the image**, where `y` and `η` have
the same image: it is the pullback along `κ(f y) → κ(y)` (Morel's (A3)(ii) for Milnor K-theory,
at points of schemes). -/
theorem specializationAt_degreeMap_residueFieldMap_of_eq (e : f η = f y)
    (α : MilnorK.degree (Y.residueField (f η)) n) :
    specializationAt hy h hne n ⟨MilnorK.degreeMap (f.residueFieldMap η).hom n α,
        degreeMap_residueFieldMap_mem_milnorUnramified hy h hne f (Or.inl e)⟩ =
      MilnorK.degreeMap ((f.residueFieldMap y).hom.comp (Y.residueFieldCongr e).hom.hom) n α := by
  have hf : f η ⤳ f y := f.base.hom.map_specializes h
  have hle : ∀ r, generizationValuation hy h hne ((f.residueFieldMap η).hom r) ≤ 1 := fun r ↦ by
    obtain ⟨b, rfl⟩ := generizationHom_surjective_of_eq hf e r
    rw [residueFieldMap_generizationHom f h b]
    exact (generizationValuation_le_one_iff hy h hne _).2 ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := exists_ord_generizationValuation_eq_one hy h hne
  have e' : (valuationResidueFieldEquiv hy h hne).toRingHom.comp
      ((IsLocalRing.residue _).comp (toValuationSubring _ (f.residueFieldMap η).hom hle)) =
      (f.residueFieldMap y).hom.comp (Y.residueFieldCongr e).hom.hom := by
    refine RingHom.ext fun r ↦ ?_
    obtain ⟨b, rfl⟩ := generizationHom_surjective_of_eq hf e r
    have hb : toValuationSubring _ (f.residueFieldMap η).hom hle (generizationHom hf b) =
        stalkToValuationSubring hy h hne (f.stalkMap y b) :=
      Subtype.ext (residueFieldMap_generizationHom f h b)
    change valuationResidueFieldEquiv hy h hne (IsLocalRing.residue _
        (toValuationSubring _ (f.residueFieldMap η).hom hle (generizationHom hf b))) =
      (f.residueFieldMap y).hom ((Y.residueFieldCongr e).hom.hom (generizationHom hf b))
    rw [hb, valuationResidueFieldEquiv_residue, residueFieldCongr_generizationHom hf e b]
    exact congr($(Scheme.residue_residueFieldMap f y).hom b).symm
  apply Subtype.ext
  rw [coe_specializationAt hy h hne s hs, MilnorK.coe_degreeMap, MilnorK.coe_degreeMap,
    milnorSpecialization_map_of_forall_le_one _ _ hle s hs, MilnorK.map_map]
  exact congrArg (fun φ ↦ MilnorK.map φ (α : MilnorK (Y.residueField (f η)))) e'

end Point

/-- The members of a section at equal points agree along the identification of the residue
fields. -/
theorem degreeMap_residueFieldCongr_apply (α : unramifiedMilnorSections Y n) {a b : Y}
    (e : a = b) (ha : Order.coheight a = 0) (hb : Order.coheight b = 0) :
    MilnorK.degreeMap (Y.residueFieldCongr e).hom.hom n (α.1 ⟨a, ha⟩) = α.1 ⟨b, hb⟩ := by
  subst e
  exact congr($(MilnorK.degreeMap_id (Y.residueField a) n) (α.1 ⟨a, ha⟩))

/-- **The value at a point commutes with the restriction** along a morphism that keeps the points
of codimension at most one. -/
theorem valueAt_unramifiedMilnorSectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f) (y : X)
    (hy : Order.coheight y = 0 ∨ IsDVRPoint X y)
    (hy' : Order.coheight (f y) = 0 ∨ IsDVRPoint Y (f y)) (α : unramifiedMilnorSections Y n) :
    valueAt y hy (unramifiedMilnorSectionsMap f hf n α) =
      MilnorK.degreeMap (f.residueFieldMap y).hom n (valueAt (f y) hy' α) := by
  by_cases h0 : Order.coheight y = 0
  · rw [valueAt_of_coheight_eq_zero hy h0, valueAt_of_coheight_eq_zero hy' (hf.minimal y h0)]
    rfl
  · have hd := hy.resolve_left h0
    obtain ⟨η, hη, h, hne⟩ := hd.exists_generization
    have hfs : f η ⤳ f y := f.base.hom.map_specializes h
    rw [valueAt_of_isDVRPoint hy hd, specializeAtPoint_apply hd ⟨η, hη⟩ h hne]
    by_cases h0' : Order.coheight (f y) = 0
    · have e : f η = f y := eq_of_specializes_of_coheight_eq_zero hfs h0'
      rw [valueAt_of_coheight_eq_zero hy' h0',
        ← degreeMap_residueFieldCongr_apply α e (hf.minimal η hη) h0', ← LinearMap.comp_apply,
        ← MilnorK.degreeMap_comp]
      exact specializationAt_degreeMap_residueFieldMap_of_eq hd h hne f e _
    · have hd' := hy'.resolve_left h0'
      have hne' : f η ≠ f y := fun e ↦ h0' (e ▸ hf.minimal η hη)
      rw [valueAt_of_isDVRPoint hy' hd',
        specializeAtPoint_apply hd' ⟨f η, hf.minimal η hη⟩ hfs hne']
      exact specializationAt_degreeMap_residueFieldMap hd h hne f hd' hne'
        (α.2 ⟨f η, hf.minimal η hη⟩ (f y) hd' hfs hne')

end Naturality

/-! ### Restriction to the generic points along any morphism into codimension at most one -/

section Restriction

variable {X Y Z : Scheme.{u}} {n : ℕ}

/-- A morphism **sends generic points to points of codimension at most one** if the image of a
generic point of a component is such a point or has a discrete valuation ring. A closed immersion
of codimension one into a scheme with regular local rings is such a morphism. -/
def MapsGenericToCodimLEOne (i : Z ⟶ X) : Prop :=
  ∀ ζ : Z, Order.coheight ζ = 0 → Order.coheight (i ζ) = 0 ∨ IsDVRPoint X (i ζ)

theorem KeepsCodimLEOnePoints.mapsGenericToCodimLEOne {f : X ⟶ Y}
    (hf : KeepsCodimLEOnePoints f) : MapsGenericToCodimLEOne f :=
  fun ζ h ↦ Or.inl (hf.minimal ζ h)

theorem MapsGenericToCodimLEOne.comp {i : Z ⟶ X} {p : X ⟶ Y} (hi : MapsGenericToCodimLEOne i)
    (hp : KeepsCodimLEOnePoints p) : MapsGenericToCodimLEOne (i ≫ p) := fun ζ h ↦ by
  rcases hi ζ h with h0 | hd
  · exact Or.inl (hp.minimal _ h0)
  · exact hp.dvr _ hd

/-- A morphism to a scheme with regular local rings that sends generic points to points of
codimension at most one, in the sense of the dimension of the local ring. -/
theorem mapsGenericToCodimLEOne_of_coheight_le_one
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] (i : Z ⟶ X)
    (h : ∀ ζ : Z, Order.coheight ζ = 0 → Order.coheight (i ζ) ≤ 1) :
    MapsGenericToCodimLEOne i := fun ζ hζ ↦ by
  rcases eq_or_lt_of_le (h ζ hζ) with h1 | h1
  · refine Or.inr ⟨inferInstance,
      IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr ?_⟩
    rw [ringKrullDim_stalk_eq_coheight, h1]
    rfl
  · exact Or.inl (Order.lt_one_iff.1 h1)

/-- **The restriction of a section to the generic points** of a scheme that maps into the points
of codimension at most one: the pullback of the values at the images. For a closed immersion of
codimension one this is the candidate for Morel's `s(i)` of Lemma 1.12; that its values are
unramified is his axiom (A4)(i), which is not proved in this file. -/
def restrictionToGenericPoints (i : Z ⟶ X) (hi : MapsGenericToCodimLEOne i) (n : ℕ) :
    unramifiedMilnorSections X n →+ ∀ ζ : MinimalPoint Z, MilnorK.degree (Z.residueField ζ) n :=
  AddMonoidHom.pi fun ζ ↦ (MilnorK.degreeMap (i.residueFieldMap ζ).hom n).toAddMonoidHom.comp
    (valueAt (i ζ) (hi ζ ζ.2))

@[simp]
theorem restrictionToGenericPoints_apply (i : Z ⟶ X) (hi : MapsGenericToCodimLEOne i)
    (α : unramifiedMilnorSections X n) (ζ : MinimalPoint Z) :
    restrictionToGenericPoints i hi n α ζ =
      MilnorK.degreeMap (i.residueFieldMap ζ).hom n (valueAt (i ζ) (hi ζ ζ.2) α) :=
  rfl

/-- Along a morphism that keeps the points of codimension at most one it is the restriction of
`MilnorSections.lean`. -/
theorem restrictionToGenericPoints_eq_unramifiedMilnorSectionsMap (f : X ⟶ Y)
    (hf : KeepsCodimLEOnePoints f) (α : unramifiedMilnorSections Y n) :
    restrictionToGenericPoints f hf.mapsGenericToCodimLEOne n α =
      (unramifiedMilnorSectionsMap f hf n α).1 := by
  funext η
  rw [restrictionToGenericPoints_apply, valueAt_of_coheight_eq_zero _ (hf.minimal η η.2)]
  rfl

/-- **On symbols the restriction is the pullback of the symbols.** -/
theorem restrictionToGenericPoints_symbolToSections (i : Z ⟶ X)
    (hi : MapsGenericToCodimLEOne i) (a : MilnorK.degree Γ(X, ⊤) n) :
    restrictionToGenericPoints i hi n (symbolToSections X n a) =
      (symbolToSections Z n (MilnorK.degreeMap i.appTop.hom n a)).1 := by
  funext ζ
  rw [restrictionToGenericPoints_apply, valueAt_symbolToSections]
  change _ = MilnorK.degreeMap (Z.Γevaluation ζ).hom n (MilnorK.degreeMap i.appTop.hom n a)
  have h : (Z.Γevaluation ζ).hom.comp i.appTop.hom =
      (i.residueFieldMap ζ).hom.comp (X.Γevaluation (i ζ)).hom :=
    congr($(Scheme.Γevaluation_naturality i ζ).hom).symm
  rw [← LinearMap.comp_apply, ← MilnorK.degreeMap_comp, ← h, MilnorK.degreeMap_comp,
    LinearMap.comp_apply]

/-- **The restriction commutes with the pullback** along a morphism of the target that keeps the
points of codimension at most one (the square in the proof of Morel's Lemma 1.12, on generic
points). -/
theorem restrictionToGenericPoints_comp (i : Z ⟶ X) (hi : MapsGenericToCodimLEOne i) (p : X ⟶ Y)
    (hp : KeepsCodimLEOnePoints p) (α : unramifiedMilnorSections Y n) :
    restrictionToGenericPoints (i ≫ p) (hi.comp hp) n α =
      restrictionToGenericPoints i hi n (unramifiedMilnorSectionsMap p hp n α) := by
  funext ζ
  have e : ((i ≫ p).residueFieldMap ζ).hom =
      (i.residueFieldMap ζ).hom.comp (p.residueFieldMap (i ζ)).hom :=
    congr($(Scheme.residueFieldMap_comp i p ζ).hom)
  rw [restrictionToGenericPoints_apply, restrictionToGenericPoints_apply,
    valueAt_unramifiedMilnorSectionsMap p hp (i ζ) (hi ζ ζ.2) ((hi.comp hp) ζ ζ.2) α,
    ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp, ← e]
  rfl

end Restriction

end AtlasOfSpheres

end
