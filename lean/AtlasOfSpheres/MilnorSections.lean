import AtlasOfSpheres.MilnorUnramified
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Unramified Milnor K-theory as a presheaf on smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The unramified sections of Milnor K-theory over a scheme with several components, and their
restriction along flat morphisms: the presheaf of Morel's Proposition 1.8 (*`𝔸¹`-algebraic
topology over a field*, §1.1) for Milnor K-theory, on the smooth schemes over a field with the
flat morphisms, which contain the smooth ones. `MilnorUnramified.lean` has the same for one
integral scheme and its function field. It is not known to be a sheaf here, and the placeholder
`KM` of `Core.lean` stays an axiom: there is no restriction along closed immersions.

**Sections.** A point `y` whose local ring is a discrete valuation ring (`IsDVRPoint`) has one
proper generization `η`, and the residue field `κ(η)` is the fraction field of `𝒪_{X,y}`
(TauCeti); `generizationValuation` is its normalized valuation. `unramifiedMilnorSections X n` is
the group of the families of classes in `K^M_n(κ(η))`, `η` over the points without proper
generization (the generic points of the irreducible components, `MinimalPoint`), with residue
zero at all these valuations. On a smooth scheme over a field this is Morel's product of the
`S(X_α)` over the components. Proved:

* in degree `0` every family is unramified (`unramifiedMilnorSections_zero`);
* the symbols of global units are unramified sections (`symbolToSections`);
* on an integral scheme the sections are the unramified classes of the function field of
  `MilnorUnramified.lean` (`unramifiedMilnorSectionsEquiv`).

**Restriction.** A morphism *keeps the points of codimension at most one*
(`KeepsCodimLEOnePoints`) if it sends generic points of components to generic points of
components, and a point with a discrete valuation ring to a generic point of a component or to a
point with a discrete valuation ring. Along such a morphism the maps of residue fields at the
generic points restrict the unramified sections (`unramifiedMilnorSectionsMap`): at a point with
the same image as its generization the pulled-back class comes from the local ring, and otherwise
the valuation extends the one of the image (`hasExtension_generizationValuation`). No dominance is
asked. Proved: functoriality (`unramifiedMilnorSectionsMap_id`, `unramifiedMilnorSectionsMap_comp`)
and naturality of the symbols (`unramifiedMilnorSectionsMap_symbolToSections`). Flat morphisms to
a scheme with regular local rings keep the points of codimension at most one
(`keepsCodimLEOnePoints_of_flat`), hence flat morphisms to a smooth scheme over a field
(`keepsCodimLEOnePoints_of_flat_of_smooth`).

**The presheaf.** `unramifiedMilnorPresheaf k n` on `SmFlat (Spec k)`, the smooth `k`-schemes with
the flat `k`-morphisms, and the map from the presheaf of symbols (`milnorSymbolsToUnramified`).

**For the sheaf property.** `mem_milnorUnramified_of_degreeMap_algebraMap_mem`: unramified classes
descend along an extension of valuations of index one whose map on the Milnor K-theory of the
residue fields is injective, the case of a Nisnevich neighbourhood (the second half of Morel's
axiom (A1)); by TauCeti's ramification formula.

Not formalized: that the presheaf is a Nisnevich sheaf (it needs the points of a fibre product
over a point with the same residue field, and that an étale morphism induces an extension of index
one at the points with a discrete valuation ring); the restriction along closed immersions by the
specializations (Morel's Lemma 1.12, axiom (A4)), hence the sheaf on all morphisms and `KM`; that
the map from the symbols is an isomorphism on local rings (Kerz's Gersten theorem).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Orders of the image of a ring -/

/-- If a ring maps into the elements of valuation at most one, its units have order zero. -/
theorem ord_eq_zero_of_forall_le_one {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {R : Type*}
    [CommRing R] (φ : R →+* F) (h : ∀ r, v (φ r) ≤ 1) (u : Rˣ) : v.ord (φ u) = 0 := by
  have h₃ : v (φ u) * v (φ ((u⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have h₄ : v (φ u) = 1 :=
    le_antisymm (h _) (by
      rw [← h₃]
      exact mul_le_of_le_one_right' (h _))
  simp [Valuation.ord_def, h₄]

/-! ### Descent along an extension of index one -/

section Descent

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
  (w : Valuation E ℤᵐ⁰) [v.HasExtension w]

/-- **Unramified classes descend along an extension of index one** whose map on the Milnor
K-theory of the residue fields is injective, for instance one with the same residue field: the
case of a Nisnevich neighbourhood, the second half of Morel's axiom (A1). -/
theorem mem_milnorUnramified_of_degreeMap_algebraMap_mem (t : Fˣ) (ht : v.ord (t : F) = 1)
    (hw : w.ord (algebraMap F E (t : F)) = 1)
    (hinj : Function.Injective (MilnorK.map (algebraMap
      (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField w.valuationSubring))))
    {n : ℕ} {α : MilnorK.degree F n}
    (hα : MilnorK.degreeMap (algebraMap F E) n α ∈ milnorUnramified w n) :
    α ∈ milnorUnramified v n := by
  rw [mem_milnorUnramified_iff v t ht]
  have hs : w.ord ((Units.map (algebraMap F E : F →* E) t : Eˣ) : E) = 1 := hw
  have h1 := hα (Units.map (algebraMap F E : F →* E) t) hs
  rw [MilnorK.coe_degreeMap, v.milnorResidue_map_algebraMap w t ht _ hs (e := 1)
    (fun r ↦ by rw [ord_algebraMap_eq_mul_ord v w t ht r, hw]), one_smul] at h1
  exact hinj (h1.trans (map_zero _).symm)

end Descent

/-! ### The valuation of a discrete valuation ring on the residue field of its generic point -/

section Generization

variable {X Y : Scheme.{u}} {η y : X}

/-- A point whose local ring is a discrete valuation ring (a domain, which is part of the
statement on a scheme that is not integral). -/
structure IsDVRPoint (X : Scheme.{u}) (y : X) : Prop where
  isDomain : IsDomain (X.presheaf.stalk y)
  isDiscreteValuationRing : @IsDiscreteValuationRing (X.presheaf.stalk y) _ isDomain

/-- The map from the local ring at `y` to the residue field of a generization `η`. -/
def generizationHom (h : η ⤳ y) : X.presheaf.stalk y →+* X.residueField η :=
  (X.presheaf.stalkSpecializes h ≫ X.residue η).hom

/-- For `η = y` this is the residue map, which is surjective. -/
theorem generizationHom_surjective_of_eq (h : η ⤳ y) (e : η = y) :
    Function.Surjective (generizationHom h) := by
  subst e
  intro a
  obtain ⟨b, rfl⟩ := X.residue_surjective η a
  exact ⟨b, by simp [generizationHom]⟩

/-- The residue field maps are compatible with the maps from the local rings. -/
theorem residueFieldMap_generizationHom (f : X ⟶ Y) (h : η ⤳ y)
    (b : Y.presheaf.stalk (f y)) :
    (f.residueFieldMap η).hom (generizationHom (f.base.hom.map_specializes h) b) =
      generizationHom h (f.stalkMap y b) := by
  change (Y.residue (f η) ≫ f.residueFieldMap η).hom (Y.presheaf.stalkSpecializes _ b) =
    (X.residue η).hom (X.presheaf.stalkSpecializes h (f.stalkMap y b))
  rw [Scheme.residue_residueFieldMap f η, ← f.stalkSpecializes_stalkMap_apply]
  rfl

/-- The normalized valuation of the residue field of the proper generization `η` of a point `y`
whose local ring is a discrete valuation ring: `κ(η)` is the fraction field of `𝒪_{X,y}`. -/
def generizationValuation (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y) :
    Valuation (X.residueField η) ℤᵐ⁰ :=
  letI := hy.isDomain
  letI := hy.isDiscreteValuationRing
  letI := (generizationHom h).toAlgebra
  haveI : IsFractionRing (X.presheaf.stalk y) (X.residueField η) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk y)).valuation (X.residueField η)

variable (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y)

/-- The elements of valuation at most one are those of the local ring. -/
theorem generizationValuation_le_one_iff (a : X.residueField η) :
    generizationValuation hy h hne a ≤ 1 ↔
      ∃ b : X.presheaf.stalk y, generizationHom h b = a := by
  let := hy.isDomain
  let := hy.isDiscreteValuationRing
  let := (generizationHom h).toAlgebra
  have : IsFractionRing (X.presheaf.stalk y) (X.residueField η) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  rw [generizationValuation, ← Valuation.mem_valuationSubring_iff,
    ← ValuationSubring.mem_toSubring,
    ← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := X.presheaf.stalk y) (K := X.residueField η),
    Subring.mem_map]
  simp [RingHom.algebraMap_toAlgebra]

/-- The elements of the local ring of valuation less than one are the non-units. -/
theorem generizationValuation_lt_one_iff (b : X.presheaf.stalk y) :
    generizationValuation hy h hne (generizationHom h b) < 1 ↔ ¬ IsUnit b := by
  let := hy.isDomain
  let := hy.isDiscreteValuationRing
  let := (generizationHom h).toAlgebra
  have : IsFractionRing (X.presheaf.stalk y) (X.residueField η) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  rw [generizationValuation]
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ b).trans
    (IsLocalRing.mem_maximalIdeal b)

/-- A unit of the local ring has order zero. -/
theorem ord_generizationValuation_unit (u : (X.presheaf.stalk y)ˣ) :
    (generizationValuation hy h hne).ord (generizationHom h u) = 0 :=
  ord_eq_zero_of_forall_le_one _ _
    (fun r ↦ (generizationValuation_le_one_iff hy h hne _).2 ⟨r, rfl⟩) u

/-- The valuation has an element of order one. -/
theorem exists_ord_generizationValuation_eq_one :
    ∃ t : (X.residueField η)ˣ,
      (generizationValuation hy h hne).ord (t : X.residueField η) = 1 := by
  let := hy.isDomain
  let := hy.isDiscreteValuationRing
  let := (generizationHom h).toAlgebra
  have : IsFractionRing (X.presheaf.stalk y) (X.residueField η) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  obtain ⟨π, hπ⟩ := (IsDiscreteValuationRing.maximalIdeal
    (X.presheaf.stalk y)).valuation_exists_uniformizer (X.residueField η)
  have h0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  exact ⟨Units.mk0 π h0, by simp [Valuation.ord_def, generizationValuation, hπ]⟩

/-- Where the image of `y` has a discrete valuation ring too and is not the image of `η`, the
valuation of `y` extends the valuation of its image along the map of residue fields. -/
theorem hasExtension_generizationValuation (f : X ⟶ Y) (hy' : IsDVRPoint Y (f y))
    (hne' : f η ≠ f y) :
    letI := (f.residueFieldMap η).hom.toAlgebra
    (generizationValuation hy' (f.base.hom.map_specializes h) hne').HasExtension
      (generizationValuation hy h hne) := by
  let := (f.residueFieldMap η).hom.toAlgebra
  have h' : f η ⤳ f y := f.base.hom.map_specializes h
  refine ⟨Valuation.isEquiv_iff_val_le_one.2 fun {a} ↦ ?_⟩
  change generizationValuation hy' h' hne' a ≤ 1 ↔
    generizationValuation hy h hne ((f.residueFieldMap η).hom a) ≤ 1
  constructor
  · intro ha
    obtain ⟨b, rfl⟩ := (generizationValuation_le_one_iff hy' h' hne' a).1 ha
    rw [residueFieldMap_generizationHom f h b]
    exact (generizationValuation_le_one_iff hy h hne _).2 ⟨_, rfl⟩
  · intro ha
    by_contra hlt
    rw [not_le] at hlt
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hlt
    have h1 : generizationValuation hy' h' hne' a⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (lt_trans zero_lt_one hlt)).2 hlt
    obtain ⟨b, hb⟩ := (generizationValuation_le_one_iff hy' h' hne' a⁻¹).1 h1.le
    rw [← hb, generizationValuation_lt_one_iff] at h1
    have h2 : ¬ IsUnit (f.stalkMap y b) := fun hu ↦
      h1 (isUnit_of_map_unit (f.stalkMap y).hom b hu)
    rw [← generizationValuation_lt_one_iff hy h hne, ← residueFieldMap_generizationHom f h b, hb,
      map_inv₀, map_inv₀] at h2
    have h3 : 0 < generizationValuation hy h hne ((f.residueFieldMap η).hom a) :=
      (Valuation.pos_iff _).2 ((map_ne_zero _).2 ha0)
    exact absurd ((inv_lt_one₀ h3).1 h2) (not_lt.2 ha)

/-- **Pullback of unramified classes, at one point**: the pullback along the map of residue
fields is unramified at `y` if `y` and `η` have the same image, or if the image of `y` has a
discrete valuation ring at which the class is unramified. -/
theorem degreeMap_residueFieldMap_mem_milnorUnramified (f : X ⟶ Y) {n : ℕ}
    {α : MilnorK.degree (Y.residueField (f η)) n}
    (hα : f η = f y ∨ ∃ (hy' : IsDVRPoint Y (f y)) (hne' : f η ≠ f y),
      α ∈ milnorUnramified
        (generizationValuation hy' (f.base.hom.map_specializes h) hne') n) :
    MilnorK.degreeMap (f.residueFieldMap η).hom n α ∈
      milnorUnramified (generizationValuation hy h hne) n := by
  rcases hα with e | ⟨hy', hne', hα⟩
  · refine degreeMap_mem_milnorUnramified _ _ (fun u ↦ ?_) α
    refine ord_eq_zero_of_forall_le_one _ _ (fun r ↦ ?_) u
    obtain ⟨b, rfl⟩ := generizationHom_surjective_of_eq (f.base.hom.map_specializes h) e r
    rw [residueFieldMap_generizationHom f h b]
    exact (generizationValuation_le_one_iff hy h hne _).2 ⟨_, rfl⟩
  · let := (f.residueFieldMap η).hom.toAlgebra
    have := hasExtension_generizationValuation hy h hne f hy' hne'
    obtain ⟨t, ht⟩ :=
      exists_ord_generizationValuation_eq_one hy' (f.base.hom.map_specializes h) hne'
    exact degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension _
      (generizationValuation hy h hne) t ht hα

end Generization

/-! ### Sections on an arbitrary scheme -/

section Sections

/-- The points without proper generization: the generic points of the irreducible components. -/
abbrev MinimalPoint (X : Scheme.{u}) : Type u := {η : X // Order.coheight η = 0}

/-- A specialization of a point without proper generization is that point. -/
theorem eq_of_specializes_of_coheight_eq_zero {X : Scheme.{u}} {a b : X} (h : a ⤳ b)
    (hb : Order.coheight b = 0) : a = b :=
  (h.antisymm (Order.coheight_eq_zero.1 hb h)).eq

variable (X : Scheme.{u}) (n : ℕ)

/-- **The unramified sections of Milnor K-theory over a scheme**: the families of classes in
`K^M_n` of the residue fields of the generic points of the irreducible components, with residue
zero at every point below one of them whose local ring is a discrete valuation ring. On a smooth
scheme over a field this is Morel's product over the components. -/
def unramifiedMilnorSections :
    AddSubgroup (∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n) where
  carrier := {α | ∀ (η : MinimalPoint X) (y : X) (hy : IsDVRPoint X y) (h : (η : X) ⤳ y)
    (hne : (η : X) ≠ y), α η ∈ milnorUnramified (generizationValuation hy h hne) n}
  zero_mem' := fun _ _ _ _ _ ↦ zero_mem _
  add_mem' := fun ha hb η y hy h hne ↦ add_mem (ha η y hy h hne) (hb η y hy h hne)
  neg_mem' := fun ha η y hy h hne ↦ neg_mem (ha η y hy h hne)

variable {X n}

theorem mem_unramifiedMilnorSections_iff
    (α : ∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n) :
    α ∈ unramifiedMilnorSections X n ↔ ∀ (η : MinimalPoint X) (y : X) (hy : IsDVRPoint X y)
      (h : (η : X) ⤳ y) (hne : (η : X) ≠ y),
      α η ∈ milnorUnramified (generizationValuation hy h hne) n :=
  Iff.rfl

variable (X) in
/-- In degree `0` every family is unramified: the sections are `ℤ` for each component. -/
theorem unramifiedMilnorSections_zero : unramifiedMilnorSections X 0 = ⊤ :=
  eq_top_iff.2 fun α _ η y hy h hne ↦ by
    rw [milnorUnramified_zero]
    trivial

variable (X n)

/-- **Symbols of global units are unramified sections.** -/
def symbolToSections : MilnorK.degree Γ(X, ⊤) n →+ unramifiedMilnorSections X n where
  toFun α := ⟨fun η ↦ MilnorK.degreeMap (X.Γevaluation η).hom n α, fun η y hy h hne ↦ by
    refine degreeMap_mem_milnorUnramified _ _ (fun u ↦ ?_) α
    have hu : (X.Γevaluation η).hom u =
        generizationHom h (Units.map (X.presheaf.germ ⊤ y trivial).hom.toMonoidHom u) :=
      congr($(X.presheaf.germ_stalkSpecializes (U := ⊤) (hy := trivial) h).hom u |>
        (X.residue η).hom).symm
    rw [hu]
    exact ord_generizationValuation_unit hy h hne _⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' α β := Subtype.ext (funext fun _ ↦ map_add _ α β)

@[simp]
theorem coe_symbolToSections (α : MilnorK.degree Γ(X, ⊤) n) (η : MinimalPoint X) :
    (symbolToSections X n α : ∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n) η =
      MilnorK.degreeMap (X.Γevaluation η).hom n α :=
  rfl

end Sections

/-! ### Restriction -/

section Restriction

variable {X Y Z : Scheme.{u}}

/-- A morphism **keeps the points of codimension at most one** if it sends generic points of
components to generic points of components, and a point whose local ring is a discrete valuation
ring to a generic point of a component or to a point whose local ring is a discrete valuation
ring. Flat morphisms to a scheme with regular local rings do. -/
structure KeepsCodimLEOnePoints (f : X ⟶ Y) : Prop where
  minimal : ∀ η : X, Order.coheight η = 0 → Order.coheight (f η) = 0
  dvr : ∀ y : X, IsDVRPoint X y → Order.coheight (f y) = 0 ∨ IsDVRPoint Y (f y)

/-- **The restriction of unramified sections** along a morphism that keeps the points of
codimension at most one: the pullback along the maps of residue fields at the generic points of
the components. -/
def unramifiedMilnorSectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f) (n : ℕ) :
    unramifiedMilnorSections Y n →+ unramifiedMilnorSections X n where
  toFun α := ⟨fun η ↦ MilnorK.degreeMap (f.residueFieldMap η).hom n
      (α.1 ⟨f η, hf.minimal η η.2⟩), fun η y hy h hne ↦ by
    refine degreeMap_residueFieldMap_mem_milnorUnramified hy h hne f ?_
    rcases hf.dvr y hy with h0 | hy'
    · exact Or.inl (eq_of_specializes_of_coheight_eq_zero (f.base.hom.map_specializes h) h0)
    · by_cases e : f η = f y
      · exact Or.inl e
      · exact Or.inr ⟨hy', e, α.2 ⟨f η, hf.minimal η η.2⟩ (f y) hy' _ e⟩⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

@[simp]
theorem coe_unramifiedMilnorSectionsMap (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f) (n : ℕ)
    (α : unramifiedMilnorSections Y n) (η : MinimalPoint X) :
    (unramifiedMilnorSectionsMap f hf n α :
        ∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n) η =
      MilnorK.degreeMap (f.residueFieldMap η).hom n (α.1 ⟨f η, hf.minimal η η.2⟩) :=
  rfl

theorem keepsCodimLEOnePoints_id : KeepsCodimLEOnePoints (𝟙 X) :=
  ⟨fun _ h ↦ h, fun _ hy ↦ Or.inr hy⟩

/-- The restriction along the identity is the identity. -/
theorem unramifiedMilnorSectionsMap_id (n : ℕ) (α : unramifiedMilnorSections X n) :
    unramifiedMilnorSectionsMap (𝟙 X) keepsCodimLEOnePoints_id n α = α := by
  refine Subtype.ext (funext fun η ↦ ?_)
  change MilnorK.degreeMap ((𝟙 X : X ⟶ X).residueFieldMap η).hom n (α.1 η) = α.1 η
  rw [Scheme.residueFieldMap_id]
  exact congr($(MilnorK.degreeMap_id (X.residueField η) n) (α.1 η))

theorem KeepsCodimLEOnePoints.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : KeepsCodimLEOnePoints f)
    (hg : KeepsCodimLEOnePoints g) : KeepsCodimLEOnePoints (f ≫ g) :=
  ⟨fun η h ↦ hg.minimal _ (hf.minimal η h), fun y hy ↦ by
    rcases hf.dvr y hy with h0 | hy'
    · exact Or.inl (hg.minimal _ h0)
    · exact hg.dvr _ hy'⟩

/-- The restriction along a composition is the composition of the restrictions. -/
theorem unramifiedMilnorSectionsMap_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : KeepsCodimLEOnePoints f)
    (hg : KeepsCodimLEOnePoints g) (n : ℕ) (α : unramifiedMilnorSections Z n) :
    unramifiedMilnorSectionsMap (f ≫ g) (hf.comp hg) n α =
      unramifiedMilnorSectionsMap f hf n (unramifiedMilnorSectionsMap g hg n α) := by
  refine Subtype.ext (funext fun η ↦ ?_)
  have e : ((f ≫ g).residueFieldMap η).hom =
      (f.residueFieldMap η).hom.comp (g.residueFieldMap (f η)).hom :=
    congr($(Scheme.residueFieldMap_comp f g η).hom)
  exact (congrArg (fun φ ↦ MilnorK.degreeMap φ n
      (α.1 ⟨g (f η), hg.minimal _ (hf.minimal η η.2)⟩)) e).trans
    congr($(MilnorK.degreeMap_comp (f.residueFieldMap η).hom (g.residueFieldMap (f η)).hom n) _)

/-- The restriction is compatible with the symbols of global units. -/
theorem unramifiedMilnorSectionsMap_symbolToSections (f : X ⟶ Y) (hf : KeepsCodimLEOnePoints f)
    (n : ℕ) (α : MilnorK.degree Γ(Y, ⊤) n) :
    unramifiedMilnorSectionsMap f hf n (symbolToSections Y n α) =
      symbolToSections X n (MilnorK.degreeMap f.appTop.hom n α) := by
  refine Subtype.ext (funext fun η ↦ ?_)
  change MilnorK.degreeMap (f.residueFieldMap η).hom n
      (MilnorK.degreeMap (Y.Γevaluation (f η)).hom n α) =
    MilnorK.degreeMap (X.Γevaluation η).hom n (MilnorK.degreeMap f.appTop.hom n α)
  have h : (X.Γevaluation η).hom.comp f.appTop.hom =
      (f.residueFieldMap η).hom.comp (Y.Γevaluation (f η)).hom :=
    congr($(Scheme.Γevaluation_naturality f η).hom).symm
  rw [← LinearMap.comp_apply, ← MilnorK.degreeMap_comp, ← h, MilnorK.degreeMap_comp,
    LinearMap.comp_apply]

/-- **A flat morphism to a scheme with regular local rings keeps the points of codimension at
most one**: flat morphisms are generalizing, so codimensions do not grow, and a regular local
ring of dimension one is a discrete valuation ring. -/
theorem keepsCodimLEOnePoints_of_flat (f : X ⟶ Y) [Flat f]
    [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)] : KeepsCodimLEOnePoints f := by
  have hle (x : X) : Order.coheight (f x) ≤ Order.coheight x :=
    (Flat.generalizingMap f).coheight_apply_le_coheight f.continuous x
  refine ⟨fun η h ↦ nonpos_iff_eq_zero.1 (h ▸ hle η), fun y hy ↦ ?_⟩
  have := hy.isDomain
  have := hy.isDiscreteValuationRing
  have h1 : ringKrullDim (X.presheaf.stalk y) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one _
  rw [ringKrullDim_stalk_eq_coheight] at h1
  have h3 : Order.coheight (f y) ≤ 1 := by
    have : (Order.coheight y : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := h1
    exact (WithBot.coe_injective this) ▸ hle y
  rcases eq_or_lt_of_le h3 with h | h
  · refine Or.inr ⟨inferInstance,
      IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr ?_⟩
    rw [ringKrullDim_stalk_eq_coheight, h]
    rfl
  · exact Or.inl (Order.lt_one_iff.1 h)

/-- **Flat morphisms to a smooth scheme over a field keep the points of codimension at most
one**; in particular the smooth morphisms of smooth schemes over a field, the morphisms of
Morel's Proposition 1.8. -/
theorem keepsCodimLEOnePoints_of_flat_of_smooth {k : Type u} [Field k] (f : X ⟶ Y) [Flat f]
    (p : Y ⟶ Spec (.of k)) [Smooth p] : KeepsCodimLEOnePoints f :=
  have : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p
  keepsCodimLEOnePoints_of_flat f

end Restriction

/-! ### The presheaf on smooth schemes with flat morphisms -/

section Presheaf

/-- The smooth schemes over `S` with the flat morphisms over `S` between them. It contains the
smooth schemes with the smooth morphisms, the category of Morel's Proposition 1.8. -/
abbrev SmFlat (S : Scheme.{u}) : Type (u + 1) := MorphismProperty.Over @Smooth @Flat S

/-- The forgetful functor from the smooth `S`-schemes with flat morphisms to schemes. -/
abbrev SmFlat.toScheme (S : Scheme.{u}) : SmFlat S ⥤ Scheme.{u} :=
  MorphismProperty.Over.forget @Smooth @Flat S ⋙ Over.forget S

variable (k : Type u) [Field k]

theorem SmFlat.keepsCodimLEOnePoints {X Y : SmFlat (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    KeepsCodimLEOnePoints f.left :=
  have : Flat f.left := f.prop_hom_left
  have : Smooth Y.hom := Y.prop
  keepsCodimLEOnePoints_of_flat_of_smooth f.left Y.hom

/-- **The presheaf of unramified Milnor K-theory** on the smooth schemes over a field, with the
flat morphisms: the unramified sections, restricted along the maps of residue fields at the
generic points of the components. -/
def unramifiedMilnorPresheaf (n : ℕ) :
    (SmFlat (Spec (CommRingCat.of k)))ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (unramifiedMilnorSections X.unop.left n)
  map f := AddCommGrpCat.ofHom
    (unramifiedMilnorSectionsMap f.unop.left (SmFlat.keepsCodimLEOnePoints k f.unop) n)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact unramifiedMilnorSectionsMap_id n α
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact unramifiedMilnorSectionsMap_comp (SmFlat.keepsCodimLEOnePoints k g.unop)
      (SmFlat.keepsCodimLEOnePoints k f.unop) n α

/-- **The comparison from the symbols**, as a map of presheaves on the smooth schemes with flat
morphisms. -/
def milnorSymbolsToUnramified (n : ℕ) :
    (SmFlat.toScheme (Spec (CommRingCat.of k))).op ⋙ Scheme.Γ ⋙ milnorKDegree n ⟶
      unramifiedMilnorPresheaf k n where
  app X := AddCommGrpCat.ofHom (symbolToSections X.unop.left n)
  naturality X Y f := by
    ext α
    exact (unramifiedMilnorSectionsMap_symbolToSections f.unop.left
      (SmFlat.keepsCodimLEOnePoints k f.unop) n α).symm

end Presheaf

/-! ### On an integral scheme -/

section Integral

variable (X : Scheme.{u}) [IsIntegral X]

theorem coheight_genericPoint : Order.coheight (genericPoint X) = 0 :=
  Order.coheight_eq_zero.2 fun ξ _ ↦ genericPoint_specializes ξ

/-- An integral scheme has one point without proper generization, its generic point. -/
instance : Unique (MinimalPoint X) where
  default := ⟨genericPoint X, coheight_genericPoint X⟩
  uniq η := Subtype.ext
    (eq_of_specializes_of_coheight_eq_zero (genericPoint_specializes (η : X)) η.2).symm

/-- The function field of an integral scheme is the residue field of its generic point. -/
def functionFieldEquivResidueField : X.functionField ≃+* X.residueField (genericPoint X) :=
  RingEquiv.ofBijective (X.residue (genericPoint X)).hom
    ⟨(X.residue (genericPoint X)).hom.injective, IsLocalRing.residue_surjective⟩

variable {X}

theorem functionFieldEquivResidueField_algebraMap (x : X) (b : X.presheaf.stalk x) :
    functionFieldEquivResidueField X (algebraMap (X.presheaf.stalk x) X.functionField b) =
      generizationHom (genericPoint_specializes x) b :=
  rfl

variable (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem isDVRPoint_of_isIntegral : IsDVRPoint X x := ⟨inferInstance, inferInstance⟩

theorem genericPoint_ne_of_isDiscreteValuationRing : genericPoint X ≠ x := fun h ↦
  not_isDiscreteValuationRing_stalk_genericPoint X (h ▸ inferInstance)

/-- The two valuations of a point with a discrete valuation ring, on the function field and on
the residue field of the generic point, correspond to each other. -/
theorem generizationValuation_functionFieldEquivResidueField_le_one_iff (a : X.functionField) :
    generizationValuation (isDVRPoint_of_isIntegral x) (genericPoint_specializes x)
        (genericPoint_ne_of_isDiscreteValuationRing x) (functionFieldEquivResidueField X a) ≤ 1 ↔
      stalkValuation X x a ≤ 1 := by
  rw [generizationValuation_le_one_iff, stalkValuation_le_one_iff]
  refine exists_congr fun b ↦ ?_
  rw [← functionFieldEquivResidueField_algebraMap x b]
  exact (functionFieldEquivResidueField X).injective.eq_iff

variable (X) in
/-- **On an integral scheme the unramified sections are the unramified classes of the function
field** (`unramifiedMilnorK`). -/
def unramifiedMilnorSectionsEquiv (n : ℕ) :
    unramifiedMilnorSections X n ≃+ unramifiedMilnorK X n where
  toFun α := ⟨MilnorK.degreeMap (functionFieldEquivResidueField X).symm.toRingHom n
      (α.1 default), by
    rw [mem_unramifiedMilnorK_iff]
    intro x hx
    have := hx
    let := (functionFieldEquivResidueField X).symm.toRingHom.toAlgebra
    have : (generizationValuation (isDVRPoint_of_isIntegral x) (genericPoint_specializes x)
        (genericPoint_ne_of_isDiscreteValuationRing x)).HasExtension (stalkValuation X x) :=
      ⟨Valuation.isEquiv_iff_val_le_one.2 fun {a} ↦ by
        have h := generizationValuation_functionFieldEquivResidueField_le_one_iff x
          ((functionFieldEquivResidueField X).symm a)
        rw [RingEquiv.apply_symm_apply] at h
        exact h⟩
    obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one (isDVRPoint_of_isIntegral x)
      (genericPoint_specializes x) (genericPoint_ne_of_isDiscreteValuationRing x)
    exact degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension _ (stalkValuation X x) t ht
      (α.2 default x _ _ _)⟩
  invFun β := ⟨uniqueElim (α := fun η : MinimalPoint X ↦ MilnorK.degree (X.residueField η) n)
      (MilnorK.degreeMap (functionFieldEquivResidueField X).toRingHom n β.1), by
    intro η y hy h hne
    obtain rfl : η = default := Subsingleton.elim _ _
    rw [uniqueElim_default]
    have := hy.isDomain
    have := hy.isDiscreteValuationRing
    let := (functionFieldEquivResidueField X).toRingHom.toAlgebra
    have : (stalkValuation X y).HasExtension (generizationValuation hy h hne) :=
      ⟨Valuation.isEquiv_iff_val_le_one.2 fun {a} ↦
        (generizationValuation_functionFieldEquivResidueField_le_one_iff y a).symm⟩
    obtain ⟨t, ht⟩ := exists_ord_stalkValuation_eq_one X y
    exact degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension (stalkValuation X y) _ t ht
      ((mem_unramifiedMilnorK_iff X β.1).1 β.2 y ‹_›)⟩
  left_inv α := by
    refine Subtype.ext (funext fun η ↦ ?_)
    obtain rfl : η = default := Subsingleton.elim _ _
    change uniqueElim (α := fun η : MinimalPoint X ↦ MilnorK.degree (X.residueField η) n)
      (MilnorK.degreeMap (functionFieldEquivResidueField X).toRingHom n
        (MilnorK.degreeMap (functionFieldEquivResidueField X).symm.toRingHom n (α.1 default)))
      default = α.1 default
    rw [uniqueElim_default, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp,
      RingEquiv.toRingHom_comp_symm_toRingHom, MilnorK.degreeMap_id]
    rfl
  right_inv β := by
    refine Subtype.ext ?_
    change MilnorK.degreeMap (functionFieldEquivResidueField X).symm.toRingHom n
      (uniqueElim (α := fun η : MinimalPoint X ↦ MilnorK.degree (X.residueField η) n)
        (MilnorK.degreeMap (functionFieldEquivResidueField X).toRingHom n β.1) default) = β.1
    rw [uniqueElim_default, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp,
      RingEquiv.symm_toRingHom_comp_toRingHom, MilnorK.degreeMap_id]
    rfl
  map_add' α β := Subtype.ext (map_add _ _ _)

end Integral

end AtlasOfSpheres

end
