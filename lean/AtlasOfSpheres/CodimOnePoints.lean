import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Points of codimension at most one and their valuations

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The geometry under Morel's unramified sheaves (*`𝔸¹`-algebraic topology over a field*, §1.1), with
no K-theory in it: the generic points of a scheme, the points whose local ring is a discrete
valuation ring, their valuations, and what flat and étale morphisms do to them. Used by
`UnramifiedSheaf.lean` for every theory of unramified classes.

**Valuations with values in `ℤᵐ⁰`.** The units of a ring that maps into the elements of valuation
at most one have order zero (`ord_eq_zero_of_forall_le_one`); along an extension of valuations the
order is multiplied by the ramification index (`ord_algebraMap_eq_mul_ord`).

**Points.** A point `y` whose local ring is a discrete valuation ring (`IsDVRPoint`) has exactly one
proper generization `η`, a generic point of a component (`IsDVRPoint.exists_generization`,
`IsDVRPoint.generization_unique`), and the residue field `κ(η)` is the fraction field of `𝒪_{X,y}`
(TauCeti); `generizationValuation` is its normalized valuation. Its valuation ring is `𝒪_{X,y}`
(`stalkToValuationSubring_bijective`), so its residue field is `κ(y)`
(`valuationResidueFieldEquiv`), and a generator of the maximal ideal has order one
(`ord_generizationHom_of_maximalIdeal_eq_span`). `MinimalPoint X` is the type of the points without
proper generization, the generic points of the irreducible components.

**Morphisms.** A morphism *keeps the points of codimension at most one* (`KeepsCodimLEOnePoints`) if
it sends generic points of components to generic points of components, and a point with a discrete
valuation ring to a generic point of a component or to a point with a discrete valuation ring. Flat
morphisms to a scheme with regular local rings do (`keepsCodimLEOnePoints_of_flat`), hence flat
morphisms to a smooth scheme over a field (`keepsCodimLEOnePoints_of_flat_of_smooth`). Where the
image of `y` has a discrete valuation ring too, the valuation of `y` extends the one of its image
(`hasExtension_generizationValuation`).

**Étale morphisms.** Along an étale morphism the maximal ideal of a local ring generates the maximal
ideal upstairs (TauCeti). So a point over a generic point with a domain as local ring is a generic
point (`coheight_eq_zero_of_etale`), and a point over a point with a discrete valuation ring has
one, where its local ring is a domain (`isDVRPoint_of_etale`).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### Orders -/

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

/-- A ring homomorphism with values of valuation at most one, to the valuation ring. -/
def toValuationSubring {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {R : Type*} [CommRing R]
    (φ : R →+* F) (h : ∀ r, v (φ r) ≤ 1) : R →+* v.valuationSubring :=
  φ.codRestrict v.valuationSubring.toSubring h

@[simp]
theorem coe_toValuationSubring {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {R : Type*}
    [CommRing R] (φ : R →+* F) (h : ∀ r, v (φ r) ≤ 1) (r : R) :
    (toValuationSubring v φ h r : F) = φ r :=
  rfl

/-- Along an extension of valuations the order is multiplied by the ramification index, the order
of a uniformizer. -/
theorem ord_algebraMap_eq_mul_ord {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ)
    (ht : v.ord (t : F) = 1) (r : F) :
    w.ord (algebraMap F E r) = w.ord (algebraMap F E (t : F)) * v.ord r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have ht0 : (t : F) ≠ 0 := t.ne_zero
  have h0 : r / (t : F) ^ v.ord r ≠ 0 := div_ne_zero hr (zpow_ne_zero _ ht0)
  have h1 : v (r / (t : F) ^ v.ord r) = 1 := by
    rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr h0),
      Valuation.ord_div_zpow v hr ht0, ht, mul_one, sub_self, neg_zero, WithZero.exp_zero]
  have h2 : w (algebraMap F E (r / (t : F) ^ v.ord r)) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff v w _).2 h1
  have h3 : w.ord (algebraMap F E r / algebraMap F E (t : F) ^ v.ord r) = 0 := by
    rw [← map_zpow₀, ← map_div₀, Valuation.ord_def, h2, WithZero.log_one, neg_zero]
  rw [Valuation.ord_div_zpow w ((map_ne_zero _).2 hr) ((map_ne_zero _).2 ht0)] at h3
  linarith [mul_comm (v.ord r) (w.ord (algebraMap F E (t : F)))]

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

end Generization

/-! ### Uniformizers and the generization of a point with a discrete valuation ring -/

section Uniformizer

variable {X : Scheme.{u}} {η y : X} (hy : IsDVRPoint X y) (h : η ⤳ y) (hne : η ≠ y)

include hy hne in
/-- The local ring of a point with a discrete valuation ring embeds into the residue field of its
proper generization. -/
theorem generizationHom_injective : Function.Injective (generizationHom h) := by
  let := hy.isDomain
  let := hy.isDiscreteValuationRing
  let := (generizationHom h).toAlgebra
  have : IsFractionRing (X.presheaf.stalk y) (X.residueField η) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  exact IsFractionRing.injective (X.presheaf.stalk y) (X.residueField η)

/-- A generator of the maximal ideal has order one. -/
theorem ord_generizationHom_of_maximalIdeal_eq_span (π : X.presheaf.stalk y)
    (hπ : maximalIdeal (X.presheaf.stalk y) = Ideal.span {π}) :
    (generizationValuation hy h hne).ord (generizationHom h π) = 1 := by
  let := hy.isDomain
  let := hy.isDiscreteValuationRing
  let := (generizationHom h).toAlgebra
  have : IsFractionRing (X.presheaf.stalk y) (X.residueField η) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact IsDiscreteValuationRing.not_a_field (X.presheaf.stalk y) (by simpa using hπ)
  have h1 : generizationValuation hy h hne (generizationHom h π) = WithZero.exp (-1 : ℤ) :=
    ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk y)).valuation_of_algebraMap π).trans
      (IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hπ0 hπ)
  rw [Valuation.ord_def, h1, WithZero.log_exp, neg_neg]

include hy in
/-- A point with a discrete valuation ring has a proper generization, a generic point of a
component. -/
theorem IsDVRPoint.exists_generization :
    ∃ η : X, Order.coheight η = 0 ∧ η ⤳ y ∧ η ≠ y := by
  have := hy.isDomain
  have := hy.isDiscreteValuationRing
  obtain ⟨η, hcoh, h, hcomap⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq
      (⊥ : Ideal (X.presheaf.stalk y))
  refine ⟨η, by simpa using hcoh, h, fun e ↦ ?_⟩
  rw [(TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff h).2 e] at hcomap
  exact IsDiscreteValuationRing.not_a_field (X.presheaf.stalk y) hcomap

include hy in
/-- A point with a discrete valuation ring has only one proper generization. -/
theorem IsDVRPoint.generization_unique {η' : X} (h : η ⤳ y) (hne : η ≠ y) (h' : η' ⤳ y)
    (hne' : η' ≠ y) : η = η' := by
  have := hy.isDomain
  have := hy.isDiscreteValuationRing
  have key : ∀ {ξ : X} (hξ : ξ ⤳ y), ξ ≠ y →
      (maximalIdeal (X.presheaf.stalk ξ)).comap (X.presheaf.stalkSpecializes hξ).hom = ⊥ := by
    intro ξ hξ hξne
    by_contra hbot
    have hmax : ((maximalIdeal (X.presheaf.stalk ξ)).comap
        (X.presheaf.stalkSpecializes hξ).hom).IsMaximal :=
      Ideal.IsPrime.isMaximal inferInstance hbot
    exact hξne ((TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff
      hξ).1 (eq_maximalIdeal hmax))
  have h1 := TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
    h h' (by rw [key h hne, key h' hne'])
  have h2 := TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
    h' h (by rw [key h hne, key h' hne'])
  exact (h1.antisymm h2).eq

end Uniformizer

/-! ### The valuation ring and its residue field -/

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

/-- For `η = y` the map from the local ring of `y` to `κ(η)` is the residue map. -/
theorem residueFieldCongr_generizationHom (h : η ⤳ y) (e : η = y)
    (b : X.presheaf.stalk y) :
    (X.residueFieldCongr e).hom.hom (generizationHom h b) = X.residue y b := by
  subst e
  simp [generizationHom]

end Point

/-! ### Morphisms that keep the points of codimension at most one -/

section Keeps

/-- The points without proper generization: the generic points of the irreducible components. -/
abbrev MinimalPoint (X : Scheme.{u}) : Type u := {η : X // Order.coheight η = 0}

/-- A specialization of a point without proper generization is that point. -/
theorem eq_of_specializes_of_coheight_eq_zero {X : Scheme.{u}} {a b : X} (h : a ⤳ b)
    (hb : Order.coheight b = 0) : a = b :=
  (h.antisymm (Order.coheight_eq_zero.1 hb h)).eq

/-- A point with a discrete valuation ring is not a generic point. -/
theorem IsDVRPoint.coheight_ne_zero {X : Scheme.{u}} {y : X} (hy : IsDVRPoint X y) : Order.coheight y ≠ 0 := by
  obtain ⟨η, -, h, hne⟩ := hy.exists_generization
  exact fun h0 ↦ hne (eq_of_specializes_of_coheight_eq_zero h h0)

variable {X Y Z : Scheme.{u}}

/-- A morphism **keeps the points of codimension at most one** if it sends generic points of
components to generic points of components, and a point whose local ring is a discrete valuation
ring to a generic point of a component or to a point whose local ring is a discrete valuation
ring. Flat morphisms to a scheme with regular local rings do. -/
structure KeepsCodimLEOnePoints (f : X ⟶ Y) : Prop where
  minimal : ∀ η : X, Order.coheight η = 0 → Order.coheight (f η) = 0
  dvr : ∀ y : X, IsDVRPoint X y → Order.coheight (f y) = 0 ∨ IsDVRPoint Y (f y)

theorem keepsCodimLEOnePoints_id : KeepsCodimLEOnePoints (𝟙 X) :=
  ⟨fun _ h ↦ h, fun _ hy ↦ Or.inr hy⟩

theorem KeepsCodimLEOnePoints.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : KeepsCodimLEOnePoints f)
    (hg : KeepsCodimLEOnePoints g) : KeepsCodimLEOnePoints (f ≫ g) :=
  ⟨fun η h ↦ hg.minimal _ (hf.minimal η h), fun y hy ↦ by
    rcases hf.dvr y hy with h0 | hy'
    · exact Or.inl (hg.minimal _ h0)
    · exact hg.dvr _ hy'⟩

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

end Keeps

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

end Integral

/-! ### Étale morphisms at points -/

section Etale

variable {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]

/-- **Over a generic point with a field as local ring, an étale morphism has generic points**:
the maximal ideal upstairs is generated by the one downstairs. -/
theorem coheight_eq_zero_of_etale (u : U) [IsDomain (X.presheaf.stalk (f u))]
    (h0 : Order.coheight (f u) = 0) : Order.coheight u = 0 := by
  have : Ring.KrullDimLE 0 (X.presheaf.stalk (f u)) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, h0]
    rfl
  have hF : IsField (X.presheaf.stalk (f u)) := Ring.KrullDimLE.isField_of_isDomain
  have hbot : maximalIdeal (U.presheaf.stalk u) = ⊥ := by
    rw [← f.map_maximalIdeal_stalkMap_of_formallyUnramified u,
      isField_iff_maximalIdeal_eq.1 hF, Ideal.map_bot]
  have h1 := ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 hbot)
  rw [ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1

/-- **Over a point with a discrete valuation ring, an étale morphism has discrete valuation
rings**, where the local ring upstairs is a domain: a uniformizer stays one. -/
theorem isDVRPoint_of_etale (u : U) [IsDomain (U.presheaf.stalk u)]
    (hy : IsDVRPoint X (f u)) : IsDVRPoint U u := by
  have := hy.isDomain
  have := hy.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (f u))
  have hmax : maximalIdeal (U.presheaf.stalk u) = Ideal.span {(f.stalkMap u).hom π} := by
    rw [← f.map_maximalIdeal_stalkMap_of_formallyUnramified u, hπ.maximalIdeal_eq, Ideal.map_span,
      Set.image_singleton]
  have : IsNoetherianRing (U.presheaf.stalk u) :=
    (f.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType u).1 inferInstance
  have hinj : Function.Injective (f.stalkMap u).hom :=
    (f.faithfullyFlat_stalkMap u (Flat.stalkMap f u)).injective
  have hne : maximalIdeal (U.presheaf.stalk u) ≠ ⊥ := by
    rw [hmax, Ne, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ hinj).2 hπ.ne_zero
  have hprin : (maximalIdeal (U.presheaf.stalk u)).IsPrincipal := ⟨⟨_, hmax⟩⟩
  have : IsPrincipalIdealRing (U.presheaf.stalk u) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (U.presheaf.stalk u)).out 1 5).2 hprin
  exact ⟨inferInstance, { not_a_field' := hne }⟩

omit [Etale f] in
/-- The residue fields of the two valuation rings are those of the local rings: if the map of
residue fields `κ(f y') → κ(y')` is surjective, so is the map of the residue fields of the
valuations. -/
theorem residueField_algebraMap_surjective_of_etale {η' y' : U} (hy' : IsDVRPoint U y')
    (h' : η' ⤳ y') (hne' : η' ≠ y') (hy : IsDVRPoint X (f y')) (hne : f η' ≠ f y')
    (hsurj : Function.Surjective (f.residueFieldMap y').hom) :
    letI := (f.residueFieldMap η').hom.toAlgebra
    haveI := hasExtension_generizationValuation hy' h' hne' f hy hne
    Function.Surjective (algebraMap
      (ResidueField (generizationValuation hy (f.base.hom.map_specializes h') hne).valuationSubring)
      (ResidueField (generizationValuation hy' h' hne').valuationSubring)) := by
  let := (f.residueFieldMap η').hom.toAlgebra
  have := hasExtension_generizationValuation hy' h' hne' f hy hne
  intro c
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
  obtain ⟨b, hb⟩ := (generizationValuation_le_one_iff hy' h' hne' (c : U.residueField η')).1 c.2
  obtain ⟨a', ha'⟩ := hsurj (U.residue y' b)
  obtain ⟨a, rfl⟩ := X.residue_surjective _ a'
  have h1 : U.residue y' (f.stalkMap y' a) = U.residue y' b := by
    rw [← ha']
    exact congr($(Scheme.residue_residueFieldMap f y').hom a).symm
  have h2 : ¬ IsUnit (f.stalkMap y' a - b) :=
    (IsLocalRing.mem_maximalIdeal _).1 ((IsLocalRing.residue_eq_zero_iff _).1 (by
      change U.residue y' (f.stalkMap y' a - b) = 0
      rw [map_sub, h1, sub_self]))
  rw [← generizationValuation_lt_one_iff hy' h' hne', map_sub, hb,
    ← residueFieldMap_generizationHom f h' a] at h2
  refine ⟨IsLocalRing.residue _ ⟨generizationHom (f.base.hom.map_specializes h') a,
    (generizationValuation_le_one_iff hy _ hne _).2 ⟨a, rfl⟩⟩, ?_⟩
  rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact h2

end Etale

/-- Equal morphisms have the same maps of residue fields, up to the identification of the
residue fields of the image. -/
theorem residueFieldMap_eq_of_eq {X Y : Scheme.{u}} {g g' : X ⟶ Y} (e : g = g') (x : X) :
    g.residueFieldMap x =
      (Y.residueFieldCongr (show g x = g' x by rw [e])).hom ≫ g'.residueFieldMap x := by
  subst e
  simp

end AtlasOfSpheres

end
