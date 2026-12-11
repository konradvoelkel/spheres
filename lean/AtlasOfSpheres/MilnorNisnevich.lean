import AtlasOfSpheres.MilnorSections
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Unramified Milnor K-theory over Nisnevich coverings

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The sheaf condition of the unramified sections of `MilnorSections.lean` for a Nisnevich covering
(TauCeti's `IsNisnevichCovering`) of schemes with regular local rings, such as smooth schemes over
a field: the second half of Morel's Proposition 1.8 (*`𝔸¹`-algebraic topology over a field*, §1.1)
for Milnor K-theory, as a statement about coverings. It is not yet a statement about a Grothendieck
topology, and the placeholder `KM` of `Core.lean` stays an axiom.

**Points with a discrete valuation ring.** Such a point has exactly one proper generization, a
generic point of a component (`IsDVRPoint.exists_generization`, `IsDVRPoint.generization_unique`),
and a generator of its maximal ideal has order one
(`ord_generizationHom_of_maximalIdeal_eq_span`).

**Étale morphisms at points.** Along an étale morphism the maximal ideal of a local ring generates
the maximal ideal upstairs (TauCeti). So a point over a generic point with a field as local ring
is a generic point (`coheight_eq_zero_of_etale`), and a point over a point with a discrete
valuation ring has one, where its local ring is a domain (`isDVRPoint_of_etale`), with ramification
index one. Hence the descent `mem_milnorUnramified_of_etale`: at a point with the residue field of
its image, a class whose pullback is unramified is unramified (the second half of Morel's axiom
(A1); TauCeti's ramification formula with index one, and the residue fields of the two valuations
are those of the local rings, `residueField_algebraMap_surjective_of_etale`).

**Coverings.** For a Nisnevich covering `f i : U i ⟶ X` of schemes with regular local rings:

* a section over `X` is determined by its restrictions to the `U i`
  (`unramifiedMilnorSections_ext_of_isNisnevichCovering`): every generic point of `X` has a point
  over it with the same residue field;
* sections over the `U i` that agree on the fibre products `U i ×_X U j` come from a section over
  `X` (`exists_unramifiedMilnorSections_of_isNisnevichCovering`). The class at a generic point is
  read off at a chosen point over it with the same residue field; it restricts to the given
  sections because a fibre product has a point over two given points, with the residue field of
  the second if the first has that of the base (TauCeti;
  `degreeMap_residueFieldMap_eq_of_pullback`); it is unramified by the descent.

Not formalized: the Nisnevich topology on the smooth schemes with flat morphisms and the sheaf
condition in its terms; the restriction along closed immersions (Morel's Lemma 1.12, axiom (A4)),
hence the sheaf on all morphisms and `KM`.
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti IsLocalRing

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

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

/-- **Unramified classes descend along an étale neighbourhood with the same residue field**: at a
point `y'` whose residue field is that of its image, a class of `K^M_n(κ(f η'))` whose pullback
is unramified at `y'` is unramified at `f y'`. The second half of Morel's axiom (A1) for Milnor
K-theory. -/
theorem mem_milnorUnramified_of_etale {η' y' : U} (hy' : IsDVRPoint U y') (h' : η' ⤳ y')
    (hne' : η' ≠ y') (hy : IsDVRPoint X (f y')) (hne : f η' ≠ f y')
    [IsIso (f.residueFieldMap y')] {n : ℕ} {α : MilnorK.degree (X.residueField (f η')) n}
    (hα : MilnorK.degreeMap (f.residueFieldMap η').hom n α ∈
      milnorUnramified (generizationValuation hy' h' hne') n) :
    α ∈ milnorUnramified (generizationValuation hy (f.base.hom.map_specializes h') hne) n := by
  have := hy.isDomain
  have := hy.isDiscreteValuationRing
  let := (f.residueFieldMap η').hom.toAlgebra
  have := hasExtension_generizationValuation hy' h' hne' f hy hne
  have hf : f η' ⤳ f y' := f.base.hom.map_specializes h'
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (f y'))
  have hπ0 : generizationHom hf π ≠ 0 :=
    (map_ne_zero_iff _ (generizationHom_injective hy hf hne)).2 hπ.ne_zero
  have ht : (generizationValuation hy hf hne).ord ((Units.mk0 _ hπ0 : (X.residueField (f η'))ˣ) :
      X.residueField (f η')) = 1 :=
    ord_generizationHom_of_maximalIdeal_eq_span hy hf hne π hπ.maximalIdeal_eq
  have hw : (generizationValuation hy' h' hne').ord (algebraMap (X.residueField (f η'))
      (U.residueField η') ((Units.mk0 _ hπ0 : (X.residueField (f η'))ˣ) :
        X.residueField (f η'))) = 1 := by
    change (generizationValuation hy' h' hne').ord
      ((f.residueFieldMap η').hom (generizationHom hf π)) = 1
    rw [residueFieldMap_generizationHom f h' π]
    refine ord_generizationHom_of_maximalIdeal_eq_span hy' h' hne' _ ?_
    rw [← f.map_maximalIdeal_stalkMap_of_formallyUnramified y', hπ.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  refine mem_milnorUnramified_of_degreeMap_algebraMap_mem _ _ _ ht hw ?_ hα
  have hbij : Function.Bijective (algebraMap
      (ResidueField (generizationValuation hy hf hne).valuationSubring)
      (ResidueField (generizationValuation hy' h' hne').valuationSubring)) :=
    ⟨(algebraMap (ResidueField (generizationValuation hy hf hne).valuationSubring)
      (ResidueField (generizationValuation hy' h' hne').valuationSubring)).injective,
      residueField_algebraMap_surjective_of_etale f hy' h' hne' hy hne
      (ConcreteCategory.bijective_of_isIso (f.residueFieldMap y')).2⟩
  let e := RingEquiv.ofBijective _ hbij
  refine Function.LeftInverse.injective (g := MilnorK.map e.symm.toRingHom) fun x ↦ ?_
  have he : e.symm.toRingHom.comp (algebraMap
      (ResidueField (generizationValuation hy hf hne).valuationSubring)
      (ResidueField (generizationValuation hy' h' hne').valuationSubring)) = RingHom.id _ :=
    e.symm_toRingHom_comp_toRingHom
  rw [MilnorK.map_map, he, MilnorK.map_id]
  rfl

end Etale

/-! ### Separatedness and gluing over a Nisnevich covering -/

section Covering

open TauCeti.AlgebraicGeometry.Scheme Limits

/-- A bijective ring homomorphism induces a bijection on Milnor K-groups. -/
theorem degreeMap_bijective {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Bijective φ) (n : ℕ) : Function.Bijective (MilnorK.degreeMap φ n) := by
  let e := RingEquiv.ofBijective φ hφ
  have h1 : (MilnorK.degreeMap e.symm.toRingHom n).comp (MilnorK.degreeMap φ n) =
      LinearMap.id := by
    rw [← MilnorK.degreeMap_comp,
      show e.symm.toRingHom.comp φ = RingHom.id R from e.symm_toRingHom_comp_toRingHom,
      MilnorK.degreeMap_id]
  have h2 : (MilnorK.degreeMap φ n).comp (MilnorK.degreeMap e.symm.toRingHom n) =
      LinearMap.id := by
    rw [← MilnorK.degreeMap_comp,
      show φ.comp e.symm.toRingHom = RingHom.id S from e.toRingHom_comp_symm_toRingHom,
      MilnorK.degreeMap_id]
  exact ⟨Function.LeftInverse.injective (g := MilnorK.degreeMap e.symm.toRingHom n)
      fun x ↦ LinearMap.congr_fun h1 x,
    Function.RightInverse.surjective (g := MilnorK.degreeMap e.symm.toRingHom n)
      fun x ↦ LinearMap.congr_fun h2 x⟩

/-- Equal morphisms have the same maps of residue fields, up to the identification of the
residue fields of the image. -/
theorem residueFieldMap_eq_of_eq {X Y : Scheme.{u}} {g g' : X ⟶ Y} (e : g = g') (x : X) :
    g.residueFieldMap x =
      (Y.residueFieldCongr (show g x = g' x by rw [e])).hom ≫ g'.residueFieldMap x := by
  subst e
  simp

variable {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
  [∀ i (u : U i), IsRegularLocalRing ((U i).presheaf.stalk u)] {n : ℕ}

omit [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] in
/-- Two sections that agree on the fibre product agree at two generic points over the same point
of the base, one of them with the residue field of the base. -/
theorem degreeMap_residueFieldMap_eq_of_pullback [∀ i, Etale (f i)] {i j : ι} (ξ : U i)
    (ζ : U j) (e : f i ξ = f j ζ) (hiso : IsIso ((f i).residueFieldMap ξ))
    (hξ0 : Order.coheight ξ = 0) (hζ0 : Order.coheight ζ = 0)
    (s : ∀ i, unramifiedMilnorSections (U i) n)
    (h₁ : KeepsCodimLEOnePoints (pullback.fst (f i) (f j)))
    (h₂ : KeepsCodimLEOnePoints (pullback.snd (f i) (f j)))
    (hs : unramifiedMilnorSectionsMap _ h₁ n (s i) = unramifiedMilnorSectionsMap _ h₂ n (s j)) :
    MilnorK.degreeMap ((f j).residueFieldMap ζ).hom n
      (MilnorK.degreeMap ((X.residueFieldCongr e).hom.hom.comp
        (haveI := hiso; inv ((f i).residueFieldMap ξ)).hom) n ((s i).1 ⟨ξ, hξ0⟩)) =
      (s j).1 ⟨ζ, hζ0⟩ := by
  obtain ⟨z, hz₁, hz₂⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := f i) (g := f j) ξ ζ e
  subst hz₁ hz₂
  have := hiso
  have : IsIso ((pullback.snd (f i) (f j)).residueFieldMap z) :=
    AlgebraicGeometry.Scheme.Pullback.isIso_residueFieldMap_snd z
  have hz0 : Order.coheight z = 0 := coheight_eq_zero_of_etale (pullback.snd (f i) (f j)) z hζ0
  have key := congrFun (congrArg Subtype.val hs) ⟨z, hz0⟩
  apply (degreeMap_bijective _ (ConcreteCategory.bijective_of_isIso
    ((pullback.snd (f i) (f j)).residueFieldMap z)) n).1
  refine Eq.trans ?_ key
  have hcat : inv ((f i).residueFieldMap (pullback.fst (f i) (f j) z)) ≫
      (X.residueFieldCongr e).hom ≫ (f j).residueFieldMap (pullback.snd (f i) (f j) z) ≫
        (pullback.snd (f i) (f j)).residueFieldMap z =
      (pullback.fst (f i) (f j)).residueFieldMap z := by
    rw [IsIso.inv_comp_eq, ← Scheme.residueFieldMap_comp, ← Scheme.residueFieldMap_comp]
    exact (residueFieldMap_eq_of_eq pullback.condition z).symm
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp,
    ← MilnorK.degreeMap_comp]
  exact congrArg (fun φ ↦ MilnorK.degreeMap φ n ((s i).1 ⟨pullback.fst (f i) (f j) z, hξ0⟩))
    (congrArg CommRingCat.Hom.hom hcat)

variable {f} (hf : IsNisnevichCovering f)

include hf

omit [∀ i (u : U i), IsRegularLocalRing ((U i).presheaf.stalk u)] in
/-- **The unramified sections are separated for Nisnevich coverings** of schemes with regular
local rings: a section is determined by its restrictions. -/
theorem unramifiedMilnorSections_ext_of_isNisnevichCovering
    {α β : unramifiedMilnorSections X n}
    (h : ∀ i (hi : KeepsCodimLEOnePoints (f i)),
      unramifiedMilnorSectionsMap (f i) hi n α = unramifiedMilnorSectionsMap (f i) hi n β) :
    α = β := by
  refine Subtype.ext (funext fun η ↦ ?_)
  obtain ⟨η, hη⟩ := η
  obtain ⟨i, ξ, rfl, hiso⟩ := hf.exists_isIso η
  have := hf.etale i
  have hξ0 : Order.coheight ξ = 0 := coheight_eq_zero_of_etale (f i) ξ hη
  have key := congrFun (congrArg Subtype.val (h i (keepsCodimLEOnePoints_of_flat (f i))))
    ⟨ξ, hξ0⟩
  exact (degreeMap_bijective _
    (ConcreteCategory.bijective_of_isIso ((f i).residueFieldMap ξ)) n).1 key

/-- **The unramified sections glue over Nisnevich coverings** of schemes with regular local
rings: sections on the members that agree on the fibre products come from a section of the base.
With the separatedness, this is the sheaf condition for the covering (Morel's Proposition 1.8). -/
theorem exists_unramifiedMilnorSections_of_isNisnevichCovering
    (s : ∀ i, unramifiedMilnorSections (U i) n)
    (hs : ∀ i j (h₁ : KeepsCodimLEOnePoints (pullback.fst (f i) (f j)))
      (h₂ : KeepsCodimLEOnePoints (pullback.snd (f i) (f j))),
      unramifiedMilnorSectionsMap _ h₁ n (s i) = unramifiedMilnorSectionsMap _ h₂ n (s j)) :
    ∃ α : unramifiedMilnorSections X n, ∀ i (hi : KeepsCodimLEOnePoints (f i)),
      unramifiedMilnorSectionsMap (f i) hi n α = s i := by
  have hE : ∀ i, Etale (f i) := hf.etale
  have hex : ∀ η : MinimalPoint X, ∃ (i : ι) (ξ : U i),
      f i ξ = η.1 ∧ IsIso ((f i).residueFieldMap ξ) := fun η ↦ hf.exists_isIso η.1
  choose I Ξ hΞ hIso using hex
  have hΞ0 : ∀ η, Order.coheight (Ξ η) = 0 := fun η ↦
    coheight_eq_zero_of_etale (f (I η)) (Ξ η) ((hΞ η).symm ▸ η.2)
  let a : ∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n := fun η ↦
    MilnorK.degreeMap ((X.residueFieldCongr (hΞ η)).hom.hom.comp
      (haveI := hIso η; inv ((f (I η)).residueFieldMap (Ξ η))).hom) n
      ((s (I η)).1 ⟨Ξ η, hΞ0 η⟩)
  have hC : ∀ (j : ι) (ζ : U j) (hζ0 : Order.coheight ζ = 0)
      (hmin : Order.coheight (f j ζ) = 0),
      MilnorK.degreeMap ((f j).residueFieldMap ζ).hom n (a ⟨f j ζ, hmin⟩) = (s j).1 ⟨ζ, hζ0⟩ :=
    fun j ζ hζ0 hmin ↦ degreeMap_residueFieldMap_eq_of_pullback f (Ξ ⟨f j ζ, hmin⟩) ζ (hΞ _)
      (hIso _) (hΞ0 _) hζ0 s (keepsCodimLEOnePoints_of_flat _) (keepsCodimLEOnePoints_of_flat _)
      (hs _ _ _ _)
  refine ⟨⟨a, ?_⟩, fun i hi ↦ Subtype.ext (funext fun ζ ↦ hC i ζ ζ.2 _)⟩
  intro η y hy h hne
  obtain ⟨η, hη⟩ := η
  obtain ⟨j, y', rfl, hiso⟩ := hf.exists_isIso y
  have hy' : IsDVRPoint (U j) y' := isDVRPoint_of_etale (f j) y' hy
  obtain ⟨η', hη'0, h', hne'⟩ := hy'.exists_generization
  have hmin : Order.coheight (f j η') = 0 :=
    (keepsCodimLEOnePoints_of_flat (f j)).minimal η' hη'0
  have hne'' : f j η' ≠ f j y' := fun e ↦
    hne (eq_of_specializes_of_coheight_eq_zero h (e ▸ hmin))
  obtain rfl : f j η' = η :=
    hy.generization_unique ((f j).base.hom.map_specializes h') hne'' h hne
  refine mem_milnorUnramified_of_etale (f j) hy' h' hne' hy hne'' ?_
  rw [hC j η' hη'0 hη]
  exact (s j).2 ⟨η', hη'0⟩ y' hy' h' hne'

end Covering

end AtlasOfSpheres

end
