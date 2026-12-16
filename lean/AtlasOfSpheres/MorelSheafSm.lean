import AtlasOfSpheres.MorelPullback
import AtlasOfSpheres.MorelSpecializationSections
import AtlasOfSpheres.MilnorComparison

/-!
# Morel's unramified sheaf on all morphisms of smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Lemma 1.12 (*`𝔸¹`-algebraic topology over a field*, manuscript, pp. 26–29) over a perfect
field `k`: the unramified sheaf of an `UnramifiedDatum` on the smooth `k`-schemes with flat
morphisms (`UnramifiedTheory.sheaf`) extends to all morphisms.

* `UnramifiedDatum.value x : M(X) → M(κ(x))`, the value of a section at **any** point `x`: the
  restriction of its member at the generic point below `x` along a flag of smooth divisors of
  `Spec 𝒪_{X,x}` (`MorelRestriction.lean`).
* `UnramifiedDatum.smMap f : M(X) → M(Y)` for every morphism `f : Y → X` of smooth `k`-schemes:
  at a generic point `ζ` of `Y`, the value at `f ζ` mapped into `κ(ζ)`.
* `value_smMap`: `value y (f^* α) = f^*(value (f y) α)`, whence functoriality.
* **`UnramifiedDatum.sheafSm : AbSheaf k`** and
  **`restrictFlatSheafSmIso : AbSheaf.restrictFlat k (sheafSm) ≅ sheaf k`**.
* `value_eq_specializeAtPoint`: at a point whose local ring is a discrete valuation ring the value
  is the specialization `s_v` (the property by which Morel's Lemma 1.12 characterizes the sheaf).

**Where this differs from the manuscript.** Morel defines `s(i)` for a closed immersion by gluing
flags over an open covering (p. 28) and `s(f) = s(Γ_f) ∘ s(pr)` through the graph. Here both are
given at the generic points of the source, so nothing has to be glued and the schemes need not be
separated; the graph is used for local rings only (`MorelPullback.lean`). This reorganization is
ours. `SmSite` has all smooth `k`-schemes, not only Morel's separated ones of finite type. The
uniqueness in Lemma 1.12 is not formalized.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### The local rings of a smooth scheme over a field -/

section Stalk

variable {k : Type u} [Field k] (X : SmSite (Spec (CommRingCat.of k))) (x : X.left)

/-- The structure map of a smooth `k`-scheme, with target `Spec k`. -/
def SmSite.toBase : X.left ⟶ Spec (CommRingCat.of k) := X.hom

instance : Smooth (SmSite.toBase X) := X.prop

/-- The structure map `k → 𝒪_{X,x}`. -/
def stalkStructureMap : CommRingCat.of k ⟶ X.left.presheaf.stalk x :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ (SmSite.toBase X).appTop ≫ X.left.presheaf.germ ⊤ x trivial

instance stalkAlgebra : Algebra k (X.left.presheaf.stalk x) :=
  (stalkStructureMap X x).hom.toAlgebra

theorem algebraMap_stalk_eq :
    algebraMap k (X.left.presheaf.stalk x) = (stalkStructureMap X x).hom :=
  rfl

instance : IsRegularLocalRing (X.left.presheaf.stalk x) :=
  TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (SmSite.toBase X) x

set_option backward.isDefEq.respectTransparency.types false in
instance : Algebra.EssFiniteType k (X.left.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hfin : RingHom.FiniteType ((SmSite.toBase X).appLE ⊤ U le_top).hom :=
    (SmSite.toBase X).finiteType_appLE (isAffineOpen_top _) hU le_top
  let := X.left.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.left.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have hloc : (algebraMap Γ(X.left, U) (X.left.presheaf.stalk x)).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.2 (Algebra.EssFiniteType.of_isLocalization
      (X.left.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  have h : (stalkStructureMap X x).hom =
      (algebraMap Γ(X.left, U) (X.left.presheaf.stalk x)).comp
        (((SmSite.toBase X).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom) := by
    have : stalkStructureMap X x = (Scheme.ΓSpecIso (.of k)).inv ≫
        (SmSite.toBase X).appLE ⊤ U le_top ≫ X.left.presheaf.germ U x hxU := by
      rw [stalkStructureMap, Scheme.Hom.appLE, Category.assoc]
      congr 2
      exact (X.left.presheaf.germ_res (homOfLE le_top) x hxU).symm
    rw [this]
    rfl
  refine RingHom.essFiniteType_algebraMap.1 ?_
  rw [algebraMap_stalk_eq, h]
  refine RingHom.EssFiniteType.comp ?_ hloc
  refine RingHom.FiniteType.essFiniteType ?_
  exact hfin.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)

/-- The structure maps commute with the morphisms of `Sm/k`. -/
theorem stalkStructureMap_stalkMap {Y : SmSite (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    (y : Y.left) :
    stalkStructureMap X (f.left y) ≫ f.left.stalkMap y = stalkStructureMap Y y := by
  have h : (SmSite.toBase X).appTop ≫ f.left.appTop = (SmSite.toBase Y).appTop := by
    rw [← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (MorphismProperty.Over.w f)
  rw [stalkStructureMap, stalkStructureMap, ← h, Category.assoc, Category.assoc,
    Category.assoc]
  congr 2
  exact Scheme.Hom.germ_stalkMap f.left ⊤ y trivial

/-- The map of a morphism of `Sm/k` on local rings, as a map of `k`-algebras. -/
def stalkAlgHom {Y : SmSite (Spec (CommRingCat.of k))} (f : Y ⟶ X) (y : Y.left) :
    X.left.presheaf.stalk (f.left y) →ₐ[k] Y.left.presheaf.stalk y where
  __ := (f.left.stalkMap y).hom
  commutes' c := by
    change (stalkStructureMap X (f.left y) ≫ f.left.stalkMap y).hom c =
      (stalkStructureMap Y y).hom c
    rw [stalkStructureMap_stalkMap]

instance {Y : SmSite (Spec (CommRingCat.of k))} (f : Y ⟶ X) (y : Y.left) :
    IsLocalHom (stalkAlgHom X f y) :=
  ⟨fun a h ↦ isUnit_of_map_unit (f.left.stalkMap y).hom a h⟩

/-! ### The generic point below a point -/

/-- Below every point there is a generic point of a component. -/
theorem exists_minimalPoint_specializes : ∃ η : MinimalPoint X.left, (η : X.left) ⤳ x := by
  obtain ⟨η, hη, h, -⟩ := exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq
    (X := X.left) (x := x) ⊥
  refine ⟨⟨η, hη.trans ?_⟩, h⟩
  exact Ideal.height_bot

/-- The generic point below `x`. -/
def genericBelow : MinimalPoint X.left :=
  (exists_minimalPoint_specializes X x).choose

theorem genericBelow_specializes : (genericBelow X x : X.left) ⤳ x :=
  (exists_minimalPoint_specializes X x).choose_spec

variable {X x}

/-- The prime of `𝒪_{X,x}` of a generization of `x`. -/
abbrev generizationPrime {y : X.left} (h : y ⤳ x) : Ideal (X.left.presheaf.stalk x) :=
  (maximalIdeal (X.left.presheaf.stalk y)).comap (X.left.presheaf.stalkSpecializes h).hom

/-- The prime of a generic point is zero. -/
theorem generizationPrime_eq_bot {η : X.left} (hη : Order.coheight η = 0) (h : η ⤳ x) :
    generizationPrime h = ⊥ := by
  let := (X.left.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  have h0 : (generizationPrime h).height = 0 := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height (generizationPrime h)
      (X.left.presheaf.stalk η)
    rw [ringKrullDim_stalk_eq_coheight, hη] at h1
    exact_mod_cast h1.symm
  have := Ideal.height_eq_zero_iff.1 h0
  rwa [IsDomain.minimalPrimes_eq_singleton_bot] at this

/-- There is only one generic point below a point. -/
theorem minimalPoint_eq_of_specializes (η η' : MinimalPoint X.left) (h : (η : X.left) ⤳ x)
    (h' : (η' : X.left) ⤳ x) : η = η' := by
  have key : ∀ (a b : MinimalPoint X.left) (ha : (a : X.left) ⤳ x) (hb : (b : X.left) ⤳ x),
      (a : X.left) ⤳ (b : X.left) := fun a b ha hb ↦
    specializes_of_comap_stalkSpecializes_maximalIdeal_le ha hb
      (le_of_eq_of_le (generizationPrime_eq_bot a.2 ha) bot_le)
  exact Subtype.ext ((key η η' h h').antisymm (key η' η h' h)).eq

theorem genericBelow_eq {η : MinimalPoint X.left} (h : (η : X.left) ⤳ x) : genericBelow X x = η :=
  minimalPoint_eq_of_specializes _ _ (genericBelow_specializes X x) h

/-- The residue field of the generic point below `x` is the fraction field of `𝒪_{X,x}`. -/
theorem isFractionRing_residueField_of_coheight_eq_zero {η : X.left} (hη : Order.coheight η = 0)
    (h : η ⤳ x) :
    letI := (generizationHom h).toAlgebra
    IsFractionRing (X.left.presheaf.stalk x) (X.left.residueField η) := by
  let := (X.left.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  have hp : generizationPrime h = ⊥ := generizationPrime_eq_bot hη h
  have hfrac : IsFractionRing (X.left.presheaf.stalk x) (X.left.presheaf.stalk η) := by
    have hle : (generizationPrime h).primeCompl = nonZeroDivisors (X.left.presheaf.stalk x) := by
      ext a
      change a ∉ generizationPrime h ↔ _
      rw [hp, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    change IsLocalization (nonZeroDivisors (X.left.presheaf.stalk x)) (X.left.presheaf.stalk η)
    rw [← hle]
    exact this
  have hF : IsField (X.left.presheaf.stalk η) :=
    (IsFractionRing.toField (X.left.presheaf.stalk x)).toIsField
  have hres : Function.Bijective (X.left.residue η).hom := by
    refine ⟨?_, X.left.residue_surjective η⟩
    let := hF.toField
    exact (X.left.residue η).hom.injective
  let := (generizationHom h).toAlgebra
  let e : X.left.presheaf.stalk η ≃ₐ[X.left.presheaf.stalk x] X.left.residueField η :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective _ hres) fun _ ↦ rfl
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (X.left.presheaf.stalk x)) e

/-- **A point of codimension one of `𝒪_{X,x}` is a point of `X`** below the generic point, with
the same valuation. -/
theorem exists_isDVRPoint_valuation {η : X.left} (hη : Order.coheight η = 0) (h : η ⤳ x)
    [Algebra (X.left.presheaf.stalk x) (X.left.residueField η)]
    [IsFractionRing (X.left.presheaf.stalk x) (X.left.residueField η)]
    (halg : algebraMap (X.left.presheaf.stalk x) (X.left.residueField η) = generizationHom h)
    (z : HeightOnePoint (X.left.presheaf.stalk x)) :
    ∃ (y : X.left) (hy : IsDVRPoint X.left y) (h' : η ⤳ y) (hne : η ≠ y),
      generizationValuation hy h' hne = z.valuation (X.left.residueField η) := by
  obtain ⟨y, hcoh, hyx, hp⟩ := exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq
    (X := X.left) (x := x) z.asIdeal
  rw [z.height_asIdeal] at hcoh
  have hy : IsDVRPoint X.left y := ⟨inferInstance,
    IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr (by
      rw [ringKrullDim_stalk_eq_coheight, hcoh]
      rfl)⟩
  have h' : η ⤳ y := specializes_of_comap_stalkSpecializes_maximalIdeal_le h hyx
    (le_of_eq_of_le (generizationPrime_eq_bot hη h) bot_le)
  have hne : η ≠ y := fun e ↦ by
    rw [e, hcoh] at hη
    exact one_ne_zero hη
  refine ⟨y, hy, h', hne, ?_⟩
  obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one hy h' hne
  have hcomp (a : X.left.presheaf.stalk x) : generizationHom h a =
      generizationHom h' (X.left.presheaf.stalkSpecializes hyx a) := by
    have e : X.left.presheaf.stalkSpecializes h =
        X.left.presheaf.stalkSpecializes hyx ≫ X.left.presheaf.stalkSpecializes h' :=
      (X.left.presheaf.stalkSpecializes_comp h' hyx).symm
    change (X.left.presheaf.stalkSpecializes h ≫ X.left.residue η).hom a = _
    rw [e]
    rfl
  refine z.eq_valuation _ _ (fun a ↦ ?_) (fun a ↦ ?_) t ht
  · rw [halg, hcomp]
    exact (generizationValuation_le_one_iff hy h' hne _).2 ⟨_, rfl⟩
  · rw [halg, hcomp, generizationValuation_lt_one_iff, ← hp]
    exact Iff.rfl

end Stalk

/-- Restricting along two paths of a commutative square gives the same. -/
theorem comp_map_op_eq_of_comm {C D : Type*} [Category C] [Category D] (P : Cᵒᵖ ⥤ D)
    {X Z U W : C} {E : D} (t : E ⟶ P.obj (op X)) {a : W ⟶ Z} {g : Z ⟶ X} {b : W ⟶ U}
    {p : U ⟶ X} (h : a ≫ g = b ≫ p) :
    (t ≫ P.map g.op) ≫ P.map a.op = (t ≫ P.map p.op) ≫ P.map b.op := by
  rw [Category.assoc, Category.assoc, ← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, h]

/-! ### The value of a section at a point -/

namespace UnramifiedDatum

variable {k : Type u} [Field k] (S : UnramifiedDatum k)

section Value

variable {X : SmSite (Spec (CommRingCat.of k))}

/-- The member of a section at a generic point is unramified on the local ring of every point
below. -/
theorem sections_mem_unramifiedOn (α : S.sections X.left) {x : X.left}
    (η : MinimalPoint X.left) (h : (η : X.left) ⤳ x)
    [Algebra (X.left.presheaf.stalk x) (X.left.residueField η)]
    [IsFractionRing (X.left.presheaf.stalk x) (X.left.residueField η)]
    (halg : algebraMap (X.left.presheaf.stalk x) (X.left.residueField η) = generizationHom h) :
    α.1 η ∈ S.unramifiedOn (X.left.presheaf.stalk x) (X.left.residueField η) := by
  refine (S.mem_unramifiedOn_iff _).2 fun z ↦ ?_
  obtain ⟨y, hy, h', hne, hv⟩ := exists_isDVRPoint_valuation η.2 h halg z
  exact hv ▸ α.2 η y hy h' hne

variable [PerfectField k]

/-- **The value of a section at any point**, computed with a generic point below it: the
restriction along a flag of smooth divisors of the local ring. -/
def valueFrom (x : X.left) (η : MinimalPoint X.left) (h : (η : X.left) ⤳ x) :
    S.sections X.left →+ S.obj (X.left.residueField x) :=
  letI := (generizationHom h).toAlgebra
  haveI := isFractionRing_residueField_of_coheight_eq_zero η.2 h
  (S.restrictAlong (X.left.residue x).hom (X.left.residue_surjective x)
    (X.left.residueField η) (X.left.residueField x)).comp
    (((Pi.evalAddMonoidHom (fun ζ : MinimalPoint X.left ↦ S.obj (X.left.residueField ζ))
      η).comp (S.sections X.left).subtype).codRestrict _ fun α ↦
        S.sections_mem_unramifiedOn α η h rfl)

/-- **The value of a section at a point.** -/
def value (x : X.left) : S.sections X.left →+ S.obj (X.left.residueField x) :=
  S.valueFrom x (genericBelow X x) (genericBelow_specializes X x)

theorem value_eq_valueFrom (x : X.left) (η : MinimalPoint X.left) (h : (η : X.left) ⤳ x) :
    S.value x = S.valueFrom x η h := by
  obtain rfl := genericBelow_eq h
  rfl

/-- At a generic point the value is the member of the family. -/
theorem value_minimalPoint (η : MinimalPoint X.left) (α : S.sections X.left) :
    S.value (η : X.left) α = α.1 η := by
  rw [S.value_eq_valueFrom (η : X.left) η (specializes_refl _)]
  let := (generizationHom (specializes_refl (η : X.left))).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero η.2
    (specializes_refl (η : X.left))
  have e : generizationHom (specializes_refl (η : X.left)) = (X.left.residue η).hom := by
    refine congrArg CommRingCat.Hom.hom (?_ : _ ≫ _ = _)
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact Category.id_comp _
  have hinj : Function.Injective (X.left.residue (η : X.left)).hom := by
    rw [← e]
    exact IsFractionRing.injective (X.left.presheaf.stalk (η : X.left))
      (X.left.residueField η)
  refine (S.restrictAlong_of_injective _ (X.left.residue_surjective η) _ _ hinj
    (RingHom.id _) (fun a ↦ DFunLike.congr_fun e a) _).trans ?_
  exact S.toUnramifiedTheory.map_id_apply _

/-- At a point of codimension zero the value is the member there. -/
theorem value_of_coheight_eq_zero {x : X.left} (hx : Order.coheight x = 0)
    (α : S.sections X.left) : S.value x α = α.1 ⟨x, hx⟩ :=
  S.value_minimalPoint ⟨x, hx⟩ α

set_option backward.isDefEq.respectTransparency.types false in
/-- **At a point with a discrete valuation ring the value is the specialization** `s_v`, the
property by which Morel's Lemma 1.12 characterizes the restriction. -/
theorem value_eq_specializeAtPoint {x : X.left} (hx : IsDVRPoint X.left x)
    (α : S.sections X.left) : S.value x α = S.specializeAtPoint x hx α := by
  set η := genericBelow X x
  have h : (η : X.left) ⤳ x := genericBelow_specializes X x
  have hne : (η : X.left) ≠ x := fun e ↦ hx.coheight_ne_zero (e ▸ η.2)
  rw [S.value_eq_valueFrom x η h, S.specializeAtPoint_apply hx η h hne]
  let := (generizationHom h).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero η.2 h
  have := hx.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.left.presheaf.stalk x)
  have hker : RingHom.ker (X.left.residue x).hom = Ideal.span {π} := by
    refine (?_ : _ = maximalIdeal _).trans hπ.maximalIdeal_eq
    exact IsLocalRing.ker_residue
  let : Field (X.left.residueField x) := inferInstance
  let : Algebra k (X.left.residueField x) :=
    ((X.left.residue x).hom.comp (algebraMap k (X.left.presheaf.stalk x))).toAlgebra
  have : IsScalarTower k (X.left.presheaf.stalk x) (X.left.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType k (X.left.residueField x) :=
    Algebra.EssFiniteType.of_surjective
      (IsScalarTower.toAlgHom k (X.left.presheaf.stalk x) (X.left.residueField x))
      (X.left.residue_surjective x)
  let αO : S.unramifiedOn (X.left.presheaf.stalk x) (X.left.residueField η) :=
    ⟨α.1 η, S.sections_mem_unramifiedOn α η h rfl⟩
  have key := S.restrictAlong_comp_step (X.left.residueField η) (X.left.residueField x)
    (X.left.residueField x) (X.left.residue x).hom (X.left.residue_surjective x) hker
    hπ.ne_zero (RingHom.id _) Function.surjective_id αO
  change S.restrictAlong (X.left.residue x).hom (X.left.residue_surjective x)
    (X.left.residueField η) (X.left.residueField x) αO = _
  change S.restrictAlong (X.left.residue x).hom (X.left.residue_surjective x)
    (X.left.residueField η) (X.left.residueField x) αO = _ at key
  rw [key, S.restrictAlong_of_injective (RingHom.id _) Function.surjective_id
    (X.left.residueField x) (X.left.residueField x) Function.injective_id (RingHom.id _)
    (fun _ ↦ rfl), S.toUnramifiedTheory.map_id_apply, S.coe_step]
  set y := divisorPoint (X.left.residue x).hom hker hπ.ne_zero
  have hval : y.valuation (X.left.residueField η) = generizationValuation hx h hne := by
    obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one hx h hne
    refine (y.eq_valuation _ _ (fun a ↦ ?_) (fun a ↦ ?_) t ht).symm
    · exact (generizationValuation_le_one_iff hx h hne _).2 ⟨a, rfl⟩
    · change generizationValuation hx h hne (generizationHom h a) < 1 ↔
        a ∈ RingHom.ker (X.left.residue x).hom
      rw [generizationValuation_lt_one_iff, hker, ← hπ.maximalIdeal_eq]
      exact Iff.rfl
  refine S.specializeTo_congr _ _ (y.reduction _ _ _) _ hval _
    (SpecializationTheory.pointReduction hx h hne)
    (fun a b hab ↦ ?_) _ _
  obtain ⟨c, rfl⟩ := (stalkToValuationSubring_bijective hx h hne).2 b
  rw [SpecializationTheory.pointReduction_stalk]
  exact (congrArg _ (Subtype.ext hab)).trans (y.reduction_algebraMap _ _ _ c)

/-! ### The restriction along any morphism -/

variable {Y : SmSite (Spec (CommRingCat.of k))} (f : Y ⟶ X)

/-- The family of `f^* α`: at a generic point `ζ`, the value of `α` at `f ζ`, mapped into
`κ(ζ)`. -/
def smFamily : S.sections X.left →+
    ∀ ζ : MinimalPoint Y.left, S.obj (Y.left.residueField ζ) :=
  AddMonoidHom.pi fun ζ ↦
    (S.map (f.left.residueFieldMap ζ).hom).comp (S.value (f.left ζ))

/-- **The member of `f^* α` at the generic point below `y` is the pullback of `α` along the map of
local rings** at `y`. -/
theorem smFamily_eq_pullback (y : Y.left) (ζ : MinimalPoint Y.left) (h : (ζ : Y.left) ⤳ y)
    [Algebra (Y.left.presheaf.stalk y) (Y.left.residueField ζ)]
    [IsFractionRing (Y.left.presheaf.stalk y) (Y.left.residueField ζ)]
    (hB : algebraMap (Y.left.presheaf.stalk y) (Y.left.residueField ζ) = generizationHom h)
    (η : MinimalPoint X.left) (hη : (η : X.left) ⤳ f.left y)
    [Algebra (X.left.presheaf.stalk (f.left y)) (X.left.residueField η)]
    [IsFractionRing (X.left.presheaf.stalk (f.left y)) (X.left.residueField η)]
    (hA : algebraMap (X.left.presheaf.stalk (f.left y)) (X.left.residueField η) =
      generizationHom hη) (α : S.sections X.left) :
    S.smFamily f α ζ = S.pullback (stalkAlgHom X f y) (X.left.residueField η)
      (Y.left.residueField ζ) ⟨α.1 η, S.sections_mem_unramifiedOn α η hη hA⟩ := by
  have hξx : (f.left ζ) ⤳ (f.left y) := f.left.base.hom.map_specializes h
  have hηξ : (η : X.left) ⤳ (f.left ζ) := by
    have hgen := genericBelow_specializes X (f.left ζ)
    rw [← minimalPoint_eq_of_specializes _ η (hgen.trans hξx) hη]
    exact hgen
  -- the local ring at `f ζ` is the localization of the one at `f y`
  let := (X.left.presheaf.stalkSpecializes hξx).hom.toAlgebra
  have := isLocalization_stalkSpecializes hξx
  let := (generizationHom hηξ).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero η.2 hηξ
  have : IsScalarTower (X.left.presheaf.stalk (f.left y)) (X.left.presheaf.stalk (f.left ζ))
      (X.left.residueField η) := by
    refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
    rw [hA]
    have e : X.left.presheaf.stalkSpecializes hη =
        X.left.presheaf.stalkSpecializes hξx ≫ X.left.presheaf.stalkSpecializes hηξ :=
      (X.left.presheaf.stalkSpecializes_comp hηξ hξx).symm
    change (X.left.presheaf.stalkSpecializes hη ≫ X.left.residue η).hom a = _
    rw [e]
    rfl
  -- the map of local rings at `y` and the generic point
  have hB' (a : X.left.presheaf.stalk (f.left y)) :
      algebraMap (Y.left.presheaf.stalk y) (Y.left.residueField ζ) (stalkAlgHom X f y a) =
        (f.left.residueFieldMap ζ).hom (generizationHom hξx a) := by
    rw [hB]
    exact (residueFieldMap_generizationHom f.left h a).symm
  have hker : ∀ a, a ∈ generizationPrime hξx ↔ stalkAlgHom X f y a = 0 := fun a ↦ by
    rw [← map_eq_zero_iff _ (IsFractionRing.injective (Y.left.presheaf.stalk y)
      (Y.left.residueField ζ)), hB', map_eq_zero_iff _ (f.left.residueFieldMap ζ).hom.injective]
    exact (IsLocalRing.residue_eq_zero_iff _).symm
  have : (generizationPrime hξx).IsPrime := Ideal.IsPrime.comap _
  have e := S.pullback_eq_map_restrictAlong (stalkAlgHom X f y) (X.left.residueField η)
    (Y.left.residueField ζ) (generizationPrime hξx) hker (A' := X.left.presheaf.stalk (f.left ζ))
    (X.left.residue (f.left ζ)).hom (X.left.residue_surjective (f.left ζ))
    (f.left.residueFieldMap ζ).hom
    (fun a ↦ (hB' a).symm)
    ⟨α.1 η, S.sections_mem_unramifiedOn α η hη hA⟩
    ⟨α.1 η, S.sections_mem_unramifiedOn α η hηξ rfl⟩ rfl
  rw [e]
  change S.map (f.left.residueFieldMap ζ).hom (S.value (f.left ζ) α) = _
  rw [S.value_eq_valueFrom (f.left ζ) η hηξ]
  rfl

/-- The family of `f^* α` is a section. -/
theorem smFamily_mem (α : S.sections X.left) : S.smFamily f α ∈ S.sections Y.left := by
  intro ζ y hy h hne
  let := (generizationHom h).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero ζ.2 h
  have hη := genericBelow_specializes X (f.left y)
  let := (generizationHom hη).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero (genericBelow X (f.left y)).2 hη
  rw [S.smFamily_eq_pullback f y ζ h rfl _ hη rfl]
  have := hy.isDiscreteValuationRing
  let z : HeightOnePoint (Y.left.presheaf.stalk y) := HeightOnePoint.closed _
  have hval : generizationValuation hy h hne = z.valuation (Y.left.residueField ζ) := by
    obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one hy h hne
    refine z.eq_valuation _ _ (fun a ↦ ?_) (fun a ↦ ?_) t ht
    · exact (generizationValuation_le_one_iff hy h hne _).2 ⟨a, rfl⟩
    · exact generizationValuation_lt_one_iff hy h hne a
  rw [hval]
  exact (S.mem_unramifiedOn_iff _).1 (S.pullback_mem _ _ _ _) z

/-- **The restriction of sections along any morphism of smooth `k`-schemes** (Morel's `s(f)`). -/
def smMap : S.sections X.left →+ S.sections Y.left :=
  (S.smFamily f).codRestrict _ (S.smFamily_mem f)

theorem smMap_apply (α : S.sections X.left) (ζ : MinimalPoint Y.left) :
    (S.smMap f α).1 ζ = S.map (f.left.residueFieldMap ζ).hom (S.value (f.left ζ) α) :=
  rfl

/-- **The value of `f^* α` at `y` is the value of `α` at `f y`**, mapped into `κ(y)`. -/
theorem value_smMap (y : Y.left) (α : S.sections X.left) :
    S.value y (S.smMap f α) = S.map (f.left.residueFieldMap y).hom (S.value (f.left y) α) := by
  set ζ := genericBelow Y y
  have h : (ζ : Y.left) ⤳ y := genericBelow_specializes Y y
  have hη := genericBelow_specializes X (f.left y)
  set η := genericBelow X (f.left y)
  let := (generizationHom h).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero ζ.2 h
  let := (generizationHom hη).toAlgebra
  have := isFractionRing_residueField_of_coheight_eq_zero η.2 hη
  let αA : S.unramifiedOn (X.left.presheaf.stalk (f.left y)) (X.left.residueField η) :=
    ⟨α.1 η, S.sections_mem_unramifiedOn α η hη rfl⟩
  have e : (S.smMap f α).1 ζ = S.pullback (stalkAlgHom X f y) (X.left.residueField η)
      (Y.left.residueField ζ) αA :=
    S.smFamily_eq_pullback f y ζ h rfl η hη rfl α
  have key := S.restrictAlong_pullback (stalkAlgHom X f y) (X.left.residueField η)
    (Y.left.residueField ζ) (X.left.residue (f.left y)).hom
    (X.left.residue_surjective _) (Y.left.residue y).hom (Y.left.residue_surjective y)
    (f.left.residueFieldMap y).hom (fun a ↦ ?_) αA
  · rw [S.value_eq_valueFrom y ζ h, S.value_eq_valueFrom (f.left y) η hη]
    refine Eq.trans ?_ key
    exact congrArg (S.restrictAlong (Y.left.residue y).hom (Y.left.residue_surjective y)
      (Y.left.residueField ζ) (Y.left.residueField y)) (Subtype.ext e)
  · exact congr($(Scheme.residue_residueFieldMap f.left y).hom a).symm

theorem smMap_id (α : S.sections X.left) : S.smMap (𝟙 X) α = α := by
  refine Subtype.ext (funext fun ζ ↦ ?_)
  rw [S.smMap_apply]
  change S.map ((𝟙 X.left : X.left ⟶ X.left).residueFieldMap ζ).hom
    (S.value (ζ : X.left) α) = α.1 ζ
  rw [Scheme.residueFieldMap_id, S.value_minimalPoint]
  exact S.toUnramifiedTheory.map_id_apply _

theorem smMap_comp {Z : SmSite (Spec (CommRingCat.of k))} (g : Z ⟶ Y) (α : S.sections X.left) :
    S.smMap (g ≫ f) α = S.smMap g (S.smMap f α) := by
  refine Subtype.ext (funext fun ζ ↦ ?_)
  rw [S.smMap_apply, S.smMap_apply, S.value_smMap, S.toUnramifiedTheory.map_map]
  change S.map ((g.left ≫ f.left).residueFieldMap ζ).hom
    (S.value (f.left (g.left ζ)) α) = _
  rw [Scheme.residueFieldMap_comp]
  rfl

/-- Along a flat morphism it is the restriction of `UnramifiedSheaf.lean`. -/
theorem smMap_eq_sectionsMap (hf : KeepsCodimLEOnePoints f.left) (α : S.sections X.left) :
    S.smMap f α = S.sectionsMap f.left hf α := by
  refine Subtype.ext (funext fun ζ ↦ ?_)
  rw [S.smMap_apply, S.value_of_coheight_eq_zero (hf.minimal ζ ζ.2)]
  rfl

/-! ### The sheaf -/

/-- **The presheaf of unramified sections** on the smooth `k`-schemes with all morphisms. -/
def smPresheaf : (SmSite (Spec (CommRingCat.of k)))ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (S.sections X.unop.left)
  map f := AddCommGrpCat.ofHom (S.smMap f.unop)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact S.smMap_id α
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact S.smMap_comp f.unop g.unop α

/-- On the flat morphisms it is the presheaf of `UnramifiedSheaf.lean`. -/
def flatPresheafIso : (flatToSm (Spec (CommRingCat.of k))).op ⋙ S.smPresheaf ≅ S.presheaf k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)
    exact S.smMap_eq_sectionsMap ((flatToSm _).map f.unop)
      (SmFlat.keepsCodimLEOnePoints k f.unop) α

/-- On the flat morphisms it is a Nisnevich sheaf. -/
private theorem isSheaf_flat_smPresheaf :
    Presheaf.IsSheaf (smFlatNisnevichTopology (Spec (CommRingCat.of k)))
      ((flatToSm (Spec (CommRingCat.of k))).op ⋙ S.smPresheaf) :=
  (Presheaf.isSheaf_of_iso_iff S.flatPresheafIso).2 (S.isSheaf_presheaf k)

set_option backward.isDefEq.respectTransparency.types false in
omit [PerfectField k] in
/-- A covering sieve contains a Nisnevich covering family of flat morphisms. -/
private theorem exists_covering_family {X : SmSite (Spec (CommRingCat.of k))} {T : Sieve X}
    (hT : T ∈ smNisnevichTopology (Spec (CommRingCat.of k)) X) :
    ∃ (ι : Type (u + 1)) (V : ι → SmFlat (Spec (CommRingCat.of k)))
      (π : ∀ i, (flatToSm _).obj (V i) ⟶ X),
      (∀ i, T (π i)) ∧ IsNisnevichCovering fun i ↦ (π i).left := by
  rw [smNisnevichTopology, Functor.mem_restrictedTopology_iff,
    GrothendieckTopology.mem_over_iff, mem_nisnevichTopology_iff] at hT
  obtain ⟨R, hR, hRT⟩ := hT
  obtain ⟨ι, U, g, rfl⟩ := R.exists_eq_ofArrows
  rw [ofArrows_mem_nisnevichPrecoverage_iff] at hR
  change ∀ i, U i ⟶ X.left at g
  have hE : ∀ i, Etale (g i) := hR.etale
  have hX : Smooth X.hom := X.prop
  let V (i : ι) : SmFlat (Spec (CommRingCat.of k)) :=
    MorphismProperty.Over.mk @Flat (g i ≫ X.hom) (inferInstanceAs (Smooth (g i ≫ X.hom)))
  let π (i : ι) : (flatToSm _).obj (V i) ⟶ X := MorphismProperty.Over.homMk (g i) rfl
  refine ⟨ι, V, π, fun i ↦ ?_, hR⟩
  have h := hRT _ _ (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at h
  obtain ⟨Z, h, l, hh, fac⟩ := h
  let l' : (flatToSm _).obj (V i) ⟶ Z := MorphismProperty.Over.homMk l.left (Over.w l)
  have e : π i = l' ≫ h := by
    ext
    exact congrArg (·.left) fac
  rw [e]
  exact T.downward_closed hh l'

set_option backward.isDefEq.respectTransparency.types false in
/-- Sections over `Z` agree if they agree on what lies over a Nisnevich covering of `X`, for
`Z ⟶ X`: the pullbacks of the covering are flat over `Z`. -/
private theorem smPresheaf_hom_ext {E : AddCommGrpCat.{u}} {X Z : SmSite (Spec (CommRingCat.of k))}
    {ι : Type (u + 1)} {V : ι → SmSite (Spec (CommRingCat.of k))} {π : ∀ i, V i ⟶ X}
    (hπ : IsNisnevichCovering fun i ↦ (π i).left) (g : Z ⟶ X)
    {t₁ t₂ : E ⟶ S.smPresheaf.obj (op Z)}
    (h : ∀ (i : ι) (W : SmSite (Spec (CommRingCat.of k))) (a : W ⟶ Z) (b : W ⟶ V i),
      a ≫ g = b ≫ π i → t₁ ≫ S.smPresheaf.map a.op = t₂ ≫ S.smPresheaf.map a.op) :
    t₁ = t₂ := by
  have hE : ∀ i, Etale (π i).left := hπ.etale
  have hZ : Smooth Z.hom := Z.prop
  let Z' : SmFlat (Spec (CommRingCat.of k)) := MorphismProperty.Over.mk @Flat Z.hom Z.prop
  let W (i : ι) : SmFlat (Spec (CommRingCat.of k)) :=
    MorphismProperty.Over.mk @Flat (pullback.fst g.left (π i).left ≫ Z.hom)
      (inferInstanceAs (Smooth (pullback.fst g.left (π i).left ≫ Z.hom)))
  let a (i : ι) : W i ⟶ Z' := MorphismProperty.Over.homMk (pullback.fst g.left (π i).left) rfl
    (inferInstanceAs (Flat (pullback.fst g.left (π i).left)))
  have hcov : IsNisnevichCovering fun i ↦ (a i).left :=
    hπ.of_isPullback g.left (fun i ↦ pullback.fst g.left (π i).left)
      (fun i ↦ pullback.snd g.left (π i).left) fun i ↦ IsPullback.of_hasPullback g.left (π i).left
  have hsheaf := S.isSheaf_flat_smPresheaf E
  rw [smFlatNisnevichTopology, Presieve.isSheaf_coverage] at hsheaf
  refine (hsheaf (Presieve.ofArrows W a) ⟨ι, W, a, rfl, hcov⟩).isSeparatedFor.ext ?_
  rintro _ _ ⟨i⟩
  have w : pullback.snd g.left (π i).left ≫ (V i).hom =
      pullback.fst g.left (π i).left ≫ Z.hom := by
    rw [← MorphismProperty.Over.w g, ← MorphismProperty.Over.w (π i), pullback.condition_assoc]
  let b : (flatToSm _).obj (W i) ⟶ V i :=
    MorphismProperty.Over.homMk (pullback.snd g.left (π i).left) w
  exact h i _ ((flatToSm _).map (a i)) b (by
    ext
    exact pullback.condition)

set_option backward.isDefEq.respectTransparency.types false in
/-- **The presheaf on all morphisms is a Nisnevich sheaf**: the members of a Nisnevich covering
are étale, so the sheaf condition is that of the flat presheaf. -/
theorem isSheaf_smPresheaf :
    Presheaf.IsSheaf (smNisnevichTopology (Spec (CommRingCat.of k))) S.smPresheaf := by
  intro E X T hT x hx
  obtain ⟨ι, V, π, hπ, hcov⟩ := exists_covering_family hT
  -- glue on the covering family, in the flat site
  have hE : ∀ i, Etale (π i).left := hcov.etale
  let X' : SmFlat (Spec (CommRingCat.of k)) := MorphismProperty.Over.mk @Flat X.hom X.prop
  let π' (i : ι) : V i ⟶ X' := MorphismProperty.Over.homMk (π i).left
    (MorphismProperty.Over.w (π i)) (inferInstanceAs (Flat (π i).left))
  have hsheaf := S.isSheaf_flat_smPresheaf E
  rw [smFlatNisnevichTopology, Presieve.isSheaf_coverage] at hsheaf
  have h1 := hsheaf (Presieve.ofArrows V π') ⟨ι, V, π', rfl, hcov⟩
  rw [Presieve.isSheafFor_arrows_iff] at h1
  obtain ⟨t, ht, -⟩ := h1 (fun i ↦ x (π i) (hπ i)) fun i j Z a b hab ↦
    hx ((flatToSm _).map a) ((flatToSm _).map b) (hπ i) (hπ j)
      (congrArg (flatToSm _).map hab)
  have hti (i) : t ≫ S.smPresheaf.map (π i).op = x (π i) (hπ i) := ht i
  refine ⟨t, fun Z g hg ↦ S.smPresheaf_hom_ext hcov g fun i W a b hab ↦ ?_, fun t' ht' ↦
    S.smPresheaf_hom_ext hcov (𝟙 X) fun i W a b hab ↦ ?_⟩
  · refine Eq.trans ?_ (hx b a (hπ i) hg hab.symm)
    rw [← hti]
    exact comp_map_op_eq_of_comm S.smPresheaf t hab
  · have h2 : t' ≫ S.smPresheaf.map (π i).op = t ≫ S.smPresheaf.map (π i).op :=
      (ht' _ (hπ i)).trans (hti i).symm
    obtain rfl : a = b ≫ π i := by rwa [Category.comp_id] at hab
    rw [op_comp, S.smPresheaf.map_comp, reassoc_of% h2]
    rfl

/-- **Morel's unramified sheaf of an unramified datum on all morphisms** of smooth schemes over a
perfect field (Lemma 1.12). -/
def sheafSm : AbSheaf k :=
  ⟨S.smPresheaf, S.isSheaf_smPresheaf⟩

/-- **Its restriction to the flat morphisms is the unramified sheaf** of the theory. -/
def restrictFlatSheafSmIso : (AbSheaf.restrictFlat k).obj S.sheafSm ≅ S.sheaf k where
  hom := ObjectProperty.homMk S.flatPresheafIso.hom
  inv := ObjectProperty.homMk S.flatPresheafIso.inv
  hom_inv_id := by
    refine ObjectProperty.hom_ext _ ?_
    exact S.flatPresheafIso.hom_inv_id
  inv_hom_id := by
    refine ObjectProperty.hom_ext _ ?_
    exact S.flatPresheafIso.inv_hom_id

end Value

end UnramifiedDatum

end AtlasOfSpheres

end
