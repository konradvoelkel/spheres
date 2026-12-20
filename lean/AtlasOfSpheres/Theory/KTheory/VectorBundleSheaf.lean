import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Exact.Equivalence
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Properties
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import AtlasOfSpheres.Theory.KTheory.VectorBundleExact
import AtlasOfSpheres.Theory.MilnorWitt.MilnorSymbols
import AtlasOfSpheres.Theory.Motivic.SmFtSite

/-!
# Vector bundles are essentially small, and the Nisnevich sheaves of their K-groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `essentiallySmall_vectorBundles`: the finite locally free `𝒪_X`-modules of a scheme form an
  essentially `u`-small category. A bundle is trivial on an open neighbourhood `U x` of every point,
  so it is a subobject of the product over the points of the pushforwards of the free modules
  `𝒪_{U x}^{n x}`; there is a small set of choices of `(U, n)`, and `X.Modules` is well-powered.
* Hence the homotopy groups of the classifying space of Quillen's category are `u`-small, and
  `vectorBundleKPresheaf n` is `X ↦ K_{n+1}(X)` with values in `AddCommGrpCat.{u}`.
* `vectorBundleKSheaf S n` is its Nisnevich sheaf on the smooth `S`-schemes, the sheaf
  `𝐊^Q_{n+1}` of Quillen K-theory.

Not here: the degree `0` (that `K_0` is abelian is not proved), and any computation of a section of
these sheaves.
-/

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory
open _root_.AlgebraicGeometry Opposite

namespace AtlasOfSpheres

universe u

-- As in `SmoothNisnevich.lean`: without it the category structure on `Sm/S` is not found.

/-! ## Essential smallness -/

/-- A bundle is free on an open neighbourhood of every point. -/
theorem exists_iso_free_near {X : Scheme.{u}} (M : X.Modules)
    (hM : Scheme.Modules.isFiniteLocallyFree X M) (x : X) :
    ∃ (U : X.Opens) (n : ℕ), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.free (ULift.{u} (Fin n))) := by
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover M).1 hM
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  obtain ⟨I, _, ⟨φ⟩⟩ := h𝒰 i
  let j := 𝒰.f i
  let e := j.isoOpensRange
  have hj : e.inv ≫ j = j.opensRange.ι := j.isoOpensRange_inv_comp
  refine ⟨j.opensRange, Nat.card I, ⟨y, hy⟩, ⟨?_⟩⟩
  have : (TopologicalSpace.Opens.map e.inv.base).IsEquivalence :=
    (TopologicalSpace.Opens.mapMapIso (asIso e.inv.base)).isEquivalence_functor
  exact (Scheme.Modules.pullbackCongr hj.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp e.inv j).symm.app M) ≪≫
    (Scheme.Modules.pullback e.inv).mapIso φ ≪≫
    SheafOfModules.pullbackObjFreeIso e.inv.toRingCatSheafHom I ≪≫
    (SheafOfModules.freeFunctor (R := j.opensRange.toScheme.ringCatSheaf)).mapIso
      (Equiv.toIso ((Finite.equivFin I).trans Equiv.ulift.symm))

/-- A choice of opens and ranks: the data of a trivialization of a bundle. -/
abbrev TrivializationData (X : Scheme.{u}) : Type u := (X → X.Opens) × (X → ℕ)

/-- The module into which every bundle with the trivialization data `d` embeds: the product of
the pushforwards of the free modules. -/
noncomputable def trivializationProduct {X : Scheme.{u}} (d : TrivializationData X) : X.Modules :=
  ∏ᶜ fun x : X ↦ (Scheme.Modules.pushforward (d.1 x).ι).obj
    (SheafOfModules.free (ULift.{u} (Fin (d.2 x))))

/-- A morphism of `𝒪_X`-modules which vanishes on the members of an open cover vanishes. -/
theorem eq_zero_of_pullback_eq_zero {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    (U : X → X.Opens) (hU : ∀ x, x ∈ U x)
    (hg : ∀ x, (Scheme.Modules.pullback (U x).ι).map g = 0) : g = 0 := by
  have hr : ∀ x, (Scheme.Modules.restrictFunctor (U x).ι).map g = 0 := fun x ↦ by
    have h := (Scheme.Modules.restrictFunctorIsoPullback (U x).ι).hom.naturality g
    rw [hg x, comp_zero] at h
    exact (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).hom.app N)).1
      (by rw [h, zero_comp])
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj N)
    (fun x : X ↦ (U x).ι ''ᵁ ((U x).ι ⁻¹ᵁ V)) V
    (fun x ↦ homOfLE ((U x).ι.image_preimage_le V)) (fun y hy ↦ ?_) _ _ fun x ↦ ?_
  · refine TopologicalSpace.Opens.mem_iSup.2 ⟨y, ⟨⟨y, hU y⟩, hy, rfl⟩⟩
  · have h0 : g.app ((U x).ι ''ᵁ ((U x).ι ⁻¹ᵁ V)) = 0 :=
      congr(($(hr x)).app ((U x).ι ⁻¹ᵁ V))
    have hle : (U x).ι ''ᵁ ((U x).ι ⁻¹ᵁ V) ≤ V := (U x).ι.image_preimage_le V
    have h₁ := NatTrans.naturality_apply g.mapPresheaf (homOfLE hle).op s
    have h₂ := NatTrans.naturality_apply (0 : M ⟶ N).mapPresheaf (homOfLE hle).op s
    simp only [Scheme.Modules.mapPresheaf_app] at h₁ h₂
    rw [h0] at h₁
    exact h₁.symm.trans h₂

-- Without this option `rw [← (adj x).homEquiv_naturality_left]` below finds no instance of the
-- pattern, and `0` has no `OfNat` instance on morphisms of `X.Modules`: the zero morphisms are
-- reached only by unfolding a type. The common cause of the other options of this kind (`@Smooth`
-- as a `MorphismProperty`, see `smoothMorphisms`) does not apply here.
set_option backward.isDefEq.respectTransparency.types false in
/-- **A bundle is a subobject of the product of its trivializations.** -/
theorem exists_mono_trivializationProduct {X : Scheme.{u}} (M : X.Modules)
    (hM : Scheme.Modules.isFiniteLocallyFree X M) :
    ∃ (d : TrivializationData X) (m : M ⟶ trivializationProduct d), Mono m := by
  choose U n hU φ using exists_iso_free_near M hM
  let φ' x := (φ x).some
  let adj x := Scheme.Modules.pullbackPushforwardAdjunction (U x).ι
  refine ⟨(U, n), Pi.lift fun x ↦ (adj x).homEquiv _ _ (φ' x).hom, ?_⟩
  refine Preadditive.mono_of_cancel_zero _ fun {N} g hg ↦
    eq_zero_of_pullback_eq_zero g U hU fun x ↦ ?_
  have h : g ≫ (adj x).homEquiv _ _ (φ' x).hom = 0 := by
    have hp : (Pi.lift fun x ↦ (adj x).homEquiv _ _ (φ' x).hom) ≫ Pi.π _ x =
        (adj x).homEquiv _ _ (φ' x).hom :=
      limit.lift_π _ (Discrete.mk x)
    refine (congrArg (g ≫ ·) hp.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (fun k ↦ k ≫ Pi.π _ x) hg).trans zero_comp
  rw [← (adj x).homEquiv_naturality_left] at h
  have : (Scheme.Modules.pushforward (U x).ι).Additive :=
    (adj x).right_adjoint_additive
  have : (Scheme.Modules.pullback (U x).ι).Additive :=
    (adj x).left_adjoint_additive
  have h₂ : (Scheme.Modules.pullback (U x).ι).map g ≫ (φ' x).hom = 0 := by
    apply ((adj x).homEquiv _ _).injective
    rw [h, (adj x).homEquiv_unit, Functor.map_zero, comp_zero]
  exact (cancel_mono (φ' x).hom).1 (by rw [h₂, zero_comp])

/-- **The vector bundles on a scheme form an essentially small category.** -/
instance essentiallySmall_vectorBundles (X : Scheme.{u}) :
    EssentiallySmall.{u} (FiniteLocallyFreeSheaf X) := by
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  let T := Σ d : TrivializationData X, Subobject (trivializationProduct d)
  have : Small.{u} T := inferInstance
  let good : T → Prop := fun t ↦ Scheme.Modules.isFiniteLocallyFree X (t.2 : X.Modules)
  refine small_of_surjective (α := Subtype good)
    (f := fun t ↦ toSkeleton (⟨(t.1.2 : X.Modules), t.2⟩ : FiniteLocallyFreeSheaf X)) fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h M => ?_
  obtain ⟨d, m, _⟩ := exists_mono_trivializationProduct M.obj M.property
  have i : ((Subobject.mk m : Subobject (trivializationProduct d)) : X.Modules) ≅ M.obj :=
    Subobject.underlyingIso m
  have hi : good ⟨d, Subobject.mk m⟩ :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso i.symm M.property
  refine ⟨⟨⟨d, Subobject.mk m⟩, hi⟩, ?_⟩
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ i)

/-! ## The K-groups are small -/

/-- The homotopy groups of the classifying space of a category equivalent to a `u`-small category
are `u`-small. -/
theorem small_homotopyGroup_of_equivalence {C : Type (u + 1)} [Category.{u + 1} C]
    {D : Type u} [Category.{u} D] (e : C ≌ D) (N : Type) [Finite N]
    (x : classifyingSpace C) : Small.{u} (HomotopyGroup N (classifyingSpace C) x) := by
  let e' : C ≌ AsSmall.{u + 1} D := e.trans AsSmall.equiv
  let h := e'.toAdjunction.classifyingSpaceHomotopyEquiv.trans
    (classifyingSpace.asSmallHomeomorph.{u + 1} D).symm.toHomotopyEquiv
  exact small_of_injective (HomotopyGroup.map_bijective_of_homotopyEquiv h x).injective

section SmallModel

variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]

/-- The K-groups of an essentially `u`-small exact category are `u`-small. -/
theorem small_quillenK [EssentiallySmall.{u} C] (E : ExactStructure C) (n : ℕ) :
    Small.{u} (QuillenK E n) := by
  -- A small full subcategory equivalent to `C`, with the exact structure carried over.
  let S := Shrink.{u} (Skeleton C)
  let rep : S → C := fun s ↦ (fromSkeleton C).obj ((equivShrink (Skeleton C)).symm s)
  have : (inducedFunctor rep).EssSurj := ⟨fun M ↦
    ⟨(equivShrink (Skeleton C)) (toSkeleton M), ⟨eqToIso (by
      change (fromSkeleton C).obj _ = _
      rw [Equiv.symm_apply_apply]) ≪≫ fromSkeletonToSkeletonIso M⟩⟩⟩
  have : (inducedFunctor rep).IsEquivalence := { }
  let e : C ≌ InducedCategory C rep := (inducedFunctor rep).asEquivalence.symm
  have : (inducedFunctor rep).asEquivalence.functor.Additive :=
    inferInstanceAs (inducedFunctor rep).Additive
  have : e.functor.Additive := (inducedFunctor rep).asEquivalence.inverse_additive
  have : HasZeroObject (InducedCategory C rep) := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    exact ⟨e.functor.obj Z, e.functor.map_isZero hZ⟩
  have : HasBinaryProducts (InducedCategory C rep) :=
    Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : HasBinaryBiproducts (InducedCategory C rep) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  let E' := ExactStructure.transport E e
  have hF : E.IsConflationExact E' e.functor :=
    ExactStructure.isConflationExact_functor_transport E e
  have hG : E'.IsConflationExact E e.inverse :=
    ExactStructure.isConflationExact_inverse_transport E e
  have eQ : E.QConstruction ≌ E'.QConstruction :=
    CategoryTheory.Equivalence.mk (ExactStructure.QConstruction.map hF)
      (ExactStructure.QConstruction.map hG)
      (eqToIso (ExactStructure.QConstruction.map_id E).symm ≪≫
        ExactStructure.QConstruction.mapNatIso ExactStructure.IsConflationExact.id (hF.comp hG)
          e.unitIso ≪≫
        eqToIso (ExactStructure.QConstruction.map_comp hF hG))
      (eqToIso (ExactStructure.QConstruction.map_comp hG hF).symm ≪≫
        ExactStructure.QConstruction.mapNatIso (hG.comp hF) ExactStructure.IsConflationExact.id
          e.counitIso ≪≫
        eqToIso (ExactStructure.QConstruction.map_id E'))
  exact small_homotopyGroup_of_equivalence eQ (Fin (n + 1)) _

end SmallModel

instance small_vectorBundleK (n : ℕ) (X : Scheme.{u}) : Small.{u} (VectorBundleK n X) :=
  small_quillenK (vectorBundleExactStructure X) n

/-! ## The presheaf and the sheaf -/

/-- **`X ↦ K_{n+1}(X)` as a presheaf of abelian groups in the universe of the schemes.** -/
noncomputable def vectorBundleKPresheaf (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (Shrink.{u} (VectorBundleK (n + 1) X.unop))
  map {X Y} f := AddCommGrpCat.ofHom
    ((Shrink.addEquiv.symm.toAddMonoidHom.comp (VectorBundleK.map f.unop (n + 1))).comp
      Shrink.addEquiv.toAddMonoidHom)
  map_id X := by
    ext x
    simp [VectorBundleK.map_id]
  map_comp f g := by
    ext x
    simp [VectorBundleK.map_comp]

/-- The sections of `vectorBundleKPresheaf n` are the K-groups. -/
noncomputable def vectorBundleKPresheafObjEquiv (n : ℕ) (X : Scheme.{u}) :
    (vectorBundleKPresheaf n).obj (op X) ≃+ VectorBundleK (n + 1) X :=
  Shrink.addEquiv

/-- The global functions `U ↦ 𝒪(U)` on the smooth `S`-schemes of finite type. -/
noncomputable def smFtFunctions (S : Scheme.{u}) : (SmFtSite S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmFtSite.toSm S ⋙ SmSite.toScheme S).op ⋙ Scheme.Γ

/-- **The sheaf `𝐊^Q_{n+1}`**: the Nisnevich sheaf on the smooth `S`-schemes of Quillen's
`K_{n+1}` of vector bundles. -/
noncomputable def vectorBundleKSheaf (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  (presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}).obj
    ((SmSite.toScheme S).op ⋙ vectorBundleKPresheaf n)

/-- The canonical map from the K-groups to the sections of the sheaf. -/
noncomputable def toVectorBundleKSheaf (S : Scheme.{u}) (n : ℕ) :
    (SmSite.toScheme S).op ⋙ vectorBundleKPresheaf n ⟶ (vectorBundleKSheaf S n).obj :=
  toSheafify _ _

end AtlasOfSpheres
