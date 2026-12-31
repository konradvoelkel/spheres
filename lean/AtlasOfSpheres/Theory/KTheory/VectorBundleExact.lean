import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import TauCeti.CategoryTheory.Exact.ExtensionClosed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import AtlasOfSpheres.Theory.KTheory.QuillenK

/-!
# The exact category of vector bundles, and its K-groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The finite locally free `𝒪_X`-modules of a scheme `X` are closed under extensions (TauCeti), so
they are an exact category, and `VectorBundleK n X` is Quillen's `K_n` of it. Pullback along any
morphism `f : X ⟶ Y` is exact: it is right exact as a left adjoint, and it keeps the
monomorphism of an extension because on stalks the extension splits, the stalk of the quotient
being free.

`VectorBundleK.presheaf n` is `X ↦ K_{n+1}(X)` on all schemes, with values in the groups of the
universe above, since the vector bundles on `X` are not a small category. That the category is
essentially small, and the Nisnevich sheaf, are in `VectorBundleSheaf.lean`.
-/

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace AtlasOfSpheres

universe u

variable {X Y Z : Scheme.{u}}

/-- The exact category of vector bundles on `X`: the finite locally free `𝒪_X`-modules, with the
short exact sequences of `𝒪_X`-modules as conflations. -/
noncomputable def vectorBundleExactStructure (X : Scheme.{u}) :
    ExactStructure (FiniteLocallyFreeSheaf X) :=
  (ExactStructure.abelian X.Modules).fullSubcategory (Scheme.Modules.isFiniteLocallyFree X)
    ((ExactStructure.isExtensionClosed_abelian_iff _).mpr inferInstance)

/-- The stalk at `x` of the underlying sheaf of abelian groups of an `𝒪_X`-module. -/
noncomputable def moduleStalkFunctor (X : Scheme.{u}) (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toSheaf X ⋙ TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

instance (X : Scheme.{u}) (x : X) : PreservesFiniteLimits (moduleStalkFunctor X x) := by
  unfold moduleStalkFunctor; infer_instance

instance (X : Scheme.{u}) (x : X) : PreservesFiniteColimits (moduleStalkFunctor X x) := by
  unfold moduleStalkFunctor; infer_instance

/-- The stalks of an `𝒪_Y`-module are projective modules over the local rings. -/
def HasProjectiveStalks {Y : Scheme.{u}} (M : Y.Modules) : Prop :=
  ∀ y : Y, Module.Projective ↑(TopCat.Presheaf.stalk Y.sheaf.obj y)
    ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf y)

/-- The stalks of a vector bundle are projective. -/
theorem hasProjectiveStalks_of_isFiniteLocallyFree {Y : Scheme.{u}} {M : Y.Modules}
    (h : Scheme.Modules.isFiniteLocallyFree Y M) : HasProjectiveStalks M := fun y ↦
  @Module.Projective.of_free _ _ _ _ _
    (FiniteLocallyFreeSheaf.free_stalk (⟨M, h⟩ : FiniteLocallyFreeSheaf Y) y)

/-- On stalks, an extension by a module with projective stalks splits: the map of the stalks of the
subsheaf has a retraction. -/
theorem exists_retraction_stalk_of_projective {Y : Scheme.{u}} {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (h₃ : HasProjectiveStalks S.X₃) (x : Y) :
    ∃ r : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) S.X₂.val.presheaf x)
        →ₗ[↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) S.X₁.val.presheaf x),
      r ∘ₗ PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x S.f.val = LinearMap.id := by
  have hx := hS.map_of_exact (moduleStalkFunctor Y x)
  have hinj : Function.Injective
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x S.f.val) := by
    rw [PresheafOfModules.coe_stalkMapCommRing]
    exact hx.ab_injective_f
  have hsurj : Function.Surjective
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x S.g.val) := by
    rw [PresheafOfModules.coe_stalkMapCommRing]
    exact hx.ab_surjective_g
  have hex : Function.Exact (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x S.f.val)
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x S.g.val) := by
    rw [PresheafOfModules.coe_stalkMapCommRing, PresheafOfModules.coe_stalkMapCommRing]
    exact (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact
  have := h₃ x
  exact ((hex.split_tfae hinj hsurj).out 1 2).1 (Module.projective_lifting_property _ _ hsurj)

/-- On stalks, an extension by a vector bundle splits: the map of the stalks of the subsheaf has a
retraction. -/
theorem exists_retraction_stalk {Y : Scheme.{u}} {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (h₃ : Scheme.Modules.isFiniteLocallyFree Y S.X₃) (x : Y) :
    ∃ r : ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) S.X₂.val.presheaf x)
        →ₗ[↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
        ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) S.X₁.val.presheaf x),
      r ∘ₗ PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x S.f.val = LinearMap.id :=
  exists_retraction_stalk_of_projective hS (hasProjectiveStalks_of_isFiniteLocallyFree h₃) x

/-- *Pullback of an extension by a module with projective stalks is exact*, along every
morphism of schemes. -/
theorem shortExact_map_pullback_of_projective {X Y : Scheme.{u}} (f : X ⟶ Y)
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) (h₃ : HasProjectiveStalks S.X₃) :
    (S.map (Scheme.Modules.pullback f)).ShortExact := by
  have : (Scheme.Modules.pullback f).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).left_adjoint_additive
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback f) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  have hepi : Epi S.g := hS.epi_g
  have hmono : Mono ((Scheme.Modules.pullback f).map S.f) := by
    refine (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing (R := X.sheaf) _).2
      fun y ↦ ?_
    let φ := f.toRingCatSheafHom
    let := TauCeti.SheafOfModules.stalkAlgebra φ y
    obtain ⟨r, hr⟩ := exists_retraction_stalk_of_projective hS h₃ (f y)
    have hbc : Function.Injective (LinearMap.baseChange ↑(TopCat.Presheaf.stalk X.sheaf.obj y)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) (f y) S.f.val)) := by
      refine Function.LeftInverse.injective
        (g := r.baseChange ↑(TopCat.Presheaf.stalk X.sheaf.obj y)) fun t ↦ ?_
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id,
        LinearMap.id_apply]
    have h : ⇑(PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) y
        ((Scheme.Modules.pullback f).map S.f).val) =
        ⇑(TauCeti.SheafOfModules.pullbackStalkEquiv φ S.X₂ y) ∘
          ⇑(LinearMap.baseChange ↑(TopCat.Presheaf.stalk X.sheaf.obj y)
            (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) (f y) S.f.val)) ∘
            ⇑(TauCeti.SheafOfModules.pullbackStalkEquiv φ S.X₁ y).symm := by
      funext t
      have ht := congr($(TauCeti.SheafOfModules.pullbackStalkEquiv_naturality φ S.X₁ y S.f)
        ((TauCeti.SheafOfModules.pullbackStalkEquiv φ S.X₁ y).symm t))
      exact (ht.trans (congrArg (PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) y
        ((Scheme.Modules.pullback f).map S.f).val) (LinearEquiv.apply_symm_apply
          (TauCeti.SheafOfModules.pullbackStalkEquiv φ S.X₁ y) t))).symm
    rw [h]
    exact (LinearEquiv.injective _).comp (hbc.comp (LinearEquiv.injective _))
  exact
    { exact := hS.exact.map_of_epi_of_preservesCokernel _ hepi inferInstance
      mono_f := hmono
      epi_g := inferInstanceAs (Epi ((Scheme.Modules.pullback f).map S.g)) }

/-- *Pullback of an extension of vector bundles is exact*, along every morphism of schemes. -/
theorem shortExact_map_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (h₃ : Scheme.Modules.isFiniteLocallyFree Y S.X₃) :
    (S.map (Scheme.Modules.pullback f)).ShortExact :=
  shortExact_map_pullback_of_projective f hS (hasProjectiveStalks_of_isFiniteLocallyFree h₃)

/-! ## The K-groups -/

instance {X Y : Scheme.{u}} (f : X ⟶ Y) : (FiniteLocallyFreeSheaf.pullback f).Additive := by
  have : (Scheme.Modules.pullback f).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).left_adjoint_additive
  exact ⟨fun {E F φ ψ} ↦ ObjectProperty.hom_ext _ (Functor.map_add (Scheme.Modules.pullback f))⟩

/-- Pullback of vector bundles is an exact functor. -/
theorem isConflationExact_vectorBundlePullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (vectorBundleExactStructure Y).IsConflationExact (vectorBundleExactStructure X)
      (FiniteLocallyFreeSheaf.pullback f) where
  map_conflation {S} hS := by
    change (ExactStructure.abelian Y.Modules).Conflation
      (S.map (Scheme.Modules.isFiniteLocallyFree Y).ι) at hS
    change (ExactStructure.abelian X.Modules).Conflation
      ((S.map (Scheme.Modules.isFiniteLocallyFree Y).ι).map (Scheme.Modules.pullback f))
    exact shortExact_map_pullback f hS S.X₃.property

/-- *The K-groups of a scheme*: Quillen's `K_n` of the exact category of vector bundles. -/
def VectorBundleK (n : ℕ) (X : Scheme.{u}) : Type (u + 1) :=
  QuillenK (vectorBundleExactStructure X) n

noncomputable instance (n : ℕ) (X : Scheme.{u}) : AddGroup (VectorBundleK n X) :=
  inferInstanceAs (AddGroup (QuillenK (vectorBundleExactStructure X) n))

noncomputable instance (n : ℕ) (X : Scheme.{u}) : AddCommGroup (VectorBundleK (n + 1) X) :=
  inferInstanceAs (AddCommGroup (QuillenK (vectorBundleExactStructure X) (n + 1)))

/-- The map `K_n(Y) → K_n(X)` of a morphism of schemes `X ⟶ Y`, by pullback of vector bundles. -/
noncomputable def VectorBundleK.map {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    VectorBundleK n Y →+ VectorBundleK n X :=
  QuillenK.map (isConflationExact_vectorBundlePullback f) n

theorem VectorBundleK.map_id (X : Scheme.{u}) (n : ℕ) :
    VectorBundleK.map (𝟙 X) n = AddMonoidHom.id (VectorBundleK n X) := by
  change QuillenK.map (isConflationExact_vectorBundlePullback (𝟙 X)) n =
    AddMonoidHom.id (QuillenK (vectorBundleExactStructure X) n)
  exact (QuillenK.map_congr _ ExactStructure.IsConflationExact.id
    (FiniteLocallyFreeSheaf.pullbackId X) n).trans (QuillenK.map_id _ n)

theorem VectorBundleK.map_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    VectorBundleK.map (f ≫ g) n = (VectorBundleK.map f n).comp (VectorBundleK.map g n) := by
  change QuillenK.map (isConflationExact_vectorBundlePullback (f ≫ g)) n =
    (QuillenK.map (isConflationExact_vectorBundlePullback f) n).comp
      (QuillenK.map (isConflationExact_vectorBundlePullback g) n)
  exact (QuillenK.map_congr
    ((isConflationExact_vectorBundlePullback g).comp (isConflationExact_vectorBundlePullback f))
    (isConflationExact_vectorBundlePullback (f ≫ g))
    (FiniteLocallyFreeSheaf.pullbackComp f g) n).symm.trans (QuillenK.map_comp _ _ n)

/-- *`K_{n+1}` as a presheaf of abelian groups on all schemes.* -/
noncomputable def VectorBundleK.presheaf (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := AddCommGrpCat.of (VectorBundleK (n + 1) X.unop)
  map f := AddCommGrpCat.ofHom (VectorBundleK.map f.unop (n + 1))
  map_id X := by
    ext x
    exact DFunLike.congr_fun (VectorBundleK.map_id X.unop (n + 1)) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (VectorBundleK.map_comp g.unop f.unop (n + 1)) x

end AtlasOfSpheres

