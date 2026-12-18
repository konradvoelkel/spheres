import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import AtlasOfSpheres.Theory.KTheory.GrothendieckWitt
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-!
# The dual of a quasi-isomorphism of bounded complexes of vector bundles

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

`dualPreservesQuasiIso`: the shifted duals `[-, 𝒪_X[j]]` preserve the quasi-isomorphisms of bounded
complexes of vector bundles, on every scheme (the axiom of Schlichting, arXiv:1209.0848v3,
Definition 1.37, for `sPerf X j`).

* `homotopyEquivalences_of_fullyFaithful`: homotopy equivalences are reflected by fully faithful
  additive functors.
* Over `Spec R` the global sections of a quasi-isomorphism of bounded complexes of vector bundles
  are one of bounded complexes of projective modules, hence a homotopy equivalence.
* Being a quasi-isomorphism is local for affine opens, and the dual commutes with pullback.
-/

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace AtlasOfSpheres

universe v u v' u'

/-! ## Homotopy equivalences and fully faithful functors -/

section FullyFaithful

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful)

include hF in
/-- A fully faithful additive functor reflects homotopies. -/
def homotopyOfMap {K L : CochainComplex C ℤ} {f g : K ⟶ L}
    (h : Homotopy ((F.mapHomologicalComplex _).map f) ((F.mapHomologicalComplex _).map g)) :
    Homotopy f g where
  hom n m := hF.preimage (h.hom n m)
  zero n m hnm := hF.map_injective (by rw [hF.map_preimage, h.zero _ _ hnm, F.map_zero])
  comm n := hF.map_injective (by
    have hc := h.comm n
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)] at hc ⊢
    rw [F.map_add, F.map_add, F.map_comp, F.map_comp, hF.map_preimage, hF.map_preimage]
    exact hc)

include hF in
/-- **A fully faithful additive functor reflects homotopy equivalences.** -/
theorem homotopyEquivalences_of_fullyFaithful {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex _).map f))) :
    HomologicalComplex.homotopyEquivalences _ _ f := by
  obtain ⟨g', hg'⟩ := (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_surjective
    (inv ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex _).map f)))
  let g : L ⟶ K :=
    { f := fun n ↦ hF.preimage (g'.f n)
      comm' := fun n m _ ↦ hF.map_injective (by
        rw [F.map_comp, F.map_comp, hF.map_preimage, hF.map_preimage]
        exact g'.comm n m) }
  have hg : (F.mapHomologicalComplex _).map g = g' := by
    ext n : 1
    exact hF.map_preimage _
  refine ⟨⟨f, g, homotopyOfMap F hF (HomotopyCategory.homotopyOfEq _ _ ?_),
    homotopyOfMap F hF (HomotopyCategory.homotopyOfEq _ _ ?_)⟩, rfl⟩
  · rw [Functor.map_comp, hg, Functor.map_comp, hg', IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hg, Functor.map_comp, hg', IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]

end FullyFaithful

/-! ## Acyclicity is local -/

section Local

variable {X Y : Scheme.{u}}

/-- Pullback along an open immersion is restriction, hence left exact. -/
theorem preservesFiniteLimits_pullback_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesFiniteLimits (Scheme.Modules.pullback f) :=
  preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback f)

/-- A module which pulls back to zero along the charts of all affine opens is zero. -/
theorem isZero_of_forall_affine (M : X.Modules) (h : ∀ (U : X.Opens) (hU : IsAffineOpen U),
    IsZero ((Scheme.Modules.pullback hU.fromSpec).obj M)) : IsZero M := by
  rw [Scheme.Modules.isZero_iff_of_iSup_eq_top (fun U : X.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top X)]
  rintro ⟨U, hU⟩
  rw [Scheme.Modules.isZero_restrict_iff]
  intro V hV
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hz : IsZero (M.restrict hU.fromSpec) :=
    (h U hU).of_iso ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M)
  have hs := (Scheme.Modules.isZero_iff_subsingleton_sections _).1 hz (hU.fromSpec ⁻¹ᵁ V)
  have e : hU.fromSpec ''ᵁ (hU.fromSpec ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right.2 hV]
  rw [← e]
  exact (M.restrictAppIso hU.fromSpec _).symm.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- **A complex of modules is acyclic if its pullbacks to all affine opens are.** -/
theorem acyclic_of_forall_affine (K : CochainComplex X.Modules ℤ)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U),
      (((Scheme.Modules.pullback hU.fromSpec).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).Acyclic) : K.Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine isZero_of_forall_affine _ fun U hU ↦ ?_
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have := preservesFiniteLimits_pullback_of_isOpenImmersion hU.fromSpec
  have : PreservesFiniteColimits (Scheme.Modules.pullback hU.fromSpec) :=
    have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback hU.fromSpec) :=
      (Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).leftAdjoint_preservesColimits
    inferInstance
  have hz : IsZero ((K.sc n).map (Scheme.Modules.pullback hU.fromSpec)).homology :=
    (ShortComplex.exact_iff_isZero_homology _).1 (h U hU n)
  exact hz.of_iso ((K.sc n).mapHomologyIso (Scheme.Modules.pullback hU.fromSpec)).symm

/-- **Being a quasi-isomorphism of complexes of vector bundles is local for affine opens.** -/
theorem vectorBundleQuasiIso_of_forall_affine {E F : CochainComplex (FiniteLocallyFreeSheaf X) ℤ}
    (φ : E ⟶ F) (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), vectorBundleQuasiIso (Spec Γ(X, U))
      (((FiniteLocallyFreeSheaf.pullback hU.fromSpec).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ)) : vectorBundleQuasiIso X φ := by
  let ιX := (Scheme.Modules.isFiniteLocallyFree X).ι
  let cone := CochainComplex.mappingCone φ
  have hc : ((ιX.mapHomologicalComplex (ComplexShape.up ℤ)).obj cone).Acyclic := by
    refine acyclic_of_forall_affine _ fun U hU n ↦ ?_
    let f := hU.fromSpec
    let ιU := (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U))).ι
    let P := (FiniteLocallyFreeSheaf.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    exact ((quasiIso_iff_acyclic_mappingCone _).1 (h U hU) n).of_iso
      ((pullbackComplexIso f cone).symm ≪≫
        (ιU.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          (CochainComplex.mappingCone.mapHomologicalComplexIso φ
            (FiniteLocallyFreeSheaf.pullback f)) ≪≫
        CochainComplex.mappingCone.mapHomologicalComplexIso (P.map φ) ιU).symm
  change QuasiIso _
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ (hc n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ ιX)

end Local

/-! ## Quasi-isomorphisms over an affine scheme -/

section Affine

variable (R : CommRingCat.{u})

/-- The global sections of vector bundles on `Spec R`, as `R`-modules. -/
noncomputable abbrev bundleSections : FiniteLocallyFreeSheaf (Spec R) ⥤ ModuleCat.{u} R :=
  (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙ moduleSpecΓFunctor

/-- A map of vector bundles on `Spec R` is a map of the modules of global sections. -/
noncomputable def bundleSectionsFullyFaithful : (bundleSections R).FullyFaithful :=
  (FiniteLocallyFreeSheaf.finiteProjectiveEquiv R).fullyFaithfulInverse.comp
    (finiteProjectiveModules R).fullyFaithfulι

variable {R}

/-- Global sections keep the quasi-isomorphisms of complexes of vector bundles on `Spec R`. -/
theorem quasiIso_bundleSections {E F : CochainComplex (FiniteLocallyFreeSheaf (Spec R)) ℤ}
    {φ : E ⟶ F} (hφ : vectorBundleQuasiIso (Spec R) φ) :
    QuasiIso (((bundleSections R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let ι := (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι
  let cone := CochainComplex.mappingCone φ
  rw [quasiIso_iff_acyclic_mappingCone]
  intro n
  have h₁ : ((ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj cone).ExactAt n :=
    (((quasiIso_iff_acyclic_mappingCone _).1 hφ) n).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ ι).symm
  refine HomologicalComplex.ExactAt.of_iso ?_
    (CochainComplex.mappingCone.mapHomologicalComplexIso φ (bundleSections R))
  have q : ∀ m, ((cone.X m).obj).IsQuasicoherent := fun m ↦
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ (cone.X m).property
  let S := ((ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj cone).sc n
  have : S.X₁.IsQuasicoherent := q _
  have : S.X₂.IsQuasicoherent := q _
  have : S.X₃.IsQuasicoherent := q _
  have h₂ := Scheme.Modules.exact_app_of_isAffineOpen (S := S) h₁ ⊤ (isAffineOpen_top _)
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (S.map (moduleSpecΓFunctor (R := R)))).2 h₂

/-- The global sections of a bounded complex of vector bundles on `Spec R` are K-projective. -/
theorem isKProjective_bundleSections {E : CochainComplex (FiniteLocallyFreeSheaf (Spec R)) ℤ}
    (hE : IsBoundedComplex E) : CochainComplex.IsKProjective
      (((bundleSections R).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) := by
  obtain ⟨a, b, hb⟩ := hE
  have : CochainComplex.IsStrictlyLE
      (((bundleSections R).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ (bundleSections R).map_isZero (hb i (Or.inr hi))
  have (n : ℤ) : Projective ((((bundleSections R).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj E).X n) :=
    @ModuleCat.projective_of_categoryTheory_projective _ _ ((bundleSections R).obj (E.X n))
      (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ (E.X n)).2
  exact CochainComplex.isKProjective_of_projective _ b

/-- **Over `Spec R` a quasi-isomorphism of bounded complexes of vector bundles is a homotopy
equivalence.** -/
theorem homotopyEquivalences_of_vectorBundleQuasiIso
    {E F : CochainComplex (FiniteLocallyFreeSheaf (Spec R)) ℤ} (hE : IsBoundedComplex E)
    (hF : IsBoundedComplex F) {φ : E ⟶ F} (hφ : vectorBundleQuasiIso (Spec R) φ) :
    HomologicalComplex.homotopyEquivalences _ _ φ := by
  refine homotopyEquivalences_of_fullyFaithful _ (bundleSectionsFullyFaithful R) φ ?_
  have := isKProjective_bundleSections hE
  have := isKProjective_bundleSections hF
  have h := (CochainComplex.IsKProjective.quasiIso_iff _).1 (quasiIso_bundleSections hφ)
  rwa [← HomotopyCategory.inverseImage_quotient_isomorphisms,
    MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff] at h

/-- The shifted dual of a quasi-isomorphism of bounded complexes of vector bundles on `Spec R` is a
quasi-isomorphism. -/
theorem vectorBundleQuasiIso_dualMap_affine (j : ℤ)
    {E F : CochainComplex (FiniteLocallyFreeSheaf (Spec R)) ℤ} (hE : IsBoundedComplex E)
    (hF : IsBoundedComplex F) {φ : E ⟶ F} (hφ : vectorBundleQuasiIso (Spec R) φ) :
    vectorBundleQuasiIso (Spec R) ((vectorBundleDuality (Spec R)).dualMap j φ) := by
  obtain ⟨⟨φ, ψ, h₁, h₂⟩, rfl⟩ := homotopyEquivalences_of_vectorBundleQuasiIso hE hF hφ
  let δ := vectorBundleDuality (Spec R)
  have hc : ∀ {A B C : CochainComplex (FiniteLocallyFreeSheaf (Spec R)) ℤ} (f : A ⟶ B)
      (g : B ⟶ C), δ.dualMap j (f ≫ g) = δ.dualMap j g ≫ δ.dualMap j f := fun f g ↦
    (δ.dualFunctor j).map_comp g.op f.op
  have hi : ∀ A, δ.dualMap j (𝟙 A) = 𝟙 (δ.dual j A) := fun A ↦ (δ.dualFunctor j).map_id (op A)
  let e : HomotopyEquiv (δ.dual j F) (δ.dual j E) :=
    { hom := δ.dualMap j φ
      inv := δ.dualMap j ψ
      homotopyHomInvId := ((Homotopy.ofEq (hc ψ φ).symm).trans (δ.dualHomotopy j h₂)).trans
        (Homotopy.ofEq (hi F))
      homotopyInvHomId := ((Homotopy.ofEq (hc φ ψ).symm).trans (δ.dualHomotopy j h₁)).trans
        (Homotopy.ofEq (hi E)) }
  exact ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapHomotopyEquiv e).quasiIso_hom

end Affine

/-! ## The theorem -/

/-- The comparison of the shifted duals is natural in the complex. -/
theorem DualityData.Hom.dualIso_naturality {C : Type u} [Category.{v} C] [Preadditive C]
    {C' : Type u} [Category.{v} C'] [Preadditive C'] {δ : DualityData C} {δ' : DualityData C'}
    (G : Hom δ δ') (j : ℤ) {E F : CochainComplex C ℤ} (φ : E ⟶ F) :
    (G.F.mapHomologicalComplex _).map (δ.dualMap j φ) ≫ (G.dualIso j E).hom =
      (G.dualIso j F).hom ≫ δ'.dualMap j ((G.F.mapHomologicalComplex _).map φ) := by
  ext n : 1
  exact G.φX_naturality (φ.f (-j - n))

/-- **The shifted dual of a quasi-isomorphism of bounded complexes of vector bundles is a
quasi-isomorphism**, on every scheme: the axiom of Schlichting, arXiv:1209.0848v3, Definition 1.37,
for `sPerf X j`. -/
theorem dualPreservesQuasiIso (X : Scheme.{u}) (j : ℤ) : DualPreservesQuasiIso X j := by
  intro E F φ hE hF hφ
  refine vectorBundleQuasiIso_of_forall_affine _ fun U hU ↦ ?_
  let G := vectorBundleDualityPullback hU.fromSpec
  have bdd : ∀ {K : CochainComplex (FiniteLocallyFreeSheaf X) ℤ}, IsBoundedComplex K →
      IsBoundedComplex ((G.F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    fun ⟨a, b, h⟩ ↦ ⟨a, b, fun n hn ↦ G.F.map_isZero (h n hn)⟩
  have h := vectorBundleQuasiIso_dualMap_affine j (bdd hE) (bdd hF)
    (vectorBundleQuasiIso_pullback hU.fromSpec hE hF hφ)
  let I := (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U))).ι.mapHomologicalComplex
    (ComplexShape.up ℤ)
  have n := congrArg I.map (G.dualIso_naturality j φ)
  rw [I.map_comp, I.map_comp] at n
  have h' : QuasiIso (I.map ((vectorBundleDuality (Spec Γ(X, U))).dualMap j
    ((G.F.mapHomologicalComplex _).map φ))) := h
  have h'' : QuasiIso (I.map ((G.F.mapHomologicalComplex _).map
      ((vectorBundleDuality X).dualMap j φ)) ≫ I.map (G.dualIso j E).hom) := by
    rw [n]
    infer_instance
  exact quasiIso_of_comp_right (hφφ' := h'') _ (I.map (G.dualIso j E).hom)

end AtlasOfSpheres
