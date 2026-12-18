import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import AtlasOfSpheres.Theory.KTheory.ComplexDuality
import AtlasOfSpheres.Theory.KTheory.VectorBundleExact

/-!
# The duality of vector bundles, and the shifted dualities of their complexes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

The dual `E ↦ 𝓗om(E, 𝒪_X)` of TauCeti makes the vector bundles on a scheme a category with duality,
so `AtlasOfSpheres.DualityData` gives the shifted dualities `E ↦ [E, 𝒪_X[j]]` of their cochain
complexes; pullback is a morphism of categories with duality.

This is the duality of `sPerf(X)` in M. Schlichting, arXiv:1209.0848v3, §9.1, p. 77. Not here: the
boundedness of the complexes and the weak equivalences.

The proofs work at the level of a general monoidal closed category where they can, and reach the
sheaves of modules only through TauCeti's simp lemmas (`dualFunctor_map_hom`, `evalIso_hom_hom`,
`pullbackDualIso_hom_hom`, `pullback_map_hom`): unfolding the internal Hom of sheaves of modules is
what makes elaboration slow.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace AtlasOfSpheres

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- Precomposition in a monoidal preadditive closed category is additive in the map. -/
theorem pre_add_app {A B : C} [Closed A] [Closed B] (g h : B ⟶ A) (Z : C) :
    (pre (g + h)).app Z = (pre g).app Z + (pre h).app Z := by
  apply uncurry_injective
  have uncurry_add : ∀ (g' h' : (ihom A).obj Z ⟶ (ihom B).obj Z),
      uncurry (g' + h') = uncurry g' + uncurry h' := fun g' h' ↦ by
    simp only [uncurry_eq, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  rw [uncurry_add, uncurry_pre, uncurry_pre, uncurry_pre, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp]

end General

section VectorBundles

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- Sums of maps of vector bundles are sums of the maps of sheaves. -/
theorem finiteLocallyFreeSheaf_add_hom {E F : FiniteLocallyFreeSheaf X} (φ ψ : E ⟶ F) :
    (φ + ψ).hom = φ.hom + ψ.hom :=
  rfl

/-- The dual of vector bundles is additive. -/
instance dualFunctor_additive : (dualFunctor (X := X)).Additive where
  map_add {E F φ ψ} := by
    apply ObjectProperty.hom_ext
    rw [finiteLocallyFreeSheaf_add_hom, dualFunctor_map_hom, dualFunctor_map_hom,
      dualFunctor_map_hom, unop_add, finiteLocallyFreeSheaf_add_hom]
    exact pre_add_app _ _ _

end VectorBundles

/-- **The duality of vector bundles**: `E ↦ 𝓗om(E, 𝒪_X)`, with the evaluation map to the double
dual. -/
noncomputable def vectorBundleDuality (X : Scheme.{u}) :
    DualityData (FiniteLocallyFreeSheaf X) where
  D := FiniteLocallyFreeSheaf.dualFunctor
  η := FiniteLocallyFreeSheaf.evalNatIso
  triangle E := FiniteLocallyFreeSheaf.evalIso_hom_dual_comp_dualFunctor_map E

/-- Pullback carries the identification of a bundle with its double dual to the one of the
pullback; the underlying maps of sheaves. -/
theorem doubleDualMap_pullbackDualIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) :
    doubleDualMap ((Scheme.Modules.pullback f).obj E.obj) ≫
        (pre (FiniteLocallyFreeSheaf.pullbackDualIso f E).hom.hom).app (𝟙_ X.Modules) =
      ((FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.evalIso E).hom).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f (FiniteLocallyFreeSheaf.dual E)).hom.hom := by
  rw [FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom,
    FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom]
  simp only [Category.assoc]
  rw [← Scheme.Modules.pullback_η]
  exact ((Scheme.Modules.pullback f).map_doubleDualMap_comp_ihomComparison_app E.obj).symm

/-- **Pullback of vector bundles commutes with the duality.** -/
noncomputable def vectorBundleDualityPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    DualityData.Hom (vectorBundleDuality Y) (vectorBundleDuality X) where
  F := FiniteLocallyFreeSheaf.pullback f
  φ := FiniteLocallyFreeSheaf.pullbackDualNatIso f
  compat E := ObjectProperty.hom_ext _ (doubleDualMap_pullbackDualIso f E)

end AtlasOfSpheres
