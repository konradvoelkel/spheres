import AtlasOfSpheres.Theory.MilnorWitt.MilnorComparison
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Products of sheaves of sets and of groups, and maps of sheaves of groups that are onto

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The homotopy sheaf $`\pi_{a,b}` of a motivic space is a sheaf of sets for `a = b`, of groups for
`a = b + 1` and of abelian groups above. The atlas says that $`\pi_{a,b}` of a product of two
spaces is the product, in every degree, and that some sheaves of groups map onto an abelian one.
For the abelian level there are `AbSheaf.sum` and `AbSheaf.SurjectsOnto`; this file has the notions
for the other two.

## Main definitions

* `SetSheaf.prod F G`, `GrpSheaf.prod F G`: the product in the category of sheaves.
* `GrpSheaf.SurjectsOnto G B`: a homomorphism from the sheaf of groups `G` to the abelian sheaf `B`
  that is onto locally in the Nisnevich topology.

## Checks that the definitions are the intended ones

* `SetSheaf.prod_bijective`, `GrpSheaf.prod_bijective`: over every smooth scheme the sections of the
  product are the pairs of sections, by the two projections.
* `AbSheaf.surjectsOnto_toGrp_iff`: on a sheaf that is abelian already, `GrpSheaf.SurjectsOnto` says
  that there is an epimorphism of abelian sheaves.

## Generality

Any commutative ring `k`. What is not proved: that an epimorphism of sheaves of groups is onto
locally (`GrpSheaf.SurjectsOnto.exists_epi` is the other direction). It is a known fact, so the
definition asks for no more than an epimorphism; it names the property that is used.

## References

The definitions are the standard ones; no source was used.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [CommRing k]

/-- The product of two sheaves of sets. -/
def SetSheaf.prod (F G : SetSheaf k) : SetSheaf k := F ⨯ G

/-- The product of two sheaves of groups. -/
def GrpSheaf.prod (F G : GrpSheaf k) : GrpSheaf k := F ⨯ G

/-- A functor to types that preserves the product of `X` and `Y` takes it to the set of pairs. -/
lemma bijective_map_fst_snd {C : Type*} [Category C] (E : C ⥤ Type u) (X Y : C)
    [HasBinaryProduct X Y] [PreservesLimit (pair X Y) E] :
    Function.Bijective fun x : E.obj (X ⨯ Y) ↦ (E.map prod.fst x, E.map prod.snd x) := by
  let hl := mapIsLimitOfPreservesOfIsLimit E _ _ (prodIsProd X Y)
  let e := hl.conePointUniqueUpToIso (Types.binaryProductLimit (E.obj X) (E.obj Y))
  have h (x : E.obj (X ⨯ Y)) : (E.map prod.fst x, E.map prod.snd x) = e.hom x :=
    Prod.ext
      (ConcreteCategory.congr_hom (hl.conePointUniqueUpToIso_hom_comp
        (Types.binaryProductLimit _ _) ⟨WalkingPair.left⟩) x).symm
      (ConcreteCategory.congr_hom (hl.conePointUniqueUpToIso_hom_comp
        (Types.binaryProductLimit _ _) ⟨WalkingPair.right⟩) x).symm
  exact (funext h) ▸ (isIso_iff_bijective e.hom).1 inferInstance

/-- *The sections of a product of sheaves of sets are the pairs of sections*, over every smooth
scheme `U`, by the two projections. -/
theorem SetSheaf.prod_bijective (F G : SetSheaf k)
    (U : (SmSite (AlgebraicGeometry.Spec (CommRingCat.of k)))ᵒᵖ) :
    Function.Bijective fun x : (SetSheaf.prod F G).obj.obj U ↦
      ((prod.fst : F ⨯ G ⟶ F).hom.app U x, (prod.snd : F ⨯ G ⟶ G).hom.app U x) :=
  bijective_map_fst_snd (sheafToPresheaf (smNisnevichTopology _) (Type u) ⋙
    (evaluation _ (Type u)).obj U) F G

/-- *The sections of a product of sheaves of groups are the pairs of sections*, over every smooth
scheme `U`, by the two projections. These are homomorphisms, so the group of sections of the
product is the product of the groups. -/
theorem GrpSheaf.prod_bijective (F G : GrpSheaf k)
    (U : (SmSite (AlgebraicGeometry.Spec (CommRingCat.of k)))ᵒᵖ) :
    Function.Bijective fun x : (GrpSheaf.prod F G).obj.obj U ↦
      ((prod.fst : F ⨯ G ⟶ F).hom.app U x, (prod.snd : F ⨯ G ⟶ G).hom.app U x) :=
  bijective_map_fst_snd (sheafToPresheaf (smNisnevichTopology _) AddGrpCat.{u} ⋙
    (evaluation _ AddGrpCat.{u}).obj U ⋙ forget AddGrpCat.{u}) F G

/-- A bound of an open value on a sheaf of groups: a homomorphism from `G` to the abelian sheaf `B`
that is onto locally in the Nisnevich topology. -/
def GrpSheaf.SurjectsOnto (G : GrpSheaf k) (B : AbSheaf k) : Prop :=
  ∃ f : G ⟶ B.toGrp, Sheaf.IsLocallySurjective f

/-- A homomorphism that is onto locally is an epimorphism of sheaves of groups. -/
theorem GrpSheaf.SurjectsOnto.exists_epi {G : GrpSheaf k} {B : AbSheaf k}
    (h : GrpSheaf.SurjectsOnto G B) : ∃ f : G ⟶ B.toGrp, Epi f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, inferInstance⟩

/-- *On an abelian sheaf `GrpSheaf.SurjectsOnto` is the notion for abelian sheaves*: there is an
epimorphism `F ⟶ B`. -/
theorem AbSheaf.surjectsOnto_toGrp_iff (F B : AbSheaf k) :
    GrpSheaf.SurjectsOnto F.toGrp B ↔ ∃ f : F ⟶ B, Epi f := by
  have key (f : F ⟶ B) : Sheaf.IsLocallySurjective
      ((sheafCompose _ (forget₂ AddCommGrpCat.{u} AddGrpCat.{u})).map f) ↔ Epi f := by
    rw [← Sheaf.isLocallySurjective_iff_epi']
    exact ⟨fun h ↦ ⟨h.imageSieve_mem⟩, fun h ↦ ⟨h.imageSieve_mem⟩⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, rfl⟩ :=
      (sheafCompose _ (forget₂ AddCommGrpCat.{u} AddGrpCat.{u})).map_surjective (X := F) (Y := B) f
    exact ⟨g, (key g).1 hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, (key f).2 hf⟩

end AtlasOfSpheres

end
