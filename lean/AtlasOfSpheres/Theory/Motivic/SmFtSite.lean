import AtlasOfSpheres.ForMathlib.AlgebraicGeometry.Separated
import AtlasOfSpheres.ForTauCeti.AlgebraicGeometry.FiniteTypeSmall
import AtlasOfSpheres.Theory.Motivic.SmoothNisnevich

/-!
# The site of smooth separated schemes of finite type, essentially small

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel–Voevodsky's unstable motivic homotopy theory over `S` lives on `Sm/S` of finite type, an
essentially small category: that is what the small object argument, and with it a model structure
or a localization with small hom-sets, needs. `SmFtSite S` is the full subcategory of `Sm/S`
(`SmSite S`) on the smooth `S`-schemes that are quasi-compact and separated, both as schemes (over
`Spec ℤ`). Over a quasi-compact and separated base such as `Spec k` these are exactly the smooth
separated `S`-schemes of finite type (smooth means locally of finite presentation; a morphism from a
quasi-compact scheme to a quasi-separated one is quasi-compact; for separatedness
`Scheme.isSeparated_iff_of_hom`), the category `Sm_k` of Asok and Fasel (arXiv:1209.5631v4).
Separated since 2026-12-15 (Konrad): the complex points of such a scheme are to be a Hausdorff
space, which the realizations need. Until then the site had the non-separated schemes too; that both
give the same homotopy sheaves is not formalized. Over a base that is not separated the condition is
not the one relative to `S`; the affine schemes are in the site over every base.

The essential smallness rests on `Scheme.essentiallySmall_compactSpace_locallyOfFiniteType`: the
quasi-compact schemes locally of finite type over any scheme `X` form, up to isomorphism, a
`u`-small family (`ForTauCeti/AlgebraicGeometry/FiniteTypeSmall.lean`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

/-- The smooth `S`-schemes with quasi-compact and separated total space: for a quasi-compact and
separated base such as `Spec k`, the smooth separated `S`-schemes of finite type, the site of
Morel–Voevodsky. -/
abbrev SmFtSite (S : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := SmSite S) fun U ↦ CompactSpace U.left ∧ U.left.IsSeparated

/-- The inclusion into all smooth `S`-schemes. -/
abbrev SmFtSite.toSm (S : Scheme.{u}) : SmFtSite S ⥤ SmSite S := ObjectProperty.ι _

/-- The site of the smooth, quasi-compact, separated `S`-schemes is essentially small. -/
instance (S : Scheme.{u}) : EssentiallySmall.{u} (SmFtSite S) := by
  refine EssentiallySmall.of_functor.{u} (SmFtSite.toSm S ⋙ MorphismProperty.Over.forget _ _ _ ⋙
    Over.forget S) ?_ fun Z ↦ ?_
  · have h := Scheme.essentiallySmall_compactSpace_locallyOfFiniteType S
    refine ObjectProperty.EssentiallySmall.of_le.{u} (Q := ObjectProperty.isoClosure
      (C := Scheme.{u}) fun Y ↦ CompactSpace Y ∧ ∃ g : Y ⟶ S, LocallyOfFiniteType g) ?_
    rintro Y ⟨U, ⟨e⟩⟩
    have : Smooth U.obj.hom := U.obj.prop
    exact ⟨U.obj.left, ⟨U.property.1, U.obj.hom, inferInstance⟩, ⟨e.symm⟩⟩
  · let obj : {g : Z ⟶ S // Smooth g ∧ CompactSpace Z ∧ Z.IsSeparated} → SmFtSite S :=
      fun g ↦ ⟨MorphismProperty.Over.mk ⊤ g.val g.property.1, g.property.2⟩
    have : ObjectProperty.Small.{u} (ObjectProperty.ofObj obj) := inferInstance
    refine ObjectProperty.EssentiallySmall.of_le.{u}
      (Q := (ObjectProperty.ofObj obj).isoClosure) ?_
    rintro U ⟨e⟩
    change U.obj.left ≅ Z at e
    have : CompactSpace U.obj.left := U.property.1
    have : U.obj.left.IsSeparated := U.property.2
    have : Smooth U.obj.hom := U.obj.prop
    have hZ : CompactSpace Z := (Scheme.homeoOfIso e).compactSpace
    refine ⟨_, ⟨⟨e.inv ≫ U.obj.hom, inferInstance, hZ, .of_hom e.inv⟩⟩, ⟨?_⟩⟩
    exact (ObjectProperty.fullyFaithfulι _).preimageIso
      (MorphismProperty.Over.isoMk e (by simp [obj, MorphismProperty.Over.mk]))

end AtlasOfSpheres

end
