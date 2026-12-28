import AtlasOfSpheres.Theory.Motivic.GmProduct

/-!
# Contraction of a Nisnevich sheaf of abelian groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Voevodsky's and Morel's contraction `F₋₁` of a sheaf `F` on `Sm/S` has the sections
`F₋₁(U) = ker (F(𝔾ₘ × U) ⟶ F(U))`, the kernel of the restriction to the unit section.

* `smGmProd S`, `smGmUnit S`: the functor `U ↦ 𝔾ₘ × U` on `Sm/S` and its unit section; the functor
  of `GmProduct.lean` is the same on the schemes of finite type.
* `contractionPresheaf S`: the presheaf `U ↦ ker (F(𝔾ₘ × U) ⟶ F(U))`, as a functor in `F`.
* `contraction S`: the contraction as a functor of sheaves. The presheaf is already a sheaf in the
  literature; that is not proved, and the definition sheafifies it, which does not change a sheaf.
* `contractionIter S j`: the `j`-fold contraction `F₋ⱼ`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

universe u

variable (S : Scheme.{u})

/-- The functor `U ↦ 𝔾ₘ × U` on the smooth schemes over `S`. -/
def smGmProd : SmSite S ⥤ SmSite S where
  obj U :=
    haveI : Smooth (gmScheme S).hom := smooth_Gm S
    haveI : Smooth U.hom := U.prop
    MorphismProperty.Over.mk ⊤ (pullback.snd (gmScheme S).hom U.hom ≫ U.hom)
      (inferInstanceAs (Smooth (pullback.snd (gmScheme S).hom U.hom ≫ U.hom)))
  map {U V} g := MorphismProperty.Over.homMk
    (gmMap U.hom V.hom g.left (MorphismProperty.Over.w g))
    (by simp [MorphismProperty.Over.w g])
  map_id U := MorphismProperty.Over.Hom.ext (gmMap_id U.hom)
  map_comp f g := MorphismProperty.Over.Hom.ext
    (gmMap_comp _ _ _ f.left (MorphismProperty.Over.w f) g.left (MorphismProperty.Over.w g))

/-- The unit section `U ⟶ 𝔾ₘ × U`. -/
def smGmUnit : 𝟭 (SmSite S) ⟶ smGmProd S where
  app U := MorphismProperty.Over.homMk (gmSec U.hom) (by simp [smGmProd])
  naturality _ _ g := MorphismProperty.Over.Hom.ext
    (gmSec_naturality _ _ g.left (MorphismProperty.Over.w g))

/-- The restriction `F(𝔾ₘ × U) ⟶ F(U)` to the unit section, natural in the presheaf `F`. -/
def restrictToUnit : (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (smGmProd S).op ⟶
    𝟭 ((SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u}) where
  app F := { app := fun U ↦ F.map ((smGmUnit S).app U.unop).op
             naturality := fun U V g ↦ by
              have h := (smGmUnit S).naturality g.unop
              change F.map ((smGmProd S).map g.unop).op ≫ F.map _ = F.map _ ≫ F.map g
              rw [← F.map_comp, ← F.map_comp]
              exact congrArg (fun x ↦ F.map x.op) h.symm }
  naturality F G φ := by
    ext U : 2
    exact (φ.naturality ((smGmUnit S).app U.unop).op).symm

/-- The presheaf `U ↦ ker (F(𝔾ₘ × U) ⟶ F(U))`, as a functor in the presheaf `F`. -/
def contractionPresheaf : ((SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  kernel (restrictToUnit S)

/-- The values of `contractionPresheaf`: the kernel of the restriction to the unit section. -/
def contractionPresheafObjIso (F : (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : (SmSite S)ᵒᵖ) :
    ((contractionPresheaf S).obj F).obj U ≅ kernel (F.map ((smGmUnit S).app U.unop).op) :=
  (((evaluation _ _).obj F ⋙ (evaluation _ _).obj U).mapIso (Iso.refl _)) ≪≫
    PreservesKernel.iso ((evaluation _ _).obj F ⋙ (evaluation _ _).obj U) (restrictToUnit S)

/-- *The contraction* `F ↦ F₋₁` of Nisnevich sheaves of abelian groups. -/
def contraction : AbSheafOn S ⥤ AbSheafOn S :=
  sheafToPresheaf _ _ ⋙ contractionPresheaf S ⋙
    presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}

/-- *The `j`-fold contraction* `F ↦ F₋ⱼ`. -/
def contractionIter : ℕ → AbSheafOn S ⥤ AbSheafOn S
  | 0 => 𝟭 _
  | j + 1 => contractionIter j ⋙ contraction S

/-- The `0`-fold contraction of a sheaf is the sheaf. -/
theorem contractionIter_zero (F : AbSheafOn S) : (contractionIter S 0).obj F = F := rfl

/-- `F₋₍ⱼ₊₁₎` is the contraction of `F₋ⱼ`. -/
theorem contractionIter_succ (j : ℕ) (F : AbSheafOn S) :
    (contractionIter S (j + 1)).obj F = (contraction S).obj ((contractionIter S j).obj F) := rfl

variable {S} in
/-- The contraction of a zero sheaf is zero. -/
theorem isZero_contraction {F : AbSheafOn S} (h : IsZero F) : IsZero ((contraction S).obj F) := by
  have h1 : ∀ U, IsZero (((contractionPresheaf S).obj F.obj).obj U) := fun U ↦ by
    have hF : IsZero F.obj := (sheafToPresheaf _ _).map_isZero h
    have h2 : IsZero (F.obj.obj (op ((smGmProd S).obj U.unop))) :=
      ((evaluation _ _).obj _).map_isZero hF
    exact (IsZero.of_mono (kernel.ι _) h2).of_iso (contractionPresheafObjIso S F.obj U)
  exact (presheafToSheaf _ _).map_isZero (Functor.isZero _ h1)

end AtlasOfSpheres
