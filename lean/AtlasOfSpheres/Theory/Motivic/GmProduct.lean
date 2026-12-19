import AtlasOfSpheres.Theory.Motivic.MotivicSpace
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType

/-!
# The functor `𝔾ₘ × -` on the site of smooth separated schemes of finite type

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Objects and morphisms of `SmFtSite S` from schemes over `S` (`SmFtSite.mk'`, `SmFtSite.homMk`),
the endofunctor `V ↦ 𝔾ₘ × V` (`SmFtSite.gmProd`) and its unit section `V ⟶ 𝔾ₘ × V`
(`SmFtSite.gmUnit`). `𝔾_{m,S}` is TauCeti's multiplicative group scheme, affine and smooth over
`S`, so `𝔾ₘ × V` is again smooth with quasi-compact and separated total space.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### Objects and morphisms of the site -/

/-- An object of the site is smooth over the base. -/
instance (X : SmFtSite S) : Smooth X.obj.hom := X.obj.prop
/-- An object of the site is quasi-compact. -/
instance (X : SmFtSite S) : CompactSpace X.obj.left := X.property.1
/-- An object of the site is separated. -/
instance (X : SmFtSite S) : X.obj.left.IsSeparated := X.property.2

/-- A smooth `S`-scheme with quasi-compact and separated total space, as an object of the site. -/
def SmFtSite.mk' {S X : Scheme.{u}} (f : X ⟶ S) [Smooth f] [CompactSpace X]
    [X.IsSeparated] : SmFtSite S :=
  ⟨MorphismProperty.Over.mk ⊤ f ‹_›, ‹_›, ‹_›⟩

/-- A morphism of the site from a morphism of schemes over `S`. -/
def SmFtSite.homMk {S : Scheme.{u}} {U V : SmFtSite S} (g : U.obj.left ⟶ V.obj.left)
    (w : g ≫ V.obj.hom = U.obj.hom := by cat_disch) : U ⟶ V :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk g w)

/-! ### The functor `𝔾ₘ × -` on the site -/

variable (S) in
/-- `𝔾ₘ` is affine over its base. -/
instance isAffineHom_Gm : IsAffineHom (TauCeti.GroupScheme.Gm S).X.hom :=
  (TauCeti.GroupScheme.isDiagonalizable_diagonalizable (S := S) (ULift.{u} ℤ)).isAffineHom

/-- The underlying scheme of an object of the site. -/
abbrev SmFtSite.scheme (V : SmFtSite S) : Scheme.{u} := V.obj.left

/-- The structure morphism of an object of the site. -/
abbrev SmFtSite.str (V : SmFtSite S) : V.scheme ⟶ S := V.obj.hom

/-- Morphisms of the site agree if their morphisms of schemes agree. -/
lemma SmFtSite.hom_ext {U V : SmFtSite S} {f g : U ⟶ V} (h : f.hom.left = g.hom.left) : f = g :=
  ObjectProperty.hom_ext _ (MorphismProperty.Over.Hom.ext h)

variable (S) in
/-- `𝔾_{m,S}`, as a scheme over `S`. -/
abbrev gmScheme : Over S := (TauCeti.GroupScheme.Gm S).X

variable (S) in
/-- The unit section `S ⟶ 𝔾_{m,S}`. -/
def gmE : S ⟶ (gmScheme S).left := (gmOne S).left

/-- The unit section is a section of `𝔾_{m,S} ⟶ S`. -/
@[reassoc (attr := simp)]
lemma gmE_hom : gmE S ≫ (gmScheme S).hom = 𝟙 S :=
  MorphismProperty.Over.w (gmOne S)

section Schemes

variable {X Y Z : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S) (fZ : Z ⟶ S)

/-- `𝔾ₘ × X ⟶ 𝔾ₘ × Y`, for a morphism `X ⟶ Y` over `S`. -/
def gmMap (g : X ⟶ Y) (w : g ≫ fY = fX) :
    pullback (gmScheme S).hom fX ⟶ pullback (gmScheme S).hom fY :=
  pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp [w])

/-- `gmMap` is the identity on the `𝔾ₘ`-coordinate. -/
@[reassoc (attr := simp)]
lemma gmMap_fst (g : X ⟶ Y) (w : g ≫ fY = fX) :
    gmMap fX fY g w ≫ pullback.fst _ _ = pullback.fst _ _ := by simp [gmMap]

/-- `gmMap g` is `g` on the second coordinate. -/
@[reassoc (attr := simp)]
lemma gmMap_snd (g : X ⟶ Y) (w : g ≫ fY = fX) :
    gmMap fX fY g w ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := by simp [gmMap]

/-- `gmMap` of the identity is the identity. -/
lemma gmMap_id : gmMap fX fX (𝟙 X) (Category.id_comp _) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- `gmMap` of a composite is the composite of the `gmMap`s. -/
lemma gmMap_comp (g : X ⟶ Y) (w : g ≫ fY = fX) (h : Y ⟶ Z) (w' : h ≫ fZ = fY) :
    gmMap fX fZ (g ≫ h) (by rw [Category.assoc, w', w]) = gmMap fX fY g w ≫ gmMap fY fZ h w' := by
  apply pullback.hom_ext <;> simp

/-- The unit section `X ⟶ 𝔾ₘ × X`. -/
def gmSec : X ⟶ pullback (gmScheme S).hom fX :=
  pullback.lift (fX ≫ gmE S) (𝟙 X) (by simp)

/-- The unit section, followed by the projection to `X`, is the identity. -/
@[reassoc (attr := simp)]
lemma gmSec_snd : gmSec fX ≫ pullback.snd _ _ = 𝟙 X := by simp [gmSec]

/-- The unit section, followed by the projection to `𝔾ₘ`, is the unit of `𝔾ₘ`. -/
@[reassoc (attr := simp)]
lemma gmSec_fst : gmSec fX ≫ pullback.fst _ _ = fX ≫ gmE S := by simp [gmSec]

/-- The unit section is natural in `X`. -/
lemma gmSec_naturality (g : X ⟶ Y) (w : g ≫ fY = fX) :
    g ≫ gmSec fY = gmSec fX ≫ gmMap fX fY g w := by
  apply pullback.hom_ext <;> simp [reassoc_of% w]

end Schemes

/-- The product `𝔾ₘ × V` of an object of the site with the multiplicative group. -/
def SmFtSite.gmProdObj (V : SmFtSite S) : SmFtSite S :=
  haveI : CompactSpace ↑(pullback (gmScheme S).hom V.str) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (gmScheme S).hom V.str)
  haveI : (pullback (gmScheme S).hom V.str).IsSeparated := .of_hom (pullback.snd _ _)
  SmFtSite.mk' (pullback.snd (gmScheme S).hom V.str ≫ V.str)

variable (S) in
/-- The functor `V ↦ 𝔾ₘ × V` on the site. -/
def SmFtSite.gmProd : SmFtSite S ⥤ SmFtSite S where
  obj V := V.gmProdObj
  map {V W} f := SmFtSite.homMk (gmMap V.str W.str f.hom.left (MorphismProperty.Over.w f.hom))
    ((gmMap_snd_assoc _ _ _ _ _).trans
      (congrArg (pullback.snd (gmScheme S).hom V.str ≫ ·) (MorphismProperty.Over.w f.hom)))
  map_id V := SmFtSite.hom_ext (gmMap_id V.str)
  map_comp {U V W} f g := SmFtSite.hom_ext
    (gmMap_comp U.str V.str W.str f.hom.left (MorphismProperty.Over.w f.hom) g.hom.left
      (MorphismProperty.Over.w g.hom))

variable (S) in
/-- The unit section `V ⟶ 𝔾ₘ × V`, `v ↦ (1, v)`, natural in `V`. -/
def SmFtSite.gmUnit : 𝟭 (SmFtSite S) ⟶ SmFtSite.gmProd S where
  app V := SmFtSite.homMk (gmSec V.str) (gmSec_snd_assoc _ _)
  naturality V W f := SmFtSite.hom_ext
    (gmSec_naturality V.str W.str f.hom.left (MorphismProperty.Over.w f.hom))

variable (S) in
/-- The projection `𝔾ₘ × V ⟶ V`, natural in `V`. -/
def SmFtSite.gmProj : SmFtSite.gmProd S ⟶ 𝟭 (SmFtSite S) where
  app V := SmFtSite.homMk (pullback.snd (gmScheme S).hom V.str) rfl
  naturality V W f := SmFtSite.hom_ext
    (gmMap_snd V.str W.str f.hom.left (MorphismProperty.Over.w f.hom))

/-- The unit section is a section of the projection. -/
lemma SmFtSite.gmUnit_gmProj (V : SmFtSite S) :
    (SmFtSite.gmUnit S).app V ≫ (SmFtSite.gmProj S).app V = 𝟙 V :=
  SmFtSite.hom_ext (gmSec_snd V.str)

end AtlasOfSpheres
