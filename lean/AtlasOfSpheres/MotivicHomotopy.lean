import AtlasOfSpheres.MotivicFibrant
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.MonCat.Colimits
import Mathlib.CategoryTheory.Monad.Limits
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup

/-!
# The motivic homotopy sheaves `π_{a,b}`, for `a ≥ b + 1`

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

The sixth step towards a real `π_{a,b}`: the homotopy sheaves of a pointed space `X` over `S`, as
Nisnevich sheaves of groups on `Sm/S` (`motivicPiGrp X n w`, the sheaf `π_{n+1+w, w}(X)`) and of
abelian groups (`motivicPiAb X n w`). The construction, for `s = n + 1 ≥ 1` and `w ≥ 0`:

1. `R X`: the fibrant replacement (`SPsh.fibrantReplacement`, `MotivicFibrant.lean`) of the
   underlying simplicial presheaf of `X`, with the image of the base point of `X`
   (`MotSpaceFtOn.basePoint`, `SPsh.BasePoint.map`). Its values are Kan complexes.
2. `V ↦ π_s(R X(V))`: TauCeti's simplicial homotopy groups of the values, a presheaf of groups on
   the site (`SPsh.piGrp`).
3. `𝔾ₘ`-loops, `w` times (`gmLoops`): `P ↦ (V ↦ ker (P(𝔾ₘ × V) ⟶ P(V)))`, the restriction along
   the unit section `V ⟶ 𝔾ₘ × V` (`SmFtSite.gmProd`, `SmFtSite.gmUnit`).
4. Nisnevich sheafification (`grpSheafify`): on the affine smooth `S`-schemes, carried to `Sm/S`
   by the equivalence of the sheaves on the two sites (`SmoothNisnevich.lean`).

## What is and is not proved

Morel's `π_{a,b}(X)` is the Nisnevich sheaf of `V ↦ [S^{a-b} ∧ 𝔾ₘ^{∧b} ∧ V₊, X]`, the maps in the
pointed motivic homotopy category. That the construction above is this sheaf rests on three
statements, none of them formalized here:

* `R X` is fibrant in the motivic model structure and `X ⟶ R X` is a motivic weak equivalence
  (Hirschhorn 4.2.4 and 4.3.1 for the localization; Dugger–Hollander–Isaksen and Blander for
  the description of the local objects by distinguished squares, over a noetherian base of
  finite Krull dimension). Then `[S^s ∧ V₊, X] = π_s(R X(V))`.
* The cofibre sequence `V₊ ⟶ (𝔾ₘ × V)₊ ⟶ 𝔾ₘ ∧ V₊` is split by the projection, so the long exact
  sequence of the fibration `R X(𝔾ₘ × V) ⟶ R X(V)` splits into short exact sequences and
  `[S^s ∧ 𝔾ₘ ∧ V₊, X]` is the kernel of `π_s(R X(𝔾ₘ × V)) ⟶ π_s(R X(V))`, for `s ≥ 1`. For
  `s = 0` this fails in general (away from the base component the map on `π₁` need not be
  surjective), which is why there is no sheaf of sets `π_{b,b}` here.
* `π_s` of a Kan complex is abelian for `s ≥ 2` (Eckmann–Hilton); TauCeti's homotopy groups do not
  have this yet. So the abelian level is defined as the sheaf of the abelianizations
  (`motivicPiAb`), which is the same sheaf for `n ≥ 1` by that theorem, and is the abelianization
  for `n = 0`.

The site is the smooth `S`-schemes of finite type; that the sheaf on all of `Sm/S` obtained from
the affine smooth schemes is the one of the literature (smooth of finite type) is not formalized
either. Functoriality in `X` is not built.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### The functor `𝔾ₘ × -` on the site -/

variable (S) in
/-- `𝔾ₘ` is affine over its base. -/
instance isAffineHom_Gm : IsAffineHom (TauCeti.GroupScheme.Gm S).X.hom :=
  (TauCeti.GroupScheme.isDiagonalizable_diagonalizable (S := S) (ULift.{u} ℤ)).isAffineHom

/-- The underlying scheme of an object of the site. -/
abbrev SmFtSite.scheme (V : SmFtSite S) : Scheme.{u} := V.obj.left

/-- The structure morphism of an object of the site. -/
abbrev SmFtSite.str (V : SmFtSite S) : V.scheme ⟶ S := V.obj.hom

lemma SmFtSite.hom_ext {U V : SmFtSite S} {f g : U ⟶ V} (h : f.hom.left = g.hom.left) : f = g :=
  ObjectProperty.hom_ext _ (MorphismProperty.Over.Hom.ext h)

variable (S) in
/-- `𝔾_{m,S}`, as a scheme over `S`. -/
abbrev gmScheme : Over S := (TauCeti.GroupScheme.Gm S).X

variable (S) in
/-- The unit section `S ⟶ 𝔾_{m,S}`. -/
def gmE : S ⟶ (gmScheme S).left := (gmOne S).left

@[reassoc (attr := simp)]
lemma gmE_hom : gmE S ≫ (gmScheme S).hom = 𝟙 S :=
  MorphismProperty.Over.w (gmOne S)

section Schemes

variable {X Y Z : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S) (fZ : Z ⟶ S)

/-- `𝔾ₘ × X ⟶ 𝔾ₘ × Y`, for a morphism `X ⟶ Y` over `S`. -/
def gmMap (g : X ⟶ Y) (w : g ≫ fY = fX) :
    pullback (gmScheme S).hom fX ⟶ pullback (gmScheme S).hom fY :=
  pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp [w])

@[reassoc (attr := simp)]
lemma gmMap_fst (g : X ⟶ Y) (w : g ≫ fY = fX) :
    gmMap fX fY g w ≫ pullback.fst _ _ = pullback.fst _ _ := by simp [gmMap]

@[reassoc (attr := simp)]
lemma gmMap_snd (g : X ⟶ Y) (w : g ≫ fY = fX) :
    gmMap fX fY g w ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := by simp [gmMap]

lemma gmMap_id : gmMap fX fX (𝟙 X) (Category.id_comp _) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

lemma gmMap_comp (g : X ⟶ Y) (w : g ≫ fY = fX) (h : Y ⟶ Z) (w' : h ≫ fZ = fY) :
    gmMap fX fZ (g ≫ h) (by rw [Category.assoc, w', w]) = gmMap fX fY g w ≫ gmMap fY fZ h w' := by
  apply pullback.hom_ext <;> simp

/-- The unit section `X ⟶ 𝔾ₘ × X`. -/
def gmSec : X ⟶ pullback (gmScheme S).hom fX :=
  pullback.lift (fX ≫ gmE S) (𝟙 X) (by simp)

@[reassoc (attr := simp)]
lemma gmSec_snd : gmSec fX ≫ pullback.snd _ _ = 𝟙 X := by simp [gmSec]

@[reassoc (attr := simp)]
lemma gmSec_fst : gmSec fX ≫ pullback.fst _ _ = fX ≫ gmE S := by simp [gmSec]

lemma gmSec_naturality (g : X ⟶ Y) (w : g ≫ fY = fX) :
    g ≫ gmSec fY = gmSec fX ≫ gmMap fX fY g w := by
  apply pullback.hom_ext <;> simp [reassoc_of% w]

end Schemes

/-- The product `𝔾ₘ × V` of an object of the site with the multiplicative group. -/
def SmFtSite.gmProdObj (V : SmFtSite S) : SmFtSite S :=
  haveI : CompactSpace ↑(pullback (gmScheme S).hom V.str) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (gmScheme S).hom V.str)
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

/-! ### The homotopy groups of an objectwise Kan presheaf -/

/-- A base point of a simplicial presheaf: a vertex of every value, compatible with restriction. -/
structure SPsh.BasePoint (Y : SPsh S) where
  /-- The base point of `Y(V)`. -/
  pt : ∀ V : (SmFtSite S)ᵒᵖ, (Y.obj V) _⦋0⦌
  map_pt : ∀ {V W : (SmFtSite S)ᵒᵖ} (f : V ⟶ W), (Y.map f).app _ (pt V) = pt W

/-- The image of a base point. -/
def SPsh.BasePoint.map {Y Z : SPsh S} (y : Y.BasePoint) (φ : Y ⟶ Z) : Z.BasePoint where
  pt V := (φ.app V).app _ (y.pt V)
  map_pt {V W} f := by
    rw [← y.map_pt f]
    exact (congrFun (congrArg (fun g : Y.obj V ⟶ Z.obj W ↦ (g.app (op ⦋0⦌) : _ → _))
      (φ.naturality f)) (y.pt V)).symm

lemma pi_map_congr {n : ℕ} {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {f g : X ⟶ Y} (h : f = g)
    (hf : f.app _ x = y) (a : SSet.KanComplex.π n X x) :
    SSet.KanComplex.π.map f hf a = SSet.KanComplex.π.map g (h ▸ hf) a := by
  subst h
  rfl

/-- The presheaf of groups `V ↦ π_{n+1}(Y(V), y)` of an objectwise Kan simplicial presheaf. -/
def SPsh.piGrp (Y : SPsh S) [∀ V, SSet.KanComplex (Y.obj V)] (y : Y.BasePoint) (n : ℕ) :
    (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of (SSet.KanComplex.π (n + 1) (Y.obj V) (y.pt V))
  map f := GrpCat.ofHom (SSet.KanComplex.π.mapHom (Y.map f) (y.map_pt f))
  map_id V := by
    ext a
    exact (pi_map_congr (Y.map_id V) _ a).trans (SSet.KanComplex.π.map_id a)
  map_comp f g := by
    ext a
    exact (pi_map_congr (Y.map_comp f g) _ a).trans
      (SSet.KanComplex.π.map_map (Y.map f) (y.map_pt f) (Y.map g) (y.map_pt g) a).symm

/-! ### `𝔾ₘ`-loops of a presheaf of groups -/

/-- The `𝔾ₘ`-loops of a presheaf of groups: `V ↦ ker (P(𝔾ₘ × V) ⟶ P(V))`, the restriction along
the unit section. -/
def gmLoops (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of (P.map ((SmFtSite.gmUnit S).app V.unop).op).hom.ker
  map {V W} f := GrpCat.ofHom
    (((P.map ((SmFtSite.gmProd S).map f.unop).op).hom.comp (Subgroup.subtype _)).codRestrict _
      fun x ↦ by
        have h : P.map ((SmFtSite.gmProd S).map f.unop).op ≫
            P.map ((SmFtSite.gmUnit S).app W.unop).op =
            P.map ((SmFtSite.gmUnit S).app V.unop).op ≫ P.map f := by
          rw [← P.map_comp, ← P.map_comp]
          exact congrArg P.map (congrArg Quiver.Hom.op ((SmFtSite.gmUnit S).naturality f.unop).symm)
        have hx := congrArg (fun g ↦ g.hom x.1) h
        simpa [MonoidHom.mem_ker.1 x.2] using hx)
  map_id V := by
    ext x
    have h : P.map ((SmFtSite.gmProd S).map (𝟙 V.unop)).op = 𝟙 _ :=
      (congrArg (fun g ↦ P.map g.op) ((SmFtSite.gmProd S).map_id V.unop)).trans (P.map_id _)
    exact congrArg (fun g ↦ g.hom x.1) h
  map_comp f g := by
    ext x
    have h : P.map ((SmFtSite.gmProd S).map (g.unop ≫ f.unop)).op =
        P.map ((SmFtSite.gmProd S).map f.unop).op ≫ P.map ((SmFtSite.gmProd S).map g.unop).op :=
      (congrArg (fun g ↦ P.map g.op) ((SmFtSite.gmProd S).map_comp g.unop f.unop)).trans
        (P.map_comp _ _)
    exact congrArg (fun g ↦ g.hom x.1) h

/-! ### Pointed spaces -/

/-- The underlying simplicial presheaf of a pointed space. -/
def MotSpaceFtOn.forget (S : Scheme.{u}) : MotSpaceFtOn S ⥤ SPsh S :=
  (Functor.whiskeringRight _ _ _).obj (Under.forget _)

/-- The base point of a pointed space. -/
def MotSpaceFtOn.basePoint (X : MotSpaceFtOn S) : ((MotSpaceFtOn.forget S).obj X).BasePoint where
  pt V := (X.obj V).point (op ⦋0⦌)
  map_pt {_ W} f :=
    congrFun (congrArg (fun g : Δ[0] ⟶ (X.obj W).right ↦ (g.app (op ⦋0⦌) : _ → _))
      (Under.w (X.map f))) _

/-! ### The homotopy sheaves -/

instance : Coreflective (forget₂ GrpCat.{u} MonCat.{u}) where
  R := MonCat.units
  adj := GrpCat.forget₂MonAdj

/-- Groups have colimits: they are coreflective in monoids (the units). -/
instance : HasColimits GrpCat.{u} := hasColimits_of_coreflective (forget₂ GrpCat.{u} MonCat.{u})

instance : HasColimits AddGrpCat.{u} :=
  Adjunction.has_colimits_of_equivalence groupAddGroupEquivalence.{u}.inverse

instance (X : SPsh S) (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (((SPsh.fibrantReplacement S).obj X).obj V) :=
  (SPsh.isMotivicFibrant_fibrantReplacement X).kanComplex V.unop

/-- Affine smooth `S`-schemes are quasi-compact: the inclusion into the site of finite type. -/
def AffSmSite.toSmFt (S : Scheme.{u}) : AffSmSite S ⥤ SmFtSite S :=
  ObjectProperty.lift _ (AffSmSite.toSm S) fun U ↦
    (inferInstance : CompactSpace (Spec U.left.unop))

/-- The Nisnevich sheaf of groups on `Sm/S` of a presheaf of groups on the site of finite type:
restricted to the affine smooth schemes, written additively, sheafified there, and carried to
`Sm/S` by the equivalence of the sheaves on the two sites. -/
def grpSheafify (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    Sheaf (smNisnevichTopology S) AddGrpCat.{u} :=
  ((AffSmSite.toSm S).sheafPushforwardContinuous AddGrpCat.{u}
    (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv.obj
    ((presheafToSheaf (AffSmSite.nisnevichTopology S) AddGrpCat.{u}).obj
      ((AffSmSite.toSmFt S).op ⋙ P ⋙ GrpCat.toAddGrp))

/-- The Nisnevich sheaf of abelian groups on `Sm/S` of the abelianization of a presheaf of groups
on the site of finite type. -/
def abSheafify (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : AbSheafOn S :=
  ((AffSmSite.toSm S).sheafPushforwardContinuous AddCommGrpCat.{u}
    (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv.obj
    ((presheafToSheaf (AffSmSite.nisnevichTopology S) AddCommGrpCat.{u}).obj
      ((AffSmSite.toSmFt S).op ⋙ P ⋙ GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp))

/-- The presheaf of groups `V ↦ π_{n+1}` of the `w`-fold `𝔾ₘ`-loops of the fibrant replacement of
a pointed space `X`: the intersection of the kernels of the `w` restrictions
`π_{n+1}(R X(𝔾ₘ^w × V)) ⟶ π_{n+1}(R X(𝔾ₘ^{w-1} × V))` along the unit sections. -/
def motivicPiPresheaf (X : MotSpaceFtOn S) (n w : ℕ) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  gmLoops^[w] (SPsh.piGrp ((SPsh.fibrantReplacement S).obj ((MotSpaceFtOn.forget S).obj X))
    (X.basePoint.map ((SPsh.toFibrantReplacement S).app _)) n)

/-- The motivic homotopy sheaf `π_{n+1+w, w}(X)`, as a Nisnevich sheaf of groups. -/
def motivicPiGrp (X : MotSpaceFtOn S) (n w : ℕ) : Sheaf (smNisnevichTopology S) AddGrpCat.{u} :=
  grpSheafify (motivicPiPresheaf X n w)

/-- The abelianization of the motivic homotopy sheaf `π_{n+1+w, w}(X)`, as a Nisnevich sheaf of
abelian groups. -/
def motivicPiAb (X : MotSpaceFtOn S) (n w : ℕ) : AbSheafOn S :=
  abSheafify (motivicPiPresheaf X n w)

end AtlasOfSpheres
