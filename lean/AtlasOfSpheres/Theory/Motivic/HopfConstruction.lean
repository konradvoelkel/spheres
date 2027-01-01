import AtlasOfSpheres.Theory.Motivic.HomotopyPushoutPath
import AtlasOfSpheres.Theory.Motivic.SuspensionCover
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneSpaces

/-!
# The Hopf construction

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a map `h : X × Y ⟶ Z` of presheaves of sets, `hopfConstruction h` is the map from the homotopy
pushout of `X ⟵ X × Y ⟶ Y`, the unreduced join `X * Y`, to that of `* ⟵ Z ⟶ *`, the unreduced
suspension of `Z`, that is `h` in the middle. Both are double mapping cylinders (`dbl`). This is
Definition C.1 of D. Dugger and D. Isaksen, *Motivic Hopf elements and relations*
(arXiv:1307.6596), for spaces that are presheaves of sets.

* `PtA1ArrowIso`: two maps of pointed spaces are joined by a zigzag of commutative squares whose
  other two maps are pointed A¹-equivalences; then the maps are isomorphic as maps in the pointed
  A¹-homotopy category.
* `homotopyCofibre f`: the unreduced homotopy cofibre; `PtA1ArrowIso.cofibre`: maps related in this
  way have A¹-equivalent cofibres.

`hopfConstruction` is a map of spaces without base points. A point of `Y`, in the end `Y` of the
join, makes it a pointed map, as in `OctonionicHopfElement.lean`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

open MotSpaceFtOn JoinCover

variable {S : Scheme.{u}}

/-! ## Products -/

/-- The product of two presheaves of sets. -/
def prodP (X Y : Pts S) : Pts S where
  obj V := X.obj V × Y.obj V
  map g := TypeCat.ofHom fun x ↦ (X.map g x.1, Y.map g x.2)
  map_id V := typ_ext fun x : X.obj V × Y.obj V ↦
    Prod.ext (Functor.map_id_apply X V x.1) (Functor.map_id_apply Y V x.2)
  map_comp {U _ _} g h := typ_ext fun x : X.obj U × Y.obj U ↦
    Prod.ext (Functor.map_comp_apply X g h x.1) (Functor.map_comp_apply Y g h x.2)

/-- The first projection. -/
def prodFst (X Y : Pts S) : prodP X Y ⟶ X where
  app _ := TypeCat.ofHom fun x ↦ x.1
  naturality _ _ _ := rfl

/-- The second projection. -/
def prodSnd (X Y : Pts S) : prodP X Y ⟶ Y where
  app _ := TypeCat.ofHom fun x ↦ x.2
  naturality _ _ _ := rfl

/-! ## The Hopf construction -/

/-- The unreduced join `X * Y`. -/
abbrev unredJoin (X Y : Pts S) : SPsh S := dbl (prodFst X Y) (prodSnd X Y)

/-- The unreduced suspension. -/
abbrev unredSusp (Z : Pts S) : SPsh S := dbl (toPtP Z) (toPtP Z)

/-- All maps to the point agree. -/
lemma comp_toPtP {D X Y : Pts S} (f : D ⟶ X) (g : D ⟶ Y) : f ≫ toPtP X = g ≫ toPtP Y := rfl

/-- *The Hopf construction* of `h : X × Y ⟶ Z`, a map `X * Y ⟶ Σ Z`. -/
def hopfConstruction {X Y Z : Pts S} (h : prodP X Y ⟶ Z) : unredJoin X Y ⟶ unredSusp Z :=
  dblMap h (toPtP X) (toPtP Y) (comp_toPtP _ _) (comp_toPtP _ _)

/-! ## Maps of pointed spaces up to A¹-equivalence -/

/-- Two maps of pointed spaces, joined by a zigzag of commutative squares in which the maps between
the sources and between the targets are A¹-equivalences. -/
def PtA1ArrowIso (f g : Arrow (MotSpaceFtOn S)) : Prop :=
  Relation.EqvGen (fun (f g : Arrow (MotSpaceFtOn S)) ↦ ∃ φ : f ⟶ g,
    IsA1Equiv ((MotSpaceFtOn.forget S).map φ.left) ∧
      IsA1Equiv ((MotSpaceFtOn.forget S).map φ.right)) f g

/-- The base point of a presheaf of pointed sets. -/
def setPoint (F : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u}) :
    (dis.obj (F ⋙ CategoryTheory.forget Pointed.{u})).BasePoint where
  pt V := (F.obj V).point
  map_pt g := (F.map g).map_point

lemma basePoint_map_comp {X Y Z : SPsh S} (x : X.BasePoint) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (x.map f).map g = x.map (f ≫ g) := rfl

/-- A pointed map of spaces with chosen points. -/
def ptHom {X Y : SPsh S} (x : X.BasePoint) (y : Y.BasePoint) (f : X ⟶ Y) (h : x.map f = y) :
    x.toPointed ⟶ y.toPointed :=
  MotSpaceFtOn.homOfUnderlying _ _ f (by
    rw [BasePoint.basePoint_toPointed, BasePoint.basePoint_toPointed]
    exact h)

/-- A commutative square of maps that preserve the base points, two of them A¹-equivalences. -/
lemma PtA1ArrowIso.of_square {X Y X' Y' : MotSpaceFtOn S} (f : X ⟶ Y) (g : X' ⟶ Y')
    (φ : (MotSpaceFtOn.forget S).obj X ⟶ (MotSpaceFtOn.forget S).obj X')
    (ψ : (MotSpaceFtOn.forget S).obj Y ⟶ (MotSpaceFtOn.forget S).obj Y')
    (hφ : X.basePoint.map φ = X'.basePoint) (hψ : Y.basePoint.map ψ = Y'.basePoint)
    (w : φ ≫ (MotSpaceFtOn.forget S).map g = (MotSpaceFtOn.forget S).map f ≫ ψ)
    (eφ : IsA1Equiv φ) (eψ : IsA1Equiv ψ) : PtA1ArrowIso (Arrow.mk f) (Arrow.mk g) := by
  refine .rel _ _ ⟨Arrow.homMk (MotSpaceFtOn.homOfUnderlying _ _ φ hφ)
    (MotSpaceFtOn.homOfUnderlying _ _ ψ hψ) ?_, eφ, eψ⟩
  ext V : 2
  ext : 1
  exact NatTrans.congr_app w V

/-- The homotopy cofibre of a map of spaces without base points: the mapping cylinder, with the
source collapsed to a point. -/
def homotopyCofibre {X Y : SPsh S} (f : X ⟶ Y) : SPsh S :=
  pushout (mapCylι f) (CartesianMonoidalCategory.toUnit X)

/-- A square of A¹-equivalences gives one of the homotopy cofibres. -/
lemma a1Iso_homotopyCofibre {X Y X' Y' : SPsh S} {f : X ⟶ Y} {g : X' ⟶ Y'} (φ : X ⟶ X')
    (ψ : Y ⟶ Y') (w : φ ≫ g = f ≫ ψ) (eφ : IsA1Equiv φ) (eψ : IsA1Equiv ψ) :
    A1Iso (homotopyCofibre f) (homotopyCofibre g) := by
  have hc : IsA1Equiv (mapCylMap φ ψ w) := (isA1Equiv_mapCylπ _).of_postcomp (by
    rw [mapCylMap_π]
    exact (isA1Equiv_mapCylπ _).comp eψ)
  exact .of_equiv _ (isA1Equiv_of_isPushout_of_isPushout (.of_hasPushout _ _) (.of_hasPushout _ _)
    (mono_mapCylι_app _) (mono_mapCylι_app _) (c := 𝟙 _) (f := pushout.map _ _ _ _
      (mapCylMap φ ψ w) (𝟙 _) φ (mapCylι_map φ ψ w).symm
      (CartesianMonoidalCategory.toUnit_unique _ _)) eφ hc (isA1Equiv_of_isIso _)
    (mapCylι_map φ ψ w) (CartesianMonoidalCategory.toUnit_unique _ _) (pushout.inl_desc _ _ _)
    (pushout.inr_desc _ _ _))

/-- *Maps that agree up to A¹-equivalence have A¹-equivalent homotopy cofibres.* -/
theorem PtA1ArrowIso.cofibre {f g : Arrow (MotSpaceFtOn S)} (h : PtA1ArrowIso f g) :
    A1Iso (homotopyCofibre ((MotSpaceFtOn.forget S).map f.hom))
      (homotopyCofibre ((MotSpaceFtOn.forget S).map g.hom)) := by
  induction h with
  | rel f g h =>
    obtain ⟨φ, h₁, h₂⟩ := h
    refine a1Iso_homotopyCofibre _ _ ?_ h₁ h₂
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ φ.w
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- The homotopy cofibre of a map of presheaves of sets, computed with an injective map to a
contractible presheaf in place of the cylinder. -/
theorem a1Iso_homotopyCofibre_dis {A B E : Pts S} (i : A ⟶ E)
    (hi : ∀ V, Function.Injective (i.app V)) (hE : A1Contr E) (f : A ⟶ B) :
    A1Iso (homotopyCofibre (dis.map f)) (dis.obj (pushout i f)) := by
  -- both are compared with the pushout of the mapping cylinder and `E`
  let M : SPsh S := pushout (mapCylι (dis.map f)) (dis.map i)
  have hM : IsPushout (mapCylι (dis.map f)) (dis.map i) (pushout.inl _ _) (pushout.inr _ _) :=
    .of_hasPushout _ _
  let t : dis.obj (ptP S) ⟶ 𝟙_ (SPsh S) := CartesianMonoidalCategory.toUnit _
  have ht : IsA1Equiv t := by
    let s : 𝟙_ (SPsh S) ⟶ dis.obj (ptP S) :=
      { app := fun V ↦ { app := fun n ↦ TypeCat.ofHom fun _ ↦ PUnit.unit } }
    have : IsIso t := ⟨s, rfl, CartesianMonoidalCategory.toUnit_unique _ _⟩
    exact isA1Equiv_of_isIso t
  have hE' : IsA1Equiv (CartesianMonoidalCategory.toUnit (dis.obj E)) := by
    rw [CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit (dis.obj E))
      (dis.map (toPtP E) ≫ t)]
    exact IsA1Equiv.comp hE ht
  have h₁ : A1Iso M (homotopyCofibre (dis.map f)) :=
    .of_equiv _ (isA1Equiv_of_isPushout_of_isPushout hM (.of_hasPushout _ _) (mono_mapCylι_app _)
      (mono_mapCylι_app _) (a := 𝟙 _) (b := 𝟙 _) (f := pushout.map _ _ _ _ (𝟙 _)
        (CartesianMonoidalCategory.toUnit (dis.obj E)) (𝟙 _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        (CartesianMonoidalCategory.toUnit_unique _ _)) (isA1Equiv_of_isIso _)
      (isA1Equiv_of_isIso _) hE' ((Category.comp_id _).trans (Category.id_comp _).symm)
      (CartesianMonoidalCategory.toUnit_unique _ _) (pushout.inl_desc _ _ _)
      (pushout.inr_desc _ _ _))
  have h₂ : A1Iso M (dis.obj (pushout i f)) :=
    .of_equiv _ (isA1Equiv_of_isPushout_of_isPushout hM.flip (isPushout_dis (.of_hasPushout i f))
      (mono_dis hi) (mono_dis hi) (a := 𝟙 _) (b := 𝟙 _) (c := mapCylπ _)
      (f := pushout.desc (mapCylπ _ ≫ dis.map (pushout.inr i f)) (dis.map (pushout.inl i f)) (by
        rw [← Category.assoc, mapCylι_π]
        exact dis_w pushout.condition.symm)) (isA1Equiv_of_isIso _) (isA1Equiv_of_isIso _)
      (isA1Equiv_mapCylπ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((mapCylι_π _).trans (Category.id_comp _).symm)
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm) (pushout.inl_desc _ _ _))
  exact h₁.symm.trans h₂

end AtlasOfSpheres

end
