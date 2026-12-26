/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Localization.Opposite
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Morphisms in a localization into an object that is local up to a relation

Let `L : C ⥤ D` be a localization functor for `W : MorphismProperty C`, and `E` an object of `C`.
Suppose the morphisms into `E` come with a quotient that `W` cannot see: a presheaf
`G : Cᵒᵖ ⥤ Type v` with a natural surjection `π : (X ⟶ E) → G X` such that

* every morphism `w : X ⟶ X'` of `W` induces a bijection `G X' → G X`, and
* two morphisms `X ⟶ E` with the same image in `G X` have the same image under `L`.

Then `L` induces a bijection `G X ≃ (L.obj X ⟶ L.obj E)`, natural in `X`
(`Localization.homEquivOfLocal`). The typical `G` is the set of homotopy classes of maps into a
fibrant object `E`, for weak equivalences `W` between cofibrant objects; for a model category this
is mathlib's fundamental lemma (`HomotopicalAlgebra`), and here it needs no model structure: no
factorization, no lifting, and no condition on objects other than `E`. The proof uses only the
universal property of the localization, for the presheaf `G` (which descends to `D`, because it
inverts `W`) and for natural transformations (`Localization.fullyFaithfulWhiskeringLeft`).

With `G` the morphisms into `E` themselves this is the case of an object that is local for `W` in
the strict sense, `(L.obj X ⟶ L.obj E) ≃ (X ⟶ E)` (`Localization.homEquivOfIsLocal`).

## Main definitions and results

* `Localization.LocalPresentation W E G`: the data above, a presheaf `G`, the natural surjection
  `π`, and the two conditions.
* `Localization.homEquivOfLocal`, `Localization.homEquivOfLocal_symm_π`: *the bijection
  `(L.obj X ⟶ L.obj E) ≃ G X`, which sends `L.map f` to `π f`.*
* `Localization.homEquivOfIsLocal`: for an object `E` such that every morphism of `W` induces a
  bijection on the morphisms into `E`, `(L.obj X ⟶ L.obj E) ≃ (X ⟶ E)`, inverse to `L.map`.

## Generality

Any categories and any localization functor; `G` takes values in the universe of the morphisms
of `C`, and the morphisms of `D` may live in another universe (as in a localization by mathlib's
construction, whose morphisms live one universe up).

## References

* D. G. Quillen, _Homotopical algebra_, Lecture Notes in Mathematics 43 (1967), I.1, Theorem 1
  (the fundamental lemma for a model category). Not read for this file, so without a finer
  locator; the statement here is the part of it that does not need a model structure.
-/

public section

universe w v u u'

namespace CategoryTheory

open Opposite

namespace Localization

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{w} D]

variable (W : MorphismProperty C) (E : C) in
/-- *A presentation of the morphisms into `E` that `W` cannot see*: a presheaf `G` with a
natural surjection `π : (X ⟶ E) → G X`, such that every morphism of `W` induces a bijection on
`G`, and morphisms with the same image in `G` become equal in every localization at `W`. For
homotopy classes of maps into a fibrant object the last condition says that homotopic maps
become equal. -/
structure LocalPresentation where
  /-- The presheaf, for example the homotopy classes of maps into `E`. -/
  G : Cᵒᵖ ⥤ Type v
  /-- The natural map from the morphisms into `E`. -/
  π : yoneda.obj E ⟶ G
  /-- Every class is the class of a morphism into `E`. -/
  surjective (X : Cᵒᵖ) : Function.Surjective (π.app X)
  /-- A morphism of `W` induces a bijection on the classes. -/
  bijective ⦃X X' : C⦄ (w : X ⟶ X') (hw : W w) : Function.Bijective (G.map w.op)
  /-- Morphisms with the same class are identified by the localization `W.Q`. -/
  map_eq ⦃X : C⦄ (f g : X ⟶ E) (h : π.app (op X) f = π.app (op X) g) :
    W.Q.map f = W.Q.map g

namespace LocalPresentation

variable {W : MorphismProperty C} {E : C} (P : LocalPresentation W E)
variable (L : C ⥤ D) [L.IsLocalization W]

/-- $`G` inverts $`W^{op}`. -/
lemma isInvertedBy : W.op.IsInvertedBy P.G := fun _ _ w hw ↦
  (isIso_iff_bijective _).2 (P.bijective w.unop hw)

/-- Morphisms with the same image in $`G` have the same image under every localization $`L`. -/
lemma map_eq' {X : C} (f g : X ⟶ E) (h : P.π.app (op X) f = P.π.app (op X) g) :
    L.map f = L.map g := by
  let e := compUniqFunctor W.Q L W
  rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, ← e.hom.naturality, Functor.comp_map,
    Functor.comp_map, P.map_eq f g h]

/-- The presheaf `G` descended to `D`. -/
noncomputable def lift : Dᵒᵖ ⥤ Type v := Localization.lift P.G P.isInvertedBy L.op

/-- The descended presheaf on the image of `L` is `G`. -/
noncomputable def fac : L.op ⋙ P.lift L ≅ P.G := Localization.fac P.G P.isInvertedBy L.op

/-- The class of the identity of `E`, in the descended presheaf at `L.obj E`. -/
noncomputable def unit : (P.lift L).obj (op (L.obj E)) :=
  (P.fac L).inv.app (op E) (P.π.app (op E) (𝟙 E))

/-- The class of the identity, back in $`G(E)`. -/
lemma fac_hom_unit : (P.fac L).hom.app (op E) (P.unit L) = P.π.app (op E) (𝟙 E) := by
  simp [unit]

/-- The map $`(L X \to L E) \to G(X)`: evaluate the descended presheaf on the class of the
identity. -/
noncomputable def toG (X : C) (φ : L.obj X ⟶ L.obj E) : P.G.obj (op X) :=
  (P.fac L).hom.app (op X) ((P.lift L).map φ.op (P.unit L))

/-- $`L f \mapsto \pi f`. -/
lemma toG_map {X : C} (f : X ⟶ E) : P.toG L X (L.map f) = P.π.app (op X) f := by
  have h₁ : (P.fac L).hom.app (op X) ((P.lift L).map (L.map f).op (P.unit L)) =
      P.G.map f.op ((P.fac L).hom.app (op E) (P.unit L)) :=
    (P.fac L).hom.naturality_apply f.op (P.unit L)
  have h₃ : P.G.map f.op (P.π.app (op E) (𝟙 E)) = P.π.app (op X) f := by
    simpa using (P.π.naturality_apply f.op (𝟙 E)).symm
  rw [toG, h₁, fac_hom_unit, h₃]

/-- $`G(X) \to (L X \to L E)`, by a choice of a preimage under $`\pi`. -/
noncomputable def ofG (X : C) (g : P.G.obj (op X)) : L.obj X ⟶ L.obj E :=
  L.map (P.surjective (op X) g).choose

/-- $`\pi f \mapsto L f`. -/
lemma ofG_π {X : C} (f : X ⟶ E) : P.ofG L X (P.π.app (op X) f) = L.map f :=
  P.map_eq' L _ _ (P.surjective (op X) _).choose_spec

/-- The map `ofG ∘ (fac.hom)` on the image of `L`, as a natural transformation of presheaves on
`C`, made to land in one universe. -/
noncomputable def ofGNatTrans :
    L.op ⋙ (P.lift L ⋙ uliftFunctor.{w}) ⟶ L.op ⋙ (yoneda.obj (L.obj E) ⋙ uliftFunctor.{v}) where
  app X := TypeCat.ofHom fun g ↦ ULift.up (P.ofG L X.unop ((P.fac L).hom.app X g.down))
  naturality X Y f := by
    ext ⟨g⟩
    obtain ⟨x, hx⟩ := P.surjective X ((P.fac L).hom.app X g)
    have h₁ : (P.fac L).hom.app Y ((P.lift L).map (L.map f.unop).op g) =
        P.G.map f ((P.fac L).hom.app X g) :=
      (P.fac L).hom.naturality_apply f g
    have h₂ : P.G.map f (P.π.app X x) = P.π.app Y (f.unop ≫ x) :=
      (P.π.naturality_apply f x).symm
    dsimp
    rw [h₁, ← hx, h₂, ofG_π, ofG_π, Functor.map_comp]

/-- The natural transformation `ofGNatTrans` descended to `D`. -/
noncomputable def ofGNatTrans' :
    P.lift L ⋙ uliftFunctor.{w} ⟶ yoneda.obj (L.obj E) ⋙ uliftFunctor.{v} :=
  (fullyFaithfulWhiskeringLeft L.op W.op _).preimage (P.ofGNatTrans L)

/-- On the image of $`L`, the descended transformation is $`g \mapsto` `ofG (fac.hom g)`. -/
lemma ofGNatTrans'_app (X : C) (g : (P.lift L).obj (op (L.obj X))) :
    ((P.ofGNatTrans' L).app (op (L.obj X)) (ULift.up g)).down =
      P.ofG L X ((P.fac L).hom.app (op X) g) := by
  have := congrArg (fun τ ↦ (τ.app (op X) (ULift.up g)).down)
    ((fullyFaithfulWhiskeringLeft L.op W.op (Type (max v w))).map_preimage (P.ofGNatTrans L))
  exact this

/-- `ofG` is a left inverse of `toG`: the naturality of `ofGNatTrans'` in `D`, at `φ`. -/
lemma ofG_toG {X : C} (φ : L.obj X ⟶ L.obj E) : P.ofG L X (P.toG L X φ) = φ := by
  have h := congrArg ULift.down ((P.ofGNatTrans' L).naturality_apply φ.op
    (show (P.lift L ⋙ uliftFunctor.{w}).obj _ from ULift.up (P.unit L)))
  dsimp at h
  rw [toG, ← ofGNatTrans'_app, h, ofGNatTrans'_app, fac_hom_unit, ofG_π, L.map_id,
    Category.comp_id]

end LocalPresentation

variable {W : MorphismProperty C} {E : C}

/-- *The morphisms into `E` in the localization are the classes of `G`*: for a presentation
`P` of the morphisms into `E` that `W` cannot see, `L` induces a bijection
`(L.obj X ⟶ L.obj E) ≃ G X`, which sends `L.map f` to `π f`.

Proof: `G` inverts `W`, so it descends to a presheaf `G'` on `D`, and evaluating `G'` on the
class of the identity of `E` gives the map `(L.obj X ⟶ L.obj E) → G X`. It sends `L.map f` to
`π f` by the naturality of `π`, so it is surjective. The other way, `π f ↦ L.map f` is well
defined by the last condition on `P` and natural on `C`, so it descends to a natural
transformation on `D` by the universal property of the localization; its naturality at a
morphism `φ : L.obj X ⟶ L.obj E` of `D` says that it is a left inverse. -/
noncomputable def homEquivOfLocal (P : LocalPresentation W E) (L : C ⥤ D) [L.IsLocalization W]
    (X : C) : (L.obj X ⟶ L.obj E) ≃ P.G.obj (op X) where
  toFun := P.toG L X
  invFun := P.ofG L X
  left_inv := P.ofG_toG L
  right_inv g := by
    obtain ⟨f, rfl⟩ := P.surjective (op X) g
    rw [P.ofG_π, P.toG_map]

/-- $`L f \mapsto \pi f`. -/
@[simp]
lemma homEquivOfLocal_map (P : LocalPresentation W E) (L : C ⥤ D) [L.IsLocalization W]
    {X : C} (f : X ⟶ E) : homEquivOfLocal P L X (L.map f) = P.π.app (op X) f :=
  P.toG_map L f

/-- $`\pi f \mapsto L f`. -/
@[simp]
lemma homEquivOfLocal_symm_π (P : LocalPresentation W E) (L : C ⥤ D) [L.IsLocalization W]
    {X : C} (f : X ⟶ E) : (homEquivOfLocal P L X).symm (P.π.app (op X) f) = L.map f :=
  P.ofG_π L f

variable (W E) in
/-- The morphisms into an object that is local for `W` in the strict sense present themselves:
`G` is `yoneda.obj E` and `π` the identity. -/
def LocalPresentation.ofIsLocal
    (hE : ∀ ⦃X X' : C⦄ (w : X ⟶ X'), W w → Function.Bijective fun g : X' ⟶ E ↦ w ≫ g) :
    LocalPresentation W E where
  G := yoneda.obj E
  π := 𝟙 _
  surjective _ := Function.surjective_id
  bijective _ _ w hw := hE w hw
  map_eq _ f g h := by
    simp only [NatTrans.id_app, types_id_apply] at h
    rw [h]

/-- *The morphisms in the localization into a local object*: if every morphism of `W` induces a
bijection on the morphisms into `E`, then `L.map : (X ⟶ E) → (L.obj X ⟶ L.obj E)` is a
bijection.

Proof: the case `G = yoneda.obj E` of `homEquivOfLocal`. -/
noncomputable def homEquivOfIsLocal (L : C ⥤ D) [L.IsLocalization W]
    (hE : ∀ ⦃X X' : C⦄ (w : X ⟶ X'), W w → Function.Bijective fun g : X' ⟶ E ↦ w ≫ g)
    (X : C) : (L.obj X ⟶ L.obj E) ≃ (X ⟶ E) :=
  homEquivOfLocal (LocalPresentation.ofIsLocal W E hE) L X

/-- $`L f \mapsto f`. -/
@[simp]
lemma homEquivOfIsLocal_symm_apply (L : C ⥤ D) [L.IsLocalization W]
    (hE : ∀ ⦃X X' : C⦄ (w : X ⟶ X'), W w → Function.Bijective fun g : X' ⟶ E ↦ w ≫ g)
    {X : C} (f : X ⟶ E) : (homEquivOfIsLocal L hE X).symm f = L.map f :=
  homEquivOfLocal_symm_π _ L f

end Localization

end CategoryTheory
