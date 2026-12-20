import AtlasOfSpheres.Theory.Presheaf.SPshFrame
import AtlasOfSpheres.Theory.Simplicial.PointedPaths
import AtlasOfSpheres.Theory.Simplicial.PointedZero

/-!
# The pointed layer of the frame of fibrant simplicial presheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Pointed spaces in the frame of `SPshFrame.lean` are presheaves of pointed simplicial sets,
`Cᵒᵖ ⥤ PointedSSet`: the motivic spaces `MotSpaceFtOn S` and the `C₂`-spaces `C2Space`. This file
is what the two have in common (decision 37 of the plan of the Lean track).

## Main definitions and results

* `SPshFrame.BasePoint Y`: a vertex of every value of a simplicial presheaf, compatible with
  restriction; `BasePoint.map` its image, `BasePoint.toPointed` the pointed space, and
  `SPshFrame.forget`, `SPshFrame.basePoint` the way back.
* `SPshFrame.pointedFibrantReplacement F X`: the fibrant replacement of the underlying presheaf,
  pointed by the image of the base point; `toPointedFibrantReplacement` the map `X ⟶ R X` of
  pointed spaces; `pointedFibrantReplacementMap` the replacement on maps, with naturality,
  identities and composition; `pointedFibrantReplacementFunctor` the functor.
* `SPshFrame.PointedFibrant F Z`: a pointed space whose underlying presheaf is fibrant; its values
  are Kan complexes.
* `exists_pointedFibrantReplacement_lift`, `pointedFibrantReplacementLift`: a map to a fibrant
  pointed space extends over the fibrant replacement (a choice).

## Generality

As `SPshFrame.lean`.

## References

None read for this file: the pointed layer is a direct construction on top of `SPshFrame.lean`.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite TauCeti

noncomputable section

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type w} [Category.{u} C]

/-- A base point of a simplicial presheaf: a vertex of every value, compatible with restriction. -/
structure BasePoint (Y : Cᵒᵖ ⥤ SSet.{u}) where
  /-- The base point of `Y(V)`. -/
  pt : ∀ V : Cᵒᵖ, (Y.obj V) _⦋0⦌
  map_pt : ∀ {V W : Cᵒᵖ} (f : V ⟶ W), (Y.map f).app _ (pt V) = pt W

/-- The image of a base point. -/
def BasePoint.map {Y Z : Cᵒᵖ ⥤ SSet.{u}} (y : BasePoint Y) (φ : Y ⟶ Z) : BasePoint Z where
  pt V := (φ.app V).app _ (y.pt V)
  map_pt {V W} f := by
    rw [← y.map_pt f]
    exact (congrFun (congrArg (fun g : Y.obj V ⟶ Z.obj W ↦ (g.app (op ⦋0⦌) : _ → _))
      (φ.naturality f)) (y.pt V)).symm

/-- Two base points are equal if they agree at every object. -/
@[ext]
lemma BasePoint.ext {Y : Cᵒᵖ ⥤ SSet.{u}} {y y' : BasePoint Y} (h : ∀ V, y.pt V = y'.pt V) :
    y = y' := by
  cases y; cases y'
  congr
  exact funext h

variable (C) in
/-- The underlying simplicial presheaf of a pointed space. -/
def forget : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (Under.forget _)

/-- The forgetful functor from pointed simplicial presheaves preserves pullbacks. -/
instance : PreservesLimitsOfShape WalkingCospan (forget C) := by
  unfold forget; infer_instance

/-- The base point of a pointed space. -/
def basePoint (X : Cᵒᵖ ⥤ PointedSSet.{u}) : BasePoint ((forget C).obj X) where
  pt V := (X.obj V).point (op ⦋0⦌)
  map_pt {_ W} f :=
    congrFun (congrArg (fun g : Δ[0] ⟶ (X.obj W).right ↦ (g.app (op ⦋0⦌) : _ → _))
      (Under.w (X.map f))) _

/-- A simplicial presheaf with a base point, as a pointed space. -/
def BasePoint.toPointed {Y : Cᵒᵖ ⥤ SSet.{u}} (y : BasePoint Y) : Cᵒᵖ ⥤ PointedSSet.{u} where
  obj V := Under.mk (SSet.const (y.pt V) : Δ[0] ⟶ Y.obj V)
  map {V W} f :=
    Under.homMk (Y.map f) ((SSet.const_comp _ _).trans (congrArg SSet.const (y.map_pt f)))
  map_id V := by ext : 1; exact Y.map_id V
  map_comp f g := by ext : 1; exact Y.map_comp f g

/-- The pointed presheaf of a base point of `Y` has underlying presheaf `Y`. -/
lemma BasePoint.forget_toPointed {Y : Cᵒᵖ ⥤ SSet.{u}} (y : BasePoint Y) :
    (forget C).obj y.toPointed = Y := rfl

/-- The base point of the pointed space of a base point. -/
lemma BasePoint.basePoint_toPointed {Y : Cᵒᵖ ⥤ SSet.{u}} (y : BasePoint Y) :
    basePoint y.toPointed = y :=
  BasePoint.ext fun _ ↦ PtSSet.const_app_zero _ _

/-- A map of pointed spaces into the pointed space of a base point, from a map of the
underlying presheaves that sends the base point to it. -/
def toPointedHom {X : Cᵒᵖ ⥤ PointedSSet.{u}} {Y : Cᵒᵖ ⥤ SSet.{u}} (y : BasePoint Y)
    (φ : (forget C).obj X ⟶ Y) (h : ∀ V, (φ.app V).app _ ((basePoint X).pt V) = y.pt V) :
    X ⟶ y.toPointed where
  app V := Under.homMk (φ.app V)
    ((congrArg (· ≫ _) (PointedSSet.hom_eq_const _)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (h V))))
  naturality V W f := by
    ext : 1
    exact φ.naturality f

/-- The pointed map `X ⟶ ((basePoint X).map φ).toPointed` of a map `φ` of the underlying
presheaves. -/
def toPointedMap (X : Cᵒᵖ ⥤ PointedSSet.{u}) {Y : Cᵒᵖ ⥤ SSet.{u}} (φ : (forget C).obj X ⟶ Y) :
    X ⟶ ((basePoint X).map φ).toPointed :=
  toPointedHom _ φ fun _ ↦ rfl

/-- A map of presheaves with base points that preserves them, as a map of pointed spaces. -/
def BasePoint.toPointedMap' {Y Y' : Cᵒᵖ ⥤ SSet.{u}} {y : BasePoint Y} {y' : BasePoint Y'}
    (ψ : Y ⟶ Y') (h : ∀ V, (ψ.app V).app _ (y.pt V) = y'.pt V) : y.toPointed ⟶ y'.toPointed :=
  toPointedHom y' ψ fun V ↦ (congrArg ((ψ.app V).app _) (PtSSet.const_app_zero _ _)).trans (h V)

/-- The base point of a pointed space, as a map from the point. -/
def pointHom (X : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (Functor.const Cᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ (forget C).obj X where
  app V := (X.obj V).hom
  naturality _ _ f := (Category.id_comp _).trans (Under.w (X.map f)).symm

/-- A map of pointed spaces into the pointed space of the image `ψ(*)` of a base point, from a
map of the underlying presheaves that agrees with `ψ` on the base points. -/
def toPointedHom' {X Z : Cᵒᵖ ⥤ PointedSSet.{u}} {Y : Cᵒᵖ ⥤ SSet.{u}}
    (ψ : (forget C).obj Z ⟶ Y) (φ : (forget C).obj X ⟶ Y)
    (h : pointHom X ≫ φ = pointHom Z ≫ ψ) : X ⟶ ((basePoint Z).map ψ).toPointed :=
  toPointedHom _ φ fun V ↦
    congrFun (congrArg (fun g ↦ ((g.app V).app (op ⦋0⦌) : _ → _)) h)
      (SSet.stdSimplex.const 0 0 _)

/-- The underlying map of `toPointedHom'` is the given one. -/
lemma forget_map_toPointedHom' {X Z : Cᵒᵖ ⥤ PointedSSet.{u}} {Y : Cᵒᵖ ⥤ SSet.{u}}
    (ψ : (forget C).obj Z ⟶ Y) (φ : (forget C).obj X ⟶ Y)
    (h : pointHom X ≫ φ = pointHom Z ≫ ψ) : (forget C).map (toPointedHom' ψ φ h) = φ := rfl

/-- Maps of pointed spaces are determined by their underlying maps. -/
lemma hom_ext_forget {X Y : Cᵒᵖ ⥤ PointedSSet.{u}} {f g : X ⟶ Y}
    (h : (forget C).map f = (forget C).map g) : f = g :=
  NatTrans.ext (funext fun V ↦ Under.UnderMorphism.ext (congrArg (fun t ↦ t.app V) h))

/-! ### The fibrant replacement of a pointed space -/

variable (F : SPshFrame C)

/-- A pointed space is fibrant when its underlying presheaf is fibrant. -/
class PointedFibrant (Z : Cᵒᵖ ⥤ PointedSSet.{u}) : Prop where
  out : F.IsFibrant ((forget C).obj Z)

/-- The values of a fibrant pointed space are Kan complexes (an instance for each frame, where the
frame is fixed). -/
theorem PointedFibrant.kanComplex (Z : Cᵒᵖ ⥤ PointedSSet.{u}) [F.PointedFibrant Z] (V : Cᵒᵖ) :
    SSet.KanComplex (Z.obj V).right :=
  (PointedFibrant.out (F := F) (Z := Z)).kanComplex V.unop

variable [EssentiallySmall.{u} C]

/-- **The fibrant replacement of a pointed space**: the fibrant replacement of the underlying
presheaf, pointed by the image of the base point. -/
def pointedFibrantReplacement (X : Cᵒᵖ ⥤ PointedSSet.{u}) : Cᵒᵖ ⥤ PointedSSet.{u} :=
  ((basePoint X).map (F.toFibrantReplacement.app ((forget C).obj X))).toPointed

/-- The fibrant replacement of a pointed space is fibrant. -/
theorem isFibrant_pointedFibrantReplacement (X : Cᵒᵖ ⥤ PointedSSet.{u}) :
    F.IsFibrant ((forget C).obj (F.pointedFibrantReplacement X)) :=
  F.isFibrant_fibrantReplacement ((forget C).obj X)

/-- The pointed fibrant replacement is fibrant. -/
instance (X : Cᵒᵖ ⥤ PointedSSet.{u}) : F.PointedFibrant (F.pointedFibrantReplacement X) :=
  ⟨F.isFibrant_pointedFibrantReplacement X⟩

/-- The map `X ⟶ R X` to the fibrant replacement, a map of pointed spaces. -/
def toPointedFibrantReplacement (X : Cᵒᵖ ⥤ PointedSSet.{u}) :
    X ⟶ F.pointedFibrantReplacement X where
  app V := Under.homMk ((F.toFibrantReplacement.app ((forget C).obj X)).app V)
    ((congrArg (· ≫ _) (PointedSSet.hom_eq_const _)).trans (SSet.const_comp _ _))
  naturality V W f := by
    ext : 1
    exact (F.toFibrantReplacement.app ((forget C).obj X)).naturality f

/-- A map of pointed spaces from `X` to a fibrant pointed space extends to the fibrant
replacement of `X`. -/
theorem exists_pointedFibrantReplacement_lift (X W : Cᵒᵖ ⥤ PointedSSet.{u})
    (hW : F.IsFibrant ((forget C).obj W)) (τ : X ⟶ W) :
    ∃ l : F.pointedFibrantReplacement X ⟶ W, F.toPointedFibrantReplacement X ≫ l = τ := by
  have sq : CommSq ((forget C).map τ) (F.toFibrantReplacement.app ((forget C).obj X))
      (terminal.from ((forget C).obj W)) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have := F.toFibrantReplacement_mem ((forget C).obj X) _ hW
  have hfac : ∀ V, (F.toFibrantReplacement.app ((forget C).obj X)).app V ≫ sq.lift.app V =
      (τ.app V).right := fun V ↦ congrArg (fun t ↦ t.app V) sq.fac_left
  refine ⟨{ app V := Under.homMk (sq.lift.app V) ?_, naturality V W f := ?_ }, ?_⟩
  · refine (SSet.const_comp _ _).trans ?_
    refine (congrArg SSet.const ?_).trans (PointedSSet.hom_eq_const (W.obj V)).symm
    exact (congrFun (congrArg (fun g : (X.obj V).right ⟶ (W.obj V).right ↦
      (g.app (op ⦋0⦌) : _ → _)) (hfac V)) _).trans (PointedSSet.app_point (τ.app V) _)
  · ext : 1
    exact sq.lift.naturality f
  · ext V : 3
    exact hfac V

/-- An extension of a map to a fibrant pointed space over the fibrant replacement (a choice). -/
def pointedFibrantReplacementLift (X W : Cᵒᵖ ⥤ PointedSSet.{u})
    (hW : F.IsFibrant ((forget C).obj W)) (τ : X ⟶ W) : F.pointedFibrantReplacement X ⟶ W :=
  (F.exists_pointedFibrantReplacement_lift X W hW τ).choose

/-- The chosen extension to the pointed fibrant replacement extends the given map. -/
@[reassoc]
lemma toPointedFibrantReplacement_lift (X W : Cᵒᵖ ⥤ PointedSSet.{u})
    (hW : F.IsFibrant ((forget C).obj W)) (τ : X ⟶ W) :
    F.toPointedFibrantReplacement X ≫ F.pointedFibrantReplacementLift X W hW τ = τ :=
  (F.exists_pointedFibrantReplacement_lift X W hW τ).choose_spec

/-- The fibrant replacement of a map of pointed spaces. -/
def pointedFibrantReplacementMap {X Y : Cᵒᵖ ⥤ PointedSSet.{u}} (f : X ⟶ Y) :
    F.pointedFibrantReplacement X ⟶ F.pointedFibrantReplacement Y where
  app V := Under.homMk ((F.fibrantReplacement.map ((forget C).map f)).app V)
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      ((congrFun (congrArg (fun g : (X.obj V).right ⟶
          (F.fibrantReplacement.obj ((forget C).obj Y)).obj V ↦ (g.app (op ⦋0⦌) : _ → _))
        (congrArg (fun t ↦ t.app V)
          (F.toFibrantReplacement.naturality ((forget C).map f))).symm) _).trans
        (congrArg (fun z ↦ ((F.toFibrantReplacement.app ((forget C).obj Y)).app V).app
          (op ⦋0⦌) z) (PointedSSet.app_point (f.app V) _)))))
  naturality V W g := by
    ext : 1
    exact (F.fibrantReplacement.map ((forget C).map f)).naturality g

/-- The map to the pointed fibrant replacement is natural. -/
lemma toPointedFibrantReplacement_naturality {X Y : Cᵒᵖ ⥤ PointedSSet.{u}} (f : X ⟶ Y) :
    F.toPointedFibrantReplacement X ≫ F.pointedFibrantReplacementMap f =
      f ≫ F.toPointedFibrantReplacement Y := by
  ext V : 3
  have h : (F.toFibrantReplacement.app ((forget C).obj X)).app V ≫
      (F.fibrantReplacement.map ((forget C).map f)).app V =
      (f.app V).right ≫ (F.toFibrantReplacement.app ((forget C).obj Y)).app V :=
    congrArg (fun t ↦ t.app V) (F.toFibrantReplacement.naturality ((forget C).map f)).symm
  exact h

/-- The pointed fibrant replacement preserves identities. -/
lemma pointedFibrantReplacementMap_id (X : Cᵒᵖ ⥤ PointedSSet.{u}) :
    F.pointedFibrantReplacementMap (𝟙 X) = 𝟙 _ := by
  ext V : 3
  have h : (F.fibrantReplacement.map ((forget C).map (𝟙 X))).app V = 𝟙 _ :=
    congrArg (fun t ↦ t.app V)
      ((congrArg F.fibrantReplacement.map ((forget C).map_id X)).trans
        (F.fibrantReplacement.map_id _))
  exact h

/-- The pointed fibrant replacement preserves composition. -/
lemma pointedFibrantReplacementMap_comp {X Y Z : Cᵒᵖ ⥤ PointedSSet.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    F.pointedFibrantReplacementMap (f ≫ g) =
      F.pointedFibrantReplacementMap f ≫ F.pointedFibrantReplacementMap g := by
  ext V : 3
  have h : (F.fibrantReplacement.map ((forget C).map (f ≫ g))).app V =
      (F.fibrantReplacement.map ((forget C).map f)).app V ≫
        (F.fibrantReplacement.map ((forget C).map g)).app V :=
    congrArg (fun t ↦ t.app V)
      ((congrArg F.fibrantReplacement.map ((forget C).map_comp f g)).trans
        (F.fibrantReplacement.map_comp _ _))
  exact h

/-- **The fibrant replacement functor of pointed spaces.** -/
@[simps]
def pointedFibrantReplacementFunctor : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ Cᵒᵖ ⥤ PointedSSet.{u} where
  obj := F.pointedFibrantReplacement
  map := F.pointedFibrantReplacementMap
  map_id := F.pointedFibrantReplacementMap_id
  map_comp := F.pointedFibrantReplacementMap_comp

/-- The map `X ⟶ R X` of pointed spaces, natural in `X`. -/
@[simps]
def toPointedFibrantReplacementFunctor : 𝟭 _ ⟶ F.pointedFibrantReplacementFunctor where
  app := F.toPointedFibrantReplacement
  naturality _ _ f := (F.toPointedFibrantReplacement_naturality f).symm

end SPshFrame

end AtlasOfSpheres
