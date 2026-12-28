import AtlasOfSpheres.Theory.Presheaf.SPshCylinder

/-!
# Representable spaces with a disjoint base point, and homotopies of maps out of them

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A map from the representable presheaf `y U` to a simplicial presheaf `Y` is a vertex of `Y(U)`, and
a based map from $`(y U)_+` to a pointed `W` is a vertex of `W(U)`. The file proves the same one
dimension higher: *an edge of `W(U)` is a pointed homotopy between the maps of its two ends*
(`SPshFrame.ptHomotopyOfEdge`). It also carries pointed homotopies through the adjunction between
$`K \wedge -` and $`\mathrm{Map}_*(K, -)` (`SPshFrame.PtHomotopy.uncurryConst`).

## Main definitions

* `SPshFrame.plus X`: the presheaf `X` with a disjoint base point; `plusDesc` extends a map of the
  underlying presheaves to it.
* `SPshFrame.repSpace U`: the representable presheaf as a discrete simplicial presheaf; `repDesc y`
  is the map given by a vertex `y`.

## Generality

Any category `C`, any constant `K`; no fibrancy is used. `MotivicSteinbergNull.lean` uses it for the
motivic site and the circle.

## References

None was read for this file.
-/

open CategoryTheory MonoidalCategory TauCeti Opposite Simplicial Limits MonoidalClosed

noncomputable section

universe u w

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type w} [Category.{u} C]

/-! ### A disjoint base point -/

/-- The simplicial presheaf `X` with a disjoint base point. -/
def plus (X : Cᵒᵖ ⥤ SSet.{u}) : Cᵒᵖ ⥤ PointedSSet.{u} := X ⋙ PointedSSet.addBasepoint

/-- The based map $`X_+ \to W` that extends a map of the underlying presheaves. -/
def plusDesc {X : Cᵒᵖ ⥤ SSet.{u}} {W : Cᵒᵖ ⥤ PointedSSet.{u}} (φ : X ⟶ (forget C).obj W) :
    plus X ⟶ W where
  app V := (PointedSSet.addBasepointHomEquiv _ _).symm (φ.app V)
  naturality _ _ f := (PointedSSet.addBasepointHomEquiv _ _).injective (φ.naturality f)

/-- On simplices of `X` the map `plusDesc φ` is `φ`. -/
lemma plusDesc_app_some {X : Cᵒᵖ ⥤ SSet.{u}} {W : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : X ⟶ (forget C).obj W) (V : Cᵒᵖ) (n : SimplexCategoryᵒᵖ) (x : (X.obj V).obj n) :
    ((plusDesc φ).app V).right.app n (some x) = (φ.app V).app n x := rfl

/-- The map $`X \to W` under a based map $`X_+ \to W`. -/
def plusRestrict {X : Cᵒᵖ ⥤ SSet.{u}} {W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : plus X ⟶ W) :
    X ⟶ (forget C).obj W where
  app V := PointedSSet.addBasepointHomEquiv _ _ (f.app V)
  naturality _ _ g := congrArg (PointedSSet.addBasepointHomEquiv _ _) (f.naturality g)

/-- The restriction of `plusDesc φ` followed by a based map. -/
lemma plusRestrict_plusDesc_comp {X : Cᵒᵖ ⥤ SSet.{u}} {W W' : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : X ⟶ (forget C).obj W) (g : W ⟶ W') :
    plusRestrict (plusDesc φ ≫ g) = φ ≫ (forget C).map g := rfl

/-! ### Maps out of a representable presheaf -/

/-- The representable presheaf `y U`, as a discrete simplicial presheaf. -/
def repSpace (U : C) : Cᵒᵖ ⥤ SSet.{u} := yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map $`y U \to Y` of a vertex of `Y(U)`, given as a map from the point. -/
def repDesc {U : C} {Y : Cᵒᵖ ⥤ SSet.{u}} (y : (Δ[0] : SSet.{u}) ⟶ Y.obj (op U)) :
    repSpace U ⟶ Y where
  app V :=
    { app n := ↾fun g : V.unop ⟶ U ↦ (Y.map g.op).app n (y.app n (SSet.stdSimplex.const 0 0 n))
      naturality n m θ := by
        ext g
        exact ConcreteCategory.congr_hom ((y ≫ Y.map (Quiver.Hom.op g)).naturality θ)
          (SSet.stdSimplex.const 0 0 n) }
  naturality V V' f := by
    ext n g
    exact ConcreteCategory.congr_hom
      (congrArg (fun t ↦ t.app n) (Y.map_comp (Quiver.Hom.op g) f)) _

/-- The map of a vertex `x` of `Y(U)` sends $`g \colon V \to U` to the restriction of `x` along
`g`. -/
lemma repDesc_app_vertex {U V : C} {Y : Cᵒᵖ ⥤ SSet.{u}} (x : (Y.obj (op U)) _⦋0⦌) (g : V ⟶ U) :
    ((repDesc (SSet.yonedaEquiv.symm x)).app (op V)).app (op ⦋0⦌) g = (Y.map g.op).app _ x := by
  have h : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 _) = x := by
    rw [SSet.yonedaEquiv_symm_zero]
    simp
  exact congrArg ((Y.map g.op).app (op ⦋0⦌)) h

/-- The vertex of a map out of $`y U`: its value at the identity. -/
def repVertex {U : C} {Y : Cᵒᵖ ⥤ SSet.{u}} (φ : repSpace U ⟶ Y) :
    (Δ[0] : SSet.{u}) ⟶ Y.obj (op U) where
  app n := ↾fun _ ↦ (φ.app (op U)).app n (𝟙 U)
  naturality _ _ θ := by
    ext _
    exact ConcreteCategory.congr_hom ((φ.app (op U)).naturality θ) (𝟙 U)

/-- *A map out of $`y U` is determined by its vertex* (Yoneda). -/
lemma repDesc_repVertex {U : C} {Y : Cᵒᵖ ⥤ SSet.{u}} (φ : repSpace U ⟶ Y) :
    repDesc (repVertex φ) = φ := by
  ext V n g
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (φ.naturality (Quiver.Hom.op g)) n) (𝟙 U)).symm.trans ?_
  exact congrArg ((φ.app V).app n) (Category.comp_id (X := V.unop) g)

/-- The vertex of the map given by a vertex is that vertex. -/
@[simp]
lemma repVertex_repDesc {U : C} {Y : Cᵒᵖ ⥤ SSet.{u}} (y : (Δ[0] : SSet.{u}) ⟶ Y.obj (op U)) :
    repVertex (repDesc y) = y := by
  ext n x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id (op U)) n) _).trans ?_
  exact congrArg (y.app n) (congrArg (fun t ↦ (t.app n) x)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _)))

/-- The map of a vertex, followed by a map, is the map of the image. -/
lemma repDesc_comp {U : C} {Y Y' : Cᵒᵖ ⥤ SSet.{u}} (y : (Δ[0] : SSet.{u}) ⟶ Y.obj (op U))
    (φ : Y ⟶ Y') : repDesc y ≫ φ = repDesc (y ≫ φ.app (op U)) := by
  ext V n g
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (Quiver.Hom.op g)) n) _

/-! ### An edge is a homotopy -/

/-- `W^{Δ[1]}` for a pointed simplicial set `W`, pointed by the constant path. -/
abbrev pathPt (W : PointedSSet.{u}) : PointedSSet.{u} :=
  Under.mk (W.hom ≫ SSet.KanComplex.toPoints W.right ≫ SSet.KanComplex.constPath W.right)

/-- The path object $`W^{\Delta[1]}` of a pointed space, pointed by the constant path. -/
def pathPointed (W : Cᵒᵖ ⥤ PointedSSet.{u}) : Cᵒᵖ ⥤ PointedSSet.{u} where
  obj V := pathPt (W.obj V)
  map {V V'} f := Under.homMk ((ihom (Δ[1] : SSet.{u})).map (W.map f).right)
    (((Category.id_comp _).symm.trans (SSet.KanComplex.comp_toPoints_constPath_natural (𝟙 _)
      (W.map f).right _ _ ((Category.id_comp _).trans (Under.w (W.map f)).symm))).symm)
  map_id V := by
    ext : 1
    exact (congrArg (ihom (Δ[1] : SSet.{u})).map (congrArg CommaMorphism.right (W.map_id V))).trans
      ((ihom _).map_id _)
  map_comp f g := by
    ext : 1
    exact (congrArg (ihom (Δ[1] : SSet.{u})).map
      (congrArg CommaMorphism.right (W.map_comp f g))).trans ((ihom _).map_comp _ _)

/-- An edge `e` of `X`, as a vertex of $`X^{\Delta[1]}`. -/
def edgePath {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  curry (SemiCartesianMonoidalCategory.fst _ _ ≫ e)

/-- The ends of the vertex `edgePath e` are the ends of `e`. -/
lemma edgePath_pre {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (j : Fin 2) :
    edgePath e ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X =
      (SSet.stdSimplex.δ j ≫ e) ≫ SSet.KanComplex.toPoints X := by
  rw [edgePath, curry_pre_app, SSet.KanComplex.toPoints, ← curry_natural_left]
  congr 1
  rw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SemiCartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) _)
      (SemiCartesianMonoidalCategory.snd _ _)]

/-- A based map $`X_+ \to W^{\Delta[1]}` has a given end if its restriction to `X` has:
both sides are based maps out of $`X_+`. -/
lemma right_comp_pre_of_addBasepoint {X : SSet.{u}} {W : PointedSSet.{u}} (j : Fin 2)
    (p : PointedSSet.addBasepoint.obj X ⟶ pathPt W) (g : PointedSSet.addBasepoint.obj X ⟶ W)
    (h : PointedSSet.addBasepointHomEquiv _ _ p ≫
      (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app W.right =
      PointedSSet.addBasepointHomEquiv _ _ g ≫ SSet.KanComplex.toPoints W.right) :
    p.right ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app W.right =
      g.right ≫ SSet.KanComplex.toPoints W.right := by
  let T : PointedSSet.{u} := Under.mk (W.hom ≫ SSet.KanComplex.toPoints W.right)
  let q : pathPt W ⟶ T :=
    Under.homMk ((pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app W.right) (by
      change (W.hom ≫ SSet.KanComplex.toPoints W.right ≫ SSet.KanComplex.constPath W.right) ≫ _ = _
      rw [Category.assoc, Category.assoc, SSet.KanComplex.constPath_pre_δ, Category.comp_id]
      rfl)
  let r : W ⟶ T := Under.homMk (SSet.KanComplex.toPoints W.right) rfl
  have key : p ≫ q = g ≫ r := (PointedSSet.addBasepointHomEquiv _ _).injective
    ((PointedSSet.addBasepointHomEquiv_comp p q).trans
      (h.trans (PointedSSet.addBasepointHomEquiv_comp g r).symm))
  exact congrArg CommaMorphism.right key

/-- *An edge of `W(U)` is a pointed homotopy*: two based maps $`(y U)_+ \to W` whose vertices are
the ends `δ 0` and `δ 1` of an edge `e` of `W(U)` are pointed homotopic. -/
def ptHomotopyOfEdge {U : C} {W : Cᵒᵖ ⥤ PointedSSet.{u}} (f f' : plus (repSpace U) ⟶ W)
    (e : (Δ[1] : SSet.{u}) ⟶ (W.obj (op U)).right)
    (h₀ : SSet.stdSimplex.δ 0 ≫ e = repVertex (plusRestrict f))
    (h₁ : SSet.stdSimplex.δ 1 ≫ e = repVertex (plusRestrict f')) : PtHomotopy C f f' :=
  let P : plus (repSpace U) ⟶ pathPointed W :=
    plusDesc (repDesc (Y := (forget C).obj (pathPointed W)) (edgePath e))
  have key (j : Fin 2) (g : plus (repSpace U) ⟶ W)
      (hg : SSet.stdSimplex.δ j ≫ e = repVertex (plusRestrict g)) (V : Cᵒᵖ) :
      (P.app V).right ≫
        (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (W.obj V).right =
        (g.app V).right ≫ SSet.KanComplex.toPoints (W.obj V).right := by
    let ev : (forget C).obj (pathPointed W) ⟶
        ((cotensor C).obj (op (Δ[0] : SSet.{u}))).obj ((forget C).obj W) :=
      { app V := (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (W.obj V).right
        naturality _ _ f :=
          (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).naturality (W.map f).right }
    let tp : (forget C).obj W ⟶
        ((cotensor C).obj (op (Δ[0] : SSet.{u}))).obj ((forget C).obj W) :=
      { app V := SSet.KanComplex.toPoints (W.obj V).right
        naturality _ _ f := (SSet.KanComplex.toPoints_naturality (W.map f).right).symm }
    have h : repDesc (Y := (forget C).obj (pathPointed W)) (edgePath e) ≫ ev =
        plusRestrict g ≫ tp :=
      (repDesc_comp _ _).trans ((congrArg repDesc ((edgePath_pre e j).trans
        (congrArg (· ≫ tp.app (op U)) hg))).trans ((repDesc_comp _ _).symm.trans
          (congrArg (· ≫ tp) (repDesc_repVertex (plusRestrict g)))))
    exact right_comp_pre_of_addBasepoint j (P.app V) (g.app V) (NatTrans.congr_app h V)
  PtHomotopy.ofPath ((forget C).map P) (fun V ↦ Under.w (P.app V)) (key 0 f h₀) (key 1 f' h₁)

/-! ### Homotopies and adjoints -/

/-- Moving a map from the unit past a braiding. -/
@[reassoc]
lemma whiskerRight_braiding_whiskerRight {D : Type*} [Category D] [MonoidalCategory D]
    [BraidedCategory D] {X K A : D} (b : 𝟙_ D ⟶ X) :
    b ▷ (K ⊗ A) ≫ (α_ X K A).inv ≫ (β_ X K).hom ▷ A ≫ (α_ K X A).hom =
      (λ_ (K ⊗ A)).hom ≫ K ◁ ((λ_ A).inv ≫ b ▷ A) := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle, braiding_tensorUnit_left, MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- *A pointed homotopy of maps to $`\mathrm{Map}_*(K, W)` gives one of the adjoint maps
$`K \wedge A \to W`.* -/
def PtHomotopy.uncurryConst (K : PointedSSet.{u}) {A W : Cᵒᵖ ⥤ PointedSSet.{u}}
    {f f' : A ⟶ (SPshFrame.mapsFrom C K).obj W} (P : PtHomotopy C f f') :
    PtHomotopy C ((Functor.const Cᵒᵖ).obj K ◁ f ≫ evalConst K W)
      ((Functor.const Cᵒᵖ).obj K ◁ f' ≫ evalConst K W) where
  H := (α_ _ _ _).inv ≫ (β_ cylinder _).hom ▷ A ≫ (α_ _ _ _).hom ≫
    (Functor.const Cᵒᵖ).obj K ◁ P.H ≫ evalConst K W
  ι₀ := by
    rw [whiskerRight_braiding_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, P.ι₀, Iso.inv_hom_id_assoc]
  ι₁ := by
    rw [whiskerRight_braiding_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, P.ι₁, Iso.inv_hom_id_assoc]

/-- A pointed homotopy followed by a map. -/
def PtHomotopy.compRight {A W W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f f' : A ⟶ W} (P : PtHomotopy C f f')
    (g : W ⟶ W') : PtHomotopy C (f ≫ g) (f' ≫ g) where
  H := P.H ≫ g
  ι₀ := by rw [← Category.assoc, P.ι₀, Category.assoc]
  ι₁ := by rw [← Category.assoc, P.ι₁, Category.assoc]

/-- The zero map to $`\mathrm{Map}_*(K, W)` is adjoint to the zero map. -/
lemma whiskerLeft_zero_evalConst (K : PointedSSet.{u}) (A W : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (Functor.const Cᵒᵖ).obj K ◁ (0 : A ⟶ (mapsFrom C K).obj W) ≫ evalConst K W = 0 := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  change K ◁ (0 : A.obj V ⟶ _) ≫ (evalConst K W).app V = 0
  rw [← id_tensorHom, PtSSet.tensorHom_zero, zero_comp]

/-- *A map out of $`K \wedge A` is null if its adjoint is.* -/
def PtHomotopy.zeroOfCurryConst (K : PointedSSet.{u}) {A W : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : (Functor.const Cᵒᵖ).obj K ⊗ A ⟶ W) (P : PtHomotopy C (curryConst K φ) 0) :
    PtHomotopy C φ 0 := by
  have h := P.uncurryConst K
  rwa [curryConst_evalConst, whiskerLeft_zero_evalConst] at h

end SPshFrame

end AtlasOfSpheres
