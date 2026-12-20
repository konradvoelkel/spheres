import AtlasOfSpheres.Theory.Simplicial.SingularPath
import AtlasOfSpheres.Theory.Simplicial.PointedLoops
import AtlasOfSpheres.Theory.Equivariant.EquivariantMapping
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Based paths in the singular simplicial set of a pointed space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The singular simplicial set of a pointed space `(X, x₀)` as a pointed simplicial set
(`PtSSet.sing`), and the based simplicial paths in it as continuous paths: the map
`PtSSet.pathTop : Map_*(Δ[1], Sing X) ⟶ Sing C(I, X)` (`Δ[1]` is pointed at the vertex `1`), the
paths of which end at `x₀` (`pathTop_one`) and start at their value at the vertex `0`
(`pathTop_zero`).

## Main definitions

* `PtSSet.sing X x₀`: the singular simplicial set of a pointed space, pointed by `x₀`;
  `PtSSet.singMap`, the map of a based map.
* `PtSSet.pathTop`: the continuous paths of the based simplicial paths.
* `PtSSet.pathSpaceMap`, `PtSSet.pathVal`, `PtSSet.pairMap`: composition of paths with a map, the
  values of a family of paths, and pairs of maps into a subspace of a product.

## Main results

* `PtSSet.pathTop_one`, `PtSSet.pathTop_zero`: the ends of the continuous paths.
* `PtSSet.pathTop_natural`: `pathTop` is natural in based maps.

## Generality

Any pointed topological space in any universe.

## References

None read for this file: the constructions are direct.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti unitInterval Convexity

noncomputable section

namespace AtlasOfSpheres

open SSet.KanComplex

namespace PtSSet

section Ends

variable (K : PointedSSet.{u})

/-- The ends map `∂Δ[1] ⊗ K ⟶ K` is the curried projection away from the boundary. -/
lemma toEnds_app_eq : toEnds.app K =
    MonoidalClosed.curry (boundaryIntervalToUnit ▷ K ≫ (λ_ K).hom) := by
  change (MonoidalClosed.unitNatIso.hom).app K ≫ (MonoidalClosed.pre _).app K = _
  have h : (MonoidalClosed.unitNatIso.hom).app K = MonoidalClosed.curry (λ_ K).hom := by
    rw [MonoidalClosed.curry_eq]
    simp [MonoidalClosed.unitNatIso, conjugateEquiv_apply_app]
  rw [h]
  exact MonoidalClosed.curry_pre_app _ _

/-- The map `toEnds K z : ∂Δ[1] ⟶ K` has the value `z` at the vertex `0`. -/
lemma toEnds_app_val {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (z : K.right.obj n)
    (c : (Δ[0] : SSet.{u}).obj m) :
    ((toEnds.app K).right.app n z).val.app m f ((SSet.boundary.ι (n := 0) 1).app m c) =
      K.right.map f z := by
  have h : (boundaryIntervalToUnit.{u}).right.app m ((SSet.boundary.ι (n := 0) 1).app m c) =
      PointedSSet.tensorUnitSimplex m :=
    congrArg (fun g ↦ g.app m c)
      (SSet.boundary.ι_descOne (PointedSSet.tensorUnitSimplex.{u} (op ⦋0⦌))
        ((𝟙_ PointedSSet.{u}).point _) 1)
  rw [toEnds_app_eq]
  refine (PointedSSet.curry_right_app_coe_app_apply _ z f _).trans ?_
  change (λ_ K).hom.right.app m (PointedSSet.smashMk (boundaryIntervalToUnit.right.app m _) _) = _
  rw [h]
  exact PointedSSet.leftUnitor_hom_app_smashMk _

end Ends

/-! ### The singular simplicial set of a pointed space -/

/-- The singular simplicial set of a pointed space. -/
def sing (X : TopCat.{u}) (x₀ : X) : PointedSSet.{u} :=
  Under.mk (Y := TopCat.toSSet.obj X)
    { app n := ↾fun _ ↦ (X.toSSetObjEquiv n).symm (ContinuousMap.const _ x₀)
      naturality _ _ _ := by ext; rfl }

variable (X : TopCat.{u}) (x₀ : X)

/-- The base point of the singular simplicial set is the constant simplex at the base point. -/
lemma toSSetObjEquiv_point (n : SimplexCategoryᵒᵖ) (w) :
    X.toSSetObjEquiv n ((sing X x₀).point n) w = x₀ := rfl

/-- The base vertex of the singular simplicial set is the base point. -/
lemma sing_point_zero : (sing X x₀).point (op ⦋0⦌) = TopCat.toSSetObj₀Equiv.symm x₀ := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The map of the singular simplicial sets of a based map. -/
def singMap {X Y : TopCat.{u}} {x₀ : X} {y₀ : Y} (f : X ⟶ Y) (hf : f x₀ = y₀) :
    sing X x₀ ⟶ sing Y y₀ :=
  Under.homMk (TopCat.toSSet.map f) (by
    ext n a
    apply (Y.toSSetObjEquiv _).injective
    ext w
    exact hf)

/-- The singular simplicial set of a pointed space is a Kan complex. -/
instance : SSet.KanComplex (sing X x₀).right := TopCat.kanComplex_toSSet_obj X

/-- The inverse of `singPath`. -/
def singPathInv : (ihom (Δ[1] : SSet.{u})).obj (TopCat.toSSet.obj X) ⟶
    TopCat.toSSet.obj (pathSpace X) :=
  (asIso (singPath X)).inv

/-- The continuous paths of the based simplicial paths. -/
def pathTop : (paths (sing X x₀)).right ⟶ TopCat.toSSet.obj (pathSpace X) :=
  pathsι (sing X x₀) ≫ singPathInv X

/-- Followed by `singPath`, the continuous path of a based simplicial path is the simplicial path
itself. -/
lemma pathTop_singPath : pathTop X x₀ ≫ singPath X = pathsι (sing X x₀) :=
  (Category.assoc _ _ _).trans ((congrArg (pathsι (sing X x₀) ≫ ·)
    (asIso (singPath X)).inv_hom_id).trans (Category.comp_id _))

variable {X x₀}

/-- The uncurried map at a simplex of `Δ[1]` and a simplex of `A`. -/
lemma uncurry_app_apply {A Y : SSet.{u}} (h : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    {n : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{u}).obj n) (a : A.obj n) :
    (MonoidalClosed.uncurry h).app n (c, a) = (h.app n a).app n (𝟙 n) c := rfl

/-- `singPath` evaluates a continuous path family at a simplex of `Δ[1]` by `singEval`. -/
lemma singPath_app_val {n : SimplexCategoryᵒᵖ} (q : (TopCat.toSSet.obj (pathSpace X)).obj n)
    (c : (Δ[1] : SSet.{u}).obj n) :
    ((singPath X).app n q).app n (𝟙 n) c = (singEval X).app n (c, q) :=
  (uncurry_app_apply (singPath X) c q).symm.trans
    (congrArg (fun g : (Δ[1] : SSet.{u}) ⊗ TopCat.toSSet.obj (pathSpace X) ⟶ TopCat.toSSet.obj X ↦
      g.app n (c, q)) (MonoidalClosed.uncurry_curry (singEval X)))

/-- The inclusion of the based paths is the underlying unbased path. -/
lemma pathsι_app_apply {K : PointedSSet.{u}} {n : SimplexCategoryᵒᵖ} (p : (paths K).right.obj n) :
    (pathsι K).app n p = p.val := rfl

/-- The value of a based simplicial path, through the continuous path. -/
lemma pathTop_apply {n : SimplexCategoryᵒᵖ} (p : (paths (sing X x₀)).right.obj n)
    (c : (Δ[1] : SSet.{u}).obj n) (w) :
    ((pathSpace X).toSSetObjEquiv n ((pathTop X x₀).app n p) w : C(I, X))
      (StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv c))) =
    X.toSSetObjEquiv n (p.val.app n (𝟙 n) c) w := by
  have h : (singPath X).app n ((pathTop X x₀).app n p) = (pathsι (sing X x₀)).app n p :=
    congrArg (fun g : (paths (sing X x₀)).right ⟶ _ ↦ g.app n p) (pathTop_singPath X x₀)
  have h' := singPath_app_val ((pathTop X x₀).app n p) c
  have h'' := (congrArg (fun q : ((ihom (Δ[1] : SSet.{u})).obj (TopCat.toSSet.obj X)).obj n ↦
    q.app n (𝟙 n) c) h).symm.trans h'
  exact (congrArg (fun t ↦ X.toSSetObjEquiv n t w) h'').symm

/-- The paths end at the base point. -/
lemma pathTop_one {n : SimplexCategoryᵒᵖ} (p : (paths (sing X x₀)).right.obj n) (w) :
    ((pathSpace X).toSSetObjEquiv _ ((pathTop X x₀).app _ p) w : C(I, X)) 1 = x₀ := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  let c : (Δ[0] : SSet.{u}) _⦋n⦌ := SSet.stdSimplex.const 0 0 _
  rw [← homeomorphI_map_δ_zero w c]
  refine (pathTop_apply p _ w).trans ?_
  have h := p.property _ (𝟙 _)
  refine Eq.trans ?_ (toSSetObjEquiv_point X x₀ _ w)
  refine congrArg (fun t ↦ X.toSSetObjEquiv _ t w) (Eq.trans ?_ h)
  rfl

/-- The paths start at the value at the vertex `0`. -/
lemma pathTop_zero {n : SimplexCategoryᵒᵖ} (p : (paths (sing X x₀)).right.obj n)
    (z : (sing X x₀).right.obj n)
    (h : (pathMap (sing X x₀)).right.app _ p = (toEnds.app (sing X x₀)).right.app _ z) (w) :
    ((pathSpace X).toSSetObjEquiv _ ((pathTop X x₀).app _ p) w : C(I, X)) 0 =
      X.toSSetObjEquiv _ z w := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  let c : (Δ[0] : SSet.{u}) _⦋n⦌ := SSet.stdSimplex.const 0 0 _
  rw [← homeomorphI_map_δ_one w c]
  refine (pathTop_apply p _ w).trans ?_
  refine congrArg (fun t ↦ X.toSSetObjEquiv _ t w) ?_
  refine Eq.trans ?_ ((congrArg (fun t ↦ t.val.app _ (𝟙 _) ((SSet.boundary.ι (n := 0) 1).app _ c))
    h).trans ((toEnds_app_val _ (𝟙 _) z c).trans ?_))
  · rfl
  · exact ConcreteCategory.congr_hom ((sing X x₀).right.map_id _) z

/-- Composition of paths with a map. -/
def pathSpaceMap {X Y : TopCat.{u}} (f : X ⟶ Y) : pathSpace X ⟶ pathSpace Y :=
  TopCat.ofHom ⟨fun p : C(I, X) ↦ f.hom.comp p, by fun_prop⟩

/-- `singPath` is natural in the space. -/
lemma singPath_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.toSSet.map (pathSpaceMap f) ≫ singPath Y =
      singPath X ≫ (ihom (Δ[1] : SSet.{u})).map (TopCat.toSSet.map f) := by
  rw [singPath, singPath, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right]
  rfl

/-- The continuous paths of the based simplicial paths are natural in the based map. -/
lemma pathTop_natural {X Y : TopCat.{u}} {x₀ : X} {y₀ : Y} (f : X ⟶ Y) (hf : f x₀ = y₀) :
    ((PointedSSet.ihom interval).map (singMap f hf)).right ≫ pathTop Y y₀ =
      pathTop X x₀ ≫ TopCat.toSSet.map (pathSpaceMap f) := by
  have hm : Mono (singPath Y) := inferInstance
  refine hm.right_cancellation _ _ ?_
  rw [Category.assoc, pathTop_singPath, Category.assoc, singPath_natural, ← Category.assoc,
    pathTop_singPath]
  rfl

/-- A value of a family of paths. -/
def pathVal {X : TopCat.{u}} {A : SSet.{u}} (g : A ⟶ TopCat.toSSet.obj (pathSpace X))
    (n : SimplexCategoryᵒᵖ) (a : A.obj n)
    (w : StdSimplex ℝ (Fin (n.unop.len + 1))) (t : I) : X :=
  ((pathSpace X).toSSetObjEquiv n (g.app n a) w : C(I, X)) t

/-- The values of a family of paths, composed with a map, are the images of the values. -/
lemma pathVal_comp_pathSpaceMap {X Y : TopCat.{u}} {A : SSet.{u}}
    (g : A ⟶ TopCat.toSSet.obj (pathSpace X)) (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (a : A.obj n)
    (w) (t : I) :
    pathVal (g ≫ TopCat.toSSet.map (pathSpaceMap f)) n a w t = f (pathVal g n a w t) := rfl

/-- The continuous paths of the base point of the based paths factor through the point: they are the
constant paths at the base point. -/
lemma paths_hom_pathTop (X : TopCat.{u}) (x₀ : X) :
    (paths (sing X x₀)).hom ≫ pathTop X x₀ =
      ((paths (sing (TopCat.of PUnit.{u + 1}) PUnit.unit)).hom ≫ pathTop _ _) ≫
        TopCat.toSSet.map (pathSpaceMap (TopCat.ofHom (ContinuousMap.const _ x₀))) := by
  have h := pathTop_natural (X := TopCat.of PUnit.{u + 1}) (x₀ := PUnit.unit) (y₀ := x₀)
    (TopCat.ofHom (ContinuousMap.const _ x₀)) rfl
  rw [Category.assoc, ← h, ← Category.assoc]
  exact congrArg (· ≫ pathTop X x₀) (Under.w ((PointedSSet.ihom interval).map _)).symm

/-- The base point of the based paths is the constant path. -/
lemma pathTop_point (X : TopCat.{u}) (x₀ : X) {n : SimplexCategoryᵒᵖ} (a : (Δ[0] : SSet.{u}).obj n)
    (w) (t : I) : pathVal ((paths (sing X x₀)).hom ≫ pathTop X x₀) n a w t = x₀ := by
  rw [paths_hom_pathTop, pathVal_comp_pathSpaceMap]
  rfl

section PairMap

variable {T : SSet.{u}} {A B : TopCat.{u}} (P : A × B → Prop)
  (a : T ⟶ TopCat.toSSet.obj A) (b : T ⟶ TopCat.toSSet.obj B)
  (h : ∀ n (z : T.obj n) w, P (A.toSSetObjEquiv n (a.app n z) w, B.toSSetObjEquiv n (b.app n z) w))

/-- A pair of maps to singular simplicial sets with values in a subspace of the product. -/
def pairMap : T ⟶ TopCat.toSSet.obj (TopCat.of {q : A × B // P q}) where
  app n := ↾fun z ↦ ((TopCat.of {q : A × B // P q}).toSSetObjEquiv n).symm
    ⟨fun w ↦ ⟨(A.toSSetObjEquiv n (a.app n z) w, B.toSSetObjEquiv n (b.app n z) w), h n z w⟩,
      ((ContinuousMap.continuous _).prodMk (ContinuousMap.continuous _)).subtype_mk _⟩
  naturality n m f := by
    ext z
    apply ((TopCat.of {q : A × B // P q}).toSSetObjEquiv _).injective
    have ha : a.app m (T.map f z) = (TopCat.toSSet.obj A).map f (a.app n z) :=
      NatTrans.naturality_apply a f z
    have hb : b.app m (T.map f z) = (TopCat.toSSet.obj B).map f (b.app n z) :=
      NatTrans.naturality_apply b f z
    refine ContinuousMap.ext fun w ↦ Subtype.ext ?_
    change (A.toSSetObjEquiv m (a.app m (T.map f z)) w,
      B.toSSetObjEquiv m (b.app m (T.map f z)) w) = _
    rw [ha, hb]
    rfl

/-- The value of `pairMap` at a simplex is the pair of the values. -/
lemma pairMap_apply (n : SimplexCategoryᵒᵖ) (z : T.obj n) (w) :
    (TopCat.of {q : A × B // P q}).toSSetObjEquiv n ((pairMap P a b h).app n z) w =
      ⟨(A.toSSetObjEquiv n (a.app n z) w, B.toSSetObjEquiv n (b.app n z) w), h n z w⟩ := rfl

end PairMap

end PtSSet

end AtlasOfSpheres
