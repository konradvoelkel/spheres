import AtlasOfSpheres.Theory.Presheaf.SPshHomotopy

/-!
# The cylinder of pointed simplicial presheaves contracts, and pointed homotopies extend to `R X`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The frame part of "homotopic maps of spectra are equal in the stable category", shared by the
motivic spectra (`Theory/Stable/Motivic/MotivicSpectrumHomotopy.lean`) and the `C₂`-spectra
(`Theory/Stable/C2/C2SpectrumHomotopy.lean`).

## Main definitions and results

* `SPshFrame.exists_path_of_path`: two maps to a fibrant presheaf whose restrictions along a
  `J`-cofibration are joined by a path are joined by a path extending it (for any frame with
  `CotensorData`); `SPshFrame.nonempty_ptHomotopy_of_ptHomotopy`: **a pointed homotopy on `X`
  extends to the fibrant replacement `R X`**, between maps `R X ⟶ W` to a fibrant pointed space.
  It generalizes `SPshFrame.nonempty_ptHomotopy_of_comp_eq` (`SPshHomotopy.lean`), the case of
  the constant homotopy.
* `SPshFrame.cylinderContraction`: `max : Δ[1]₊ ∧ Δ[1]₊ ⟶ Δ[1]₊` is a pointed homotopy from the
  collapse onto an end to the identity; `SPshFrame.PtHomotopy.whiskerRight`: smashing with an
  object keeps pointed homotopies.

## Generality

Pointed simplicial presheaves on any category `C`; the extension to `R X` for any frame on `C`
with `CotensorData`, `C` essentially small.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, §II.3 (simplicial model categories, homotopies through a cylinder). Not read
  for this file; the arguments are the standard ones.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti MonoidalClosed

noncomputable section

universe u w

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type w} [Category.{u} C]

open SSet.KanComplex in
/-- A path whose ends are `i ≫ a` and `i ≫ b` restricts on the boundary to `i ≫ (a, b)`. -/
lemma comp_pre_boundary_of_ends {T T' X : SSet.{u}} (P : T' ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (i : T' ⟶ T) (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X)
    (ha : P ≫ (pre (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = i ≫ a)
    (hb : P ≫ (pre (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = i ≫ b) :
    P ≫ (pre (SSet.boundary.{u} 1).ι).app X = i ≫ boundaryOnePair a b := by
  apply boundaryOne_hom_ext
  intro j
  rw [Category.assoc, Category.assoc, boundaryOnePair_pre, ← NatTrans.comp_app, ← pre_map,
    SSet.boundary.ι_ι]
  fin_cases j
  · exact ha
  · exact hb

open SSet.KanComplex in
/-- Two maps to a fibrant presheaf whose restrictions along a map with the left lifting property
against the `J`-fibrations are joined by a path are themselves joined by a path extending it. -/
theorem exists_path_of_path [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})] [HasLimitsOfShape Cᵒᵖ SSet.{u}]
    {F : SPshFrame C} (D : CotensorData F) {A B Y : Cᵒᵖ ⥤ SSet.{u}} (hY : F.IsFibrant Y)
    (i : A ⟶ B) (hi : F.J.rlp.llp i) (g g' : B ⟶ Y)
    (P : A ⟶ ((cotensor C).obj (op (Δ[1] : SSet.{u}))).obj Y)
    (hP₀ : ∀ V, P.app V ≫ (pre (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
      i.app V ≫ g.app V ≫ toPoints (Y.obj V))
    (hP₁ : ∀ V, P.app V ≫ (pre (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
      i.app V ≫ g'.app V ≫ toPoints (Y.obj V)) :
    ∃ H : B ⟶ ((cotensor C).obj (op (Δ[1] : SSet.{u}))).obj Y,
      (∀ V, H.app V ≫ (pre (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        g.app V ≫ toPoints (Y.obj V)) ∧
      (∀ V, H.app V ≫ (pre (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        g'.app V ≫ toPoints (Y.obj V)) ∧
      ∀ V, i.app V ≫ H.app V = P.app V := by
  let ends : B ⟶ ((cotensor C).obj (op (∂Δ[1] : SSet.{u}))).obj Y :=
    { app V := boundaryOnePair (g.app V ≫ toPoints (Y.obj V)) (g'.app V ≫ toPoints (Y.obj V))
      naturality V W f := boundaryOnePair_natural (B.map f) (Y.map f) _ _ _ _
        (comp_toPoints_natural _ _ _ _ (g.naturality f))
        (comp_toPoints_natural _ _ _ _ (g'.naturality f)) }
  have := hi _ (IsFibrant.rlp_cotensor_map D hY (SSet.boundary.{u} 1).ι)
  have sq : CommSq P i (((cotensor C).map (SSet.boundary.{u} 1).ι.op).app Y) ends := ⟨by
    ext V : 2
    exact comp_pre_boundary_of_ends (P.app V) (i.app V) _ _ (hP₀ V) (hP₁ V)⟩
  have hl (j : Fin 2) (V : Cᵒᵖ) :
      sq.lift.app V ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        ![g.app V ≫ toPoints (Y.obj V), g'.app V ≫ toPoints (Y.obj V)] j :=
    comp_pre_δ_of_comp_pre_boundary _ _ _ (congrArg (fun t ↦ t.app V) sq.fac_right) j
  exact ⟨sq.lift, hl 0, hl 1, fun V ↦ congrArg (fun t ↦ t.app V) sq.fac_left⟩

/-- The path of a pointed homotopy is natural. -/
lemma pathOfHomotopy_natural {A A' W W' : PointedSSet.{u}}
    (H : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A ⟶ W)
    (H' : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A' ⟶ W') (a : A ⟶ A') (b : W ⟶ W')
    (h : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ◁ a ≫ H' = H ≫ b) :
    a.right ≫ pathOfHomotopy H' = pathOfHomotopy H ≫ (ihom (Δ[1] : SSet.{u})).map b.right := by
  rw [pathOfHomotopy, pathOfHomotopy, ← curry_natural_left, ← curry_natural_right]
  congr 1
  ext n ⟨v, x⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.right h) n)
    (PointedSSet.smashMk (X := PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u})) (some v) x)

/-- The path `A ⟶ W ^ Δ[1]` of a pointed homotopy `Δ[1]₊ ∧ A ⟶ W`, natural in the object. -/
def pathOfHomotopyNat {A W : Cᵒᵖ ⥤ PointedSSet.{u}} (H : cylinder ⊗ A ⟶ W) :
    (forget C).obj A ⟶ ((cotensor C).obj (op (Δ[1] : SSet.{u}))).obj ((forget C).obj W) where
  app V := pathOfHomotopy (H.app V)
  naturality _ _ f := pathOfHomotopy_natural _ _ _ _ (H.naturality f)

/-- **A pointed homotopy on `X` extends to the fibrant replacement**: maps `R X ⟶ W` to a
fibrant pointed space whose restrictions to `X` are pointed homotopic are pointed homotopic. -/
theorem nonempty_ptHomotopy_of_ptHomotopy [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})]
    [HasLimitsOfShape Cᵒᵖ SSet.{u}] [EssentiallySmall.{u} C] {F : SPshFrame C}
    (D : CotensorData F) {X W : Cᵒᵖ ⥤ PointedSSet.{u}} (hW : F.IsFibrant ((forget C).obj W))
    (l l' : F.pointedFibrantReplacement X ⟶ W)
    (P : PtHomotopy C (F.toPointedFibrantReplacement X ≫ l)
      (F.toPointedFibrantReplacement X ≫ l')) :
    Nonempty (PtHomotopy C l l') := by
  obtain ⟨H, h₀, h₁, hA⟩ := exists_path_of_path D hW
    (F.toFibrantReplacement.app ((forget C).obj X)) (F.toFibrantReplacement_mem _)
    ((forget C).map l) ((forget C).map l') (pathOfHomotopyNat P.H)
    (fun V ↦ (pathOfHomotopy_pre _ 0 _ (NatTrans.congr_app P.ι₀ V)).trans (Category.assoc _ _ _))
    (fun V ↦ (pathOfHomotopy_pre _ 1 _ (NatTrans.congr_app P.ι₁ V)).trans (Category.assoc _ _ _))
  refine ⟨PtHomotopy.ofPath H (fun V ↦ ?_) h₀ h₁⟩
  rw [← Under.w ((F.toPointedFibrantReplacement X).app V)]
  change ((X.obj V).hom ≫ (F.toFibrantReplacement.app ((forget C).obj X)).app V) ≫ H.app V = _
  exact (Category.assoc _ _ _).trans ((congrArg _ (hA V)).trans
    (hom_comp_pathOfHomotopy (P.H.app V)))

/-- The maximum `Δ[1] × Δ[1] ⟶ Δ[1]` of two simplices, vertexwise. -/
def stdSimplexOneMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app n := TypeCat.ofHom fun p ↦ SSet.stdSimplex.objMk
    (SSet.stdSimplex.asOrderHom p.1 ⊔ SSet.stdSimplex.asOrderHom p.2)
  naturality n m f := by
    ext ⟨a, b⟩
    rfl

/-- The maximum with the vertex `δ 0` (the vertex `1`) is that vertex. -/
lemma stdSimplexOneMax_vertex_zero (n : SimplexCategoryᵒᵖ) (v : (Δ[1] : SSet.{u}).obj n) :
    stdSimplexOneMax.app n ((SSet.stdSimplex.δ 0).app n (SSet.stdSimplex.const 0 0 n), v) =
      (SSet.stdSimplex.δ 0).app n (SSet.stdSimplex.const 0 0 n) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  change (1 : Fin 2) ⊔ _ = 1
  exact sup_eq_left.2 le_top

/-- The maximum with the vertex `δ 1` (the vertex `0`) is the other simplex. -/
lemma stdSimplexOneMax_vertex_one (n : SimplexCategoryᵒᵖ) (v : (Δ[1] : SSet.{u}).obj n) :
    stdSimplexOneMax.app n ((SSet.stdSimplex.δ 1).app n (SSet.stdSimplex.const 0 0 n), v) = v := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  change (0 : Fin 2) ⊔ _ = _
  exact bot_sup_eq _

/-- The cylinder `Δ[1]₊` of pointed simplicial sets. -/
abbrev cyl₀ : PointedSSet.{u} := PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u})

/-- `max` on the cartesian product of `Δ[1]₊` with itself, the base point where a factor is. -/
def cylinderMaxApp : cyl₀.{u}.right ⊗ cyl₀.{u}.right ⟶ cyl₀.{u}.right where
  app n := TypeCat.ofHom fun p ↦
    Option.bind p.1 fun s ↦ Option.map (fun t ↦ stdSimplexOneMax.app n (s, t)) p.2
  naturality n m f := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> rfl

/-- The map `Δ[1]₊ ∧ Δ[1]₊ ⟶ Δ[1]₊`, `s ∧ t ↦ max s t`. -/
def cylinderMax : cyl₀.{u} ⊗ cyl₀.{u} ⟶ cyl₀.{u} :=
  PointedSSet.smashLift cylinderMaxApp (fun _ _ ↦ rfl) (fun _ x ↦ by cases x <;> rfl)

/-- The collapse `Δ[1]₊ ⟶ S⁰`. -/
def cylinderCollapse : cyl₀.{u} ⟶ 𝟙_ PointedSSet.{u} :=
  (PointedSSet.addBasepointHomEquiv _ _).symm (SSet.const (PointedSSet.tensorUnitSimplex _))

/-- Each end of `Δ[1]₊` followed by the collapse is the identity of `S⁰`. -/
lemma ofVertex_cylinderCollapse (j : Fin 2) :
    PtSSet.ofVertex (some (cylinderVertex.{u} j)) ≫ cylinderCollapse = 𝟙 _ :=
  PtSSet.unit_hom_ext rfl

/-- `max` with the vertex `δ 0` is constant at that vertex. -/
lemma ofVertex_zero_whiskerRight_cylinderMax :
    PtSSet.ofVertex (some (cylinderVertex.{u} 0)) ▷ cyl₀ ≫ cylinderMax =
      (λ_ cyl₀).hom ≫ cylinderCollapse ≫ PtSSet.ofVertex (some (cylinderVertex 0)) := by
  refine PointedSSet.tensor_ext fun n s y ↦ ?_
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
  · exact (congrArg _ (PointedSSet.smashMk_point_left y)).trans
      ((PointedSSet.app_point _ n).trans ((PointedSSet.app_point _ n).symm.trans
        (congrArg _ (PointedSSet.smashMk_point_left y).symm)))
  · cases y with
    | none =>
      exact (congrArg _ (PointedSSet.smashMk_point_right _)).trans
        ((PointedSSet.app_point _ n).trans ((PointedSSet.app_point _ n).symm.trans
          (congrArg _ (PointedSSet.smashMk_point_right _).symm)))
    | some t => exact congrArg some (stdSimplexOneMax_vertex_zero n t)

/-- `max` with the vertex `δ 1` is the identity. -/
lemma ofVertex_one_whiskerRight_cylinderMax :
    PtSSet.ofVertex (some (cylinderVertex.{u} 1)) ▷ cyl₀ ≫ cylinderMax = (λ_ cyl₀).hom := by
  refine PointedSSet.tensor_ext fun n s y ↦ ?_
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
  · exact (congrArg _ (PointedSSet.smashMk_point_left y)).trans
      ((PointedSSet.app_point _ n).trans ((PointedSSet.app_point _ n).symm.trans
        (congrArg _ (PointedSSet.smashMk_point_left y).symm)))
  · cases y with
    | none =>
      exact (congrArg _ (PointedSSet.smashMk_point_right _)).trans
        ((PointedSSet.app_point _ n).trans ((PointedSSet.app_point _ n).symm.trans
          (congrArg _ (PointedSSet.smashMk_point_right _).symm)))
    | some t => exact congrArg some (stdSimplexOneMax_vertex_one n t)

/-- `max` on the constant cylinder, `Δ[1]₊ ∧ Δ[1]₊ ⟶ Δ[1]₊`. -/
def cylinderMaxNat : cylinder ⊗ cylinder ⟶ (cylinder : Cᵒᵖ ⥤ PointedSSet.{u}) where
  app _ := cylinderMax
  naturality _ _ _ := by simp

/-- The collapse `Δ[1]₊ ⟶ S⁰` of the constant cylinder. -/
def cylinderCollapseNat : (cylinder : Cᵒᵖ ⥤ PointedSSet.{u}) ⟶ 𝟙_ _ :=
  (Functor.const Cᵒᵖ).map cylinderCollapse

/-- Each end of the cylinder followed by the collapse is the identity. -/
lemma cylinderι_cylinderCollapseNat (j : Fin 2) :
    cylinderι j ≫ cylinderCollapseNat = 𝟙 (𝟙_ (Cᵒᵖ ⥤ PointedSSet.{u})) := by
  rw [cylinderι, cylinderCollapseNat, ← Functor.map_comp, ofVertex_cylinderCollapse]
  exact CategoryTheory.Functor.map_id _ _

variable (C) in
/-- **The cylinder contracts to an end**: `max` is a pointed homotopy from the collapse followed by
the end `δ 0` to the identity of `Δ[1]₊`. -/
def cylinderContraction :
    PtHomotopy C (cylinderCollapseNat ≫ cylinderι 0) (𝟙 (cylinder : Cᵒᵖ ⥤ PointedSSet.{u})) where
  H := cylinderMaxNat
  ι₀ := NatTrans.ext (funext fun _ ↦ ofVertex_zero_whiskerRight_cylinderMax)
  ι₁ := NatTrans.ext (funext fun _ ↦
    ofVertex_one_whiskerRight_cylinderMax.trans (Category.comp_id _).symm)

/-- A pointed homotopy of maps `K ⟶ K'` gives one of the maps `K ∧ X ⟶ K' ∧ X`. -/
def PtHomotopy.whiskerRight {K K' : Cᵒᵖ ⥤ PointedSSet.{u}} {a b : K ⟶ K'}
    (P : PtHomotopy C a b) (X : Cᵒᵖ ⥤ PointedSSet.{u}) : PtHomotopy C (a ▷ X) (b ▷ X) where
  H := (α_ cylinder K X).inv ≫ P.H ▷ X
  ι₀ := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.ι₀]
    monoidal
  ι₁ := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.ι₁]
    monoidal

end SPshFrame

end AtlasOfSpheres
