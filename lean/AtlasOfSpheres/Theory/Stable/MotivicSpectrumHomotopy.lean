import AtlasOfSpheres.Theory.Stable.MotivicSpectrum
import AtlasOfSpheres.Theory.Motivic.MotivicCotensor
import AtlasOfSpheres.Theory.Presheaf.SPshHomotopy
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumCylinder

/-!
# Homotopic maps of motivic spectra are equal in `SH(S)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A homotopy of maps `f f' : E ⟶ F` of motivic spectra is a map `Δ[1]₊ ∧ E ⟶ F` of spectra that is
`f` and `f'` at the two ends. Homotopic maps become equal in `SH(S)`, the localization at the
`π_{*,*}`-isomorphisms: the projection `Δ[1]₊ ∧ E ⟶ E` is a `π_{*,*}`-isomorphism, because the
cylinder contracts to an end and pointed homotopies survive the fibrant replacement. This is the
condition `map_eq` of `Localization.homEquivOfLocal`
(`ForMathlib/CategoryTheory/Localization/HomToLocal.lean`) for homotopy classes, the second step
towards the morphisms of `SH(S)` and the existence of completions (K5.2 of the plan).

## Main definitions and results

* `SPshFrame.exists_path_of_path`: two maps to a fibrant presheaf whose restrictions along a
  `J`-cofibration are joined by a path are joined by a path extending it (for any frame with
  `CotensorData`); `SPshFrame.nonempty_ptHomotopy_of_ptHomotopy`: **a pointed homotopy on `X`
  extends to the fibrant replacement `R X`**, between maps `R X ⟶ W` to a fibrant pointed space.
* `SPshFrame.cylinderContraction`: `max : Δ[1]₊ ∧ Δ[1]₊ ⟶ Δ[1]₊` is a pointed homotopy from the
  collapse onto an end to the identity; `SPshFrame.PtHomotopy.whiskerRight`: smashing with an
  object keeps pointed homotopies.
* `MotSpaceFtOn.motivicPiPresheafMap_eq_of_ptHomotopy`: **pointed-homotopic maps of pointed motivic
  spaces induce the same maps of the presheaves `π_{n+1+w,w}`**.
* `MotSpectrumOn.smashLeft K E`: the smash product of a pointed space and a spectrum, levelwise,
  with the structure maps moved past `K` by the braiding (`smashStrength`); functorial in `K`.
* `MotSpectrumOn.cylinderOf E`: `Δ[1]₊ ∧ E` with its two ends and its projection, a cylinder in the
  sense of `ForMathlib/CategoryTheory/SequentialSpectrumCylinder.lean`.
* `MotSpectrumOn.Homotopy f f'`, with `Homotopy.ptHomotopy` (a pointed homotopy on every level)
  and `Homotopy.toSH_map_eq`: **homotopic maps of motivic spectra are equal in `SH(S)`**.

## Generality

The frame statements hold for any small category with a frame that has `CotensorData`; the
strength `smashStrength` in any braided monoidal category. The rest is for motivic spectra over
any base scheme `S`. Only one direction is proved: that every equality in `SH(S)` comes from a
homotopy needs the stable model structure (K5.3, K5.4 of the plan), not formalized.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, §II.3 (simplicial model categories, homotopies through a cylinder). Not read
  for this file; the arguments are the standard ones.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
  MonoidalClosed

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


variable {C : Type w} [Category.{u} C]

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

section Strength

variable {M : Type*} [Category M] [MonoidalCategory M] [BraidedCategory M]

/-- The map `(c ⊗ (K ⊗ X)) ⊗ g ⟶ K ⊗ ((c ⊗ X) ⊗ g)` moving `K` to the front, in a braided
monoidal category. -/
def smashStrength (c g K X : M) : (c ⊗ (K ⊗ X)) ⊗ g ⟶ K ⊗ ((c ⊗ X) ⊗ g) :=
  ((α_ c K X).inv ≫ (β_ c K).hom ▷ X ≫ (α_ K c X).hom) ▷ g ≫ (α_ K (c ⊗ X) g).hom

/-- Moving `K` to the front is natural in `K`. -/
lemma smashStrength_natural (c g : M) {K K' : M} (k : K ⟶ K') (X : M) :
    (c ◁ (k ▷ X)) ▷ g ≫ smashStrength c g K' X = smashStrength c g K X ≫ k ▷ ((c ⊗ X) ⊗ g) := by
  simp only [smashStrength, ← comp_whiskerRight_assoc, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right]
  monoidal

/-- Moving the unit to the front, followed by the unitor, is the unitor inside. -/
lemma smashStrength_unit (c g X : M) :
    smashStrength c g (𝟙_ M) X ≫ (λ_ _).hom = (c ◁ (λ_ X).hom) ▷ g := by
  simp only [smashStrength, braiding_tensorUnit_right]
  monoidal

/-- Moving `K` to the front, then a map from the back, then a map of `K`. -/
lemma smashStrength_comp_whiskerRight (c g : M) {K K' : M} (k : K ⟶ K') {X Y : M}
    (σ : (c ⊗ X) ⊗ g ⟶ Y) :
    (smashStrength c g K X ≫ K ◁ σ) ≫ k ▷ Y =
      (c ◁ (k ▷ X)) ▷ g ≫ smashStrength c g K' X ≫ K' ◁ σ := by
  rw [Category.assoc, whisker_exchange, ← Category.assoc, ← smashStrength_natural,
    Category.assoc]

/-- Moving the unit to the front, then a map from the back, then the unitor. -/
lemma smashStrength_comp_leftUnitor (c g : M) {X Y : M} (σ : (c ⊗ X) ⊗ g ⟶ Y) :
    (smashStrength c g (𝟙_ M) X ≫ 𝟙_ M ◁ σ) ≫ (λ_ Y).hom = (c ◁ (λ_ X).hom) ▷ g ≫ σ := by
  rw [Category.assoc, leftUnitor_naturality, ← Category.assoc, smashStrength_unit]

/-- The inverse unitor, then moving the unit to the front and a map from the back. -/
lemma leftUnitor_inv_comp_smashStrength (c g : M) {X Y : M} (σ : (c ⊗ X) ⊗ g ⟶ Y) :
    σ ≫ (λ_ Y).inv = (c ◁ (λ_ X).inv) ▷ g ≫ smashStrength c g (𝟙_ M) X ≫ 𝟙_ M ◁ σ := by
  have h := smashStrength_comp_leftUnitor c g σ
  rw [Category.assoc] at h
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h, ← Category.assoc, ← comp_whiskerRight,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, Category.id_comp]

omit [BraidedCategory M] in
/-- A map followed by the unitor, its inverse and another map. -/
lemma whiskerRight_leftUnitor_comp {K L : M} (a : K ⟶ 𝟙_ M) (b : 𝟙_ M ⟶ L) (X : M) :
    (a ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ b ▷ X = (a ≫ b) ▷ X := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

end Strength

variable {S : Scheme.{u}}

namespace MotSpaceFtOn

open SPshFrame

/-- **Pointed-homotopic maps have pointed-homotopic fibrant replacements.** -/
theorem nonempty_ptHomotopy_fibrantReplacementMap {X Y : MotSpaceFtOn S} {f f' : X ⟶ Y}
    (P : PtHomotopy (SmFtSite S) f f') :
    Nonempty (PtHomotopy (SmFtSite S) (fibrantReplacementMap f) (fibrantReplacementMap f')) :=
  nonempty_ptHomotopy_of_ptHomotopy (SPsh.motivicCotensorData S)
    (isMotivicFibrant_fibrantReplacement Y) _ _
    { H := P.H ≫ Y.toFibrantReplacement
      ι₀ := by
        rw [← Category.assoc, P.ι₀, Category.assoc]
        exact congrArg _ (toFibrantReplacement_naturality f).symm
      ι₁ := by
        rw [← Category.assoc, P.ι₁, Category.assoc]
        exact congrArg _ (toFibrantReplacement_naturality f').symm }

/-- **Pointed-homotopic maps induce the same maps of the presheaves of motivic homotopy groups.**
-/
theorem motivicPiPresheafMap_eq_of_ptHomotopy {X Y : MotSpaceFtOn S} {f f' : X ⟶ Y}
    (P : PtHomotopy (SmFtSite S) f f') (n w : ℕ) :
    motivicPiPresheafMap f n w = motivicPiPresheafMap f' n w := by
  obtain ⟨Q⟩ := nonempty_ptHomotopy_fibrantReplacementMap P
  have h : piGrpMap (fibrantReplacementMap f) n = piGrpMap (fibrantReplacementMap f') n := by
    ext V a
    exact Q.π_map_eq V a
  exact congrArg (gmLoopsIterMap w) h

/-- The map `(S¹ ∧ (K ∧ X)) ∧ 𝔾ₘ ⟶ K ∧ ((S¹ ∧ X) ∧ 𝔾ₘ)` that moves `K` to the front, by the
braiding of `S¹` and `K` and the associators. -/
def suspP1Strength (K X : MotSpaceFtOn S) : (suspP1 S).obj (K ⊗ X) ⟶ K ⊗ (suspP1 S).obj X :=
  smashStrength (circle S) (gm S) K X

/-- The map moving `K` to the front is natural in `K`. -/
@[reassoc]
lemma suspP1Strength_natural {K K' : MotSpaceFtOn S} (k : K ⟶ K') (X : MotSpaceFtOn S) :
    (suspP1 S).map (k ▷ X) ≫ suspP1Strength K' X =
      suspP1Strength K X ≫ k ▷ (suspP1 S).obj X :=
  smashStrength_natural (circle S) (gm S) k X

/-- For `K = S⁰` the map moving `K` to the front is the suspension of the unitor. -/
lemma suspP1Strength_unit (X : MotSpaceFtOn S) :
    suspP1Strength (𝟙_ _) X ≫ (λ_ _).hom = (suspP1 S).map (λ_ X).hom :=
  smashStrength_unit (circle S) (gm S) X

end MotSpaceFtOn

namespace MotSpectrumOn

open MotSpaceFtOn SPshFrame

/-- The smash product `K ∧ E` of a pointed space and a spectrum, levelwise: `(K ∧ E)_n = K ∧ E_n`,
with the structure maps of `E` after moving `K` to the front. -/
def smashLeft (K : MotSpaceFtOn S) (E : MotSpectrumOn S) : MotSpectrumOn S where
  obj n := K ⊗ E.obj n
  σ n := suspP1Strength K (E.obj n) ≫ K ◁ E.σ n

/-- The map `K ∧ E ⟶ K' ∧ E` of a map `K ⟶ K'`. -/
def smashLeftMap {K K' : MotSpaceFtOn S} (k : K ⟶ K') (E : MotSpectrumOn S) :
    smashLeft K E ⟶ smashLeft K' E where
  app n := k ▷ E.obj n
  comm n := by
    exact smashStrength_comp_whiskerRight (circle S) (gm S) k (E.σ n)

/-- `K ∧ E` is functorial in `K`: composition. -/
lemma smashLeftMap_comp {K K' K'' : MotSpaceFtOn S} (k : K ⟶ K') (k' : K' ⟶ K'')
    (E : MotSpectrumOn S) : smashLeftMap (k ≫ k') E = smashLeftMap k E ≫ smashLeftMap k' E :=
  SequentialSpectrum.hom_ext fun _ ↦ comp_whiskerRight k k' _

/-- `K ∧ E` is functorial in `K`: identity. -/
lemma smashLeftMap_id (K : MotSpaceFtOn S) (E : MotSpectrumOn S) :
    smashLeftMap (𝟙 K) E = 𝟙 _ :=
  SequentialSpectrum.hom_ext fun _ ↦ id_whiskerRight K _

/-- The unitor `S⁰ ∧ E ⟶ E`. -/
def smashLeftUnitorHom (E : MotSpectrumOn S) : smashLeft (𝟙_ _) E ⟶ E where
  app n := (λ_ (E.obj n)).hom
  comm n := by
    exact smashStrength_comp_leftUnitor (circle S) (gm S) (E.σ n)

/-- The inverse unitor `E ⟶ S⁰ ∧ E`. -/
def smashLeftUnitorInv (E : MotSpectrumOn S) : E ⟶ smashLeft (𝟙_ _) E where
  app n := (λ_ (E.obj n)).inv
  comm n := by
    exact leftUnitor_inv_comp_smashStrength (circle S) (gm S) (E.σ n)

/-- The inverse unitor followed by the unitor is the identity. -/
lemma smashLeftUnitorInv_hom (E : MotSpectrumOn S) :
    smashLeftUnitorInv E ≫ smashLeftUnitorHom E = 𝟙 E :=
  SequentialSpectrum.hom_ext fun n ↦ (λ_ (E.obj n)).inv_hom_id

/-- The end `E ⟶ Δ[1]₊ ∧ E` of the cylinder at the vertex `δ j`. -/
def cylinderEnd (j : Fin 2) (E : MotSpectrumOn S) : E ⟶ smashLeft cylinder E :=
  smashLeftUnitorInv E ≫ smashLeftMap (cylinderι j) E

/-- The projection `Δ[1]₊ ∧ E ⟶ E` of the cylinder. -/
def cylinderProj (E : MotSpectrumOn S) : smashLeft cylinder E ⟶ E :=
  smashLeftMap cylinderCollapseNat E ≫ smashLeftUnitorHom E

/-- Each end of the cylinder followed by the projection is the identity. -/
lemma cylinderEnd_cylinderProj (j : Fin 2) (E : MotSpectrumOn S) :
    cylinderEnd j E ≫ cylinderProj E = 𝟙 E := by
  rw [cylinderEnd, cylinderProj, Category.assoc, ← Category.assoc (smashLeftMap _ _),
    ← smashLeftMap_comp, cylinderι_cylinderCollapseNat, smashLeftMap_id, Category.id_comp,
    smashLeftUnitorInv_hom]

/-- **The cylinder `Δ[1]₊ ∧ E` of a motivic spectrum** (`HomotopyData.Cylinder`): the projection
followed by an end is homotopic to the identity on every level (`cylinderContraction`), so it is
the identity on the presheaves of homotopy groups (`motivicPiPresheafMap_eq_of_ptHomotopy`). -/
def cylinderOf (E : MotSpectrumOn S) : (homotopyData S).Cylinder E where
  Cyl := smashLeft cylinder E
  i₀ := cylinderEnd 0 E
  i₁ := cylinderEnd 1 E
  p := cylinderProj E
  i₀_p := cylinderEnd_cylinderProj 0 E
  i₁_p := cylinderEnd_cylinderProj 1 E
  π_map_p_i₀ n m w := by
    have e : (cylinderProj E ≫ cylinderEnd 0 E).app n =
        (cylinderCollapseNat ≫ cylinderι 0) ▷ E.obj n := by
      exact whiskerRight_leftUnitor_comp _ _ _
    change motivicPiPresheafMap _ m w = 𝟙 _
    exact (congrArg (motivicPiPresheafMap · m w) e).trans
      ((motivicPiPresheafMap_eq_of_ptHomotopy
        ((cylinderContraction (SmFtSite S)).whiskerRight (E.obj n)) m w).trans
        ((congrArg (motivicPiPresheafMap · m w) (id_whiskerRight _ _)).trans
          (motivicPiPresheafMap_id _ m w)))

/-- A **homotopy** between maps `f f' : E ⟶ F` of motivic spectra: a map `Δ[1]₊ ∧ E ⟶ F` of
spectra that is `f` at the end `δ 0` and `f'` at the end `δ 1`. -/
structure Homotopy {E F : MotSpectrumOn S} (f f' : E ⟶ F) where
  /-- The homotopy. -/
  H : smashLeft cylinder E ⟶ F
  ι₀ : cylinderEnd 0 E ≫ H = f
  ι₁ : cylinderEnd 1 E ≫ H = f'

namespace Homotopy

variable {E F : MotSpectrumOn S} {f f' : E ⟶ F}

/-- A homotopy of maps of spectra is a pointed homotopy on every level. -/
def ptHomotopy (P : Homotopy f f') (n : ℕ) : PtHomotopy (SmFtSite S) (f.app n) (f'.app n) where
  H := P.H.app n
  ι₀ := (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans (congrArg (·.app n) P.ι₀))
  ι₁ := (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans (congrArg (·.app n) P.ι₁))

/-- **Homotopic maps of motivic spectra are equal in `SH(S)`.**

Proof: the projection of the cylinder `Δ[1]₊ ∧ E` is a `π_{*,*}`-isomorphism
(`HomotopyData.Cylinder.piIsomorphisms_p`, with `cylinderOf`), so its two ends agree in `SH(S)`;
`f` and `f'` are the two ends followed by the homotopy. -/
theorem toSH_map_eq (P : Homotopy f f') : (toSH S).map f = (toSH S).map f' :=
  (cylinderOf E).toStable_map_eq P.H P.ι₀ P.ι₁

end Homotopy

end MotSpectrumOn

end AtlasOfSpheres
