import AtlasOfSpheres.SimplicialCategoryPi

/-!
# Homotopy groups of the homotopy fibre of a map of simplicial categories

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

The homotopy fibre of `|φ| : |X| → |Y|` over the image of a vertex `c` depends on `c`, so a map of
such squares, which moves `c`, does not act on it directly. The homotopy pullback of `|φ|` and
`N(Y₀) → |Y|` does not depend on `c`; if `Y₀` has the image of `c` as a terminal object, the fibre
is homotopy equivalent to it.

* `HPullback F ι`, `HPullback.map`, `HPullback.mapHomotopy`; `HPullback.fiberEquiv`: the comparison
  with TauCeti's `MappingPathFiber` over a point to which the space `Z` contracts.
* `sqPullback φ`: the homotopy pullback of `|φ|` and `N(Y₀) → |Y|`; `sqPiMap`: the map of homotopy
  groups of a commutative square and an arrow between the base points; `sqPiMap_id`, `sqPiMap_comp`,
  `sqPiMap_cell`.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open TauCeti TauCeti.CategoryTheory
open TauCeti.CategoryTheory.classifyingSpace
open scoped Topology unitInterval

namespace AtlasOfSpheres

universe v u

section HPullback
variable {E K Z : Type*} [TopologicalSpace E] [TopologicalSpace K] [TopologicalSpace Z]

/-- **The homotopy pullback** of `F : E → K` and `ι : Z → K`: points of `E` and `Z` and a path
between their images. -/
abbrev HPullback (F : C(E, K)) (ι : C(Z, K)) : Type _ :=
  {q : E × C(I, K) × Z // q.2.1 0 = F q.1 ∧ q.2.1 1 = ι q.2.2}

variable (F : C(E, K)) (ι : C(Z, K))

/-- The inclusion of the mapping-path fibre over a point of `Z`. -/
def HPullback.ofFiber (z₀ : Z) : C(MappingPathFiber F (ι z₀), HPullback F ι) where
  toFun q := ⟨(q.1.1, q.1.2, z₀), q.2⟩
  continuous_toFun := by fun_prop

variable {F ι}

/-- The path `p` followed by the image of the track of `z` under `c` up to the time `t`, as a
function of everything. -/
noncomputable def slideFun (c : C(I × Z, Z)) (x : (I × HPullback F ι) × I) : K :=
  if (x.2 : ℝ) ≤ 1 - x.1.1 / 2 then
    x.1.2.1.2.1 (Set.projIcc 0 1 zero_le_one (x.2 / (1 - x.1.1 / 2)))
  else ι (c (Set.projIcc 0 1 zero_le_one (2 * x.2 - 2 + x.1.1), x.1.2.1.2.2))

theorem continuous_slideFun (c : C(I × Z, Z)) (hc : ∀ z, c (0, z) = z) :
    Continuous (slideFun (F := F) (ι := ι) c) := by
  have hpos : ∀ x : (I × HPullback F ι) × I, (1 - (x.1.1 : ℝ) / 2) ≠ 0 := fun x ↦ by
    have := x.1.1.2.2
    linarith
  refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  · refine (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).snd.fst.eval ?_
    have h₁ : Continuous fun x : (I × HPullback F ι) × I ↦ (x.2 : ℝ) := by fun_prop
    have h₂ : Continuous fun x : (I × HPullback F ι) × I ↦ 1 - (x.1.1 : ℝ) / 2 := by fun_prop
    exact continuous_projIcc.comp (h₁.div h₂ hpos)
  · refine ι.continuous.comp (c.continuous.comp (Continuous.prodMk ?_ (by fun_prop)))
    exact continuous_projIcc.comp (by fun_prop)
  · have h₁ : (x.2 : ℝ) / (1 - x.1.1 / 2) = 1 := by rw [hx, div_self (hpos x)]
    have h₂ : 2 * (x.2 : ℝ) - 2 + x.1.1 = 0 := by rw [hx]; ring
    rw [h₁, h₂, Set.projIcc_right, Set.projIcc_left]
    exact x.1.2.2.2.trans (congrArg ι (hc _).symm)

/-- The points `(e, p · c_z|[0,t], c_z(t))`. -/
noncomputable def slide (c : C(I × Z, Z)) (hc : ∀ z, c (0, z) = z) :
    C(I × HPullback F ι, HPullback F ι) where
  toFun x := ⟨(x.2.1.1, ⟨fun s ↦ slideFun c (x, s),
      (continuous_slideFun c hc).comp (Continuous.prodMk_right x)⟩, c (x.1, x.2.1.2.2)), by
    constructor
    · have h : ((0 : I) : ℝ) ≤ 1 - x.1 / 2 := by
        have := x.1.2.2
        simp only [Set.Icc.coe_zero]
        linarith
      change slideFun c (x, 0) = _
      rw [slideFun, ite_eq_left h]
      simp only [Set.Icc.coe_zero, zero_div, Set.projIcc_left]
      exact x.2.2.1
    · change slideFun c (x, 1) = _
      rcases eq_or_lt_of_le x.1.2.1 with h | h
      · have h0 : x.1 = 0 := Subtype.ext h.symm
        rw [slideFun, ite_eq_left (by simp [h0])]
        simp only [h0, Set.Icc.coe_zero, Set.Icc.coe_one, zero_div, sub_zero, div_one,
          Set.projIcc_right, hc]
        exact x.2.2.2
      · rw [slideFun, ite_eq_right (by simpa using h)]
        have : 2 * ((1 : I) : ℝ) - 2 + x.1 = x.1 := by simp
        simp only [this, Set.projIcc_val]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_
      (by fun_prop))) _
    exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_slideFun c hc)

theorem slide_zero (c : C(I × Z, Z)) (hc : ∀ z, c (0, z) = z) (q : HPullback F ι) :
    slide c hc (0, q) = q := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (ContinuousMap.ext fun s ↦ ?_) (hc _)))
  change slideFun c ((0, q), s) = _
  have h : (s : ℝ) ≤ 1 - ((0 : I) : ℝ) / 2 := by simpa using s.2.2
  rw [slideFun, ite_eq_left h]
  simp

/-- **The mapping-path fibre over a point `z₀` to which `Z` contracts, fixing `z₀`, is homotopy
equivalent to the homotopy pullback.** -/
noncomputable def HPullback.fiberEquiv (z₀ : Z) (c : C(I × Z, Z)) (hc : ∀ z, c (0, z) = z)
    (hc₁ : ∀ z, c (1, z) = z₀) (hc₀ : ∀ t, c (t, z₀) = z₀) :
    ContinuousMap.HomotopyEquiv (MappingPathFiber F (ι z₀)) (HPullback F ι) :=
  let r : C(HPullback F ι, MappingPathFiber F (ι z₀)) :=
    ⟨fun q ↦ ⟨((slide c hc (1, q)).1.1, (slide c hc (1, q)).1.2.1), (slide c hc (1, q)).2.1,
      (slide c hc (1, q)).2.2.trans (congrArg ι (hc₁ _))⟩, by fun_prop⟩
  let H : C(I × MappingPathFiber F (ι z₀), MappingPathFiber F (ι z₀)) :=
    ⟨fun x ↦ ⟨((slide c hc (x.1, HPullback.ofFiber F ι z₀ x.2)).1.1,
        (slide c hc (x.1, HPullback.ofFiber F ι z₀ x.2)).1.2.1),
      (slide c hc (x.1, HPullback.ofFiber F ι z₀ x.2)).2.1,
      (slide c hc (x.1, HPullback.ofFiber F ι z₀ x.2)).2.2.trans (congrArg ι (hc₀ _))⟩, by
        fun_prop⟩
  { toFun := HPullback.ofFiber F ι z₀
    invFun := r
    left_inv := ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := H
      map_zero_left := fun q ↦ by
        have h := congrArg Subtype.val (slide_zero c hc (HPullback.ofFiber F ι z₀ q))
        exact Subtype.ext (Prod.ext rfl (congrArg (fun y ↦ y.2.1) h))
      map_one_left := fun q ↦ rfl }⟩
    right_inv := ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := slide c hc
      map_zero_left := slide_zero c hc
      map_one_left := fun q ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl (hc₁ _))) }⟩ }

/-- The map of homotopy pullbacks of a map of cospans. -/
def HPullback.map {E' K' Z' : Type*} [TopologicalSpace E'] [TopologicalSpace K']
    [TopologicalSpace Z']
    {F' : C(E', K')} {ι' : C(Z', K')} (a : C(E, E')) (b : C(K, K')) (z : C(Z, Z'))
    (h₁ : ∀ e, b (F e) = F' (a e)) (h₂ : ∀ x, b (ι x) = ι' (z x)) :
    C(HPullback F ι, HPullback F' ι') where
  toFun q := ⟨(a q.1.1, b.comp q.1.2.1, z q.1.2.2),
    (congrArg b q.2.1).trans (h₁ _), (congrArg b q.2.2).trans (h₂ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_
      (by fun_prop))) _
    exact (ContinuousMap.continuous_postcomp b).comp (by fun_prop)

/-- The homotopy of maps of homotopy pullbacks of a homotopy of maps of cospans. -/
def HPullback.mapHomotopy {E' K' Z' : Type*} [TopologicalSpace E'] [TopologicalSpace K']
    [TopologicalSpace Z'] {F' : C(E', K')} {ι' : C(Z', K')} {a a' : C(E, E')} {b b' : C(K, K')}
    {z z' : C(Z, Z')} (A : a.Homotopy a') (B : b.Homotopy b') (W : z.Homotopy z')
    (h₁ : ∀ t e, B (t, F e) = F' (A (t, e))) (h₂ : ∀ t x, B (t, ι x) = ι' (W (t, x)))
    (h₁₀ h₂₀ h₁₁ h₂₁) :
    (HPullback.map (F := F) (ι := ι) (F' := F') (ι' := ι') a b z h₁₀ h₂₀).Homotopy
      (HPullback.map a' b' z' h₁₁ h₂₁) where
  toFun x := ⟨(A (x.1, x.2.1.1), ⟨fun s ↦ B (x.1, x.2.1.2.1 s), by fun_prop⟩, W (x.1, x.2.1.2.2)),
    (congrArg (fun k ↦ B (x.1, k)) x.2.2.1).trans (h₁ _ _),
    (congrArg (fun k ↦ B (x.1, k)) x.2.2.2).trans (h₂ _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_
      (by fun_prop))) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine B.continuous.comp (Continuous.prodMk (by fun_prop) ?_)
    exact (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).snd.fst.eval
      continuous_snd
  map_zero_left q := Subtype.ext (Prod.ext (A.map_zero_left _)
    (Prod.ext (ContinuousMap.ext fun _ ↦ B.map_zero_left _) (W.map_zero_left _)))
  map_one_left q := Subtype.ext (Prod.ext (A.map_one_left _)
    (Prod.ext (ContinuousMap.ext fun _ ↦ B.map_one_left _) (W.map_one_left _)))

end HPullback

/-! ## The homotopy pullback of a map of simplicial categories -/

section Square

variable {X Y X' Y' X'' Y'' : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}}

/-- **The homotopy pullback of `|φ| : |X| → |Y|` and `N(Y₀) → |Y|`.** -/
abbrev sqPullback (φ : X ⟶ Y) : Type _ :=
  HPullback (simplicialRealizationMap φ).hom (constRealization Y).hom

/-- The points of `N(X₀)` in the homotopy pullback, with the constant paths. -/
noncomputable def sqVertexMap (φ : X ⟶ Y) : C(classifyingSpace (X.obj (op ⦋0⦌)), sqPullback φ) where
  toFun p := ⟨(constRealization X p, ContinuousMap.const _ (simplicialRealizationMap φ
      (constRealization X p)), (φ.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap p), rfl,
    constRealization_naturality φ p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_
      (by fun_prop))) _
    exact ContinuousMap.continuous_const'.comp (by fun_prop)

/-- The base point of an object of `X₀`. -/
noncomputable def sqVertex (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌)) : sqPullback φ :=
  sqVertexMap φ (vertex c)

/-- The path of an arrow of `X₀`. -/
noncomputable def sqEdge (φ : X ⟶ Y) {c d : X.obj (op ⦋0⦌)} (f : c ⟶ d) :
    Path (sqVertex φ c) (sqVertex φ d) :=
  (edge f).map (sqVertexMap φ).continuous

theorem sqEdge_id (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌)) : sqEdge φ (𝟙 c) = Path.refl _ := by
  rw [sqEdge, edge_id]
  rfl

theorem sqEdge_trans_homotopic (φ : X ⟶ Y) {c d e : X.obj (op ⦋0⦌)} (f : c ⟶ d) (g : d ⟶ e) :
    ((sqEdge φ f).trans (sqEdge φ g)).Homotopic (sqEdge φ (f ≫ g)) := by
  have h := (edge_trans_homotopic f g).map (sqVertexMap φ)
  rwa [Path.map_trans] at h

/-- **The map of homotopy pullbacks** of a commutative square. -/
noncomputable def sqMap {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y') (h : φ ≫ β = α ≫ φ') :
    C(sqPullback φ, sqPullback φ') :=
  HPullback.map (simplicialRealizationMap α).hom (simplicialRealizationMap β).hom
    (β.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap.hom
    (fun e ↦ by
      have h' := (simplicialRealizationMap_comp φ β).symm.trans
        ((congrArg simplicialRealizationMap h).trans (simplicialRealizationMap_comp α φ'))
      exact ConcreteCategory.congr_hom h' e)
    (constRealization_naturality β)

theorem sqMap_vertexMap {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y')
    (h : φ ≫ β = α ≫ φ') (p : classifyingSpace (X.obj (op ⦋0⦌))) :
    sqMap α β h (sqVertexMap φ p) =
      sqVertexMap φ' ((α.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap p) := by
  have h₁ := constRealization_naturality α p
  have h₂ := ConcreteCategory.congr_hom ((simplicialRealizationMap_comp φ β).symm.trans
    ((congrArg simplicialRealizationMap h).trans (simplicialRealizationMap_comp α φ')))
      (constRealization X p)
  have h₃ : (φ.app (op ⦋0⦌)).toFunctor ⋙ (β.app (op ⦋0⦌)).toFunctor =
      (α.app (op ⦋0⦌)).toFunctor ⋙ (φ'.app (op ⦋0⦌)).toFunctor :=
    congrArg Cat.Hom.toFunctor (NatTrans.congr_app h (op ⦋0⦌))
  have h₄ := (Functor.classifyingSpaceMap_comp _ _).symm.trans
    ((congrArg Functor.classifyingSpaceMap h₃).trans (Functor.classifyingSpaceMap_comp _ _))
  refine Subtype.ext (Prod.ext h₁ (Prod.ext (ContinuousMap.ext fun _ ↦ ?_)
    (ConcreteCategory.congr_hom h₄ p)))
  exact h₂.trans (congrArg (simplicialRealizationMap φ') h₁)

theorem sqMap_vertex {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y') (h : φ ≫ β = α ≫ φ')
    (c : X.obj (op ⦋0⦌)) :
    sqMap α β h (sqVertex φ c) = sqVertex φ' ((α.app (op ⦋0⦌)).toFunctor.obj c) :=
  (sqMap_vertexMap α β h _).trans (congrArg _ (Functor.classifyingSpaceMap_vertex _ c))

theorem map_sqEdge {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y') (h : φ ≫ β = α ≫ φ')
    {c d : X.obj (op ⦋0⦌)} (f : c ⟶ d) :
    (sqEdge φ f).map (sqMap α β h).continuous =
      (sqEdge φ' ((α.app (op ⦋0⦌)).toFunctor.map f)).cast (sqMap_vertex α β h c)
        (sqMap_vertex α β h d) := by
  refine Path.ext (funext fun t ↦ ?_)
  refine (sqMap_vertexMap α β h _).trans (congrArg (sqVertexMap φ') ?_)
  exact congrArg (fun P ↦ P t) (map_edge (α.app (op ⦋0⦌)).toFunctor f)

theorem sqMap_id (φ : X ⟶ Y) (h : φ ≫ 𝟙 Y = 𝟙 X ≫ φ) :
    sqMap (𝟙 X) (𝟙 Y) h = ContinuousMap.id _ := by
  ext1 q
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom simplicialRealizationMap_id _)
    (Prod.ext (ContinuousMap.ext fun _ ↦ ConcreteCategory.congr_hom simplicialRealizationMap_id _)
      (ConcreteCategory.congr_hom Functor.classifyingSpaceMap_id _)))

theorem sqMap_comp {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {φ'' : X'' ⟶ Y''} (α : X ⟶ X') (β : Y ⟶ Y')
    (h : φ ≫ β = α ≫ φ') (α' : X' ⟶ X'') (β' : Y' ⟶ Y'') (h' : φ' ≫ β' = α' ≫ φ'')
    (h'' : φ ≫ β ≫ β' = (α ≫ α') ≫ φ'') :
    sqMap (α ≫ α') (β ≫ β') h'' = (sqMap α' β' h').comp (sqMap α β h) := by
  ext1 q
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (simplicialRealizationMap_comp α α') _)
    (Prod.ext (ContinuousMap.ext fun _ ↦
      ConcreteCategory.congr_hom (simplicialRealizationMap_comp β β') _)
      (ConcreteCategory.congr_hom (Functor.classifyingSpaceMap_comp _ _) _)))

/-- **Compatible cells** of the two maps of a square induce a homotopy. -/
theorem cell_homotopy_comm {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {α α' : X ⟶ X'} {β β' : Y ⟶ Y'}
    (η : SimplicialCell α α') (θ : SimplicialCell β β')
    (h : ∀ n, Arrow.mk (Functor.whiskerLeft (φ.app n).toFunctor (θ.app n)) =
      Arrow.mk (Functor.whiskerRight (η.app n) (φ'.app n).toFunctor))
    (t : I) (e : simplicialRealization X) :
    θ.homotopy (t, simplicialRealizationMap φ e) =
      simplicialRealizationMap φ' (η.homotopy (t, e)) := by
  have hs : diagNerveMap φ ▷ Δ[1] ≫ θ.cylinder = η.cylinder ≫ diagNerveMap φ' := by
    ext n x
    change cylString (θ.app n) _ (x.1 ⋙ (φ.app n).toFunctor) =
      cylString (η.app n) _ x.1 ⋙ (φ'.app n).toFunctor
    exact (cylString_precomp (θ.app n) (φ.app n).toFunctor _ _).trans
      ((cylString_congr (h n) _ _).trans (cylString_comp (η.app n) (φ'.app n).toFunctor _ _).symm)
  change SSet.toTop.map θ.cylinder (SSet.toTopCylinder _ (SSet.toTop.map (diagNerveMap φ) e, t)) =
    SSet.toTop.map (diagNerveMap φ') (SSet.toTop.map η.cylinder (SSet.toTopCylinder _ (e, t)))
  rw [← SSet.toTopCylinder_naturality]
  have h' := congrArg SSet.toTop.map hs
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact ConcreteCategory.congr_hom h' _

theorem cell_homotopy_const {β β' : Y ⟶ Y'} (θ : SimplicialCell β β') (t : I)
    (z : classifyingSpace (Y.obj (op ⦋0⦌))) :
    θ.homotopy (t, constRealization Y z) =
      constRealization Y' ((θ.app (op ⦋0⦌)).classifyingSpaceHomotopy (t, z)) := by
  rw [NatTrans.classifyingSpaceHomotopy_def]
  change SSet.toTop.map θ.cylinder (SSet.toTopCylinder _ (SSet.toTop.map (constDiag Y) z, t)) =
    SSet.toTop.map (constDiag Y') (SSet.toTop.map (θ.app (op ⦋0⦌)).nerveHomotopy.h
      (SSet.toTopCylinder _ (z, t)))
  rw [← SSet.toTopCylinder_naturality]
  have h' := congrArg SSet.toTop.map θ.constDiag_cylinder
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact ConcreteCategory.congr_hom h' _

/-- Compatible natural transformations have compatible homotopies of classifying spaces. -/
theorem classifyingSpaceHomotopy_comm {A B A' B' : Type u} [Category.{v} A] [Category.{v} B]
    [Category.{v} A'] [Category.{v} B'] (S : A ⥤ B) (S' : A' ⥤ B') {F F' : A ⥤ A'} {G G' : B ⥤ B'}
    (η : F ⟶ F') (θ : G ⟶ G')
    (h : Arrow.mk (Functor.whiskerLeft S θ) = Arrow.mk (Functor.whiskerRight η S'))
    (t : I) (z : classifyingSpace A) :
    θ.classifyingSpaceHomotopy (t, S.classifyingSpaceMap z) =
      S'.classifyingSpaceMap (η.classifyingSpaceHomotopy (t, z)) := by
  have hs : nerveMap S ▷ Δ[1] ≫ θ.nerveHomotopy.h = η.nerveHomotopy.h ≫ nerveMap S' := by
    ext n x
    change cylString θ _ (x.1 ⋙ S) = cylString η _ x.1 ⋙ S'
    exact (cylString_precomp θ S _ _).trans
      ((cylString_congr h _ _).trans (cylString_comp η S' _ _).symm)
  rw [NatTrans.classifyingSpaceHomotopy_def, NatTrans.classifyingSpaceHomotopy_def]
  change SSet.toTop.map θ.nerveHomotopy.h
    (SSet.toTopCylinder _ (SSet.toTop.map (nerveMap S) z, t)) =
    SSet.toTop.map (nerveMap S') (SSet.toTop.map η.nerveHomotopy.h (SSet.toTopCylinder _ (z, t)))
  rw [← SSet.toTopCylinder_naturality]
  have h' := congrArg SSet.toTop.map hs
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact ConcreteCategory.congr_hom h' _

/-- The homotopy of the maps of homotopy pullbacks. -/
noncomputable def sqHomotopy {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {α α' : X ⟶ X'} {β β' : Y ⟶ Y'}
    (hαβ : φ ≫ β = α ≫ φ') (hαβ' : φ ≫ β' = α' ≫ φ')
    (η : SimplicialCell α α') (θ : SimplicialCell β β')
    (h : ∀ n, Arrow.mk (Functor.whiskerLeft (φ.app n).toFunctor (θ.app n)) =
      Arrow.mk (Functor.whiskerRight (η.app n) (φ'.app n).toFunctor)) :
    (sqMap α β hαβ).Homotopy (sqMap α' β' hαβ') :=
  HPullback.mapHomotopy η.homotopy θ.homotopy (θ.app (op ⦋0⦌)).classifyingSpaceHomotopy
    (cell_homotopy_comm η θ h) (cell_homotopy_const θ) _ _ _ _

theorem sqHomotopy_vertex {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {α α' : X ⟶ X'} {β β' : Y ⟶ Y'}
    (hαβ : φ ≫ β = α ≫ φ') (hαβ' : φ ≫ β' = α' ≫ φ')
    (η : SimplicialCell α α') (θ : SimplicialCell β β')
    (h : ∀ n, Arrow.mk (Functor.whiskerLeft (φ.app n).toFunctor (θ.app n)) =
      Arrow.mk (Functor.whiskerRight (η.app n) (φ'.app n).toFunctor))
    (t : I) (c : X.obj (op ⦋0⦌)) :
    sqHomotopy hαβ hαβ' η θ h (t, sqVertex φ c) = sqEdge φ' ((η.app (op ⦋0⦌)).app c) t := by
  have h₁ : η.homotopy (t, constRealization X (vertex c)) =
      constRealization X' (edge ((η.app (op ⦋0⦌)).app c) t) :=
    (congrArg (fun p ↦ η.homotopy (t, p)) (constRealization_vertex c)).trans
      (η.homotopy_vertex t c)
  refine Subtype.ext (Prod.ext h₁ (Prod.ext (ContinuousMap.ext fun _ ↦ ?_) ?_))
  · exact (cell_homotopy_comm η θ h t _).trans (congrArg (simplicialRealizationMap φ') h₁)
  · exact (classifyingSpaceHomotopy_comm _ _ _ _ (h (op ⦋0⦌)) t (vertex c)).trans
      (congrArg _ (NatTrans.classifyingSpaceHomotopy_apply_vertex _ t c))

/-! ### The maps of homotopy groups -/

variable {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **The map of homotopy groups** of a square and an arrow between the base points. -/
noncomputable def sqPiMap {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y')
    (h : φ ≫ β = α ≫ φ') {c : X.obj (op ⦋0⦌)} {d : X'.obj (op ⦋0⦌)}
    (f : (α.app (op ⦋0⦌)).toFunctor.obj c ⟶ d) :
    HomotopyGroup N (sqPullback φ) (sqVertex φ c) →*
      HomotopyGroup N (sqPullback φ') (sqVertex φ' d) :=
  (homotopyGroupMulEquivOfPath (sqEdge φ' f)).toMonoidHom.comp
    (HomotopyGroup.mapHom (sqMap α β h) (sqMap_vertex α β h c))

theorem sqPiMap_apply {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (α : X ⟶ X') (β : Y ⟶ Y')
    (h : φ ≫ β = α ≫ φ') {c : X.obj (op ⦋0⦌)} {d : X'.obj (op ⦋0⦌)}
    (f : (α.app (op ⦋0⦌)).toFunctor.obj c ⟶ d)
    (x : HomotopyGroup N (sqPullback φ) (sqVertex φ c)) :
    sqPiMap α β h f x = homotopyGroupTransport (sqEdge φ' f)
      (HomotopyGroup.map (sqMap α β h) (sqMap_vertex α β h c) x) := by
  simp [sqPiMap]

theorem sqPiMap_id (φ : X ⟶ Y) (h : φ ≫ 𝟙 Y = 𝟙 X ≫ φ) (c : X.obj (op ⦋0⦌)) :
    sqPiMap (N := N) (𝟙 X) (𝟙 Y) h (𝟙 c) = MonoidHom.id _ := by
  ext x
  rw [sqPiMap_apply,
    show sqEdge φ (𝟙 c : ((𝟙 X : X ⟶ X).app (op ⦋0⦌)).toFunctor.obj c ⟶ c) = Path.refl _
      from sqEdge_id φ c]
  refine (congrFun homotopyGroupTransport_refl _).trans ?_
  exact (HomotopyGroup.map_congr (sqMap_id φ h) _ rfl x).trans (HomotopyGroup.map_id_apply x)

theorem sqPiMap_comp {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {φ'' : X'' ⟶ Y''} (α : X ⟶ X') (β : Y ⟶ Y')
    (h : φ ≫ β = α ≫ φ') (α' : X' ⟶ X'') (β' : Y' ⟶ Y'') (h' : φ' ≫ β' = α' ≫ φ'')
    (h'' : φ ≫ β ≫ β' = (α ≫ α') ≫ φ'') {c : X.obj (op ⦋0⦌)} {d : X'.obj (op ⦋0⦌)}
    {e : X''.obj (op ⦋0⦌)} (f : (α.app (op ⦋0⦌)).toFunctor.obj c ⟶ d)
    (g : (α'.app (op ⦋0⦌)).toFunctor.obj d ⟶ e) :
    (sqPiMap (N := N) α' β' h' g).comp (sqPiMap α β h f) =
      sqPiMap (α ≫ α') (β ≫ β') h'' ((α'.app (op ⦋0⦌)).toFunctor.map f ≫ g) := by
  ext x
  rw [MonoidHom.comp_apply, sqPiMap_apply, sqPiMap_apply, sqPiMap_apply]
  rw [map_homotopyGroupTransport_of_homotopic (sqMap α' β' h') (sqEdge φ' f)
      (sqMap_vertex α' β' h' d)
      (P := (sqEdge φ'' ((α'.app (op ⦋0⦌)).toFunctor.map f)).cast (sqMap_vertex α' β' h' _) rfl)
      (by rw [map_sqEdge]; exact Path.Homotopic.refl _),
    transport_cast_map, HomotopyGroup.map_comp_apply]
  refine Eq.trans ?_ (congrFun (homotopyGroupTransport_congr
    (sqEdge_trans_homotopic φ'' ((α'.app (op ⦋0⦌)).toFunctor.map f) g)) _)
  rw [homotopyGroupTransport_trans]
  refine congrArg _ (congrArg _ ?_)
  exact HomotopyGroup.map_congr (sqMap_comp α β h α' β' h' h'').symm _ _ x

/-- **Compatible cells change nothing.** -/
theorem sqPiMap_cell {φ : X ⟶ Y} {φ' : X' ⟶ Y'} {α α' : X ⟶ X'} {β β' : Y ⟶ Y'}
    (hαβ : φ ≫ β = α ≫ φ') (hαβ' : φ ≫ β' = α' ≫ φ')
    (η : SimplicialCell α α') (θ : SimplicialCell β β')
    (h : ∀ n, Arrow.mk (Functor.whiskerLeft (φ.app n).toFunctor (θ.app n)) =
      Arrow.mk (Functor.whiskerRight (η.app n) (φ'.app n).toFunctor))
    {c : X.obj (op ⦋0⦌)} {d : X'.obj (op ⦋0⦌)} (f : (α'.app (op ⦋0⦌)).toFunctor.obj c ⟶ d) :
    sqPiMap (N := N) α β hαβ ((η.app (op ⦋0⦌)).app c ≫ f) = sqPiMap α' β' hαβ' f := by
  ext x
  rw [sqPiMap_apply, sqPiMap_apply, ← homotopyGroupTransport_congr (sqEdge_trans_homotopic φ' _ f),
    homotopyGroupTransport_trans, Function.comp_apply]
  refine congrArg _ ?_
  have H := homotopyGroupTransport_map (N := N) (sqHomotopy hαβ hαβ' η θ h)
    (sqMap_vertex α β hαβ c) (sqMap_vertex α' β' hαβ' c) x
  rw [← H]
  congr 1
  refine Path.ext (funext fun t ↦ ?_)
  exact (sqHomotopy_vertex hαβ hαβ' η θ h t c).symm

/-! ### The comparison with the homotopy fibre -/

/-- The inclusion of the homotopy fibre of `|φ|` over the image of the vertex `c`. -/
noncomputable def fibreToSq (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌)) :
    C(MappingPathFiber (simplicialRealizationMap φ).hom
      (simplicialRealizationMap φ (simplicialRealization.vertex X c)), sqPullback φ) where
  toFun q := ⟨(q.1.1, q.1.2, vertex ((φ.app (op ⦋0⦌)).toFunctor.obj c)), q.2.1,
    q.2.2.trans ((simplicialRealizationMap_vertex φ c).trans (constRealization_vertex _).symm)⟩
  continuous_toFun := by fun_prop

/-- The base point of the homotopy fibre: the vertex `c` with the constant path. -/
noncomputable abbrev fibreBasepoint (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌)) :
    MappingPathFiber (simplicialRealizationMap φ).hom
      (simplicialRealizationMap φ (simplicialRealization.vertex X c)) :=
  (TopCat.Hom.homotopyFiberBasepoint (simplicialRealizationMap φ)
    (simplicialRealization.vertex X c)).val

theorem fibreToSq_basepoint (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌)) :
    fibreToSq φ c (fibreBasepoint φ c) = sqVertex φ c := by
  have h := constRealization_vertex c
  refine Subtype.ext (Prod.ext h.symm (Prod.ext (ContinuousMap.ext fun _ ↦ ?_) ?_))
  · exact congrArg (simplicialRealizationMap φ) h.symm
  · exact (Functor.classifyingSpaceMap_vertex _ c).symm

/-- A contraction of the classifying space of a category to a terminal object, fixing it. -/
theorem exists_contraction {A : Type u} [Category.{v} A] {a : A} (ha : IsTerminal a) :
    ∃ H : C(I × classifyingSpace A, classifyingSpace A), (∀ z, H (0, z) = z) ∧
      (∀ z, H (1, z) = vertex a) ∧ ∀ t, H (t, vertex a) = vertex a := by
  let η : 𝟭 A ⟶ (Functor.const A).obj a :=
    { app := fun x ↦ ha.from x, naturality := fun _ _ _ ↦ ha.hom_ext _ _ }
  refine ⟨η.classifyingSpaceHomotopy.toContinuousMap, fun z ↦ ?_, fun z ↦ ?_, fun t ↦ ?_⟩
  · exact (η.classifyingSpaceHomotopy.map_zero_left z).trans
      (ConcreteCategory.congr_hom Functor.classifyingSpaceMap_id z)
  · exact (η.classifyingSpaceHomotopy.map_one_left z).trans
      (DFunLike.congr_fun (Functor.classifyingSpaceMap_const a) z)
  · refine (NatTrans.classifyingSpaceHomotopy_apply_vertex η t a).trans ?_
    rw [show η.app a = 𝟙 a from ha.hom_ext _ _]
    exact DFunLike.congr_fun (edge_id a) t

omit [Nonempty N] [DecidableEq N] in
/-- **The homotopy groups of the homotopy fibre are those of the homotopy pullback**, if the image
of the base point is a terminal object of `Y₀`. -/
theorem fibreToSq_bijective (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌))
    (hc : IsTerminal ((φ.app (op ⦋0⦌)).toFunctor.obj c)) :
    Function.Bijective (HomotopyGroup.map (N := N) (fibreToSq φ c) (fibreToSq_basepoint φ c)) := by
  obtain ⟨H, h₀, h₁, h₂⟩ := exists_contraction hc
  have key : ∀ (k : simplicialRealization Y)
      (hk : k = constRealization Y (vertex ((φ.app (op ⦋0⦌)).toFunctor.obj c)))
      (j : C(MappingPathFiber (simplicialRealizationMap φ).hom k, sqPullback φ))
      (_ : ∀ q, (j q).1 = (q.1.1, q.1.2, vertex ((φ.app (op ⦋0⦌)).toFunctor.obj c)))
      (b : MappingPathFiber (simplicialRealizationMap φ).hom k) (b' : sqPullback φ) (hb : j b = b'),
      Function.Bijective (HomotopyGroup.map (N := N) j hb) := by
    intro k hk j hj b b' hb
    subst hk hb
    let e := HPullback.fiberEquiv (F := (simplicialRealizationMap φ).hom)
      (ι := (constRealization Y).hom) _ H h₀ h₁ h₂
    have : j = e.toFun := ContinuousMap.ext fun q ↦ Subtype.ext (hj q)
    subst this
    exact HomotopyGroup.map_bijective_of_homotopyEquiv e b
  exact key _ ((simplicialRealizationMap_vertex φ c).trans (constRealization_vertex _).symm) _
    (fun _ ↦ rfl) _ _ _

/-- The isomorphism of homotopy groups. -/
noncomputable def fibrePiEquiv (φ : X ⟶ Y) (c : X.obj (op ⦋0⦌))
    (hc : IsTerminal ((φ.app (op ⦋0⦌)).toFunctor.obj c)) :
    HomotopyGroup N (MappingPathFiber (simplicialRealizationMap φ).hom
      (simplicialRealizationMap φ (simplicialRealization.vertex X c))) (fibreBasepoint φ c) ≃*
    HomotopyGroup N (sqPullback φ) (sqVertex φ c) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (fibreToSq φ c) (fibreToSq_basepoint φ c)) (by
    convert fibreToSq_bijective (N := N) φ c hc using 1
    ext x
    simp)

end Square

/-! ## Smallness -/

section Small

universe w u'

/-- A self-map homotopic to the identity with small image makes the homotopy groups small. -/
theorem small_homotopyGroup_of_homotopic {N : Type} [Fintype N] {W : Type*} [TopologicalSpace W]
    (R : C(W, W)) (H : R.Homotopic (ContinuousMap.id _)) [Small.{w} (Set.range R)] (x : W) :
    Small.{w} (HomotopyGroup N W x) := by
  let p : C(W, Set.range R) := ⟨Set.rangeFactorization R, by fun_prop⟩
  let i : C(Set.range R, W) := ⟨Subtype.val, continuous_subtypeVal⟩
  have := small_homotopyGroup.{w} (N := N) (Set.range R) (p x)
  let e : ContinuousMap.HomotopyEquiv W W := ⟨R, ContinuousMap.id _, H, H⟩
  have he := HomotopyGroup.map_bijective_of_homotopyEquiv (N := N) e x
  refine small_of_injective (f := HomotopyGroup.map (N := N) p rfl) fun a b hab ↦ he.injective ?_
  have key : ∀ c : HomotopyGroup N W x,
      HomotopyGroup.map (N := N) e.toFun (rfl : e.toFun x = e.toFun x) c =
        HomotopyGroup.map i (rfl : i (p x) = R x) (HomotopyGroup.map p rfl c) := fun c ↦ by
    rw [HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr rfl _ _ c
  rw [key a, key b, hab]

/-- The realization of a map with levelwise small image has small image. -/
theorem small_range_toTop {S T : SSet.{u'}} (ρ : S ⟶ T)
    (h : ∀ n : ℕ, Small.{w} (Set.range (ρ.app (op ⦋n⦌)))) :
    Small.{w} (Set.range (SSet.toTop.map ρ).hom) := by
  let g : (Σ n : ℕ, (Set.range (ρ.app (op ⦋n⦌))) × Convexity.StdSimplex ℝ (Fin (n + 1))) →
    SSet.toTop.obj T := fun z ↦ SSet.toTopObjMk z.2.1.1 z.2.2
  have : Small.{w} (Set.range g) := small_range g
  suffices h : Set.range (SSet.toTop.map ρ).hom ⊆ Set.range g from small_subset h
  rintro _ ⟨p, rfl⟩
  obtain ⟨n, x, t, rfl⟩ := SSet.exists_toTopObjMk p
  exact ⟨⟨n, ⟨_, x, rfl⟩, t⟩, (SSet.toTop_map_toTopObjMk ρ x t).symm⟩

/-- The map of homotopy pullbacks of maps with small images has small image. -/
theorem small_range_hPullbackMap {E K Z E' K' Z' : Type*} [TopologicalSpace E] [TopologicalSpace K]
    [TopologicalSpace Z] [TopologicalSpace E'] [TopologicalSpace K'] [TopologicalSpace Z']
    {F : C(E, K)} {ι : C(Z, K)} {F' : C(E', K')} {ι' : C(Z', K')} (a : C(E, E')) (b : C(K, K'))
    (z : C(Z, Z')) (h₁ h₂) [Small.{w} (Set.range a)] [Small.{w} (Set.range b)]
    [Small.{w} (Set.range z)] :
    Small.{w} (Set.range (HPullback.map (F := F) (ι := ι) (F' := F') (ι' := ι') a b z h₁ h₂)) := by
  let T := Set.range a × (I → Set.range b) × Set.range z
  have : Small.{w} T := inferInstance
  choose g hg using fun q : Set.range
    (HPullback.map (F := F) (ι := ι) (F' := F') (ι' := ι') a b z h₁ h₂) ↦ q.2
  refine small_of_injective (β := T) (f := fun q ↦ (⟨a (g q).1.1, _, rfl⟩,
    fun s ↦ ⟨b ((g q).1.2.1 s), _, rfl⟩, ⟨z (g q).1.2.2, _, rfl⟩)) fun q q' hq ↦ ?_
  refine Subtype.ext ((hg q).symm.trans (Eq.trans ?_ (hg q')))
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hq
  obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 e₂
  exact Subtype.ext (Prod.ext (congrArg Subtype.val e₁) (Prod.ext
    (ContinuousMap.ext fun s ↦ congrArg Subtype.val (congrFun e₂ s)) (congrArg Subtype.val e₃)))

end Small

end AtlasOfSpheres
