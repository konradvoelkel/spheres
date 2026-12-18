import AtlasOfSpheres.Theory.KTheory.GrothendieckWittSpace
import AtlasOfSpheres.Theory.KTheory.QuillenK

/-!
# Homotopy groups of the realization of a simplicial category

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

The statements of `QuillenK.lean` on `π_N(BA, [a])`, for `π_N(|X|, [c])` with `X` a simplicial
category, `|X|` the realization of the diagonal of its levelwise nerve and `c` an object of `X₀`:

* `constDiag X : N(X₀) ⟶ diagNerve X`, the inclusion of the constant simplices; `realizationEdge f`
  is the path of an arrow `f` of `X₀`.
* `realizationPiMap α f`: the map of homotopy groups of a map `α` of simplicial categories followed
  by the change of base point along `f : α c ⟶ c'`; `realizationPiMap_id`, `realizationPiMap_comp`.
* `SimplicialCell α β`: natural transformations `α_n ⟶ β_n` compatible with the simplicial
  structure. It induces a homotopy of the realizations (`SimplicialCell.homotopy`), levelwise the
  one of TauCeti's `NatTrans.nerveHomotopy`, and `realizationPiMap_cell` says that `α` and `β` then
  induce the same map.
* `small_homotopyGroup_toTop`: if a self-map `ρ` of a simplicial set has a realization homotopic to
  the identity and levelwise small image, then the homotopy groups of the realization are small.
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open TauCeti TauCeti.CategoryTheory
open TauCeti.CategoryTheory.classifyingSpace
open scoped Topology unitInterval

namespace AtlasOfSpheres

universe v u

variable {X Y Z : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}}

/-! ## The constant simplices -/

/-- The map `⦋0⦌ ⟵ n` in the opposite of the simplex category. -/
def toZero (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n :=
  (SimplexCategory.const n.unop ⦋0⦌ 0).op

theorem toZero_comp {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) : toZero m ≫ θ = toZero n :=
  Quiver.Hom.unop_inj (by ext; rfl)

/-- The simplices of the nerve of `X₀`, as constant simplices of the diagonal. -/
def constDiag (X : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) : nerve (X.obj (op ⦋0⦌)) ⟶ diagNerve X where
  app n := ↾fun s ↦ s ⋙ (X.map (toZero n)).toFunctor
  naturality {m n} θ := by
    ext s
    change (nerve _).map θ s ⋙ (X.map (toZero n)).toFunctor =
      (nerve _).map θ ((s ⋙ (X.map (toZero m)).toFunctor) ⋙ (X.map θ).toFunctor)
    rw [← toZero_comp θ, X.map_comp]
    rfl

/-- An object of `X₀` as a vertex of the diagonal. -/
def diagVertex (c : X.obj (op ⦋0⦌)) : (diagNerve X) _⦋0⦌ :=
  (nerveEquiv (C := X.obj (op ⦋0⦌))).symm c

theorem constDiag_vertex (c : X.obj (op ⦋0⦌)) :
    (constDiag X).app (op ⦋0⦌) ((nerveEquiv (C := X.obj (op ⦋0⦌))).symm c) = diagVertex c := by
  have h : toZero (op ⦋0⦌) = 𝟙 _ :=
    Quiver.Hom.unop_inj (by ext x; exact (Nat.lt_one_iff.1 x.2).symm)
  change ((nerveEquiv (C := X.obj (op ⦋0⦌))).symm c : ComposableArrows _ 0) ⋙
    (X.map (toZero (op ⦋0⦌))).toFunctor = _
  rw [h, X.map_id]
  rfl

/-- The constant simplices are natural. -/
theorem constDiag_naturality (α : X ⟶ Y) :
    constDiag X ≫ diagNerveMap α = nerveMap (α.app (op ⦋0⦌)).toFunctor ≫ constDiag Y := by
  ext n s
  change (s ⋙ (X.map (toZero n)).toFunctor) ⋙ (α.app n).toFunctor =
    (s ⋙ (α.app (op ⦋0⦌)).toFunctor) ⋙ (Y.map (toZero n)).toFunctor
  exact congrArg (fun k ↦ s ⋙ Cat.Hom.toFunctor k) (α.naturality (toZero n))

/-- The realization of the constant simplices. -/
noncomputable abbrev constRealization (X : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) :
    classifyingSpace (X.obj (op ⦋0⦌)) ⟶ simplicialRealization X :=
  SSet.toTop.map (constDiag X)

theorem constRealization_vertex (c : X.obj (op ⦋0⦌)) :
    constRealization X (vertex c) = simplicialRealization.vertex X c :=
  (SSet.toTop_map_toTopPoint _ _).trans (congrArg SSet.toTopPoint (constDiag_vertex c))

theorem constRealization_naturality (α : X ⟶ Y) (p : classifyingSpace (X.obj (op ⦋0⦌))) :
    simplicialRealizationMap α (constRealization X p) =
      constRealization Y ((α.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap p) := by
  have h := congrArg SSet.toTop.map (constDiag_naturality α)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h p

theorem simplicialRealizationMap_vertex (α : X ⟶ Y) (c : X.obj (op ⦋0⦌)) :
    (simplicialRealizationMap α).hom (simplicialRealization.vertex X c) =
      simplicialRealization.vertex Y ((α.app (op ⦋0⦌)).toFunctor.obj c) := by
  rw [← constRealization_vertex, ← constRealization_vertex]
  exact (constRealization_naturality α _).trans
    (congrArg _ (Functor.classifyingSpaceMap_vertex _ c))

theorem simplicialRealizationMap_id : simplicialRealizationMap (𝟙 X) = 𝟙 _ :=
  SSet.toTop.map_id _

theorem simplicialRealizationMap_comp (α : X ⟶ Y) (β : Y ⟶ Z) :
    simplicialRealizationMap (α ≫ β) =
      simplicialRealizationMap α ≫ simplicialRealizationMap β :=
  SSet.toTop.map_comp (diagNerveMap α) (diagNerveMap β)

/-! ## The path of an arrow -/

/-- **The path of an arrow of `X₀`** in the realization. -/
noncomputable def realizationEdge {c d : X.obj (op ⦋0⦌)} (f : c ⟶ d) :
    Path (simplicialRealization.vertex X c) (simplicialRealization.vertex X d) :=
  ((edge f).map (constRealization X).hom.continuous).cast (constRealization_vertex c).symm
    (constRealization_vertex d).symm

theorem realizationEdge_apply {c d : X.obj (op ⦋0⦌)} (f : c ⟶ d) (t : I) :
    realizationEdge f t = constRealization X (edge f t) :=
  rfl

theorem realizationEdge_id (c : X.obj (op ⦋0⦌)) : realizationEdge (𝟙 c) = Path.refl _ := by
  ext t
  rw [realizationEdge_apply, edge_id]
  exact constRealization_vertex c

theorem homotopic_cast {T : Type*} [TopologicalSpace T] {a b a' b' : T} {p q : Path a b}
    (ha : a' = a) (hb : b' = b) (h : p.Homotopic q) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha hb
  exact h

theorem realizationEdge_trans_homotopic {c d e : X.obj (op ⦋0⦌)} (f : c ⟶ d) (g : d ⟶ e) :
    ((realizationEdge f).trans (realizationEdge g)).Homotopic (realizationEdge (f ≫ g)) := by
  have h := homotopic_cast (constRealization_vertex c).symm (constRealization_vertex e).symm
    ((edge_trans_homotopic f g).map (constRealization X).hom)
  have e₁ : (realizationEdge f).trans (realizationEdge g) =
      (((edge f).trans (edge g)).map (constRealization X).hom.continuous).cast
        (constRealization_vertex c).symm (constRealization_vertex e).symm := by
    ext t
    simp only [realizationEdge, Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl
  rw [e₁]
  exact h

theorem map_realizationEdge (α : X ⟶ Y) {c d : X.obj (op ⦋0⦌)} (f : c ⟶ d) :
    (realizationEdge f).map (simplicialRealizationMap α).hom.continuous =
      (realizationEdge ((α.app (op ⦋0⦌)).toFunctor.map f)).cast
        (simplicialRealizationMap_vertex α c) (simplicialRealizationMap_vertex α d) := by
  ext t
  refine (constRealization_naturality α _).trans (congrArg (constRealization Y) ?_)
  exact congrArg (fun P ↦ P t) (map_edge (α.app (op ⦋0⦌)).toFunctor f)

/-! ## Simplicial natural transformations -/

/-- **A cell `α ⟶ β`** between maps of simplicial categories: natural transformations
`α_n ⟶ β_n` which commute with the simplicial structure (as arrows of functors, since the sources
and the targets agree only up to the naturality of `α` and `β`). -/
structure SimplicialCell (α β : X ⟶ Y) where
  /-- The natural transformation in each degree. -/
  app (n : SimplexCategoryᵒᵖ) : (α.app n).toFunctor ⟶ (β.app n).toFunctor
  naturality {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    Arrow.mk (Functor.whiskerRight (app m) (Y.map θ).toFunctor) =
      Arrow.mk (Functor.whiskerLeft (X.map θ).toFunctor (app n))

section Cylinder

variable {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']

/-- The string of `B` given by a string of `A`, a monotone map to `{0 < 1}` and a natural
transformation. -/
abbrev cylString {J : Type*} [Category J] {F G : A ⥤ B} (η : F ⟶ G) (s : J ⥤ Fin 2) (y : J ⥤ A) :
    J ⥤ B :=
  s.prod' y ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)

theorem cylString_congr {J : Type*} [Category J] {F G F' G' : A ⥤ B} {η : F ⟶ G} {η' : F' ⟶ G'}
    (h : Arrow.mk η = Arrow.mk η') (s : J ⥤ Fin 2) (y : J ⥤ A) :
    cylString η s y = cylString η' s y := by
  obtain ⟨h₁, h₂, h₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₃
  rw [h₃]

theorem cylString_comp {J : Type*} [Category J] {F G : A ⥤ B} (η : F ⟶ G) (U : B ⥤ B')
    (s : J ⥤ Fin 2) (y : J ⥤ A) :
    cylString η s y ⋙ U = cylString (Functor.whiskerRight η U) s y := by
  have h : ComposableArrows.mk₁ η ⋙ (Functor.whiskeringRight A B B').obj U =
      ComposableArrows.mk₁ (Functor.whiskerRight η U) :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  rw [cylString, cylString, ← h]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp

theorem cylString_precomp {J : Type*} [Category J] {F G : A' ⥤ B} (η : F ⟶ G) (V : A ⥤ A')
    (s : J ⥤ Fin 2) (y : J ⥤ A) :
    cylString η s (y ⋙ V) = cylString (Functor.whiskerLeft V η) s y := by
  have h : ComposableArrows.mk₁ η ⋙ (Functor.whiskeringLeft A A' B).obj V =
      ComposableArrows.mk₁ (Functor.whiskerLeft V η) :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  rw [cylString, cylString, ← h]
  rfl

end Cylinder

namespace SimplicialCell

variable {α β : X ⟶ Y} (η : SimplicialCell α β)

/-- The homotopy of diagonals, levelwise TauCeti's homotopy of nerves. -/
noncomputable def cylinder : diagNerve X ⊗ Δ[1] ⟶ diagNerve Y where
  app n := ↾fun x ↦ cylString (η.app n) (SSet.stdSimplex.asOrderHom x.2).monotone.functor x.1
  naturality {m n} θ := by
    ext x
    change cylString (η.app n) _ ((nerve _).map θ x.1 ⋙ (X.map θ).toFunctor) =
      (nerve _).map θ (cylString (η.app m) _ x.1 ⋙ (Y.map θ).toFunctor)
    refine (cylString_precomp (η.app n) (X.map θ).toFunctor _ _).trans ?_
    refine (cylString_congr (η.naturality θ).symm _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((nerve (Y.obj n)).map θ) (cylString_comp (η.app m)
      (Y.map θ).toFunctor (SSet.stdSimplex.asOrderHom x.2).monotone.functor x.1)).symm
    rfl

theorem cylinder_app (n : SimplexCategoryᵒᵖ)
    (x : (nerve (X.obj n) ⊗ Δ[1] : SSet).obj n) :
    η.cylinder.app n x = (η.app n).nerveHomotopy.h.app n x :=
  (NatTrans.nerveHomotopy_h_app (η.app n) x).symm

/-- **The simplicial homotopy of diagonals** given by a cell. -/
noncomputable def diagHomotopy : SSet.Homotopy (diagNerveMap α) (diagNerveMap β) :=
  SSet.Homotopy.mk' η.cylinder
    (by
      ext n x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.app n).nerveHomotopy.h₀ n) x)
    (by
      ext n x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.app n).nerveHomotopy.h₁ n) x)

/-- **The homotopy of realizations** given by a cell. -/
noncomputable def homotopy :
    TopCat.Homotopy (simplicialRealizationMap α) (simplicialRealizationMap β) :=
  η.diagHomotopy.toTop

/-- On the constant simplices the cylinder is the homotopy of nerves in degree `0`. -/
theorem constDiag_cylinder :
    constDiag X ▷ Δ[1] ≫ η.cylinder =
      (η.app (op ⦋0⦌)).nerveHomotopy.h ≫ constDiag Y := by
  ext n x
  change cylString (η.app n) _ (x.1 ⋙ (X.map (toZero n)).toFunctor) =
    cylString (η.app (op ⦋0⦌)) _ x.1 ⋙ (Y.map (toZero n)).toFunctor
  refine (cylString_precomp (η.app n) (X.map (toZero n)).toFunctor _ _).trans ?_
  refine (cylString_congr (η.naturality (toZero n)).symm _ _).trans ?_
  exact (cylString_comp (η.app (op ⦋0⦌)) (Y.map (toZero n)).toFunctor _ x.1).symm

/-- **The homotopy moves the vertex of `c` along the path of `η_0 c`.** -/
theorem homotopy_vertex (t : I) (c : X.obj (op ⦋0⦌)) :
    η.homotopy (t, simplicialRealization.vertex X c) =
      realizationEdge ((η.app (op ⦋0⦌)).app c) t := by
  have h₁ : η.homotopy (t, simplicialRealization.vertex X c) =
      SSet.toTopObjMk (η.cylinder.app _ (SSet.verticalEdge (diagVertex c)))
        (Convexity.StdSimplex.homeomorphI.symm t) := by
    change SSet.toTop.map η.cylinder
      (SSet.toTopCylinder _ (SSet.toTopPoint (X := diagNerve X) (diagVertex c), t)) = _
    rw [SSet.toTopPoint_eq_toTopObjMk (X := diagNerve X) (diagVertex c) default,
      SSet.toTopCylinder_toTopObjMk_verticalEdge, SSet.toTop_map_toTopObjMk]
  have h₂ : SSet.verticalEdge (diagVertex c) = (constDiag X ▷ Δ[1]).app _
      (SSet.verticalEdge ((nerveEquiv (C := X.obj (op ⦋0⦌))).symm c)) := by
    exact ((SSet.whiskerRight_app_verticalEdge (constDiag X) _).trans
      (congrArg SSet.verticalEdge (constDiag_vertex c))).symm
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app η.constDiag_cylinder (op ⦋1⦌))
    (SSet.verticalEdge ((nerveEquiv (C := X.obj (op ⦋0⦌))).symm c))
  have h₄ : realizationEdge ((η.app (op ⦋0⦌)).app c) t =
      SSet.toTopObjMk ((constDiag Y).app (op ⦋1⦌) (nerve.edgeMk ((η.app (op ⦋0⦌)).app c)).edge)
        (Convexity.StdSimplex.homeomorphI.symm t) := by
    rw [realizationEdge_apply, edge_eq_toTopPath]
    exact (congrArg (constRealization Y) (SSet.Edge.toTopPath_apply _ t)).trans
      (SSet.toTop_map_toTopObjMk _ _ _)
  refine h₁.trans (Eq.trans (congrArg (fun z ↦ SSet.toTopObjMk z _) ?_) h₄.symm)
  refine (congrArg (η.cylinder.app (op ⦋1⦌)) h₂).trans (h₃.trans ?_)
  exact congrArg ((constDiag Y).app (op ⦋1⦌))
    (NatTrans.nerveHomotopy_h_app_verticalEdge (η.app (op ⦋0⦌)) c)

end SimplicialCell

/-! ## The maps of homotopy groups -/

section PiMap

variable {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **The map `π_N(|X|, [c]) → π_N(|Y|, [d])`** of a map `α` of simplicial categories and an arrow
`f : α c ⟶ d` of `Y₀`. -/
noncomputable def realizationPiMap (α : X ⟶ Y) {c : X.obj (op ⦋0⦌)} {d : Y.obj (op ⦋0⦌)}
    (f : (α.app (op ⦋0⦌)).toFunctor.obj c ⟶ d) :
    HomotopyGroup N (simplicialRealization X) (simplicialRealization.vertex X c) →*
      HomotopyGroup N (simplicialRealization Y) (simplicialRealization.vertex Y d) :=
  (homotopyGroupMulEquivOfPath (realizationEdge f)).toMonoidHom.comp
    (HomotopyGroup.mapHom (simplicialRealizationMap α).hom (simplicialRealizationMap_vertex α c))

theorem realizationPiMap_apply (α : X ⟶ Y) {c : X.obj (op ⦋0⦌)} {d : Y.obj (op ⦋0⦌)}
    (f : (α.app (op ⦋0⦌)).toFunctor.obj c ⟶ d)
    (x : HomotopyGroup N (simplicialRealization X) (simplicialRealization.vertex X c)) :
    realizationPiMap α f x = homotopyGroupTransport (realizationEdge f)
      (HomotopyGroup.map (simplicialRealizationMap α).hom (simplicialRealizationMap_vertex α c)
        x) := by
  simp [realizationPiMap]

theorem realizationPiMap_id (c : X.obj (op ⦋0⦌)) :
    realizationPiMap (N := N) (𝟙 X) (𝟙 c) = MonoidHom.id _ := by
  ext x
  rw [realizationPiMap_apply,
    show realizationEdge (𝟙 c : ((𝟙 X : X ⟶ X).app (op ⦋0⦌)).toFunctor.obj c ⟶ c) = Path.refl _
      from realizationEdge_id c]
  refine (congrFun homotopyGroupTransport_refl _).trans ?_
  exact (HomotopyGroup.map_congr (by rw [simplicialRealizationMap_id]; rfl) _ rfl x).trans
    (HomotopyGroup.map_id_apply x)

theorem realizationPiMap_comp (α : X ⟶ Y) (β : Y ⟶ Z) {c : X.obj (op ⦋0⦌)} {d : Y.obj (op ⦋0⦌)}
    {e : Z.obj (op ⦋0⦌)} (f : (α.app (op ⦋0⦌)).toFunctor.obj c ⟶ d)
    (g : (β.app (op ⦋0⦌)).toFunctor.obj d ⟶ e) :
    (realizationPiMap (N := N) β g).comp (realizationPiMap α f) =
      realizationPiMap (α ≫ β) ((β.app (op ⦋0⦌)).toFunctor.map f ≫ g) := by
  ext x
  rw [MonoidHom.comp_apply, realizationPiMap_apply, realizationPiMap_apply, realizationPiMap_apply]
  rw [map_homotopyGroupTransport_of_homotopic (simplicialRealizationMap β).hom (realizationEdge f)
      (simplicialRealizationMap_vertex β d)
      (P := (realizationEdge ((β.app (op ⦋0⦌)).toFunctor.map f)).cast
        (simplicialRealizationMap_vertex β _) rfl)
      (by rw [map_realizationEdge]; exact Path.Homotopic.refl _),
    transport_cast_map, HomotopyGroup.map_comp_apply]
  refine Eq.trans ?_ (congrFun (homotopyGroupTransport_congr
    (realizationEdge_trans_homotopic ((β.app (op ⦋0⦌)).toFunctor.map f) g)) _)
  rw [homotopyGroupTransport_trans]
  refine congrArg _ (congrArg _ ?_)
  exact HomotopyGroup.map_congr (by rw [simplicialRealizationMap_comp]; rfl) _ _ x

/-- **A cell changes nothing**: `α` and `β` induce the same map, up to the arrow of the cell at the
base point. -/
theorem realizationPiMap_cell {α β : X ⟶ Y} (η : SimplicialCell α β) {c : X.obj (op ⦋0⦌)}
    {d : Y.obj (op ⦋0⦌)} (f : (β.app (op ⦋0⦌)).toFunctor.obj c ⟶ d) :
    realizationPiMap (N := N) α ((η.app (op ⦋0⦌)).app c ≫ f) = realizationPiMap β f := by
  ext x
  rw [realizationPiMap_apply, realizationPiMap_apply,
    ← homotopyGroupTransport_congr (realizationEdge_trans_homotopic _ f),
    homotopyGroupTransport_trans, Function.comp_apply]
  refine congrArg _ ?_
  have H := homotopyGroupTransport_map (N := N) η.homotopy
    (simplicialRealizationMap_vertex α c) (simplicialRealizationMap_vertex β c) x
  rw [← H]
  congr 1
  ext t
  exact (η.homotopy_vertex t c).symm

end PiMap

/-! ## Smallness -/

section Small

universe w u'

variable {N : Type}

/-- The homotopy groups of a small space are small. -/
theorem small_homotopyGroup (T : Type*) [TopologicalSpace T] [Small.{w} T] (t : T) :
    Small.{w} (HomotopyGroup N T t) := by
  have : Small.{w} (GenLoop N T t) :=
    small_of_injective (β := (N → I) → T) (f := fun γ ↦ γ) DFunLike.coe_injective
  exact small_of_surjective Quotient.mk_surjective

/-- The realization of a levelwise small simplicial set is small. -/
theorem small_toTop (S : SSet.{u'}) (h : ∀ n : ℕ, Small.{w} (S _⦋n⦌)) :
    Small.{w} (SSet.toTop.obj S) := by
  refine small_of_surjective
    (f := fun z : Σ n : ℕ, (S _⦋n⦌) × Convexity.StdSimplex ℝ (Fin (n + 1)) ↦
      SSet.toTopObjMk z.2.1 z.2.2) fun p ↦ ?_
  obtain ⟨n, x, t, rfl⟩ := SSet.exists_toTopObjMk p
  exact ⟨⟨n, x, t⟩, rfl⟩

/-- A self-map homotopic to the identity with small image makes the homotopy groups small. -/
theorem small_homotopyGroup_of_homotopic [Finite N] {W : Type*} [TopologicalSpace W]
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

/-- **A smallness criterion**: a self-map with levelwise small image whose realization is homotopic
to the identity makes the homotopy groups of the realization small. -/
theorem small_homotopyGroup_toTop [Finite N] (S : SSet.{u'}) (ρ : S ⟶ S)
    (H : (SSet.toTop.map ρ).hom.Homotopic (ContinuousMap.id _))
    (h : ∀ n : ℕ, Small.{w} (Set.range (ρ.app (op ⦋n⦌)))) (x : SSet.toTop.obj S) :
    Small.{w} (HomotopyGroup N (SSet.toTop.obj S) x) :=
  have := small_range_toTop ρ h
  small_homotopyGroup_of_homotopic _ H x

end Small

end AtlasOfSpheres
