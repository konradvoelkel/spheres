/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.Fibration
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.PullbackHom

/-!
# Homotopic maps of Kan complexes agree on homotopy groups

For a Kan complex `X`, the path space `Fun(Δ[1], X)` with its two ends in `Fun(Δ[0], X) ≅ X`:

* `π_map_injective_of_rlp`: a map with the right lifting property against the monomorphisms
  (a trivial fibration) is injective on `π_{n+1}`, by the long exact sequence: its fibres have
  trivial homotopy groups.
* `toPoints`, `fromPoints`: `X ⟶ Fun(Δ[0], X)` and its retraction;
  `constPath`: the constant paths, a section of both ends.
* `π_map_eq_of_path`: two maps `g, g' : T ⟶ X` that are the ends of a map
  `H : T ⟶ Fun(Δ[1], X)`, constant at a vertex `t`, induce the same map on `π_{n+1}(T, t)`. The end
  at the vertex `1` is a trivial fibration (restriction along an anodyne map), so injective on
  `π_{n+1}`; both ends are retractions of the constant paths, so they agree on `π_{n+1}`.
* `boundaryOnePair`, `boundaryOne_hom_ext`: a map to `Fun(∂Δ[1], X)` is a pair of
  maps to `Fun(Δ[0], X)`, its two ends.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial HomotopicalAlgebra SSet
  SSet.KanComplex SSet.KanComplex.HomotopySequence SSet.modelCategoryQuillen

noncomputable section

namespace SSet.KanComplex

/-- The inclusion of either vertex of the interval is anodyne. -/
lemma anodyneExtensions_δ (j : Fin 2) :
    SSet.anodyneExtensions (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hiso : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1]) :=
    ⟨CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp), by simp⟩
  have key : ∀ i : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1], SSet.anodyneExtensions i →
      i ≫ CartesianMonoidalCategory.snd _ _ = SSet.stdSimplex.δ j →
      SSet.anodyneExtensions (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    fun i hi h ↦ h ▸ MorphismProperty.comp_mem _ _ _ hi (.of_isIso _)
  fin_cases j
  · exact key _ (SSet.anodyneExtensions_ι₁ _) (by
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl)
  · exact key _ (SSet.anodyneExtensions_ι₀ _) (by
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl)

/-- A map with the right lifting property against the monomorphisms is injective on the homotopy
groups in positive degrees: its fibres have trivial homotopy groups. -/
theorem π_map_injective_of_rlp {X B : SSet.{u}} [KanComplex X] [KanComplex B] (p : X ⟶ B)
    [Fibration p]
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (n : ℕ) {x : X _⦋0⦌} {b : B _⦋0⦌}
    (hx : p.app _ x = b) : Function.Injective (π.map p hx : π (n + 1) X x → π (n + 1) B b) := by
  have hF : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (fiber p b : SSet.{u})) :=
    MorphismProperty.of_isPullback (fiber.isPullback p b) hp
  have : Subsingleton (π (n + 1) (fiber p b : SSet.{u}) (fiber.basePoint p hx)) :=
    subsingleton_π_succ_of_rlp stdSimplex.isTerminalObj₀ _ hF n _
  suffices h : Function.Injective (π.mapHom p hx) from
    fun a b hab ↦ h (by rwa [π.mapHom_apply, π.mapHom_apply])
  refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
  obtain ⟨y, rfl⟩ := (map_eq_one_iff (he := hx) a).1 
    ((π.mapHom_apply p hx a).symm.trans (ha.trans π.one_eq_group_one.symm))
  rw [Subsingleton.elim y 1, π.map_one, π.one_eq_group_one]

variable (X : SSet.{u})

/-- `X ⟶ Fun(Δ[0], X)`, the constant maps. -/
def toPoints : X ⟶ (ihom (Δ[0] : SSet.{u})).obj X :=
  curry (CartesianMonoidalCategory.snd _ _)

/-- `Fun(Δ[0], X) ⟶ X`, the value at the vertex. -/
def fromPoints : (ihom (Δ[0] : SSet.{u})).obj X ⟶ X :=
  (λ_ _).inv ≫ stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ▷ _ ≫ (ihom.ev _).app X

@[reassoc (attr := simp)]
lemma toPoints_fromPoints : toPoints X ≫ fromPoints X = 𝟙 X := by
  unfold toPoints fromPoints
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry]
  simp

variable {X} in
@[reassoc]
lemma toPoints_naturality {Y : SSet.{u}} (f : X ⟶ Y) :
    toPoints X ≫ (ihom (Δ[0] : SSet.{u})).map f = f ≫ toPoints Y := by
  unfold toPoints
  rw [← curry_natural_right, ← curry_natural_left]
  simp

/-- The constant paths `Fun(Δ[0], X) ⟶ Fun(Δ[1], X)`. -/
def constPath : (ihom (Δ[0] : SSet.{u})).obj X ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  (pre (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0])).app X

@[reassoc (attr := simp)]
lemma constPath_pre_δ (j : Fin 2) :
    constPath X ≫ (pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = 𝟙 _ := by
  unfold constPath
  rw [← NatTrans.comp_app, ← pre_map,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ j ≫ stdSimplex.σ 0) (𝟙 _), pre_id]
  rfl

variable {X}

/-- **Homotopic maps agree on homotopy groups**: two maps `g, g' : T ⟶ X` to a Kan complex that are
the two ends of a map `H : T ⟶ Fun(Δ[1], X)` which is a constant path at a vertex `t` induce the same
map on `π_{n+1}(T, t)`. -/
theorem π_map_eq_of_path {T : SSet.{u}} [KanComplex X] (g g' : T ⟶ X)
    (H : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h₀ : H ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = g ≫ toPoints X)
    (h₁ : H ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = g' ≫ toPoints X)
    {t : T _⦋0⦌} {x : X _⦋0⦌} (hg : g.app _ t = x) (hg' : g'.app _ t = x)
    (hH : H.app _ t = (constPath X).app _ ((toPoints X).app _ x)) {n : ℕ} (a : π (n + 1) T t) :
    π.map g hg a = π.map g' hg' a := by
  have hev (j : Fin 2) : ((pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X).app _
      ((constPath X).app _ ((toPoints X).app _ x)) = (toPoints X).app _ x :=
    congrFun (congrArg (fun f ↦ (f.app (Opposite.op ⦋0⦌) : _ → _)) (constPath_pre_δ X j)) _
  -- the two ends agree on the homotopy groups of the path space at a constant path
  have key (w : π (n + 1) ((ihom (Δ[1] : SSet.{u})).obj X)
      ((constPath X).app _ ((toPoints X).app _ x))) :
      π.map _ (hev 1) w = π.map _ (hev 0) w := by
    have hinj := π_map_injective_of_rlp
      ((pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X)
      (SSet.rlp_monomorphisms_pre_app (anodyneExtensions_δ 0) X) n (hev 0)
    have hw : π.map (constPath X) rfl (π.map _ (hev 0) w) = w :=
      hinj (π_map_retract _ _ (constPath_pre_δ X 0) rfl (hev 0) _)
    calc π.map _ (hev 1) w = π.map _ (hev 1) (π.map (constPath X) rfl (π.map _ (hev 0) w)) := by
          rw [hw]
      _ = π.map _ (hev 0) w := π_map_retract _ _ (constPath_pre_δ X 1) rfl (hev 1) _
  have hκ : (toPoints X ≫ fromPoints X).app _ x = x := by simp
  have e₀ : π.map (toPoints X) rfl (π.map g hg a) = π.map _ (hev 0) (π.map H hH a) :=
    (π_map_map_eq _ _ _ _ h₀ _ _ _ _ a).symm
  have e₁ : π.map (toPoints X) rfl (π.map g' hg' a) = π.map _ (hev 1) (π.map H hH a) :=
    (π_map_map_eq _ _ _ _ h₁ _ _ _ _ a).symm
  have hr (b : π (n + 1) X x) : π.map (fromPoints X) hκ (π.map (toPoints X) rfl b) = b :=
    π_map_retract _ _ (toPoints_fromPoints X) rfl hκ b
  rw [← hr (π.map g hg a), ← hr (π.map g' hg' a), e₀, e₁, key]

/-! ### Maps to `Fun(∂Δ[1], X)` -/

lemma uncurry_comp_pre_app {A B T : SSet.{u}} (f : A ⟶ B) (β : T ⟶ (ihom B).obj X) :
    uncurry (β ≫ (pre f).app X) = f ▷ T ≫ uncurry β := by
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]

/-- A map to `Fun(∂Δ[1], X)` is determined by its two ends. -/
lemma boundaryOne_hom_ext {T : SSet.{u}} {β β' : T ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X}
    (h : ∀ j : Fin 2, β ≫ (pre (boundary.ι j)).app X = β' ≫ (pre (boundary.ι j)).app X) :
    β = β' := by
  apply uncurry_injective
  apply boundary.hom_ext_whiskerRight
  intro j
  rw [← uncurry_comp_pre_app, ← uncurry_comp_pre_app, h j]

/-- The map to `Fun(∂Δ[1], X)` with the two given ends: `b` at the vertex `0` (the face `1`) and
`a` at the vertex `1` (the face `0`). -/
def boundaryOnePair {T : SSet.{u}} (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X) :
    T ⟶ (ihom (∂Δ[1] : SSet.{u})).obj X :=
  curry ((β_ _ _).hom ≫ uncurry (boundary.IsCompatible.desc
    (f := ![curry ((β_ T Δ[0]).hom ≫ uncurry a), curry ((β_ T Δ[0]).hom ≫ uncurry b)])
    ((boundary.isCompatible_zero_iff_true _).2 trivial)))

lemma boundaryOnePair_pre {T : SSet.{u}} (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X) (j : Fin 2) :
    boundaryOnePair a b ≫ (pre (boundary.ι j)).app X = ![a, b] j := by
  apply uncurry_injective
  rw [uncurry_comp_pre_app, boundaryOnePair, uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    boundary.IsCompatible.ι_desc]
  fin_cases j <;> simp

/-! ### Naturality, for the objectwise use on presheaves -/

lemma comp_toPoints_natural {T T' X' : SSet.{u}} (u : T ⟶ T') (φ : X ⟶ X') (g : T ⟶ X)
    (g' : T' ⟶ X') (w : u ≫ g' = g ≫ φ) :
    u ≫ g' ≫ toPoints X' = (g ≫ toPoints X) ≫ (ihom (Δ[0] : SSet.{u})).map φ := by
  rw [Category.assoc, toPoints_naturality, ← Category.assoc, ← Category.assoc, w]

lemma constPath_naturality {X' : SSet.{u}} (φ : X ⟶ X') :
    constPath X ≫ (ihom (Δ[1] : SSet.{u})).map φ =
      (ihom (Δ[0] : SSet.{u})).map φ ≫ constPath X' :=
  ((pre (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0])).naturality φ).symm

lemma comp_toPoints_constPath_natural {T T' X' : SSet.{u}} (u : T ⟶ T') (φ : X ⟶ X')
    (g : T ⟶ X) (g' : T' ⟶ X') (w : u ≫ g' = g ≫ φ) :
    u ≫ g' ≫ toPoints X' ≫ constPath X' =
      (g ≫ toPoints X ≫ constPath X) ≫ (ihom (Δ[1] : SSet.{u})).map φ := by
  rw [Category.assoc, Category.assoc, constPath_naturality, toPoints_naturality_assoc,
    ← Category.assoc, ← Category.assoc, w, Category.assoc, Category.assoc]

lemma boundaryOnePair_natural {T T' X' : SSet.{u}} (u : T ⟶ T') (φ : X ⟶ X')
    (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X) (a' b' : T' ⟶ (ihom (Δ[0] : SSet.{u})).obj X')
    (ha : u ≫ a' = a ≫ (ihom (Δ[0] : SSet.{u})).map φ)
    (hb : u ≫ b' = b ≫ (ihom (Δ[0] : SSet.{u})).map φ) :
    u ≫ boundaryOnePair a' b' =
      boundaryOnePair a b ≫ (ihom (∂Δ[1] : SSet.{u})).map φ := by
  apply boundaryOne_hom_ext
  intro j
  rw [Category.assoc, Category.assoc, boundaryOnePair_pre,
    (pre (boundary.ι j)).naturality φ, ← Category.assoc, boundaryOnePair_pre]
  fin_cases j
  · exact ha
  · exact hb

/-- The restriction of a constant path to the boundary. -/
lemma comp_constPath_pre_boundary {T T' : SSet.{u}} (i : T' ⟶ T)
    (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X) (p : T' ⟶ (ihom (Δ[0] : SSet.{u})).obj X)
    (ha : i ≫ a = p) (hb : i ≫ b = p) :
    (p ≫ constPath X) ≫ (pre (boundary.{u} 1).ι).app X = i ≫ boundaryOnePair a b := by
  apply boundaryOne_hom_ext
  intro j
  rw [Category.assoc, Category.assoc, Category.assoc, boundaryOnePair_pre, ← NatTrans.comp_app,
    ← pre_map, boundary.ι_ι, constPath_pre_δ, Category.comp_id]
  fin_cases j
  · exact ha.symm
  · exact hb.symm

/-- The ends of a path with given restriction to the boundary. -/
lemma comp_pre_δ_of_comp_pre_boundary {T : SSet.{u}} (H : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (a b : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X)
    (hH : H ≫ (pre (boundary.{u} 1).ι).app X = boundaryOnePair a b) (j : Fin 2) :
    H ≫ (pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = ![a, b] j := by
  rw [← boundaryOnePair_pre, ← hH, Category.assoc, ← NatTrans.comp_app, ← pre_map, boundary.ι_ι]

end SSet.KanComplex
