import AtlasOfSpheres.PathHomotopy
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# The mapping path fibration of a weak homotopy equivalence

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a map `f : Y ⟶ X` of Kan complexes, the mapping path space `P = X^{Δ[1]} ×_X Y` (paths in `X`
that end at a point of `f`) maps to `X` by the start of the path.

* `SSet.fibration_mappingPath`: `P ⟶ X` is a Kan fibration: over a horn, first the point of `Y` is
  extended, then the path with its two ends.
* `SSet.rlp_monomorphisms_mappingPath`: it is a trivial fibration if `f` is a weak homotopy
  equivalence (in the sense of TauCeti's `SSet.IsWeakHomotopyEquivalence`).

`P` is given by a pullback square, with any object `E ≅ X^{Δ[1]}` in the place of the path object,
since the criterion for motivic fibrancy (`MotivicFibrantCriterion.lean`) meets it in that form.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra
  SSet.modelCategoryQuillen MonoidalClosed

noncomputable section

namespace SSet

open AtlasOfSpheres.KanAux

variable {X Y E P : SSet.{u}} [KanComplex X] [KanComplex Y]

/-- The restriction of paths to their ends is a Kan fibration. -/
lemma fibration_pre_app {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    Fibration ((pre i).app X) :=
  fibration_pullbackObjObjπ
    (Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from X) terminalIsTerminal)

/-- The evaluation of paths at the end `1` (restriction along `δ 1`) is a trivial fibration. -/
lemma rlp_monomorphisms_pre_δ_one :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X) := by
  refine SSet.rlp_monomorphisms_pre_app ?_ X
  have hiso : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1]) :=
    ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp), by simp⟩
  have h : (ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ CartesianMonoidalCategory.snd _ _ =
      stdSimplex.δ 1 := by
    apply yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  rw [← h]
  exact MorphismProperty.comp_mem _ _ _ (anodyneExtensions_ι₀ _) (.of_isIso _)

/-- `Fun(Δ[0], X) ≅ X`. -/
lemma fromPoints_toPoints (X : SSet.{u}) : fromPoints X ≫ toPoints X = 𝟙 _ := by
  apply uncurry_injective
  rw [uncurry_natural_left, toPoints, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
    uncurry_id_eq_ev, fromPoints, ← Category.assoc, ← Category.assoc]
  convert Category.id_comp _
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp

instance (X : SSet.{u}) : IsIso (toPoints X) :=
  ⟨fromPoints X, toPoints_fromPoints X, fromPoints_toPoints X⟩

instance (X : SSet.{u}) : IsIso (fromPoints X) :=
  ⟨toPoints X, fromPoints_toPoints X, toPoints_fromPoints X⟩

variable {e : E ⟶ (ihom (Δ[1] : SSet.{u})).obj X} [IsIso e] {e₀ e₁ : E ⟶ X} {f : Y ⟶ X}
  {a : P ⟶ E} {b : P ⟶ Y}

/-- **The mapping path space `P` of `f : Y ⟶ X` fibres over `X`**, by the free end of the path. -/
theorem fibration_mappingPath
    (h₀ : e₀ ≫ toPoints X = e ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X)
    (h₁ : e₁ ≫ toPoints X = e ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X)
    (sq : IsPullback a b e₁ f) : Fibration (a ≫ e₀) := by
  have hinj {T : SSet.{u}} {g g' : T ⟶ X} (h : g ≫ toPoints X = g' ≫ toPoints X) : g = g' := by
    simpa using congrArg (· ≫ fromPoints X) h
  rw [modelCategoryQuillen.fibration_iff]
  intro A B j hj
  refine ⟨fun {u v} w ↦ ⟨⟨?_⟩⟩⟩
  have : HasLiftingProperty j (terminal.from Y) :=
    (modelCategoryQuillen.fibration_iff (terminal.from Y)).1 inferInstance j hj
  have sqy : CommSq (u ≫ b) j (terminal.from Y) (terminal.from B) := ⟨Subsingleton.elim _ _⟩
  -- the end of the new paths
  let y : B ⟶ Y := sqy.lift
  have hy : j ≫ y = u ≫ b := sqy.fac_left
  have : HasLiftingProperty j ((pre (boundary.{u} 1).ι).app X) :=
    (modelCategoryQuillen.fibration_iff _).1 (fibration_pre_app _) j hj
  have sqh : CommSq (u ≫ a ≫ e) j ((pre (boundary.{u} 1).ι).app X)
      (boundaryOnePair (v ≫ toPoints X) ((y ≫ f) ≫ toPoints X)) := ⟨by
    apply boundaryOne_hom_ext
    intro i
    rw [Category.assoc, Category.assoc, Category.assoc, ← NatTrans.comp_app, ← pre_map,
      boundary.ι_ι, Category.assoc, boundaryOnePair_pre]
    fin_cases i
    · have hw : u ≫ a ≫ e₀ = j ≫ v := w.w
      exact (congrArg (fun g ↦ u ≫ a ≫ g) h₀.symm).trans
        ((by simp only [Category.assoc] : _ = (u ≫ a ≫ e₀) ≫ toPoints X).trans
          ((congrArg (· ≫ toPoints X) hw).trans (Category.assoc _ _ _)))
    · simp [← h₁, reassoc_of% hy, reassoc_of% sq.w]⟩
  let H : B ⟶ (ihom (Δ[1] : SSet.{u})).obj X := sqh.lift
  have hH (i : Fin 2) := comp_pre_δ_of_comp_pre_boundary H _ _ sqh.fac_right i
  have hH₁ : (H ≫ inv e) ≫ e₁ = y ≫ f := hinj (by simpa [h₁] using hH 1)
  refine { l := sq.lift (H ≫ inv e) y hH₁, fac_left := sq.hom_ext ?_ ?_, fac_right := ?_ }
  · simp [H, reassoc_of% sqh.fac_left]
  · simp [hy]
  · exact hinj (by simpa [h₀] using hH 0)

/-- **The mapping path fibration of a weak homotopy equivalence is a trivial fibration.** -/
theorem rlp_monomorphisms_mappingPath [IsWeakHomotopyEquivalence f]
    (h₀ : e₀ ≫ toPoints X = e ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X)
    (h₁ : e₁ ≫ toPoints X = e ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X)
    (sq : IsPullback a b e₁ f) : (MorphismProperty.monomorphisms SSet.{u}).rlp (a ≫ e₀) := by
  have hinj {T : SSet.{u}} {g g' : T ⟶ X} (h : g ≫ toPoints X = g' ≫ toPoints X) : g = g' := by
    simpa using congrArg (· ≫ fromPoints X) h
  have := fibration_mappingPath h₀ h₁ sq
  rw [rlp_monomorphisms_iff_isWeakHomotopyEquivalence]
  -- the end of a path is a trivial fibration, and so is `b`
  have he₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp e₁ := by
    have h : e₁ = e ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ fromPoints X := by
      rw [← Category.assoc, ← h₁]; simp
    rw [h]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ e)
      (MorphismProperty.comp_mem _ _ _ rlp_monomorphisms_pre_δ_one (MorphismProperty.of_isIso _ _))
  have hb : (MorphismProperty.monomorphisms SSet.{u}).rlp b := MorphismProperty.of_isPullback sq he₁
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hb
  -- the constant paths, a section of `b`
  let c : X ⟶ E := toPoints X ≫ constPath X ≫ inv e
  have hc₀ : c ≫ e₀ = 𝟙 X := hinj (by simp [c, h₀])
  have hc₁ : c ≫ e₁ = 𝟙 X := hinj (by simp [c, h₁])
  let s : Y ⟶ P := sq.lift (f ≫ c) (𝟙 Y) (by simp [hc₁])
  rw [← isWeakHomotopyEquivalence_section_comp_iff (a ≫ e₀) s (sq.lift_snd _ _ _)]
  have : s ≫ a ≫ e₀ = f := by
    rw [← Category.assoc, sq.lift_fst, Category.assoc, hc₀, Category.comp_id]
  rw [this]
  infer_instance

end SSet
