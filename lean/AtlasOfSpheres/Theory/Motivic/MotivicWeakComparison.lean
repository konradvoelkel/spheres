import AtlasOfSpheres.Theory.Motivic.MotivicTrivialFibration

/-!
# Two maps out of a fibrant replacement that agree on the original presheaf

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `i : A ⟶ R` have the left lifting property against the `J`-fibrations, with `R` motivically
fibrant, and let `u, g : R ⟶ T` be two maps with `i ≫ g = i ≫ u`. If the values of `T` are Kan
complexes and `u` is a weak homotopy equivalence at every scheme, then so is `g`
(`SPsh.isWeakHomotopyEquivalence_app_of_comp_eq`). `T` need not be motivically fibrant.

The proof: the mapping path presheaf `P` of `u` maps to `T` by an objectwise trivial fibration
(`MappingPath.lean`), against which `i` lifts (`MotivicTrivialFibration.lean`). So `g` lifts to
`R ⟶ P`, and the composite with `P ⟶ R` is a map `R ⟶ R` that is the identity on `A`, hence joined
to the identity by a path (`SPsh.exists_path_of_comp_eq`), hence a weak homotopy equivalence at
every scheme.

## Generality

Every base scheme `S`.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace SPsh

open SSet.KanComplex

/-- `Y ^ Δ[0] ⟶ Y` is natural. -/
lemma fromPoints_naturality {X Y : SSet.{u}} (φ : X ⟶ Y) :
    (ihom (Δ[0] : SSet.{u})).map φ ≫ fromPoints Y = fromPoints X ≫ φ := by
  rw [← cancel_epi (toPoints X), ← Category.assoc, toPoints_naturality, Category.assoc,
    toPoints_fromPoints, Category.comp_id, ← Category.assoc, toPoints_fromPoints, Category.id_comp]

/-- The path object `T ^ Δ[1]`. -/
abbrev pathObj (T : SPsh S) : SPsh S := ((cotensor S).obj (op (Δ[1] : SSet.{u}))).obj T

/-- The end `i` of a path. -/
def pathEnd (T : SPsh S) (i : Fin 2) : pathObj T ⟶ T where
  app V := (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (T.obj V) ≫ fromPoints (T.obj V)
  naturality V W f := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (T.obj V)
      ≫ ·) (fromPoints_naturality (T.map f)))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ fromPoints (T.obj W))
      ((pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).naturality (T.map f))

/-- The end of a path, through `T ≅ T ^ Δ[0]`. -/
lemma pathEnd_toPoints (T : SPsh S) (i : Fin 2) (V : (SmFtSite S)ᵒᵖ) :
    (pathEnd T i).app V ≫ toPoints (T.obj V) =
      (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (T.obj V) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fromPoints_toPoints _)).trans
    (Category.comp_id _))

/-- The constant paths. -/
def constPaths (T : SPsh S) : T ⟶ pathObj T where
  app V := toPoints (T.obj V) ≫ constPath (T.obj V)
  naturality V W f := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ constPath (T.obj W)) (toPoints_naturality (T.map f)).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (toPoints (T.obj V) ≫ ·)
      (constPath_naturality (T.map f)).symm).trans (Category.assoc _ _ _).symm)

/-- The ends of a constant path. -/
lemma constPaths_pathEnd (T : SPsh S) (i : Fin 2) : constPaths T ≫ pathEnd T i = 𝟙 T := by
  refine NatTrans.ext (funext fun V ↦ (cancel_mono (toPoints (T.obj V))).1 ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathEnd_toPoints T i V)).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (toPoints (T.obj V) ≫ ·) (constPath_pre_δ _ i)).trans ?_)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The ends of a path in a Kan complex are weak equivalences. -/
lemma isWeakHomotopyEquivalence_pathEnd (T : SPsh S) (i : Fin 2) (V : (SmFtSite S)ᵒᵖ)
    [KanComplex (T.obj V)] : IsWeakHomotopyEquivalence ((pathEnd T i).app V) := by
  have h : IsWeakHomotopyEquivalence
      ((pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (T.obj V)) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (SSet.rlp_monomorphisms_pre_app (anodyneExtensions_δ i) _)
  have h' : IsWeakHomotopyEquivalence ((pathEnd T i).app V ≫ toPoints (T.obj V)) := by
    rw [pathEnd_toPoints]
    exact h
  exact .of_postcomp _ (toPoints _)

/-- A self-map of a motivically fibrant `R` that is the identity along `i : A ⟶ R` is a weak
homotopy equivalence at every scheme. -/
theorem isWeakHomotopyEquivalence_app_of_comp_eq_self {A R : SPsh S} (hR : IsMotivicFibrant R)
    (i : A ⟶ R) (hi : (motivicJ S).rlp.llp i) (h : R ⟶ R) (hh : i ≫ h = i)
    (V : (SmFtSite S)ᵒᵖ) : IsWeakHomotopyEquivalence (h.app V) := by
  obtain ⟨H, h₀, h₁, -⟩ :=
    exists_path_of_comp_eq hR i hi h (𝟙 R) (hh.trans (Category.comp_id i).symm)
  have : KanComplex (R.obj V) := hR.kanComplex V.unop
  have e (g : R ⟶ R) (j : Fin 2) (hg : H.app V ≫
      (pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (R.obj V) =
        g.app V ≫ toPoints (R.obj V)) : H.app V ≫ (pathEnd R j).app V = g.app V := by
    refine (cancel_mono (toPoints (R.obj V))).1 ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (H.app V ≫ ·) (pathEnd_toPoints R j V)).trans hg
  have w (j : Fin 2) := isWeakHomotopyEquivalence_pathEnd R j V
  have hH : IsWeakHomotopyEquivalence (H.app V) := by
    have := w 1
    have : IsWeakHomotopyEquivalence (H.app V ≫ (pathEnd R 1).app V) := by
      rw [e _ 1 (h₁ V)]
      exact inferInstanceAs (IsWeakHomotopyEquivalence (𝟙 (R.obj V)))
    exact .of_postcomp _ ((pathEnd R 1).app V)
  have := w 0
  rw [← e _ 0 (h₀ V)]
  infer_instance

/-- *Two maps `u, g : R ⟶ T` that agree along `i : A ⟶ R`*: if `u` is a weak homotopy equivalence
at every scheme, so is `g`. Here `i` has the left lifting property against the `J`-fibrations, `R`
is motivically fibrant, and the values of `T` are Kan complexes. -/
theorem isWeakHomotopyEquivalence_app_of_comp_eq {A R T : SPsh S} (hR : IsMotivicFibrant R)
    (i : A ⟶ R) (hi : (motivicJ S).rlp.llp i) (hT : ∀ V, KanComplex (T.obj V)) (u g : R ⟶ T)
    (hu : ∀ V, IsWeakHomotopyEquivalence (u.app V)) (h : i ≫ g = i ≫ u) (V : (SmFtSite S)ᵒᵖ) :
    IsWeakHomotopyEquivalence (g.app V) := by
  have hRK (V : (SmFtSite S)ᵒᵖ) : KanComplex (R.obj V) := hR.kanComplex V.unop
  let P := pullback (pathEnd T 1) u
  let a : P ⟶ pathObj T := pullback.fst _ _
  let b : P ⟶ R := pullback.snd _ _
  have sq : IsPullback a b (pathEnd T 1) u := IsPullback.of_hasPullback _ _
  let q : P ⟶ T := a ≫ pathEnd T 0
  have hq : objectwiseTrivialFibrations S q := fun V ↦ by
    have := hu V
    have hs := sq.map ((evaluation _ _).obj V)
    have : KanComplex (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).obj R) := hRK V
    have : KanComplex (T.obj V) := hT V
    have : IsWeakHomotopyEquivalence (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).map u) := hu V
    exact rlp_monomorphisms_mappingPath (e := 𝟙 ((ihom (Δ[1] : SSet.{u})).obj (T.obj V)))
      (e₀ := (pathEnd T 0).app V) (e₁ := (pathEnd T 1).app V)
      ((pathEnd_toPoints T 0 V).trans (Category.id_comp _).symm)
      ((pathEnd_toPoints T 1 V).trans (Category.id_comp _).symm) hs
  let c : A ⟶ P := sq.lift ((i ≫ u) ≫ constPaths T) i
    (by rw [Category.assoc, constPaths_pathEnd, Category.comp_id])
  have := hi q (rlp_motivicJ_of_objectwise hq)
  have σ : CommSq c i q g := ⟨by
    rw [← Category.assoc, sq.lift_fst, Category.assoc, constPaths_pathEnd, Category.comp_id, h]⟩
  let l : R ⟶ P := σ.lift
  have hl : i ≫ l ≫ b = i := by rw [← Category.assoc, σ.fac_left, sq.lift_snd]
  have h₁ : IsWeakHomotopyEquivalence ((l ≫ b).app V) :=
    isWeakHomotopyEquivalence_app_of_comp_eq_self hR i hi (l ≫ b) hl V
  -- `b` is a base change of the trivial fibration `pathEnd T 1`
  have h₂ : IsWeakHomotopyEquivalence (b.app V) := by
    have ht : (MorphismProperty.monomorphisms SSet.{u}).rlp ((pathEnd T 1).app V) :=
      MorphismProperty.comp_mem _ _ _ rlp_monomorphisms_pre_δ_one (MorphismProperty.of_isIso _ _)
    exact isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (MorphismProperty.of_isPullback (sq.map ((evaluation _ _).obj V)) ht)
  have h₃ : IsWeakHomotopyEquivalence (l.app V) := by
    have : IsWeakHomotopyEquivalence (l.app V ≫ b.app V) := h₁
    exact .of_postcomp _ (b.app V)
  have h₄ := isWeakHomotopyEquivalence_of_rlp_monomorphisms (hq V)
  have e : g.app V = l.app V ≫ q.app V := (NatTrans.congr_app σ.fac_right V).symm
  rw [e]
  infer_instance

end SPsh

end AtlasOfSpheres

end
