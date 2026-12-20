module

public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Realization
public import AtlasOfSpheres.Theory.Simplicial.MappingPath
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# The singular simplicial set of a path space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`Sing C(I, Y) ≅ (Sing Y) ^ Δ[1]` (`SSet.isIso_singPath`), with the ends and the constant paths. It
rests on `|X ⊗ Δ[1]| ≅ |X| × I`: TauCeti has the continuous map `SSet.toTopCylinder` from right to
left; here it is shown to be inverse to the two coordinates (`SSet.toTopCylinder_coords`). The
reason: a probability measure on `Fin (p + 1) × Fin 2` that is supported on a chain is determined by
its marginals (`SSet.map_eq_of_marginals`).

## Main definitions

* `SSet.singPath : Sing C(I, Y) ⟶ (Sing Y)^{Δ[1]}` and `SSet.pathFun`, the continuous map
  `|X| × I ⟶ Y` of a map `X ⟶ (Sing Y)^{Δ[1]}`.

## Main results

* `SSet.toTopCylinder_coords`: the triangulation `|X| × I ⟶ |X ⊗ Δ[1]|` is inverse to the
  coordinates.
* `SSet.isIso_singPath`: `Sing C(I, Y) ≅ (Sing Y)^{Δ[1]}`.
* `SSet.singPath_pre_δ_one`, `SSet.singPath_pre_δ_zero`: the ends of the paths.

## Generality

Any simplicial set `X` and any topological space `Y`, in any universe.

## References

None read for this file: the argument with marginals is ours.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Opposite Convexity Simplicial CartesianMonoidalCategory
  unitInterval MonoidalClosed

noncomputable section

namespace SSet

/-! ### Measures on a chain -/

/-- The sum over the intersection of two lower sets of a chain is the minimum of the sums. -/
lemma sum_filter_and_eq_min {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (P Q : Fin (n + 1) → Prop)
    [DecidablePred P] [DecidablePred Q] (hP : ∀ i j, i ≤ j → P j → P i)
    (hQ : ∀ i j, i ≤ j → Q j → Q i) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ P i ∧ Q i), w.weights i =
      min (∑ i ∈ Finset.univ.filter P, w.weights i) (∑ i ∈ Finset.univ.filter Q, w.weights i) := by
  by_cases h : ∀ i, P i → Q i
  · rw [min_eq_left]
    · exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ ⟨And.left, fun hi ↦ ⟨hi, h i hi⟩⟩)
        fun _ _ ↦ rfl
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.monotone_filter_right _ fun i _ ↦ h i) fun i _ _ ↦ w.nonneg i
  · push Not at h
    obtain ⟨k, hk, hk'⟩ := h
    have h : ∀ i, Q i → P i := fun i hi ↦ by
      rcases le_total i k with hik | hik
      · exact hP i k hik hk
      · exact absurd (hQ k i hik hi) hk'
    rw [min_eq_right]
    · exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ ⟨And.right, fun hi ↦ ⟨h i hi, hi⟩⟩)
        fun _ _ ↦ rfl
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.monotone_filter_right _ fun i _ ↦ h i) fun i _ _ ↦ w.nonneg i

/-- For measures on `Fin (p + 1) × Fin 2` pushed forward along monotone maps (supported on chains),
the mass of `P × {0}`, for a lower set `P`, is determined by the two marginals: it is the minimum
of the masses of `P` and of `{0}` (`sum_filter_and_eq_min`). -/
lemma sum_lower_zero_eq_of_marginals {p n n' : ℕ} (f : Fin (n + 1) →o Fin (p + 1) × Fin 2)
    (f' : Fin (n' + 1) →o Fin (p + 1) × Fin 2) (w : StdSimplex ℝ (Fin (n + 1)))
    (w' : StdSimplex ℝ (Fin (n' + 1)))
    (h₁ : StdSimplex.map (fun i ↦ (f i).1) w = StdSimplex.map (fun i ↦ (f' i).1) w')
    (h₂ : StdSimplex.map (fun i ↦ (f i).2) w = StdSimplex.map (fun i ↦ (f' i).2) w')
    (P : Fin (p + 1) → Prop) [DecidablePred P] (hP : ∀ i j, i ≤ j → P j → P i) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (p + 1) × Fin 2 ↦ P y.1 ∧ y.2 = 0),
        (StdSimplex.map f w).weights y =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (p + 1) × Fin 2 ↦ P y.1 ∧ y.2 = 0),
        (StdSimplex.map f' w').weights y := by
  classical
  have hz : ∀ a b : Fin 2, a ≤ b → b = 0 → a = 0 := by decide
  rw [StdSimplex.sum_filter_weights_map, StdSimplex.sum_filter_weights_map,
    sum_filter_and_eq_min w (fun a ↦ P (f a).1) (fun a ↦ (f a).2 = 0)
      (fun i j hij ↦ hP _ _ (f.monotone hij).1) (fun i j hij ↦ hz _ _ (f.monotone hij).2),
    sum_filter_and_eq_min w' (fun a ↦ P (f' a).1) (fun a ↦ (f' a).2 = 0)
      (fun i j hij ↦ hP _ _ (f'.monotone hij).1) (fun i j hij ↦ hz _ _ (f'.monotone hij).2),
    ← StdSimplex.sum_filter_weights_map (fun i ↦ (f i).1) w P,
    ← StdSimplex.sum_filter_weights_map (fun i ↦ (f' i).1) w' P,
    ← StdSimplex.sum_filter_weights_map (fun i ↦ (f i).2) w (fun b ↦ b = 0),
    ← StdSimplex.sum_filter_weights_map (fun i ↦ (f' i).2) w' (fun b ↦ b = 0), h₁, h₂]

/-- A measure on `Fin (p + 1) × Fin 2` that is supported on a chain is determined by its
marginals. -/
lemma map_eq_of_marginals {p n n' : ℕ} (f : Fin (n + 1) →o Fin (p + 1) × Fin 2)
    (f' : Fin (n' + 1) →o Fin (p + 1) × Fin 2) (w : StdSimplex ℝ (Fin (n + 1)))
    (w' : StdSimplex ℝ (Fin (n' + 1)))
    (h₁ : StdSimplex.map (fun i ↦ (f i).1) w = StdSimplex.map (fun i ↦ (f' i).1) w')
    (h₂ : StdSimplex.map (fun i ↦ (f i).2) w = StdSimplex.map (fun i ↦ (f' i).2) w') :
    StdSimplex.map f w = StdSimplex.map f' w' := by
  classical
  have key := sum_lower_zero_eq_of_marginals f f' w w' h₁ h₂
  have h₀ (i : Fin (p + 1)) : (StdSimplex.map f w).weights (i, 0) =
      (StdSimplex.map f' w').weights (i, 0) := by
    have hle := key (· ≤ i) fun _ _ h h' ↦ h.trans h'
    have hlt := key (· < i) fun _ _ h h' ↦ h.trans_lt h'
    have hs : Finset.univ.filter (fun y : Fin (p + 1) × Fin 2 ↦ y.1 ≤ i ∧ y.2 = 0) =
        insert (i, 0) (Finset.univ.filter (fun y : Fin (p + 1) × Fin 2 ↦ y.1 < i ∧ y.2 = 0)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq,
        le_iff_eq_or_lt, or_and_right]
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hlt] at hle
    exact add_right_cancel hle
  have hm (i : Fin (p + 1)) (g : StdSimplex ℝ (Fin (p + 1) × Fin 2)) :
      (g.map Prod.fst).weights i = g.weights (i, 0) + g.weights (i, 1) := by
    rw [StdSimplex.weights_map_apply, Finset.sum_filter, Fintype.sum_prod_type_right]
    simp
  rw [← StdSimplex.weights_inj]
  ext ⟨i, b⟩
  have h₃ := hm i (StdSimplex.map f w)
  have h₄ := hm i (StdSimplex.map f' w')
  rw [StdSimplex.map_map] at h₃ h₄
  have h₅ : (StdSimplex.map (fun x ↦ (f x).1) w).weights i =
      (StdSimplex.map (fun x ↦ (f' x).1) w').weights i :=
    congrArg (fun t ↦ t.weights i) h₁
  have h₆ := h₀ i
  fin_cases b
  · exact h₆
  · change (StdSimplex.map f w).weights (i, 1) = (StdSimplex.map f' w').weights (i, 1)
    linarith [h₃, h₄, h₅, h₆]

/-! ### The realization of the cylinder -/

variable {X Z : SSet.{u}}

/-- The second coordinate of the triangulated prism. -/
lemma toTop_snd_toTopCylinder (z : |X|) (t : I) :
    toTop.map (snd X Δ[1]) (toTopCylinder X (z, t)) =
      toTopObjMk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (StdSimplex.homeomorphI.symm t) := by
  let f : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  have h : f ▷ Δ[1] ≫ snd _ _ = snd X Δ[1] := whiskerRight_snd _ _
  rw [← h, Functor.map_comp, ConcreteCategory.comp_apply, toTopCylinder_naturality]
  obtain ⟨n, x, w, hx⟩ := exists_toTopObjMk (toTop.map f z)
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let w₀ : StdSimplex ℝ (Fin 1) := w.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  have hz : toTop.map f z = toTopObjMk v w₀ := by
    rw [hx, ← toTopObjMk_map]
    congr 1
    apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [hz, toTopCylinder_toTopObjMk_verticalEdge, toTop_map_toTopObjMk]
  congr 1
  change (verticalEdge v).2 = _
  rw [verticalEdge_snd]
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- **The triangulation `|X| × I ⟶ |X ⊗ Δ[1]|` is inverse to the coordinates.** -/
theorem toTopCylinder_coords {n : ℕ} (a : X _⦋n⦌) (b : (Δ[1] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopCylinder X (toTopObjMk a w, StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv b))) =
      toTopObjMk (X := X ⊗ Δ[1]) (a, b) w := by
  -- reduce to the simplex `a : Δ[n] ⟶ X`
  let ι : (Δ[n] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  set t := StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv b)) with ht
  have h : toTopCylinder (Δ[n] : SSet.{u}) (toTopObjMk ι w, t) =
      toTopObjMk (X := (Δ[n] ⊗ Δ[1] : SSet.{u})) (ι, b) w := by
    obtain ⟨m, ⟨a', b'⟩, w', hx⟩ :=
      exists_toTopObjMk (toTopCylinder (Δ[n] : SSet.{u}) (toTopObjMk ι w, t))
    have h₁ := toTop_fst_toTopCylinder (X := (Δ[n] : SSet.{u})) (toTopObjMk ι w) t
    have h₂ := toTop_snd_toTopCylinder (X := (Δ[n] : SSet.{u})) (toTopObjMk ι w) t
    rw [hx, toTop_map_toTopObjMk] at h₁ h₂
    replace h₁ := congrArg (SimplexCategory.toTopHomeo ⦋n⦌) h₁
    replace h₂ := congrArg (SimplexCategory.toTopHomeo ⦋1⦌) h₂
    rw [stdSimplex.toTopHomeo_toTopObjMk, stdSimplex.toTopHomeo_toTopObjMk] at h₁ h₂
    rw [hx]
    refine prodStdSimplex.toTopObjMk_eq_of_map_eq (map_eq_of_marginals _ _ _ _ ?_ ?_)
    · exact h₁
    · refine h₂.trans ?_
      rw [ht, Homeomorph.symm_apply_apply, StdSimplex.map_map]
      rfl
  have h₃ := toTopCylinder_naturality (yonedaEquiv.symm a) (toTopObjMk ι w) t
  rw [h, toTop_map_toTopObjMk, toTop_map_toTopObjMk] at h₃
  have h₄ : (yonedaEquiv.symm a).app _ ι = a := by
    rw [yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id, types_id_apply]
  rw [h₄] at h₃
  refine h₃.symm.trans (congrArg (fun x ↦ toTopObjMk x w) ?_)
  exact Prod.ext h₄ rfl

/-! ### Paths in a singular simplicial set -/

variable (Y : TopCat.{u})

/-- The space of paths `C(I, Y)`. -/
abbrev pathSpace : TopCat.{u} := TopCat.of C(I, Y)

/-- The singular simplex of `Y` of a singular simplex of `C(I, Y)` and a simplex of `Δ[1]`. -/
def singEval : (Δ[1] : SSet.{u}) ⊗ TopCat.toSSet.obj (pathSpace Y) ⟶ TopCat.toSSet.obj Y where
  app n := ↾fun x ↦ (Y.toSSetObjEquiv n).symm
    ⟨fun w ↦ ((pathSpace Y).toSSetObjEquiv n x.2 w : C(I, Y))
      (StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv x.1))), by
      have h := ((pathSpace Y).toSSetObjEquiv n x.2).continuous
      fun_prop⟩
  naturality n m f := by
    ext x
    apply (Y.toSSetObjEquiv _).injective
    ext w
    refine congrArg (fun t ↦ ((pathSpace Y).toSSetObjEquiv n x.2 (w.map f.unop) : C(I, Y))
      (StdSimplex.homeomorphI t)) ?_
    exact (StdSimplex.map_map (R := ℝ) w f.unop (stdSimplex.objEquiv x.1)).symm

/-- `Sing C(I, Y) ⟶ (Sing Y) ^ Δ[1]`. -/
def singPath :
    TopCat.toSSet.obj (pathSpace Y) ⟶ (ihom (Δ[1] : SSet.{u})).obj (TopCat.toSSet.obj Y) :=
  curry (singEval Y)

variable {Y}

/-- The continuous map `|X| × I ⟶ Y` of a map `X ⟶ (Sing Y) ^ Δ[1]`. -/
def pathFun (h : X ⟶ (ihom (Δ[1] : SSet.{u})).obj (TopCat.toSSet.obj Y)) : C(|X| × I, Y) :=
  (((sSetTopAdj.homEquiv _ _).symm ((β_ X Δ[1]).hom ≫ uncurry h)).hom).comp (toTopCylinder X)

/-- On the point of `|X| × I` given by simplices `a` of `X` and `b` of `Δ[1]` at a point `w` of the
simplex, `pathFun h` is the value of the uncurried map at `(b, a)`. -/
lemma pathFun_apply (h : X ⟶ (ihom (Δ[1] : SSet.{u})).obj (TopCat.toSSet.obj Y)) {n : ℕ}
    (a : X _⦋n⦌) (b : (Δ[1] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    pathFun h (toTopObjMk a w, StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv b))) =
      Y.toSSetObjEquiv _ ((uncurry h).app _ (b, a)) w := by
  rw [pathFun, ContinuousMap.comp_apply, toTopCylinder_coords]
  refine (apply_toTopObjMk _ _ _).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- Every point of `|X| × I` is given by the coordinates of a simplex of `X ⊗ Δ[1]`. -/
lemma exists_coords (z : |X|) (t : I) : ∃ (n : ℕ) (a : X _⦋n⦌) (b : (Δ[1] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))),
    z = toTopObjMk a w ∧ t = StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv b)) := by
  obtain ⟨n, ⟨a, b⟩, w, hx⟩ := exists_toTopObjMk (toTopCylinder X (z, t))
  have h₁ := toTop_fst_toTopCylinder z t
  have h₂ := toTop_snd_toTopCylinder z t
  rw [hx, toTop_map_toTopObjMk] at h₁ h₂
  replace h₂ := congrArg (SimplexCategory.toTopHomeo ⦋1⦌) h₂
  rw [stdSimplex.toTopHomeo_toTopObjMk, stdSimplex.toTopHomeo_toTopObjMk] at h₂
  refine ⟨n, a, b, w, h₁.symm, ?_⟩
  rw [← Homeomorph.symm_apply_eq]
  refine Eq.trans ?_ h₂.symm
  exact (StdSimplex.map_id _).symm

/-- A map `X ⟶ (Sing Y)^{Δ[1]}` is determined by its continuous map `|X| × I ⟶ Y`. -/
lemma pathFun_injective : Function.Injective (pathFun (X := X) (Y := Y)) := by
  intro h h' hh
  apply uncurry_injective
  ext n ⟨b, a⟩
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  apply (Y.toSSetObjEquiv _).injective
  ext w
  exact (pathFun_apply h a b w).symm.trans
    ((DFunLike.congr_fun hh _).trans (pathFun_apply h' a b w))

/-- The continuous map of `g ≫ singPath Y` is the adjoint of `g`, uncurried. -/
lemma pathFun_comp_singPath (g : X ⟶ TopCat.toSSet.obj (pathSpace Y)) (z : |X|) (t : I) :
    pathFun (g ≫ singPath Y) (z, t) = (((sSetTopAdj.homEquiv _ _).symm g) z : C(I, Y)) t := by
  obtain ⟨n, a, b, w, rfl, rfl⟩ := exists_coords z t
  rw [pathFun_apply, singPath, uncurry_natural_left, uncurry_curry]
  have h := apply_toTopObjMk ((sSetTopAdj.homEquiv _ _).symm g) a w
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg (fun p : C(I, Y) ↦ p _) h).symm

/-- **`singPath` is bijective on maps out of any simplicial set**: maps into `Sing C(I, Y)` and into
`(Sing Y)^{Δ[1]}` are both continuous maps `|X| × I ⟶ Y`. -/
lemma bijective_comp_singPath (X : SSet.{u}) (Y : TopCat.{u}) :
    Function.Bijective fun g : X ⟶ TopCat.toSSet.obj (pathSpace Y) ↦ g ≫ singPath Y := by
  constructor
  · intro g g' h
    apply (sSetTopAdj.homEquiv _ _).symm.injective
    ext z t
    have h' := DFunLike.congr_fun (congrArg pathFun h) (z, t)
    exact (pathFun_comp_singPath g z t).symm.trans (h'.trans (pathFun_comp_singPath g' z t))
  · intro h
    refine ⟨sSetTopAdj.homEquiv _ _ (TopCat.ofHom (pathFun h).curry), pathFun_injective ?_⟩
    ext ⟨z, t⟩
    refine (pathFun_comp_singPath _ z t).trans ?_
    rw [Equiv.symm_apply_apply]
    rfl

/-- **`Sing C(I, Y) ≅ (Sing Y) ^ Δ[1]`.** -/
instance isIso_singPath (Y : TopCat.{u}) : IsIso (singPath Y) := by
  obtain ⟨s, hs⟩ := (bijective_comp_singPath _ Y).2 (𝟙 _)
  refine ⟨s, (bijective_comp_singPath _ Y).1 ?_, hs⟩
  change (singPath Y ≫ s) ≫ singPath Y = 𝟙 _ ≫ singPath Y
  rw [Category.assoc, show s ≫ singPath Y = 𝟙 _ from hs, Category.comp_id, Category.id_comp]

/-- The evaluation of paths. -/
def pathEval (Y : TopCat.{u}) (t : I) : pathSpace Y ⟶ Y :=
  TopCat.ofHom ⟨fun p : C(I, Y) ↦ p t, by fun_prop⟩

/-- The constant paths. -/
def pathConst (Y : TopCat.{u}) : Y ⟶ pathSpace Y :=
  TopCat.ofHom ⟨fun y ↦ ContinuousMap.const I y, by fun_prop⟩

open SSet.KanComplex

/-- The face `δ 1` of `Δ[1]` is the point `0` of the interval. -/
lemma homeomorphI_map_δ_one {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (c : (Δ[0] : SSet.{u}) _⦋n⦌) :
    StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv ((stdSimplex.δ 1).app _ c))) = 0 := by
  refine Eq.trans (congrArg _ ?_) (StdSimplex.homeomorphI_map_succAbove_one
    (w.map (stdSimplex.objEquiv c)))
  rw [StdSimplex.map_map]
  rfl

/-- The face `δ 0` of `Δ[1]` is the point `1` of the interval. -/
lemma homeomorphI_map_δ_zero {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) (c : (Δ[0] : SSet.{u}) _⦋n⦌) :
    StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv ((stdSimplex.δ 0).app _ c))) = 1 := by
  refine Eq.trans (congrArg _ ?_) (StdSimplex.homeomorphI_map_succAbove_zero
    (w.map (stdSimplex.objEquiv c)))
  rw [StdSimplex.map_map]
  rfl

/-- Restricting a path family to a vertex of `Δ[1]` is evaluating the continuous paths at the
corresponding time. -/
lemma singPath_pre (Y : TopCat.{u}) (i : Fin 2) (t : I)
    (h : ∀ (n : ℕ) (w : StdSimplex ℝ (Fin (n + 1))) (c : (Δ[0] : SSet.{u}) _⦋n⦌),
      StdSimplex.homeomorphI (w.map (stdSimplex.objEquiv ((stdSimplex.δ i).app _ c))) = t) :
    singPath Y ≫ (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      TopCat.toSSet.map (pathEval Y t) ≫ toPoints _ := by
  rw [singPath, curry_pre_app, toPoints, ← curry_natural_left, whiskerLeft_snd]
  congr 1
  ext n ⟨c, x⟩
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  apply (Y.toSSetObjEquiv _).injective
  ext w
  exact congrArg (fun r ↦ ((pathSpace Y).toSSetObjEquiv _ x w : C(I, Y)) r) (h n w c)

/-- The start of a path is its end at the vertex `0`. -/
lemma singPath_pre_δ_one (Y : TopCat.{u}) :
    singPath Y ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      TopCat.toSSet.map (pathEval Y 0) ≫ toPoints _ :=
  singPath_pre Y 1 0 fun _ ↦ homeomorphI_map_δ_one

/-- Restricting to the vertex `δ 0` of `Δ[1]` is evaluating the continuous paths at `1`. -/
lemma singPath_pre_δ_zero (Y : TopCat.{u}) :
    singPath Y ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      TopCat.toSSet.map (pathEval Y 1) ≫ toPoints _ :=
  singPath_pre Y 0 1 fun _ ↦ homeomorphI_map_δ_zero

/-- Constant paths are constant paths. -/
lemma pathConst_singPath (Y : TopCat.{u}) :
    TopCat.toSSet.map (pathConst Y) ≫ singPath Y = toPoints _ ≫ constPath _ := by
  rw [singPath, ← curry_natural_left, toPoints, constPath, curry_pre_app, whiskerRight_snd]
  congr 1

end SSet
