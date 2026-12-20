import AtlasOfSpheres.Theory.Realization.SingularSmash
import AtlasOfSpheres.Theory.Equivariant.EquivariantHomotopy
import TauCeti.AlgebraicTopology.Homotopy.SingularSet

/-!
# The simplicial loop isomorphism of a singular simplicial set, on cubes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A pairing `ν : C × Y ⟶ X` that is based in each variable and a loop `κ` in `C` give
`S¹ ∧ Sing Y ⟶ Sing X`, so a map `Sing Y ⟶ Map_*(S¹, Sing X)` (`PtSSet.loopAdj`). Composed with
`π_{n+1}(Map_*(S¹, Sing X)) ⟶ π_{n+2}(Sing X)` (`PtSSet.loopPi`), it is on cubes

`[γ] ↦ [(t₀, t₁, …) ↦ ν (κ (1 - t₀), γ (t₁, …))]`  (`PtSSet.loopPi_loopAdj`),

with no indeterminacy of sign: TauCeti's cube map `Iⁿ⁺² → Δⁿ⁺²` is the cone from the vertex `0` in
the first coordinate, and the connecting map of the path fibration is the face `0`.

## Main definitions

* `PtSSet.loopAdj`: the map `Sing Y ⟶ Map_*(S¹, Sing X)` of a pairing and a loop.
* `PtSSet.endPaths`: the space of paths ending at the base point, the path fibration of `X`.

## Main results

* `PtSSet.exists_loopCone`: the cone over the family of paths `t ↦ ν (κ t, φ z)` of a based simplex.
* `PtSSet.loopPi_loopAdj_mk`: the loop of `loopAdj p` is the class of the starting points of such a
  cone.
* `PtSSet.loopPi_loopAdj`: the formula above, on cubes.

## Generality

Any pointed spaces `C`, `Y`, `X`, any pairing based in each variable and any loop in `C`.

## References

None read for this file: the computation is ours, with TauCeti's cube maps and its connecting map.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti unitInterval Convexity
  Topology
open scoped Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

/-- The new coordinate first: `Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2)`, `inr 0 ↦ 0`, `inl i ↦ i + 1`. -/
def firstIndex (n : ℕ) : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2) where
  toFun := Sum.elim Fin.succ fun _ ↦ 0
  invFun := Fin.cases (Sum.inr 0) Sum.inl
  left_inv := by
    rintro (i | i)
    · simp
    · fin_cases i; rfl
  right_inv i := by induction i using Fin.cases <;> simp

namespace PtSSet

/-! ### Cones -/

section Cone

variable {Y P : TopCat.{u}} {n : ℕ}

/-- A map `I × Δⁿ ⟶ P` that is constant on `{0} × Δⁿ` descends to the cone `Δⁿ⁺¹`. -/
lemma exists_cone (f : C(I × StdSimplex ℝ (Fin (n + 1)), P)) (p₀ : P) (hf : ∀ w, f (0, w) = p₀) :
    ∃ g : C(StdSimplex ℝ (Fin (n + 2)), P), ∀ t : Fin (n + 1) → I,
      g (StdSimplex.ofCube (n + 1) t) = f (t 0, StdSimplex.ofCube n (Fin.tail t)) := by
  let q : C(Fin (n + 1) → I, StdSimplex ℝ (Fin (n + 2))) :=
    ⟨StdSimplex.ofCube (n + 1), StdSimplex.continuous_ofCube _⟩
  have hq : IsQuotientMap q :=
    .of_surjective_continuous (StdSimplex.surjective_ofCube _) (StdSimplex.continuous_ofCube _)
  let F : C(Fin (n + 1) → I, P) := f.comp ⟨fun t ↦ (t 0, StdSimplex.ofCube n (Fin.tail t)),
    (continuous_apply 0).prodMk ((StdSimplex.continuous_ofCube n).comp
      (continuous_pi fun j ↦ continuous_apply j.succ))⟩
  have hF : Function.FactorsThrough F q := fun t t' h ↦ by
    have h' : StdSimplex.ofCube (n + 1) t = StdSimplex.ofCube (n + 1) t' := h
    have h0 : t 0 = t' 0 := Subtype.ext (by simpa using congrArg (fun w ↦ w.weights 0) h')
    change f (t 0, _) = f (t' 0, _)
    by_cases ht : t 0 = 0
    · rw [← h0, ht, hf, hf]
    · have : StdSimplex.ofCube n (Fin.tail t) = StdSimplex.ofCube n (Fin.tail t') := by
        refine StdSimplex.ext (Finsupp.ext fun k ↦ ?_)
        have hk := congrArg (fun w ↦ w.weights k.succ) h'
        simp only [StdSimplex.ofCube_weights_succ, ← h0] at hk
        exact mul_left_cancel₀ (fun h ↦ ht (Subtype.ext h)) hk
      rw [h0, this]
  exact ⟨hq.lift F hF, fun t ↦ DFunLike.congr_fun (hq.lift_comp F hF) t⟩

end Cone

/-- The simplices of `∂Δ[1]` are those of its two vertices. -/
lemma exists_boundary_one {n : SimplexCategoryᵒᵖ} (b : (SSet.boundary.{u} 1 : SSet.{u}).obj n) :
    ∃ (i : Fin 2) (c : (Δ[0] : SSet.{u}).obj n), (SSet.boundary.ι (n := 0) i).app n c = b := by
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨s, hs⟩ := b
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s).1 hs
  refine ⟨j, SSet.stdSimplex.const 0 0 _, Subtype.ext ?_⟩
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  have h : s i ≠ j := fun h ↦ hj ⟨i, h⟩
  change ((j.succAbove (0 : Fin 1) : Fin 2) : ℕ) = (s i : ℕ)
  refine congrArg Fin.val ?_
  generalize s i = t at h
  clear hj hs
  revert h
  fin_cases t <;> fin_cases j <;> simp

/-! ### The space of paths that end at the base point -/

section Paths

variable (X : TopCat.{u}) (x₀ : X)

/-- The paths in `X` that end at `x₀`. -/
abbrev endPaths : TopCat.{u} := TopCat.of {p : C(I, X) // p 1 = x₀}

/-- The constant path. -/
def endPathsPt : endPaths X x₀ := ⟨ContinuousMap.const _ x₀, rfl⟩

/-- The evaluation `I × PX ⟶ X`. -/
def endPathsEv : C(TopCat.of (ULift.{u} I) × endPaths X x₀, X) :=
  ⟨fun q ↦ q.2.val q.1.down, (continuous_subtypeVal.comp continuous_snd).eval
    (continuous_uliftDown.comp continuous_fst)⟩

/-- The starting point. -/
def endPathsZero : endPaths X x₀ ⟶ X :=
  TopCat.ofHom ⟨fun p ↦ p.val 0, (continuous_eval_const _).comp continuous_subtypeVal⟩

/-- The constant path starts at the base point. -/
lemma endPathsZero_pt : endPathsZero X x₀ (endPathsPt X x₀) = x₀ := rfl

/-- The interval, as a map to its singular simplicial set. -/
def intervalSing : interval.{u} ⟶ sing (TopCat.of (ULift.{u} I)) ⟨1⟩ :=
  Under.homMk (intervalTop (X := TopCat.of (ULift.{u} I)) ⟨ULift.up, continuous_uliftUp⟩) (by
    ext n c
    induction n using Opposite.rec with | op n
    induction n using SimplexCategory.rec with | _ n
    apply ((TopCat.of (ULift.{u} I)).toSSetObjEquiv _).injective
    ext w
    exact congrArg (fun t : I ↦ (t : ℝ)) (SSet.homeomorphI_map_δ_zero w c))

/-- The continuous paths that end at the base point as simplicial paths. -/
def endPathsTo : sing (endPaths X x₀) (endPathsPt X x₀) ⟶ paths (sing X x₀) :=
  MonoidalClosed.curry ((intervalSing ▷ _) ≫
    singSmash (endPathsEv X x₀) (fun p ↦ p.property) (fun _ ↦ rfl))

/-- The end points of the simplicial path of a continuous path. -/
lemma endPathsTo_pathMap : endPathsTo X x₀ ≫ pathMap (sing X x₀) =
    singMap (endPathsZero X x₀) (endPathsZero_pt X x₀) ≫ toEnds.app (sing X x₀) := by
  refine (MonoidalClosed.curry_pre_app _ _).trans ?_
  rw [toEnds_app_eq]
  refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
  refine congrArg MonoidalClosed.curry (PointedSSet.tensor_ext fun n b p ↦ ?_)
  obtain ⟨i, c, rfl⟩ := exists_boundary_one b
  apply (X.toSSetObjEquiv _).injective
  ext w
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  have hb : (boundaryIntervalToUnit.{u}).right.app _ ((SSet.boundary.ι (n := 0) i).app _ c) =
      ![(𝟙_ PointedSSet.{u}).point _, PointedSSet.tensorUnitSimplex _] i := by
    have h := congrArg (fun g ↦ g.app (op ⦋n⦌) c)
      (SSet.boundary.ι_descOne (PointedSSet.tensorUnitSimplex.{u} (op ⦋0⦌))
        ((𝟙_ PointedSSet.{u}).point _) i)
    refine h.trans ?_
    fin_cases i <;> rfl
  change _ = X.toSSetObjEquiv _ ((λ_ (sing X x₀)).hom.right.app _ (PointedSSet.smashMk
    ((boundaryIntervalToUnit.{u}).right.app _ ((SSet.boundary.ι (n := 0) i).app _ c)) _)) w
  rw [hb]
  fin_cases i
  · refine (congrArg (((endPaths X x₀).toSSetObjEquiv _ p w).val)
      (SSet.homeomorphI_map_δ_zero w c)).trans ?_
    refine ((endPaths X x₀).toSSetObjEquiv _ p w).property.trans ?_
    refine Eq.trans ?_ (congrArg (fun t ↦ X.toSSetObjEquiv _ ((λ_ (sing X x₀)).hom.right.app _ t) w)
      (PointedSSet.smashMk_point_left _)).symm
    exact (congrArg (fun t ↦ X.toSSetObjEquiv _ t w)
      (PointedSSet.app_point (λ_ (sing X x₀)).hom (op ⦋n⦌))).symm
  · exact congrArg (((endPaths X x₀).toSSetObjEquiv _ p w).val) (SSet.homeomorphI_map_δ_one w c)

end Paths

/-! ### The adjoint of a pairing with a loop -/

section Adjoint

variable {C Y X : TopCat.{u}} {c₀ : C} {y₀ : Y} {x₀ : X} (ν : C(C × Y, X))
  (hl : ∀ y, ν (c₀, y) = x₀) (hr : ∀ c, ν (c, y₀) = x₀) (κ : C(I, C)) (h₀ : κ 0 = c₀)
  (h₁ : κ 1 = c₀)

/-- The map `Sing Y ⟶ Map_*(S¹, Sing X)` of a pairing `C × Y ⟶ X` and a loop in `C`. -/
def loopAdj : sing Y y₀ ⟶ (PointedSSet.ihom circle).obj (sing X x₀) :=
  MonoidalClosed.curry ((circleTop κ h₀ h₁ ▷ _) ≫ singSmash ν hl hr)

/-- The map from `Y` to the paths in `X`. -/
def pairPaths : Y ⟶ endPaths X x₀ :=
  TopCat.ofHom ⟨fun y ↦ ⟨⟨fun t ↦ ν (κ t, y), by fun_prop⟩,
    (congrArg (fun c ↦ ν (c, y)) h₁).trans (hl y)⟩, by
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact ν.continuous.comp ((κ.continuous.comp continuous_snd).prodMk continuous_fst)⟩

include hr in
/-- The base point of `Y` goes to the constant path. -/
lemma pairPaths_pt : pairPaths ν hl κ h₁ y₀ = endPathsPt X x₀ :=
  Subtype.ext (ContinuousMap.ext fun t ↦ hr (κ t))

/-- The adjoint of the pairing, as simplicial paths, is the map to the continuous paths. -/
lemma loopAdj_pre : loopAdj ν hl hr κ h₀ h₁ ≫
      (MonoidalClosed.pre circleQuotient).app (sing X x₀) =
    singMap (pairPaths ν hl κ h₁) (pairPaths_pt ν hl hr κ h₁) ≫ endPathsTo X x₀ := by
  refine (MonoidalClosed.curry_pre_app _ _).trans ?_
  refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
  refine congrArg MonoidalClosed.curry (PointedSSet.tensor_ext fun n b y ↦ ?_)
  apply (X.toSSetObjEquiv _).injective
  ext w
  have h : (circleTop κ h₀ h₁).right.app n ((circleQuotient.{u}).right.app n b) =
      (intervalTop κ).app n b :=
    congrArg (fun g ↦ g.app n b) (circleQuotient_circleTop κ h₀ h₁)
  exact congrArg (fun t ↦ ν (C.toSSetObjEquiv n t w, Y.toSSetObjEquiv n y w)) h

/-! ### The loop isomorphism -/

open SSet.KanComplex SSet.KanComplex.HomotopySequence

/-- The reversed loop, as a map on the cube `I¹`. -/
def revCube : C(Fin 1 → I, C) := κ.comp ⟨fun s ↦ σ (s 0), by fun_prop⟩

include h₀ h₁ in
/-- The reversed loop sends the boundary of the cube to the base point. -/
lemma revCube_boundary (s : Fin 1 → I) (hs : s ∈ Cube.boundary (Fin 1)) : revCube κ s = c₀ := by
  obtain ⟨i, hi⟩ := hs
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases hi with hi | hi
  · exact (congrArg (fun t ↦ κ (σ t)) hi).trans ((congrArg κ unitInterval.symm_zero).trans h₁)
  · exact (congrArg (fun t ↦ κ (σ t)) hi).trans ((congrArg κ unitInterval.symm_one).trans h₀)

/-- The simplicial loop isomorphism applied to a class that lifts to the path space. -/
lemma loopPi_eq_of_delta {K : PointedSSet.{u}} [SSet.KanComplex K.right] {n : ℕ}
    (b : π (n + 1) ((PointedSSet.ihom circle).obj K).right
      (((PointedSSet.ihom circle).obj K).point (op ⦋0⦌)))
    (q : π (n + 2) K.right (K.point (op ⦋0⦌)))
    (h : δ (pathMap K).right (pathMap_app_point K) (n + 1)
        (π.map (toEnds.app K).right (PointedSSet.app_point (toEnds.app K) _) q) =
      π.map (loopToFiber K circleQuotient boundaryIntervalι_circleQuotient)
        (loopToFiber_app_point K circleQuotient boundaryIntervalι_circleQuotient) b) :
    loopPi K circleQuotient boundaryIntervalι_circleQuotient n b = q := by
  change π.map (evZeroAt K).right _ ((δIso K n).symm (π.map (loopToFiber K _ _) _ b)) = q
  rw [← h]
  have h' : (δIso K n).symm (δ (pathMap K).right (pathMap_app_point K) (n + 1)
      (π.map (toEnds.app K).right (PointedSSet.app_point (toEnds.app K) _) q)) = _ :=
    (δIso K n).symm_apply_apply _
  rw [h']
  exact SSet.KanComplex.π_map_retract (toEnds.app K).right (evZeroAt K).right
    (congrArg (fun t ↦ (t.app K).right) toEnds_evZero) _ _ q

/-- The facet `0` of the simplex, in the coordinates of the cube. -/
lemma ofCube_cons_one {n : ℕ} (t : Fin n → I) : StdSimplex.ofCube (n + 1) (Fin.cons 1 t) =
    (StdSimplex.ofCube n t).map (0 : Fin (n + 2)).succAbove := by
  refine StdSimplex.ext (Finsupp.ext fun k ↦ ?_)
  induction k using Fin.cases with
  | zero =>
    rw [StdSimplex.ofCube_weights_zero, StdSimplex.weights_map_succAbove_self]
    simp
  | succ k =>
    rw [StdSimplex.ofCube_weights_succ, Fin.succAbove_zero,
      StdSimplex.weights_map_apply_of_injective (Fin.succ_injective _)]
    simp

/-- A simplex of a space as a map to the singular simplicial set. -/
def simplexMap {Z : TopCat.{u}} {m : ℕ} (φ : C(StdSimplex ℝ (Fin (m + 1)), Z)) :
    (Δ[m] : SSet.{u}) ⟶ TopCat.toSSet.obj Z :=
  yonedaEquiv.symm ((Z.toSSetObjEquiv (op ⦋m⦌)).symm φ)

/-- The simplex of a continuous map composed with a map of spaces is the simplex of the composite.
-/
lemma simplexMap_map {Z W : TopCat.{u}} {m : ℕ} (φ : C(StdSimplex ℝ (Fin (m + 1)), Z)) (g : Z ⟶ W) :
    simplexMap φ ≫ TopCat.toSSet.map g = simplexMap (g.hom.comp φ) := by
  refine TopCat.hom_ext_stdSimplex fun z ↦ ?_
  rfl

/-- A face of the simplex of a continuous map is the simplex of its restriction to the face. -/
lemma δ_simplexMap {Z : TopCat.{u}} {m : ℕ} (φ : C(StdSimplex ℝ (Fin (m + 2)), Z))
    (i : Fin (m + 2)) (ψ : C(StdSimplex ℝ (Fin (m + 1)), Z))
    (h : ∀ z, φ (z.map i.succAbove) = ψ z) :
    SSet.stdSimplex.δ i ≫ simplexMap φ = simplexMap ψ := by
  refine TopCat.hom_ext_stdSimplex fun z ↦ ?_
  simp only [TopCat.toSSetObjEquiv_yonedaEquiv_δ_comp_apply, simplexMap, Equiv.apply_symm_apply]
  exact h z

/-- The simplex of a constant map is the constant map at the base vertex. -/
lemma simplexMap_const {Z : TopCat.{u}} {m : ℕ} (z : Z) :
    simplexMap (ContinuousMap.const (StdSimplex ℝ (Fin (m + 1))) z) =
      SSet.const ((sing Z z).point (op ⦋0⦌)) := by
  refine TopCat.hom_ext_stdSimplex fun w ↦ ?_
  rfl

include hr in
/-- The cone over the family of paths of a map on the simplex. -/
lemma exists_loopCone {n : ℕ} (φ : C(StdSimplex ℝ (Fin (n + 2)), Y))
    (hφ : ∀ (i : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))), φ (z.map i.succAbove) = y₀) :
    ∃ Θ : C(StdSimplex ℝ (Fin (n + 3)), endPaths X x₀),
      (∀ z : StdSimplex ℝ (Fin (n + 2)), Θ (z.map (0 : Fin (n + 3)).succAbove) =
        pairPaths ν hl κ h₁ (φ z)) ∧
      (∀ (j : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 2))),
        Θ (z.map j.succ.succAbove) = endPathsPt X x₀) ∧
      ∀ t : Fin (n + 2) → I, (Θ (StdSimplex.ofCube (n + 2) t)).val 0 =
        ν (κ (σ (t 0)), φ (StdSimplex.ofCube (n + 1) (Fin.tail t))) := by
  let f : C(I × StdSimplex ℝ (Fin (n + 2)), endPaths X x₀) :=
    ⟨fun q ↦ ⟨⟨fun u ↦ ν (κ (σ (q.1 * σ u)), φ q.2), by fun_prop⟩, by
        change ν (κ (σ (q.1 * σ 1)), φ q.2) = x₀
        rw [unitInterval.symm_one, mul_zero, unitInterval.symm_zero, h₁, hl]⟩, by
      refine Continuous.subtype_mk ?_ _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have h : Continuous fun q : (I × StdSimplex ℝ (Fin (n + 2))) × I ↦ σ (q.1.1 * σ q.2) := by
        fun_prop
      exact ν.continuous.comp ((κ.continuous.comp h).prodMk (φ.continuous.comp
        (continuous_snd.comp continuous_fst)))⟩
  obtain ⟨Θ, hΘ⟩ := exists_cone f (endPathsPt X x₀) fun w ↦
    Subtype.ext (ContinuousMap.ext fun u ↦ by
    change ν (κ (σ (0 * σ u)), φ w) = x₀
    rw [zero_mul, unitInterval.symm_zero, h₁, hl])
  refine ⟨Θ, fun z ↦ ?_, fun j z ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := StdSimplex.surjective_ofCube _ z
    rw [← ofCube_cons_one, hΘ]
    refine Subtype.ext (ContinuousMap.ext fun u ↦ ?_)
    change ν (κ (σ (1 * σ u)), φ (StdSimplex.ofCube _ t)) = ν (κ u, _)
    rw [one_mul, unitInterval.symm_symm]
  · obtain ⟨t, ht⟩ := StdSimplex.surjective_ofCube _ (z.map j.succ.succAbove)
    rw [← ht, hΘ]
    refine Subtype.ext (ContinuousMap.ext fun u ↦ ?_)
    change ν (κ (σ (t 0 * σ u)), φ (StdSimplex.ofCube _ (Fin.tail t))) = x₀
    have hw : (StdSimplex.ofCube (n + 2) t).weights j.succ = 0 := by
      rw [ht, StdSimplex.weights_map_succAbove_self]
    rw [StdSimplex.ofCube_weights_succ] at hw
    rcases mul_eq_zero.1 hw with hw | hw
    · rw [show t 0 = 0 from Subtype.ext hw, zero_mul, unitInterval.symm_zero, h₁, hl]
    · have h := (GenLoop.simplexEquiv Y y₀ (n + 1) ⟨φ, hφ⟩).property _
        (StdSimplex.mem_boundary_of_weights_ofCube_eq_zero hw)
      exact (congrArg (fun y ↦ ν (κ _, y)) h).trans (hr _)
  · rw [hΘ]
    change ν (κ (σ (t 0 * σ 0)), _) = _
    rw [unitInterval.symm_zero, mul_one]

/-- **The loop of the image of a simplex under `loopAdj` is the cone over its paths**: for a based
simplex `p` of `Sing Y` with continuous map `φ` and a cone `Θ` over the paths `t ↦ ν (κ t, φ z)`
whose other faces are constant (as `exists_loopCone` gives one), the simplicial loop isomorphism
sends the class of `loopAdj p` to the class of the starting points of `Θ`. The proof is the
`δ`-structure of the homotopy sequence with the simplex `Θ` of the path space. -/
theorem loopPi_loopAdj_mk (n : ℕ) (p : (sing Y y₀).right.PtSimplex (n + 1)
      ((sing Y y₀).point (op ⦋0⦌)))
    (Θ : C(StdSimplex ℝ (Fin (n + 3)), endPaths X x₀))
    (hΘ₀ : ∀ z : StdSimplex ℝ (Fin (n + 2)), Θ (z.map (0 : Fin (n + 3)).succAbove) =
      pairPaths ν hl κ h₁ ((TopCat.ptSimplexEquiv Y y₀ n p).val z))
    (hΘs : ∀ (j : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 2))),
      Θ (z.map j.succ.succAbove) = endPathsPt X x₀)
    (hψ : ∀ (i : Fin (n + 3)) (z : StdSimplex ℝ (Fin (n + 2))),
      (endPathsZero X x₀).hom.comp Θ (z.map i.succAbove) = x₀) :
    loopPi (sing X x₀) circleQuotient boundaryIntervalι_circleQuotient n
        (π.map (loopAdj ν hl hr κ h₀ h₁).right
          (PointedSSet.app_point (loopAdj ν hl hr κ h₀ h₁) _) (π.mk p)) =
      π.mk ((TopCat.ptSimplexEquiv X x₀ (n + 1)).symm ⟨(endPathsZero X x₀).hom.comp Θ, hψ⟩) := by
  let φ := TopCat.ptSimplexEquiv Y y₀ n p
  let q : (sing X x₀).right.PtSimplex (n + 2) ((sing X x₀).point (op ⦋0⦌)) :=
    (TopCat.ptSimplexEquiv X x₀ (n + 1)).symm ⟨(endPathsZero X x₀).hom.comp Θ, hψ⟩
  change _ = π.mk q
  apply loopPi_eq_of_delta
  rw [π.map_mk, π.map_mk, π.map_mk]
  have hp : p.map = simplexMap φ.val := by
    change _ = yonedaEquiv.symm ((Y.toSSetObjEquiv _).symm (Y.toSSetObjEquiv _ _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine δ_mk_eq_of_deltaStruct
    { map := simplexMap Θ ≫ (endPathsTo X x₀).right
      map_comp := ?_
      δ_zero_map := ?_
      δ_succ_map := fun j ↦ ?_ }
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (simplexMap Θ ≫ ·) (congrArg (fun g ↦ g.right)
      (endPathsTo_pathMap X x₀))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (toEnds.app (sing X x₀)).right)
      (simplexMap_map Θ (endPathsZero X x₀)))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (endPathsTo X x₀).right)
      (δ_simplexMap Θ 0 ((pairPaths ν hl κ h₁).hom.comp φ.val) hΘ₀)).trans ?_)
    refine (congrArg (· ≫ (endPathsTo X x₀).right) ((simplexMap_map φ.val _).symm.trans
      (congrArg (· ≫ TopCat.toSSet.map (pairPaths ν hl κ h₁)) hp.symm))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (p.map ≫ ·) (congrArg (fun g ↦ g.right)
      (loopAdj_pre ν hl hr κ h₀ h₁))).symm.trans ?_)
    rfl
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (endPathsTo X x₀).right)
      (δ_simplexMap Θ j.succ (ContinuousMap.const _ (endPathsPt X x₀)) (hΘs j))).trans ?_)
    rw [simplexMap_const, SSet.const_comp]
    exact congrArg SSet.const (PointedSSet.app_point (endPathsTo X x₀) _)

/-- **The simplicial loop isomorphism on cubes**: the new coordinate is the first one, reversed. -/
theorem loopPi_loopAdj (n : ℕ)
    (a : π (n + 1) (sing Y y₀).right ((sing Y y₀).point (op ⦋0⦌))) :
    TopCat.toSSetPiEquivHomotopyGroup X x₀ (n + 1)
        (loopPi (sing X x₀) circleQuotient boundaryIntervalι_circleQuotient n
          (π.map (loopAdj ν hl hr κ h₀ h₁).right
            (PointedSSet.app_point (loopAdj ν hl hr κ h₀ h₁) _) a)) =
      HomotopyGroup.congrEquiv (firstIndex n) (extProd ν hl hr (revCube κ)
        (revCube_boundary κ h₀ h₁) (TopCat.toSSetPiEquivHomotopyGroup Y y₀ n a)) := by
  induction a using π.rec with | mk p
  let φ := TopCat.ptSimplexEquiv Y y₀ n p
  obtain ⟨Θ, hΘ₀, hΘs, hΘ⟩ := exists_loopCone ν hl hr κ h₁ φ.val φ.property
  have hψ (i : Fin (n + 3)) (z : StdSimplex ℝ (Fin (n + 2))) :
      (endPathsZero X x₀).hom.comp Θ (z.map i.succAbove) = x₀ := by
    induction i using Fin.cases with
    | zero =>
      refine (congrArg (endPathsZero X x₀) (hΘ₀ z)).trans ?_
      exact (congrArg (fun c ↦ ν (c, _)) h₀).trans (hl _)
    | succ j => exact congrArg (endPathsZero X x₀) (hΘs j z)
  rw [loopPi_loopAdj_mk ν hl hr κ h₀ h₁ n p Θ hΘ₀ hΘs hψ]
  refine (TopCat.toSSetPiEquivHomotopyGroup_mk _).trans ?_
  refine Eq.trans ?_ (congrArg (HomotopyGroup.congrEquiv (firstIndex n)) (congrArg
    (extProd ν hl hr (revCube κ) (revCube_boundary κ h₀ h₁))
      (TopCat.toSSetPiEquivHomotopyGroup_mk p).symm))
  refine Eq.trans ?_ (HomotopyGroup.congrEquiv_mk _ _).symm
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
  rw [Equiv.apply_symm_apply]
  exact hΘ t

end Adjoint

end PtSSet

end AtlasOfSpheres

end
