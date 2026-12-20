module

public import AtlasOfSpheres.Theory.Equivariant.RepSphereSmash
public import AtlasOfSpheres.Theory.Equivariant.SignHemisphere

/-!
# Restricting equivariant maps to the equator

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `X` be a `C₂`-space, `x₀` a fixed point, and `SignMaps X x₀ b = Map_*(S^{bσ}, X)^{C₂}`. Since
`S^{(b+1)σ}` arises from `S^{bσ}` by attaching one free cell of dimension `b + 1`, an equivariant
map is determined by its values on the equator and the upper hemisphere, where no equivariance is
left. So if `π_j(X, x) = 0` for `j < n + b + 1`, the restriction `SignMaps X x₀ (b + 1) → SignMaps X
x₀ b` lifts `n`-cubes (`cubeLifting_restrictEquator`). Down to `b = 0`, where `S⁰` consists of the
base point and the south pole: evaluation at the south pole, `SignMaps X x₀ b → X^{C₂}`, lifts
`n`-cubes if `π_j(X, x) = 0` for `j < n + b` (`cubeLifting_evalSouth`).

This is the cofibre sequence `C₂₊ → S⁰ → S^σ` and the fibration it induces on mapping spaces, in the
form in which the connectivity of `X` uses it. The fibration and its exact sequence are in
`EquivariantFibration.lean`.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II.3 (equivariant obstruction theory for
  relative `G`-complexes with free cells; here only the case of one cell, by hand).
-/

@[expose] public section

open MulAction Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

open RepSphere

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}

variable (X x₀) in
/-- The space `Map_*(S^{bσ}, X)^{C₂}` of based `C₂`-maps. -/
abbrev SignMaps (b : ℕ) : Type _ :=
  BasedEquivariantMaps C₂ (RepSphere 0 b) (RepSphere.pt 0 b) X x₀

/-- Restriction to the equator. -/
noncomputable def restrictEquator (b : ℕ) : C(SignMaps X x₀ (b + 1), SignMaps X x₀ b) where
  toFun f := ⟨f.1.comp equator, by
      change f.1 (equator (pt 0 b)) = x₀
      rw [equator_pt]; exact f.2.1,
    fun g y ↦ by
      change f.1 (equator (g • y)) = g • f.1 (equator y)
      rw [equator_smul]; exact f.2.2 g _⟩
  continuous_toFun := ((continuous_precomp equator).comp continuous_subtypeVal).subtype_mk _

/-- Restriction to the equator precomposes a sign map with the inclusion of the equator. -/
theorem restrictEquator_apply {b : ℕ} (f : SignMaps X x₀ (b + 1)) (y : RepSphere 0 b) :
    (restrictEquator b f).1 y = f.1 (equator y) := rfl

/-- A family of based `C₂`-maps from one map on the product. -/
def signFamily {T : Type*} [TopologicalSpace T] {b : ℕ} (F : C(T × RepSphere 0 b, X))
    (h₀ : ∀ t, F (t, pt 0 b) = x₀) (h : ∀ t (u : C₂) y, F (t, u • y) = u • F (t, y)) :
    C(T, SignMaps X x₀ b) :=
  ⟨fun t ↦ ⟨F.curry t, h₀ t, h t⟩, F.curry.continuous.subtype_mk _⟩

/-- Evaluating a continuous family of sign maps at a continuous family of points is continuous. -/
theorem continuous_signMaps_eval {T : Type*} [TopologicalSpace T] {b : ℕ}
    {f : T → SignMaps X x₀ b} (hf : Continuous f) {y : T → RepSphere 0 b} (hy : Continuous y) :
    Continuous fun t ↦ (f t).1 (y t) :=
  (continuous_subtypeVal.comp hf).eval hy

/-- A map between `C₂`-spaces is equivariant as soon as it commutes with the action of `-1`. -/
theorem c2_equivariant_of_neg_one {Y Z : Type*} [MulAction C₂ Y] [MulAction C₂ Z] {f : Y → Z}
    (h : ∀ y, f ((-1 : C₂) • y) = (-1 : C₂) • f y) (u : C₂) (y : Y) : f (u • y) = u • f y := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · exact h y

/-- Acting twice by `-1` is the identity. -/
theorem neg_one_smul_neg_one_smul {Y : Type*} [MulAction C₂ Y] (y : Y) :
    (-1 : C₂) • (-1 : C₂) • y = y := by rw [smul_smul]; simp

/-- Off the interiors, the values on `Iⁿ ×` (upper hemisphere) are prescribed; they extend. -/
theorem exists_hemisphere_extension {n b : ℕ}
    (hX : ∀ j, j < n + (b + 1) → ∀ x : X, Subsingleton (π_ j X x))
    (β : C(Cube.boundary (Fin n), SignMaps X x₀ (b + 1))) (α : C(I^(Fin n), SignMaps X x₀ b))
    (hβα : ∀ t, restrictEquator b (β t) = α t) :
    ∃ G : C((I^(Fin n)) × RepSphere 0 (b + 1), X),
      (∀ (t : Cube.boundary (Fin n)) x, 0 ≤ height x → G (t, x) = (β t).1 x) ∧
      ∀ t x (hx : height x = 0), G (t, x) = (α t).1 (dropHeight ⟨x, hx⟩) := by
  classical
  have : Nonempty X := ⟨x₀⟩
  have hβα' (t : Cube.boundary (Fin n)) (y : RepSphere 0 b) : (β t).1 (equator y) = (α t).1 y :=
    congrArg (fun f : SignMaps X x₀ b ↦ f.1 y) (hβα t)
  -- the prescribed values on the boundary of `Iⁿ × I^{b+1}`
  let Φ (z : (I^(Fin n)) × (I^(Fin (b + 1)))) : X :=
    if h : z.1 ∈ Cube.boundary (Fin n) then (β ⟨z.1, h⟩).1 (hemisphere z.2)
    else if h' : height (hemisphere z.2) = 0 then (α z.1).1 (dropHeight ⟨_, h'⟩) else x₀
  have hΦ₁ (t : I^(Fin n)) (c) (h : t ∈ Cube.boundary (Fin n)) :
      Φ (t, c) = (β ⟨t, h⟩).1 (hemisphere c) := dite_eq_left h
  have hΦ₂ (t : I^(Fin n)) (c) (h : height (hemisphere c) = 0) :
      Φ (t, c) = (α t).1 (dropHeight ⟨_, h⟩) := by
    by_cases ht : t ∈ Cube.boundary (Fin n)
    · rw [hΦ₁ t c ht, ← hβα' ⟨t, ht⟩, equator_dropHeight]
    · exact (dite_eq_right ht).trans (dite_eq_left h)
  have hΦ : ContinuousOn Φ
      ({z | z.1 ∈ Cube.boundary (Fin n)} ∪ {z | height (hemisphere z.2) = 0}) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (Cube.isClosed_boundary.preimage continuous_fst)
      (isClosed_singleton.preimage
        (continuous_height.comp (hemisphere.continuous.comp continuous_snd)))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_signMaps_eval (f := fun z : {z : (I^(Fin n)) × (I^(Fin (b + 1))) |
          z.1 ∈ Cube.boundary (Fin n)} ↦ β ⟨z.1.1, z.2⟩) (y := fun z ↦ hemisphere z.1.2)
        (β.continuous.comp (by fun_prop)) (by fun_prop)).congr fun z ↦ (hΦ₁ _ _ z.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_signMaps_eval (f := fun z : {z : (I^(Fin n)) × (I^(Fin (b + 1))) |
          height (hemisphere z.2) = 0} ↦ α z.1.1) (y := fun z ↦ dropHeight ⟨_, z.2⟩)
        (by fun_prop) (continuous_dropHeight.comp (by fun_prop))).congr fun z ↦ (hΦ₂ _ _ z.2).symm
  obtain ⟨G, hG⟩ := exists_extension_cube_prod hX (hΦ.mono fun z hz ↦
    hz.imp id (height_hemisphere_eq_zero_iff z.2).2)
  refine ⟨G.comp ((ContinuousMap.id _).prodMap toCube), fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · refine (hG (t, toCube x) (.inl t.2)).trans ((hΦ₁ _ _ t.2).trans ?_)
    rw [hemisphere_toCube hx]
  · have h0 : height (hemisphere (toCube x)) = 0 := by rwa [hemisphere_toCube hx.ge]
    refine (hG (t, toCube x) (.inr ((toCube_mem_boundary_iff x).2 hx))).trans
      ((hΦ₂ _ _ h0).trans ?_)
    congr 2
    exact Subtype.ext (hemisphere_toCube hx.ge)

/-- A family of maps on the upper hemisphere that is compatible on the equator extends to an
equivariant family. -/
theorem exists_equivariant_double [ContinuousConstSMul C₂ X] {T : Type*} [TopologicalSpace T]
    {b : ℕ} (G : C(T × RepSphere 0 (b + 1), X))
    (hG : ∀ t x, height x = 0 → (-1 : C₂) • G (t, (-1 : C₂) • x) = G (t, x)) :
    ∃ F : C(T × RepSphere 0 (b + 1), X), (∀ t x, 0 ≤ height x → F (t, x) = G (t, x)) ∧
      ∀ t x, F (t, (-1 : C₂) • x) = (-1 : C₂) • F (t, x) := by
  let F : C(T × RepSphere 0 (b + 1), X) :=
    ⟨fun z ↦ if 0 ≤ height z.2 then G z else (-1 : C₂) • G (z.1, (-1 : C₂) • z.2),
      Continuous.if_le G.continuous (Continuous.const_smul (G.continuous.comp
        (continuous_fst.prodMk (continuous_snd.const_smul (-1 : C₂)))) (-1 : C₂)) continuous_const
        (continuous_height.comp continuous_snd) fun z hz ↦ (hG z.1 z.2 hz.symm).symm⟩
  have h₁ (t) (x : RepSphere 0 (b + 1)) (hx : 0 ≤ height x) : F (t, x) = G (t, x) :=
    ite_eq_left hx
  have h₂ (t) (x : RepSphere 0 (b + 1)) (hx : height x ≤ 0) :
      F (t, x) = (-1 : C₂) • G (t, (-1 : C₂) • x) := by
    rcases hx.lt_or_eq with h | h
    · exact ite_eq_right (not_le.2 h)
    · rw [h₁ t x h.ge, hG t x h]
  refine ⟨F, h₁, fun t x ↦ ?_⟩
  rcases le_total 0 (height x) with h | h
  · rw [h₂ t _ (by simpa using h), h₁ t x h, neg_one_smul_neg_one_smul]
  · rw [h₁ t _ (by simpa using h), h₂ t x h, neg_one_smul_neg_one_smul]

/-- `dropHeight` commutes with the action of `-1` on the points of height `0`. -/
theorem dropHeight_neg_one_smul {b : ℕ} (x : RepSphere 0 (b + 1)) (hx : height x = 0)
    (hx' : height ((-1 : C₂) • x) = 0) :
    dropHeight ⟨(-1 : C₂) • x, hx'⟩ = (-1 : C₂) • dropHeight ⟨x, hx⟩ := by
  have h1 : (⟨(-1 : C₂) • x, hx'⟩ : {x : RepSphere 0 (b + 1) // height x = 0}) =
      ⟨equator ((-1 : C₂) • dropHeight ⟨x, hx⟩), height_equator _⟩ :=
    Subtype.ext ((equator_smul _ _).trans (by rw [equator_dropHeight])).symm
  rw [h1, dropHeight_equator]

/-- A family of maps on the upper hemisphere that is a given family `α` of equivariant maps on the
equator extends to a family of equivariant maps whose restriction is `α`. -/
theorem exists_signMaps_of_hemisphere [ContinuousConstSMul C₂ X] {T : Type*} [TopologicalSpace T]
    {b : ℕ} (G : C(T × RepSphere 0 (b + 1), X)) (α : T → SignMaps X x₀ b)
    (hG : ∀ t x (hx : height x = 0), G (t, x) = (α t).1 (dropHeight ⟨x, hx⟩)) :
    ∃ F : C(T, SignMaps X x₀ (b + 1)), (∀ t x, 0 ≤ height x → (F t).1 x = G (t, x)) ∧
      ∀ t, restrictEquator b (F t) = α t := by
  obtain ⟨F, hFG, hFσ⟩ := exists_equivariant_double G fun t x hx ↦ by
    have hx' : height ((-1 : C₂) • x) = 0 := by simp [hx]
    rw [hG t x hx, hG t _ hx', dropHeight_neg_one_smul x hx hx', (α t).2.2,
      neg_one_smul_neg_one_smul]
  have hFα (t) (y : RepSphere 0 b) : F (t, equator y) = (α t).1 y := by
    rw [hFG t _ (height_equator y).ge, hG t _ (height_equator y), dropHeight_equator]
  refine ⟨signFamily F (fun t ↦ ?_) fun t ↦
    c2_equivariant_of_neg_one (f := fun x ↦ F (t, x)) (hFσ t), hFG, fun t ↦
      Subtype.ext (ContinuousMap.ext (hFα t))⟩
  rw [← equator_pt, hFα]
  exact (α t).2.1

/-- A based `C₂`-map on `S^{(b+1)σ}` is determined by its values on the upper hemisphere. -/
theorem signMaps_ext {b : ℕ} {f g : SignMaps X x₀ (b + 1)}
    (h : ∀ x, 0 ≤ height x → f.1 x = g.1 x) : f = g := by
  refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
  rcases le_total 0 (height x) with hx | hx
  · exact h x hx
  · have := h ((-1 : C₂) • x) (by simpa using hx)
    rw [f.2.2, g.2.2] at this
    exact smul_left_cancel _ this

/-- **Restriction to the equator lifts cubes**. -/
theorem cubeLifting_restrictEquator [ContinuousConstSMul C₂ X] {n b : ℕ}
    (hX : ∀ j, j < n + (b + 1) → ∀ x : X, Subsingleton (π_ j X x)) :
    CubeLifting n (restrictEquator (X := X) (x₀ := x₀) b) := fun β α hβα ↦ by
  obtain ⟨G, hGβ, hGα⟩ := exists_hemisphere_extension hX β α hβα
  obtain ⟨F, hFG, hFα⟩ := exists_signMaps_of_hemisphere G α hGα
  exact ⟨F, fun t ↦ signMaps_ext fun x hx ↦ (hFG t x hx).trans (hGβ t x hx), hFα⟩

variable (X x₀) in
/-- Evaluation at the south pole of `S^{bσ}`, the other fixed point. -/
noncomputable abbrev evalSouth (b : ℕ) : C(SignMaps X x₀ b, fixedPoints C₂ X) :=
  BasedEquivariantMaps.evalFixed (southPole 0 b) southPole_mem_fixedPoints

/-- Evaluation at the south pole on `S^{(b+1)σ}` is evaluation at the south pole on `S^{bσ}` after
restriction to the equator. -/
theorem evalSouth_succ (b : ℕ) :
    evalSouth X x₀ (b + 1) = (evalSouth X x₀ b).comp (restrictEquator b) := by
  ext f
  change f.1 _ = f.1 (equator _)
  rw [equator_southPole]

/-- The last coordinate of a point of `S⁰` is `1` or `-1`. -/
theorem eq_pt_or_eq_southPole (x : RepSphere 0 0) :
    (x = pt 0 0 ∧ (toSphere x : RepSpace 0 0) (Sum.inr 0) = 1) ∨
      (x = southPole 0 0 ∧ (toSphere x : RepSpace 0 0) (Sum.inr 0) = -1) := by
  have h : (toSphere x : RepSpace 0 0) (Sum.inr 0) = 1 ∨
      (toSphere x : RepSpace 0 0) (Sum.inr 0) = -1 := by simpa using sum_sq_eq_one x
  refine h.imp (fun h ↦ ⟨ext_toSphere ?_, h⟩) fun h ↦ ⟨ext_toSphere ?_, h⟩ <;>
  · rintro (j | i)
    · exact j.elim0
    · obtain rfl : i = 0 := Fin.ext (by omega)
      rw [h]; simp [pt, southPole]

/-- For `b = 0`, evaluation at the south pole lifts all cubes (it is a homeomorphism). -/
theorem cubeLifting_evalSouth_zero (n : ℕ) (hx₀ : x₀ ∈ fixedPoints C₂ X) :
    CubeLifting n (evalSouth X x₀ 0) := fun β α hβα ↦ by
  let F : C((I^(Fin n)) × RepSphere 0 0, X) :=
    ⟨fun z ↦ if 0 ≤ (toSphere z.2 : RepSpace 0 0) (Sum.inr 0) then x₀ else (α z.1).1, by
      refine Continuous.if_le continuous_const (by fun_prop) continuous_const
        ((continuous_coord _).comp continuous_snd) fun z hz ↦ ?_
      rcases eq_pt_or_eq_southPole z.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hz <;> norm_num at hz⟩
  have h₀ (t) : F (t, pt 0 0) = x₀ := ite_eq_left (by simp [pt])
  have h₁ (t) : F (t, southPole 0 0) = (α t).1 := ite_eq_right (by simp [southPole])
  refine ⟨signFamily F h₀ fun t u y ↦ ?_, fun t ↦ Subtype.ext (ContinuousMap.ext fun x ↦ ?_),
    fun t ↦ Subtype.ext (h₁ t)⟩
  · rcases eq_pt_or_eq_southPole y with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [pt_mem_fixedPoints u, h₀, hx₀ u]
    · rw [southPole_mem_fixedPoints u, h₁, (α t).2 u]
  · rcases eq_pt_or_eq_southPole x with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (h₀ t).trans (β t).2.1.symm
    · exact (h₁ t).trans (congrArg Subtype.val (hβα t)).symm

/-- **Evaluation at the south pole lifts `n`-cubes** if `π_j(X, x) = 0` for `j < n + b`. -/
theorem cubeLifting_evalSouth [ContinuousConstSMul C₂ X] (hx₀ : x₀ ∈ fixedPoints C₂ X) {n : ℕ} :
    (b : ℕ) → (b = 0 ∨ ∀ j, j < n + b → ∀ x : X, Subsingleton (π_ j X x)) →
      CubeLifting n (evalSouth X x₀ b)
  | 0, _ => cubeLifting_evalSouth_zero n hx₀
  | b + 1, hX => by
    have hX := hX.resolve_left (by omega)
    rw [evalSouth_succ]
    exact (cubeLifting_evalSouth hx₀ b (.inr fun j hj ↦ hX j (by omega))).comp
      (cubeLifting_restrictEquator hX)

end AtlasOfSpheres
