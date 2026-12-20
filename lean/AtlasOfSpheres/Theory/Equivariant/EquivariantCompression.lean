module

public import AtlasOfSpheres.Theory.Foundations.CubeCompression
public import AtlasOfSpheres.Theory.Equivariant.EquivariantFibration

/-!
# Equivariant maps out of `S^{bσ}` into a connected `C₂`-map

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `e : X → Y` be a based map of `C₂`-spaces. It induces `Map_*(S^{bσ}, X)^{C₂} →
Map_*(S^{bσ}, Y)^{C₂}` (`signMapsMap`). If `e` compresses `n`-cubes on the fixed points and
`(n + j)`-cubes on the underlying spaces for `1 ≤ j ≤ b`, the induced map compresses `n`-cubes
(`cubeCompression_signMapsMap`): the sphere `S^{bσ}` has two fixed points and one free cell in each
dimension `1, …, b`, and the cube is compressed cell by cell. With `CubeCompression.lean` this is
the equivariant Whitehead theorem for the spheres `S^{bσ}`: the induced map is bijective on `π_n`
at every base point if `e` is `(n + 1)`-connected on the fixed points and `(n + b + 1)`-connected
on the underlying spaces.

One step (`cubeCompression_signMapsMap_succ`): the restriction of the cube to the equator is
compressed first; the homotopy is lifted along the restriction, a fibration; what is left is a cube
`Iⁿ × I^{b+1}` on the upper hemisphere, whose boundary is already in `X`, and it is compressed and
doubled equivariantly.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (2.6) (the equivariant Whitehead
  theorem, as the atlas statement `c2_freudenthal_iso` cites it; here only for the cells of
  `S^{bσ}`, by hand).
-/

@[expose] public section

open MulAction Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

open RepSphere

universe u

/-! ## Compression and homeomorphisms -/

section Conj

variable {E E' E₁ E₁' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E₁] [TopologicalSpace E₁']

/-- Compression of cubes is invariant under homeomorphisms of source and target. -/
theorem CubeCompression.conj {n : ℕ} {φ : C(E, E')} {φ₁ : C(E₁, E₁')} (a : E₁ ≃ₜ E)
    (c : E₁' ≃ₜ E') (h : ∀ x, φ (a x) = c (φ₁ x)) (hφ : CubeCompression n φ) :
    CubeCompression n φ₁ := fun β α hαβ ↦ by
  obtain ⟨F, hF, ⟨K⟩⟩ := hφ (c.toContinuousMap.comp β) (a.toContinuousMap.comp α) fun y ↦ by
    change φ (a (α y)) = c (β y)
    rw [h, hαβ]
  have h' (x : E) : c.symm (φ x) = φ₁ (a.symm x) := by
    rw [c.symm_apply_eq, ← h, a.apply_symm_apply]
  refine ⟨a.symm.toContinuousMap.comp F, fun y ↦ ?_, ⟨⟨⟨c.symm.toContinuousMap.comp K.toContinuousMap,
    fun t ↦ ?_, fun t ↦ ?_⟩, fun s t ht ↦ ?_⟩⟩⟩
  · change a.symm (F y) = α y
    rw [hF]; exact a.symm_apply_apply _
  · change c.symm (K (0, t)) = β t
    rw [K.apply_zero]; exact c.symm_apply_apply _
  · change c.symm (K (1, t)) = φ₁ (a.symm (F t))
    rw [K.apply_one]; exact h' _
  · change c.symm (K (s, t)) = β t
    rw [K.eq_fst s ht]; exact c.symm_apply_apply _

end Conj

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction C₂ X]
  [MulAction C₂ Y] {x₀ : X} {y₀ : Y}

/-! ## The induced maps -/

/-- A based map of `C₂`-spaces. -/
structure IsBasedEquivariant (e : C(X, Y)) (x₀ : X) (y₀ : Y) : Prop where
  base : e x₀ = y₀
  smul : ∀ (u : C₂) (x : X), e (u • x) = u • e x

/-- Composition with a based map of `C₂`-spaces, on the based `C₂`-maps out of `S^{bσ}`. -/
def signMapsMap {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) (b : ℕ) :
    C(SignMaps X x₀ b, SignMaps Y y₀ b) where
  toFun f := ⟨e.comp f.1, by
      change e (f.1 (pt 0 b)) = y₀
      rw [f.2.1, he.base],
    fun u y ↦ by
      change e (f.1 (u • y)) = u • e (f.1 y)
      rw [f.2.2, he.smul]⟩
  continuous_toFun := ((continuous_postcomp e).comp continuous_subtypeVal).subtype_mk _

/-- A based equivariant map acts on a sign map by postcomposition. -/
theorem signMapsMap_apply {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) {b : ℕ}
    (f : SignMaps X x₀ b) (y : RepSphere 0 b) : (signMapsMap he b f).1 y = e (f.1 y) := rfl

/-- Pushing forward sign maps along a based equivariant map commutes with restriction to the
equator. -/
theorem restrictEquator_signMapsMap {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) {b : ℕ}
    (f : SignMaps X x₀ (b + 1)) :
    restrictEquator b (signMapsMap he (b + 1) f) = signMapsMap he b (restrictEquator b f) := rfl

/-- The map on the fixed points. -/
def fixedMap {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) :
    C(fixedPoints C₂ X, fixedPoints C₂ Y) where
  toFun x := ⟨e x.1, fun u ↦ by rw [← he.smul, x.2 u]⟩
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _

/-! ## The boundary of a cube on the hemisphere -/

/-- The values on the boundary of `Iⁿ × I^{b+1}` that a family of maps on `∂Iⁿ` and a family of
maps on the equator prescribe. -/
theorem exists_hemisphere_datum {n b : ℕ} (β : C(Cube.boundary (Fin n), SignMaps X x₀ (b + 1)))
    (α : C(I^(Fin n), SignMaps X x₀ b)) (hβα : ∀ t, restrictEquator b (β t) = α t) :
    ∃ A : C({z : (I^(Fin n)) × (I^(Fin (b + 1))) //
        z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin (b + 1))}, X),
      (∀ z (h : z.1.1 ∈ Cube.boundary (Fin n)), A z = (β ⟨z.1.1, h⟩).1 (hemisphere z.1.2)) ∧
      ∀ z (h : height (hemisphere z.1.2) = 0), A z = (α z.1.1).1 (dropHeight ⟨_, h⟩) := by
  classical
  have hβα' (t : Cube.boundary (Fin n)) (y : RepSphere 0 b) : (β t).1 (equator y) = (α t).1 y :=
    congrArg (fun f : SignMaps X x₀ b ↦ f.1 y) (hβα t)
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
  have hΦ' : ContinuousOn Φ
      {z | z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin (b + 1))} :=
    hΦ.mono fun z hz ↦ hz.imp id (height_hemisphere_eq_zero_iff z.2).2
  exact ⟨⟨fun z ↦ Φ z.1, hΦ'.comp_continuous continuous_subtypeVal fun z ↦ z.2⟩,
    fun z h ↦ hΦ₁ _ _ h, fun z h ↦ hΦ₂ _ _ h⟩

/-! ## One cell -/

/-- **The equator.** If the induced map on the maps out of `S^{bσ}` compresses `n`-cubes, then a
cube `β` of maps out of `S^{(b+1)σ}` whose boundary comes from `α` is homotopic relative to `∂Iⁿ`
to a cube `G 1` whose restriction to the equator `S^{bσ}` comes from a cube `F₀` that extends the
restriction of `α`: compress on the equator, and lift the homotopy along the Serre fibration that
restricts to the equator. -/
theorem exists_equator_compression [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y]
    {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) {n b : ℕ}
    (h₂ : CubeCompression n (signMapsMap he b)) (β : C(I^(Fin n), SignMaps Y y₀ (b + 1)))
    (α : C(Cube.boundary (Fin n), SignMaps X x₀ (b + 1)))
    (hαβ : ∀ y, signMapsMap he (b + 1) (α y) = β y) :
    ∃ F₀ : C(I^(Fin n), SignMaps X x₀ b),
      (∀ y : Cube.boundary (Fin n), F₀ y = restrictEquator b (α y)) ∧
      ∃ G : C(I × I^(Fin n), SignMaps Y y₀ (b + 1)), (∀ t, G (0, t) = β t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin n) → G (s, t) = β t) ∧
        ∀ t, restrictEquator b (G (1, t)) = signMapsMap he b (F₀ t) := by
  obtain ⟨F₀, hF₀, ⟨H₀⟩⟩ := h₂ ((restrictEquator b).comp β) ((restrictEquator b).comp α)
    fun y ↦ congrArg (restrictEquator b) (hαβ y)
  obtain ⟨G, hG, hGβ⟩ := TauCeti.TopCat.exists_lift_openBox_of_mem_serreFibrations
    (restrictEquator_mem_serreFibrations (X := Y) (x₀ := y₀) b) (Fin n)
    (β.comp ⟨fun x ↦ x.1.2, by fun_prop⟩) H₀.toContinuousMap fun x ↦ by
      rcases TauCeti.mem_cylinderExtensionDomain_iff.1 x.2 with h | h
      · change restrictEquator b (β x.1.2) = H₀ (x.1.1, x.1.2)
        rw [h, H₀.apply_zero]; rfl
      · exact (H₀.eq_fst x.1.1 h).symm
  exact ⟨F₀, hF₀, G, fun t ↦ hGβ ⟨(0, t), TauCeti.mem_cylinderExtensionDomain_iff.2 (.inl rfl)⟩,
    fun s t ht ↦ hGβ ⟨(s, t), TauCeti.mem_cylinderExtensionDomain_iff.2 (.inr ht)⟩,
    fun t ↦ (congrFun hG (1, t)).trans (H₀.apply_one t)⟩

/-- **One free cell.** If `e` compresses `(n + b + 1)`-cubes and the induced map on the maps out
of `S^{bσ}` compresses `n`-cubes, the induced map on the maps out of `S^{(b+1)σ}` compresses
`n`-cubes. -/
theorem cubeCompression_signMapsMap_succ [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y]
    {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) {n b : ℕ}
    (h₁ : CubeCompression (n + (b + 1)) e) (h₂ : CubeCompression n (signMapsMap he b)) :
    CubeCompression n (signMapsMap he (b + 1)) := fun β α hαβ ↦ by
  obtain ⟨F₀, hF₀, G, hG₀, hGb, hGres⟩ := exists_equator_compression he h₂ β α hαβ
  -- the cube on the upper hemisphere and its boundary in `X`
  obtain ⟨A, hA₁, hA₂⟩ := exists_hemisphere_datum α F₀ fun t ↦ (hF₀ t).symm
  let φ := Fin.appendHomeomorph (X := I) n (b + 1)
  have hφ (z) : φ z ∈ Cube.boundary (Fin (n + (b + 1))) ↔
      z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin (b + 1)) :=
    Cube.append_mem_boundary_iff (x := z.1) (y := z.2)
  have hφ' (y : Cube.boundary (Fin (n + (b + 1)))) :
      (φ.symm y).1 ∈ Cube.boundary (Fin n) ∨ (φ.symm y).2 ∈ Cube.boundary (Fin (b + 1)) :=
    (hφ _).1 (by rw [φ.apply_symm_apply]; exact y.2)
  let B₁ : C(I^(Fin (n + (b + 1))), Y) :=
    ⟨fun y ↦ (G (1, (φ.symm y).1)).1 (hemisphere (φ.symm y).2),
      continuous_signMaps_eval (by fun_prop) (by fun_prop)⟩
  let A' : C(Cube.boundary (Fin (n + (b + 1))), X) :=
    A.comp ⟨fun y ↦ ⟨φ.symm y, hφ' y⟩, by fun_prop⟩
  -- on the boundary the cube is the image of the datum
  have hAB (z : (I^(Fin n)) × (I^(Fin (b + 1))))
      (hz : z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin (b + 1))) :
      e (A ⟨z, hz⟩) = (G (1, z.1)).1 (hemisphere z.2) := by
    by_cases h : z.1 ∈ Cube.boundary (Fin n)
    · rw [hA₁ ⟨z, hz⟩ h, hGb 1 z.1 h, ← hαβ ⟨z.1, h⟩]; rfl
    · have h' : height (hemisphere z.2) = 0 :=
        (height_hemisphere_eq_zero_iff z.2).2 (hz.resolve_left h)
      rw [hA₂ ⟨z, hz⟩ h', ← signMapsMap_apply he, ← hGres, restrictEquator_apply,
        equator_dropHeight]
  obtain ⟨F', hF', ⟨K⟩⟩ := h₁ B₁ A' fun y ↦ hAB (φ.symm y) (hφ' y)
  have hF'A (z : (I^(Fin n)) × (I^(Fin (b + 1))))
      (hz : z.1 ∈ Cube.boundary (Fin n) ∨ z.2 ∈ Cube.boundary (Fin (b + 1))) :
      F' (φ z) = A ⟨z, hz⟩ := by
    refine (hF' ⟨φ z, (hφ z).2 hz⟩).trans (congrArg A (Subtype.ext ?_))
    exact φ.symm_apply_apply z
  have hB₁ (z : (I^(Fin n)) × (I^(Fin (b + 1)))) :
      B₁ (φ z) = (G (1, z.1)).1 (hemisphere z.2) := by
    change (G (1, (φ.symm (φ z)).1)).1 (hemisphere (φ.symm (φ z)).2) = _
    rw [φ.symm_apply_apply]
  have hcube (x : RepSphere 0 (b + 1)) (hx : height x = 0) :
      toCube x ∈ Cube.boundary (Fin (b + 1)) := (toCube_mem_boundary_iff x).2 hx
  -- double the compressed cube
  obtain ⟨F, hF, hFres⟩ := exists_signMaps_of_hemisphere (b := b)
    ⟨fun z : (I^(Fin n)) × RepSphere 0 (b + 1) ↦ F' (φ (z.1, toCube z.2)), by fun_prop⟩ F₀
    fun t x hx ↦ by
      change F' (φ (t, toCube x)) = _
      have h0 : height (hemisphere (toCube x)) = 0 := by rwa [hemisphere_toCube hx.ge]
      rw [hF'A (t, toCube x) (.inr (hcube x hx)), hA₂ ⟨(t, toCube x), .inr (hcube x hx)⟩ h0]
      exact congrArg (fun y ↦ (F₀ t).1 (dropHeight y)) (Subtype.ext (hemisphere_toCube hx.ge))
  have hFα (y : Cube.boundary (Fin n)) : F y = α y := signMaps_ext fun x hx ↦ by
    rw [hF y x hx]
    change F' (φ ((y : I^(Fin n)), toCube x)) = _
    rw [hF'A (y, toCube x) (.inl y.2), hA₁ ⟨((y : I^(Fin n)), toCube x), .inl y.2⟩ y.2]
    exact congrArg (α y).1 (hemisphere_toCube hx)
  -- double the homotopy
  obtain ⟨L, hL, -⟩ := exists_signMaps_of_hemisphere (b := b)
    ⟨fun z : (I × I^(Fin n)) × RepSphere 0 (b + 1) ↦ K (z.1.1, φ (z.1.2, toCube z.2)),
      by fun_prop⟩ (fun z ↦ signMapsMap he b (F₀ z.2)) fun z x hx ↦ by
      change K (z.1, φ (z.2, toCube x)) = _
      rw [K.eq_fst z.1 ((hφ _).2 (.inr (hcube x hx))), hB₁, ← hGres, restrictEquator_apply,
        equator_dropHeight]
      exact congrArg (G (1, z.2)).1 (hemisphere_toCube hx.ge)
  have hL' (s : I) (t : I^(Fin n)) (x : RepSphere 0 (b + 1)) (hx : 0 ≤ height x) :
      (L (s, t)).1 x = K (s, φ (t, toCube x)) := hL (s, t) x hx
  refine ⟨F, hFα, HomotopicRel.trans (f := β) (g := ⟨fun t ↦ G (1, t), by fun_prop⟩) ?_ ?_⟩
  · exact ⟨⟨⟨G, hG₀, fun t ↦ rfl⟩, fun s t ht ↦ hGb s t ht⟩⟩
  · refine ⟨⟨⟨L, fun t ↦ signMaps_ext fun x hx ↦ ?_, fun t ↦ signMaps_ext fun x hx ↦ ?_⟩,
      fun s t ht ↦ signMaps_ext fun x hx ↦ ?_⟩⟩
    · refine (hL' 0 t x hx).trans ?_
      rw [K.apply_zero, hB₁]
      exact congrArg (G (1, t)).1 (hemisphere_toCube hx)
    · refine (hL' 1 t x hx).trans ?_
      rw [K.apply_one]
      exact congrArg e (hF t x hx).symm
    · refine (hL' s t x hx).trans ?_
      rw [K.eq_fst s ((hφ _).2 (.inl ht)), hB₁]
      exact congrArg (G (1, t)).1 (hemisphere_toCube hx)

/-! ## The fixed points: maps out of `S⁰` -/

/-- The based `C₂`-map on `S⁰` with a given value at the south pole. -/
noncomputable def southMaps (hx₀ : x₀ ∈ fixedPoints C₂ X) :
    C(fixedPoints C₂ X, SignMaps X x₀ 0) :=
  signFamily (b := 0)
    ⟨fun z : fixedPoints C₂ X × RepSphere 0 0 ↦
      if 0 ≤ (toSphere z.2 : RepSpace 0 0) (Sum.inr 0) then x₀ else z.1.1, by
      refine Continuous.if_le continuous_const (by fun_prop) continuous_const
        ((continuous_coord _).comp continuous_snd) fun z hz ↦ ?_
      rcases eq_pt_or_eq_southPole z.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hz <;> norm_num at hz⟩
    (fun z ↦ ite_eq_left (by simp [pt]))
    fun z u y ↦ by
      rcases eq_pt_or_eq_southPole y with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [pt_mem_fixedPoints u]
        exact ((ite_eq_left (by simp [pt])).trans (hx₀ u).symm).trans
          (congrArg (u • ·) (ite_eq_left (by simp [pt])).symm)
      · rw [southPole_mem_fixedPoints u]
        exact ((ite_eq_right (by simp [southPole])).trans (z.2 u).symm).trans
          (congrArg (u • ·) (ite_eq_right (by simp [southPole])).symm)

/-- The based `C₂`-map out of `S⁰` attached to a fixed point `z` takes the value `z` at the south
pole. -/
theorem southMaps_southPole (hx₀ : x₀ ∈ fixedPoints C₂ X) (z : fixedPoints C₂ X) :
    (southMaps hx₀ z).1 (southPole 0 0) = z.1 :=
  ite_eq_right (by simp [southPole])

/-- A based `C₂`-map out of `S⁰` is its value at the south pole, a fixed point. -/
noncomputable def southHomeomorph (hx₀ : x₀ ∈ fixedPoints C₂ X) :
    SignMaps X x₀ 0 ≃ₜ fixedPoints C₂ X where
  toFun := evalSouth X x₀ 0
  invFun := southMaps hx₀
  left_inv f := Subtype.ext <| ContinuousMap.ext fun x ↦ by
    rcases eq_pt_or_eq_southPole x with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (southMaps hx₀ _).2.1.trans f.2.1.symm
    · exact southMaps_southPole hx₀ _
  right_inv z := Subtype.ext (southMaps_southPole hx₀ z)
  continuous_toFun := (evalSouth X x₀ 0).continuous
  continuous_invFun := (southMaps hx₀).continuous

/-- A based equivariant map sends a fixed base point to a fixed point. -/
theorem IsBasedEquivariant.mem_fixedPoints {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀)
    (hx₀ : x₀ ∈ fixedPoints C₂ X) : y₀ ∈ fixedPoints C₂ Y := fun u ↦ by
  rw [← he.base, ← he.smul, hx₀ u]

/-- **No free cell.** On the maps out of `S⁰` the induced map is the map on the fixed points. -/
theorem cubeCompression_signMapsMap_zero {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀)
    (hx₀ : x₀ ∈ fixedPoints C₂ X) {n : ℕ} (h : CubeCompression n (fixedMap he)) :
    CubeCompression n (signMapsMap he 0) :=
  h.conj (southHomeomorph hx₀) (southHomeomorph (he.mem_fixedPoints hx₀)) fun _ ↦ rfl

/-! ## All cells -/

/-- **The induced map on the based `C₂`-maps out of `S^{bσ}` compresses `n`-cubes** if the one on
the maps out of `S⁰` does and `e` compresses `(n + j)`-cubes for `1 ≤ j ≤ b`. -/
theorem cubeCompression_signMapsMap_of_zero [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y]
    {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) {n : ℕ}
    (h0 : CubeCompression n (signMapsMap he 0)) :
    (b : ℕ) → (∀ j, 1 ≤ j → j ≤ b → CubeCompression (n + j) e) →
      CubeCompression n (signMapsMap he b)
  | 0, _ => h0
  | b + 1, h => cubeCompression_signMapsMap_succ he (h (b + 1) (by omega) le_rfl)
      (cubeCompression_signMapsMap_of_zero he h0 b fun j h1 h2 ↦ h j h1 (by omega))

/-- The same from the fixed points: `e` compresses `n`-cubes on the fixed points and
`(n + j)`-cubes for `1 ≤ j ≤ b`. -/
theorem cubeCompression_signMapsMap [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y]
    {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) (hx₀ : x₀ ∈ fixedPoints C₂ X) {n : ℕ}
    (hfix : CubeCompression n (fixedMap he)) (b : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ b → CubeCompression (n + j) e) :
    CubeCompression n (signMapsMap he b) :=
  cubeCompression_signMapsMap_of_zero he (cubeCompression_signMapsMap_zero he hx₀ hfix) b h

/-- **The equivariant Whitehead theorem for `S^{bσ}`, in a range.** If `e` is `m₁`-connected on the
fixed points and `m₂`-connected on the underlying spaces, the induced map on the based `C₂`-maps out
of `S^{bσ}` compresses `n`-cubes for `n ≤ m₁` and `n + b ≤ m₂`. -/
theorem cubeCompression_signMapsMap_of_isNConnected [ContinuousConstSMul C₂ X]
    [ContinuousConstSMul C₂ Y] {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀)
    (hx₀ : x₀ ∈ fixedPoints C₂ X) {m₁ m₂ : ℕ} (hfix : (fixedMap he).IsNConnected m₁)
    (hund : e.IsNConnected m₂) {n b : ℕ} (h₁ : n ≤ m₁) (h₂ : n + b ≤ m₂) :
    CubeCompression n (signMapsMap he b) :=
  cubeCompression_signMapsMap he hx₀ (hfix.cubeCompression h₁) b fun _ _ _ ↦
    hund.cubeCompression (by omega)

/-- In that range the induced map is onto on `π_n`, at every base point. -/
theorem surjective_map_signMapsMap [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y]
    {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) (hx₀ : x₀ ∈ fixedPoints C₂ X) {m₁ m₂ : ℕ}
    (hfix : (fixedMap he).IsNConnected m₁) (hund : e.IsNConnected m₂) {n b : ℕ} (h₁ : n ≤ m₁)
    (h₂ : n + b ≤ m₂) {f : SignMaps X x₀ b} {g : SignMaps Y y₀ b} (hfg : signMapsMap he b f = g) :
    Function.Surjective (HomotopyGroup.map (N := Fin n) (signMapsMap he b) hfg) :=
  (cubeCompression_signMapsMap_of_isNConnected he hx₀ hfix hund h₁ h₂).surjective_map hfg

/-- One below it is bijective. -/
theorem bijective_map_signMapsMap [ContinuousConstSMul C₂ X] [ContinuousConstSMul C₂ Y]
    {e : C(X, Y)} (he : IsBasedEquivariant e x₀ y₀) (hx₀ : x₀ ∈ fixedPoints C₂ X) {m₁ m₂ : ℕ}
    (hfix : (fixedMap he).IsNConnected m₁) (hund : e.IsNConnected m₂) {n b : ℕ} (h₁ : n < m₁)
    (h₂ : n + b < m₂) {f : SignMaps X x₀ b} {g : SignMaps Y y₀ b} (hfg : signMapsMap he b f = g) :
    Function.Bijective (HomotopyGroup.map (N := Fin n) (signMapsMap he b) hfg) :=
  (cubeCompression_signMapsMap_of_isNConnected he hx₀ hfix hund h₁.le (by omega)).bijective_map
    (cubeCompression_signMapsMap_of_isNConnected he hx₀ hfix hund h₁ (by omega)) hfg

end AtlasOfSpheres
