import AtlasOfSpheres.Equivariant
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.Topology.Category.TopPair.Quotient

/-!
# `π^{C₂}_{a,b}(S^{p,q})` is the set of based `C₂`-homotopy classes `[S^{a,b}, S^{p,q}]^{C₂}_*`

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three. `C2Pi p q a b` is defined (`Equivariant.lean`) as the homotopy group
`π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂})` of the space of based `C₂`-maps. This file shows that it is
what its name says: the based `C₂`-homotopy classes of based `C₂`-maps `S^{a,b} → S^{p,q}`
(`c2PiEquiv`), as path components of the space of based `C₂`-maps with the compact-open topology.

## The exponential law, for any group `G`

A **smash map** (`IsSmashMap`) is a continuous `G`-map `Ψ : Iᴺ × Y → W` onto a compact Hausdorff
`W` that sends exactly `∂Iᴺ × Y ∪ Iᴺ × {y₀}` to the base point `w₀` and is injective off it, so
that `W = (Iᴺ/∂Iᴺ) ∧ Y = Sᴺ ∧ Y`. For such a map, uncurrying a generalized loop
`Iᴺ → Map_*(Y, X)^G` and descending it along `Ψ` is a bijection onto the based `G`-maps `W → X`
(`IsSmashMap.loopEquiv`), and it matches homotopy relative to `∂Iᴺ` with paths of based `G`-maps
(`IsSmashMap.joined_of_homotopic`, `IsSmashMap.homotopic_of_joined`). Hence

`π_N (Map_*(Y, X)^G) ≃ π₀ (Map_*(W, X)^G)` (`IsSmashMap.equivZerothHomotopy`).

## `Sᴺ ∧ S^{bσ} ≅ S^{N+bσ}`

In stereographic coordinates from the base points the smash map is `(u, v) ↦ s⁻¹ (s u, s v)`.
With `A = 1 - u_last`, `B = 1 - v_last` and `D = 2A + 2B - AB` it is the polynomial map

`(u, v) ↦ (2A v_sign, 2B u_trivial, D - 2AB) / D`  (`Smash.vec`, `Smash.smashMap`),

which is `C₂`-equivariant, sends exactly the wedge `Sᴺ ∨ S^{bσ}` to the base point, is injective
off it (its stereographic coordinates are read back) and surjective (an explicit preimage by
inverse stereographic projection). Every coordinate is bounded by a continuous function that
vanishes where `D` does (`D ≥ 2A`, `D ≥ 2B`), which gives continuity at the one point
`D = 0`. So it induces a homeomorphism from the smash product, TauCeti's pointed quotient
`(Sᴺ × S^{bσ}) / (Sᴺ ∨ S^{bσ})`, onto `S^{N+bσ}` (`Smash.smashHomeomorph`). Precomposed with
TauCeti's cube map `Iᴺ → Sᴺ`, which collapses exactly the boundary, it is a smash map
`Iᴺ × S^{bσ} → S^{N+bσ}` (`isSmashMap_cubeSmashMap`), and the exponential law gives `c2PiEquiv`.
For `N = 0` (`a = b`) the same map is the identity of `S^{bσ}` up to the cube point, and the
statement holds as well.

## Continued in `EquivariantHomotopy.lean`

That paths of based `G`-maps are `G`-homotopies, so that the path components are the
`G`-homotopy classes; that the group structure of `C2Pi` (concatenation along a cube coordinate) is
the pinch along a trivial coordinate of `S^{a,b}`; and the underlying map to `πₐ(Sᵖ)`.

## References

* T. tom Dieck, *Transformation groups*, de Gruyter, 1987, Chapter II.1 (equivariant homotopy).
* J. P. May et al., *Equivariant homotopy and cohomology theory*, CBMS 91, 1996, Chapter I.
* A. Hatcher, *Algebraic Topology*, Section 4.1 (`Iⁿ/∂Iⁿ = Sⁿ`, as in TauCeti's `CubeQuotient`).
-/

open Metric MulAction Topology Filter
open scoped unitInterval

namespace AtlasOfSpheres

section Smash

variable {G : Type*} [Group G]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] {y₀ : Y}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {W : Type*} [TopologicalSpace W] [CompactSpace W] [T2Space W] [MulAction G W] {w₀ : W}
  {N : Type*}

/-- A smash map `Iᴺ × Y → W` presenting `W` as `Sᴺ ∧ Y`. -/
structure IsSmashMap (G : Type*) [Group G] [MulAction G Y] [MulAction G W] (y₀ : Y) (w₀ : W) (Ψ : C((I^N) × Y, W)) : Prop where
  surjective : Function.Surjective Ψ
  eq_basepoint_iff : ∀ t y, Ψ (t, y) = w₀ ↔ t ∈ Cube.boundary N ∨ y = y₀
  injOn : ∀ a b, Ψ a = Ψ b → Ψ a ≠ w₀ → a = b
  map_smul : ∀ (g : G) t y, Ψ (t, g • y) = g • Ψ (t, y)

variable {Ψ : C((I^N) × Y, W)} (hΨ : IsSmashMap G y₀ w₀ Ψ)

namespace IsSmashMap

include hΨ

omit [T2Space Y] [CompactSpace W] in
theorem isQuotientMap : IsQuotientMap Ψ :=
  (Ψ.continuous.isClosedMap).isQuotientMap Ψ.continuous hΨ.surjective

omit [T2Space Y] [CompactSpace W] in
theorem isQuotientMap_prodMap : IsQuotientMap ((ContinuousMap.id I).prodMap Ψ) :=
  ((continuous_id.prodMap Ψ.continuous).isClosedMap).isQuotientMap
    (continuous_id.prodMap Ψ.continuous) (Function.surjective_id.prodMap hΨ.surjective)

omit [CompactSpace Y] [T2Space Y] [TopologicalSpace X] [MulAction G X] [CompactSpace W] [T2Space W] in
/-- A map out of `Iᴺ × Y` that is `x₀` on the collapsed locus factors through `Ψ`. -/
theorem factorsThrough {h : (I^N) × Y → X}
    (hh : ∀ t y, t ∈ Cube.boundary N ∨ y = y₀ → h (t, y) = x₀) :
    Function.FactorsThrough h Ψ := by
  intro a b hab
  by_cases ha : Ψ a = w₀
  · have hb : Ψ b = w₀ := hab ▸ ha
    rw [hh a.1 a.2 ((hΨ.eq_basepoint_iff a.1 a.2).1 ha), hh b.1 b.2 ((hΨ.eq_basepoint_iff b.1 b.2).1 hb)]
  · rw [hΨ.injOn a b hab ha]

end IsSmashMap

section Loops

variable (hx₀ : x₀ ∈ fixedPoints G X)

/-- The generalized loops of the space of based `G`-maps `Y → X` at the constant map. -/
abbrev EquivLoop (G Y X : Type*) [Group G] [TopologicalSpace Y] [MulAction G Y] (y₀ : Y)
    [TopologicalSpace X] [MulAction G X] (x₀ : X) (N : Type*) (hx₀ : x₀ ∈ fixedPoints G X) :=
  GenLoop N (BasedEquivariantMaps G Y y₀ X x₀) (BasedEquivariantMaps.const hx₀)

variable {hx₀}

/-- A generalized loop of based `G`-maps, uncurried: a map `Iᴺ × Y → X`. -/
def uncurryLoop (γ : EquivLoop G Y X y₀ x₀ N hx₀) : C((I^N) × Y, X) :=
  ContinuousMap.uncurry ((⟨Subtype.val, continuous_subtypeVal⟩ :
    C(BasedEquivariantMaps G Y y₀ X x₀, C(Y, X))).comp γ.1)

@[simp]
theorem uncurryLoop_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^N) (y : Y) :
    uncurryLoop γ (t, y) = (γ.1 t).1 y :=
  rfl

theorem uncurryLoop_eq (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^N) (y : Y)
    (h : t ∈ Cube.boundary N ∨ y = y₀) : uncurryLoop γ (t, y) = x₀ := by
  rcases h with h | rfl
  · rw [uncurryLoop_apply, γ.2 t h]; rfl
  · exact (γ.1 t).2.1

end Loops

namespace IsSmashMap

variable {hx₀ : x₀ ∈ fixedPoints G X}

include hΨ

omit [CompactSpace W] in
theorem lift_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (a : (I^N) × Y) :
    hΨ.isQuotientMap.lift (uncurryLoop γ) (hΨ.factorsThrough (uncurryLoop_eq γ)) (Ψ a) =
      uncurryLoop γ a :=
  DFunLike.congr_fun (hΨ.isQuotientMap.lift_comp (uncurryLoop γ)
    (hΨ.factorsThrough (uncurryLoop_eq γ))) a

omit [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W] in
theorem basepoint_eq : w₀ = Ψ ((fun _ => 0 : I^N), y₀) :=
  ((hΨ.eq_basepoint_iff _ _).2 (Or.inr rfl)).symm

/-- The based `G`-map `W → X` of a generalized loop: its uncurried form, descended along `Ψ`. -/
noncomputable def toMap (γ : EquivLoop G Y X y₀ x₀ N hx₀) : BasedEquivariantMaps G W w₀ X x₀ :=
  ⟨hΨ.isQuotientMap.lift (uncurryLoop γ) (hΨ.factorsThrough (uncurryLoop_eq γ)), by
    have := hΨ.lift_apply γ ((fun _ => 0 : I^N), y₀)
    rw [← hΨ.basepoint_eq] at this
    rw [this]
    exact uncurryLoop_eq γ _ _ (Or.inr rfl), fun g w => by
    obtain ⟨⟨t, y⟩, rfl⟩ := hΨ.surjective w
    rw [← hΨ.map_smul, hΨ.lift_apply, hΨ.lift_apply]
    exact (γ.1 t).2.2 g y⟩

omit [CompactSpace W] in
theorem toMap_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^N) (y : Y) :
    (hΨ.toMap γ).1 (Ψ (t, y)) = (γ.1 t).1 y :=
  hΨ.lift_apply γ (t, y)

/-- The generalized loop of a based `G`-map `W → X`: precomposed with `Ψ`, and curried. -/
noncomputable def ofMap (f : BasedEquivariantMaps G W w₀ X x₀) : EquivLoop G Y X y₀ x₀ N hx₀ :=
  ⟨(ContinuousMap.curry (f.1.comp Ψ)).codRestrict _ fun t =>
    ⟨by simp [(hΨ.eq_basepoint_iff t y₀).2 (Or.inr rfl), f.2.1], fun g y => by
      simp [hΨ.map_smul, f.2.2]⟩,
    fun t ht => Subtype.ext <| ContinuousMap.ext fun y => by
      change f.1 (Ψ (t, y)) = x₀
      rw [(hΨ.eq_basepoint_iff t y).2 (Or.inl ht), f.2.1]⟩

omit [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W] in
@[simp]
theorem ofMap_apply (f : BasedEquivariantMaps G W w₀ X x₀) (t : I^N) (y : Y) :
    ((hΨ.ofMap (hx₀ := hx₀) f).1 t).1 y = f.1 (Ψ (t, y)) :=
  rfl

/-- **The exponential law**, on points: generalized loops `Iᴺ → Map_*(Y, X)^G` are based `G`-maps
`W = Sᴺ ∧ Y → X`. -/
noncomputable def loopEquiv : EquivLoop G Y X y₀ x₀ N hx₀ ≃ BasedEquivariantMaps G W w₀ X x₀ where
  toFun := hΨ.toMap
  invFun := hΨ.ofMap
  left_inv γ := Subtype.ext <| ContinuousMap.ext fun t => Subtype.ext <| ContinuousMap.ext fun y =>
    hΨ.toMap_apply γ t y
  right_inv f := Subtype.ext <| ContinuousMap.ext fun w => by
    obtain ⟨⟨t, y⟩, rfl⟩ := hΨ.surjective w
    rw [toMap_apply, ofMap_apply]

omit [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W] in
/-- A map `W → X` that reads a family of based `G`-maps `Y → X` along `Ψ` is a based `G`-map. -/
theorem mem_of_apply {k : C(W, X)} {φ : (I^N) → BasedEquivariantMaps G Y y₀ X x₀}
    (h : ∀ t y, k (Ψ (t, y)) = (φ t).1 y) : k ∈ BasedEquivariantMaps G W w₀ X x₀ :=
  ⟨by rw [hΨ.basepoint_eq, h]; exact (φ _).2.1, fun g w => by
    obtain ⟨⟨t, y⟩, rfl⟩ := hΨ.surjective w
    rw [← hΨ.map_smul, h, h]
    exact (φ t).2.2 g y⟩

omit [CompactSpace W] in
/-- Homotopic generalized loops give based `G`-maps joined by a path of based `G`-maps. -/
theorem joined_of_homotopic {γ γ' : EquivLoop G Y X y₀ x₀ N hx₀} (h : GenLoop.Homotopic γ γ') :
    Joined (hΨ.loopEquiv γ) (hΨ.loopEquiv γ') := by
  obtain ⟨H⟩ := h
  let K₀ : C(I × ((I^N) × Y), X) :=
    (ContinuousMap.uncurry ((⟨Subtype.val, continuous_subtypeVal⟩ :
      C(BasedEquivariantMaps G Y y₀ X x₀, C(Y, X))).comp H.toContinuousMap)).comp
      (Homeomorph.prodAssoc I (I^N) Y).symm.toContinuousMap
  have hK₀ : ∀ s t y, K₀ (s, (t, y)) = (H (s, t)).1 y := fun _ _ _ => rfl
  have hfac : Function.FactorsThrough K₀ ((ContinuousMap.id I).prodMap Ψ) := by
    rintro ⟨s, t, y⟩ ⟨s', t', y'⟩ hab
    simp only [ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map, Prod.mk.injEq] at hab
    obtain ⟨rfl, hab⟩ := hab
    have key : ∀ t y, Ψ (t, y) = w₀ → K₀ (s, (t, y)) = x₀ := fun t y hw => by
      rw [hK₀]
      rcases (hΨ.eq_basepoint_iff t y).1 hw with ht | rfl
      · rw [H.eq_fst s ht, γ.2 t ht]; rfl
      · exact (H (s, t)).2.1
    by_cases hw : Ψ (t, y) = w₀
    · rw [key t y hw, key t' y' (hab ▸ hw)]
    · rw [hΨ.injOn _ _ hab hw]
  let K := hΨ.isQuotientMap_prodMap.lift K₀ hfac
  have hK : ∀ s t y, K (s, Ψ (t, y)) = (H (s, t)).1 y := fun s t y =>
    DFunLike.congr_fun (hΨ.isQuotientMap_prodMap.lift_comp K₀ hfac) (s, (t, y))
  have mem : ∀ s, K.curry s ∈ BasedEquivariantMaps G W w₀ X x₀ := fun s =>
    hΨ.mem_of_apply (φ := fun t => H (s, t)) fun t y => hK s t y
  refine ⟨⟨⟨fun s => ⟨K.curry s, mem s⟩, K.curry.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
  · apply Subtype.ext; ext w
    obtain ⟨⟨t, y⟩, rfl⟩ := hΨ.surjective w
    change K (0, Ψ (t, y)) = (hΨ.toMap γ).1 (Ψ (t, y))
    rw [hK, toMap_apply, H.apply_zero]
  · apply Subtype.ext; ext w
    obtain ⟨⟨t, y⟩, rfl⟩ := hΨ.surjective w
    change K (1, Ψ (t, y)) = (hΨ.toMap γ').1 (Ψ (t, y))
    rw [hK, toMap_apply, H.apply_one]

/-- Based `G`-maps joined by a path of based `G`-maps come from homotopic generalized loops. -/
theorem homotopic_of_joined {γ γ' : EquivLoop G Y X y₀ x₀ N hx₀}
    (h : Joined (hΨ.loopEquiv γ) (hΨ.loopEquiv γ')) : GenLoop.Homotopic γ γ' := by
  obtain ⟨P⟩ := h
  let K₁ : C((I × I^N) × Y, X) :=
    (ContinuousMap.uncurry ((⟨Subtype.val, continuous_subtypeVal⟩ :
      C(BasedEquivariantMaps G W w₀ X x₀, C(W, X))).comp P.toContinuousMap)).comp
      ⟨fun q => (q.1.1, Ψ (q.1.2, q.2)), by fun_prop⟩
  have hK₁ : ∀ s t y, K₁ ((s, t), y) = (P s).1 (Ψ (t, y)) := fun _ _ _ => rfl
  have mem : ∀ q, K₁.curry q ∈ BasedEquivariantMaps G Y y₀ X x₀ := fun q =>
    ⟨by
      change K₁ (q, y₀) = x₀
      rw [hK₁, (hΨ.eq_basepoint_iff _ _).2 (Or.inr rfl)]
      exact (P q.1).2.1, fun g y => by
      change K₁ (q, g • y) = g • K₁ (q, y)
      rw [hK₁, hK₁, hΨ.map_smul]
      exact (P q.1).2.2 g _⟩
  let F : C(I × I^N, BasedEquivariantMaps G Y y₀ X x₀) := K₁.curry.codRestrict _ mem
  have hF : ∀ s t y, (F (s, t)).1 y = (P s).1 (Ψ (t, y)) := fun _ _ _ => rfl
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro t
    apply Subtype.ext; ext y
    change (F (0, t)).1 y = _
    rw [hF, P.source]
    exact hΨ.toMap_apply γ t y
  · intro t
    apply Subtype.ext; ext y
    change (F (1, t)).1 y = _
    rw [hF, P.target]
    exact hΨ.toMap_apply γ' t y
  · intro s t ht
    apply Subtype.ext; ext y
    change (F (s, t)).1 y = (γ.1 t).1 y
    rw [hF, (hΨ.eq_basepoint_iff t y).2 (Or.inl ht), (P s).2.1, γ.2 t ht]
    rfl

variable (hx₀) in
/-- **`π_N (Map_*(Y, X)^G) ≅ [Sᴺ ∧ Y, X]^G_*`**: for a smash map `Ψ : Iᴺ × Y → W`, the homotopy group
of the space of based `G`-maps `Y → X` is the set of path components of the space of based
`G`-maps `W → X`, the based `G`-homotopy classes. -/
noncomputable def equivZerothHomotopy :
    EquivariantHomotopyGroup G Y y₀ X x₀ N hx₀ ≃ ZerothHomotopy (BasedEquivariantMaps G W w₀ X x₀) :=
  Quotient.congr hΨ.loopEquiv fun _ _ => ⟨hΨ.joined_of_homotopic, hΨ.homotopic_of_joined⟩

end IsSmashMap

end Smash


namespace RepSphere

variable {m n : ℕ}

instance : CompactSpace (RepSphere m n) :=
  inferInstanceAs (CompactSpace (sphere (0 : RepSpace m n) 1))

instance : T2Space (RepSphere m n) :=
  inferInstanceAs (T2Space (sphere (0 : RepSpace m n) 1))

theorem continuous_coord (s : Fin n ⊕ Fin (m + 1)) :
    Continuous fun x : RepSphere m n => (toSphere x : RepSpace m n) s :=
  (PiLp.continuous_apply 2 _ s).comp (continuous_subtypeVal.comp homeomorphSphere.continuous)

/-- The sum of squares, split into the sign coordinates, the trivial ones below the last, and the
last. -/
theorem sum_sq_split (x : RepSphere m n) :
    ∑ j, (toSphere x : RepSpace m n) (Sum.inl j) ^ 2 +
      ∑ i : Fin m, (toSphere x : RepSpace m n) (Sum.inr i.castSucc) ^ 2 +
      (toSphere x : RepSpace m n) (Sum.inr (Fin.last m)) ^ 2 = 1 := by
  have := sum_sq_eq_one x
  rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc] at this
  linarith

theorem coord_le_one (x : RepSphere m n) (s : Fin n ⊕ Fin (m + 1)) :
    (toSphere x : RepSpace m n) s ≤ 1 := by
  have := PiLp.norm_apply_le (p := 2) (toSphere x : RepSpace m n) s
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  exact (abs_le.1 this).2

theorem neg_one_le_coord (x : RepSphere m n) (s : Fin n ⊕ Fin (m + 1)) :
    -1 ≤ (toSphere x : RepSpace m n) s := by
  have := PiLp.norm_apply_le (p := 2) (toSphere x : RepSpace m n) s
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  exact (abs_le.1 this).1

/-- A point is the base point exactly when its last coordinate is one. -/
theorem eq_pt_iff (x : RepSphere m n) :
    x = pt m n ↔ (toSphere x : RepSpace m n) (Sum.inr (Fin.last m)) = 1 := by
  refine ⟨fun h => by simp [h, pt], fun h => ?_⟩
  have hs := sum_sq_split x
  rw [h] at hs
  have h1 : ∑ j, (toSphere x : RepSpace m n) (Sum.inl j) ^ 2 = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg ((toSphere x : RepSpace m n) (Sum.inr (Fin.castSucc i)))
    have := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg ((toSphere x : RepSpace m n) (Sum.inl j))
    linarith
  have h2 : ∑ i : Fin m, (toSphere x : RepSpace m n) (Sum.inr i.castSucc) ^ 2 = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg ((toSphere x : RepSpace m n) (Sum.inl j))
    linarith
  have z1 (j : Fin n) : (toSphere x : RepSpace m n) (Sum.inl j) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1 j (Finset.mem_univ _)
  have z2 (i : Fin m) : (toSphere x : RepSpace m n) (Sum.inr i.castSucc) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h2 i (Finset.mem_univ _)
  ext s
  rcases s with j | i
  · simp [pt, z1]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [pt, h]
    · simp [pt, z2, Fin.castSucc_ne_last]

end RepSphere

theorem mem_sphere_of_sum_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (h : ∑ i, x i ^ 2 = 1) : x ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, h, one_pow]

/-- A real function `P / D` is continuous where it is bounded by a continuous function vanishing
at the zeros of `D`. -/
theorem continuous_div_of_abs_le {α : Type*} [TopologicalSpace α] {P D g : α → ℝ}
    (hP : Continuous P) (hD : Continuous D) (hg : Continuous g) (hb : ∀ x, |P x / D x| ≤ g x)
    (hz : ∀ x, D x = 0 → g x = 0) : Continuous fun x => P x / D x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : D x = 0
  · have : Tendsto (fun y => P y / D y) (𝓝 x) (𝓝 0) :=
      squeeze_zero_norm (fun y => (Real.norm_eq_abs _).le.trans (hb y))
        (hz x hx ▸ hg.tendsto x)
    simpa [ContinuousAt, hx] using this
  · exact hP.continuousAt.div hD.continuousAt hx

namespace Smash

variable {N b : ℕ}

local notation "𝔼" N => EuclideanSpace ℝ (Fin (N + 1))

/-- `1 - height` of a point of `Sᴺ`: zero exactly at the north pole. -/
noncomputable def depU (u : Sphere N) : ℝ := 1 - (u : 𝔼 N) (Fin.last N)

/-- `1 - height` of a point of `S^{bσ}`. -/
noncomputable def depV (v : RepSphere 0 b) : ℝ :=
  1 - (RepSphere.toSphere v : RepSpace 0 b) (Sum.inr (Fin.last 0))

/-- The denominator `2A + 2B - AB` of the smash map. -/
noncomputable def den (u : Sphere N) (v : RepSphere 0 b) : ℝ :=
  2 * depU u + 2 * depV v - depU u * depV v

/-- The sign coordinates of `v`. -/
noncomputable def vc (v : RepSphere 0 b) (j : Fin b) : ℝ :=
  (RepSphere.toSphere v : RepSpace 0 b) (Sum.inl j)

theorem sum_sq_u (u : Sphere N) :
    ∑ i : Fin N, (u : 𝔼 N) i.castSucc ^ 2 = depU u * (2 - depU u) := by
  have := EuclideanSpace.real_norm_sq_eq (u : 𝔼 N)
  rw [Fin.sum_univ_castSucc, norm_eq_of_mem_sphere u] at this
  unfold depU; linarith

theorem sum_sq_v (v : RepSphere 0 b) : ∑ j, vc v j ^ 2 = depV v * (2 - depV v) := by
  have := RepSphere.sum_sq_split v
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
  unfold depV vc; linarith

theorem depU_nonneg (u : Sphere N) : 0 ≤ depU u := by
  have := PiLp.norm_apply_le (p := 2) (u : 𝔼 N) (Fin.last N)
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  unfold depU; linarith [(abs_le.1 this).2]

theorem depU_le_two (u : Sphere N) : depU u ≤ 2 := by
  have := PiLp.norm_apply_le (p := 2) (u : 𝔼 N) (Fin.last N)
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  unfold depU; linarith [(abs_le.1 this).1]

theorem depV_nonneg (v : RepSphere 0 b) : 0 ≤ depV v := by
  unfold depV; linarith [RepSphere.coord_le_one v (Sum.inr (Fin.last 0))]

theorem depV_le_two (v : RepSphere 0 b) : depV v ≤ 2 := by
  unfold depV; linarith [RepSphere.neg_one_le_coord v (Sum.inr (Fin.last 0))]

theorem two_depU_le_den (u : Sphere N) (v : RepSphere 0 b) : 2 * depU u ≤ den u v := by
  unfold den; nlinarith [depV_nonneg v, depU_le_two u]

theorem two_depV_le_den (u : Sphere N) (v : RepSphere 0 b) : 2 * depV v ≤ den u v := by
  unfold den; nlinarith [depU_nonneg u, depV_le_two v]

theorem den_eq_zero {u : Sphere N} {v : RepSphere 0 b} (h : den u v = 0) :
    depU u = 0 ∧ depV v = 0 :=
  ⟨le_antisymm (by linarith [two_depU_le_den u v]) (depU_nonneg u),
    le_antisymm (by linarith [two_depV_le_den u v]) (depV_nonneg v)⟩

/-- The smash map `Sᴺ × S^{bσ} → S^{N + bσ}` in coordinates: with `A = 1 - u_last`,
`B = 1 - v_last` and `D = 2A + 2B - AB`, the sign coordinates are `2A vⱼ / D`, the trivial ones
`2B uᵢ / D`, the last `1 - 2AB / D` (read as the base point where `D = 0`, at `u` and `v` both the
base point). It is `(u, v) ↦ s⁻¹ (s u, s v)` for the stereographic projections `s` from the base
points. -/
noncomputable def vec (u : Sphere N) (v : RepSphere 0 b) : RepSpace N b :=
  WithLp.toLp 2 (Sum.elim (fun j => 2 * depU u * vc v j / den u v)
    (fun i => if i = Fin.last N then 1 - 2 * depU u * depV v / den u v
      else 2 * depV v * (u : 𝔼 N) i / den u v))

theorem vec_mem (u : Sphere N) (v : RepSphere 0 b) :
    vec u v ∈ sphere (0 : RepSpace N b) 1 := by
  apply mem_sphere_of_sum_sq
  rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  simp only [vec, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Fin.castSucc_ne_last, ite_false,
    ite_true]
  by_cases hD : den u v = 0
  · obtain ⟨hA, hB⟩ := den_eq_zero hD
    simp [hD, hA, hB]
  · simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, sum_sq_u, sum_sq_v]
    field_simp
    unfold den
    ring

theorem continuous_depU : Continuous fun u : Sphere N => depU u :=
  continuous_const.sub ((PiLp.continuous_apply 2 _ _).comp continuous_subtypeVal)

theorem continuous_depV : Continuous fun v : RepSphere 0 b => depV v :=
  continuous_const.sub (RepSphere.continuous_coord _)

theorem continuous_den : Continuous fun p : Sphere N × RepSphere 0 b => den p.1 p.2 := by
  unfold den
  have hu := continuous_depU.comp (continuous_fst (X := Sphere N) (Y := RepSphere 0 b))
  have hv := continuous_depV.comp (continuous_snd (X := Sphere N) (Y := RepSphere 0 b))
  exact ((continuous_const.mul hu).add (continuous_const.mul hv)).sub (hu.mul hv)

theorem continuous_bound_v :
    Continuous fun p : Sphere N × RepSphere 0 b => √(depV p.2 * (2 - depV p.2)) :=
  (Real.continuous_sqrt.comp (continuous_depV.mul (continuous_const.sub continuous_depV))).comp
    continuous_snd

theorem continuous_bound_u :
    Continuous fun p : Sphere N × RepSphere 0 b => √(depU p.1 * (2 - depU p.1)) :=
  (Real.continuous_sqrt.comp (continuous_depU.mul (continuous_const.sub continuous_depU))).comp
    continuous_fst

theorem abs_vc_le (v : RepSphere 0 b) (j : Fin b) : |vc v j| ≤ √(depV v * (2 - depV v)) := by
  rw [← sum_sq_v, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => vc v j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem abs_u_le (u : Sphere N) (i : Fin N) :
    |(u : 𝔼 N) i.castSucc| ≤ √(depU u * (2 - depU u)) := by
  rw [← sum_sq_u, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i : Fin N => (u : 𝔼 N) i.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- `|c X / D| ≤ |X|` when `0 ≤ c ≤ D`. -/
theorem abs_mul_div_le {c x d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) : |c * x / d| ≤ |x| := by
  rcases eq_or_lt_of_le (hc.trans hcd) with hd | hd
  · simp [← hd]
  · rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hd, div_le_iff₀ hd]
    nlinarith [abs_nonneg x]

theorem continuous_vec : Continuous fun p : Sphere N × RepSphere 0 b => vec p.1 p.2 := by
  have hu := continuous_depU.comp (continuous_fst (X := Sphere N) (Y := RepSphere 0 b))
  have hv := continuous_depV.comp (continuous_snd (X := Sphere N) (Y := RepSphere 0 b))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  rcases s with j | i
  · simp only [Sum.elim_inl]
    have hvc : Continuous fun p : Sphere N × RepSphere 0 b => vc p.2 j :=
      (RepSphere.continuous_coord _).comp continuous_snd
    refine continuous_div_of_abs_le ((continuous_const.mul hu).mul hvc) continuous_den
      continuous_bound_v
      (fun p => ?_) (fun p hp => ?_)
    · exact (abs_mul_div_le (by linarith [depU_nonneg p.1]) (two_depU_le_den p.1 p.2)).trans
        (abs_vc_le p.2 j)
    · simp [(den_eq_zero hp).2]
  · simp only [Sum.elim_inr]
    by_cases hi : i = Fin.last N
    · simp only [hi, ite_true]
      refine continuous_const.sub (continuous_div_of_abs_le ((continuous_const.mul hu).mul hv)
        continuous_den hv (fun p => ?_) (fun p hp => (den_eq_zero hp).2))
      show |2 * depU p.1 * depV p.2 / den p.1 p.2| ≤ depV p.2
      exact (abs_mul_div_le (by linarith [depU_nonneg p.1]) (two_depU_le_den p.1 p.2)).trans
        (abs_of_nonneg (depV_nonneg p.2)).le
    · simp only [hi, ite_false]
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      have hc : Continuous fun p : Sphere N × RepSphere 0 b => (p.1 : 𝔼 N) i.castSucc :=
        (PiLp.continuous_apply 2 _ _).comp (continuous_subtypeVal.comp continuous_fst)
      refine continuous_div_of_abs_le ((continuous_const.mul hv).mul hc) continuous_den
        continuous_bound_u
        (fun p => ?_) (fun p hp => ?_)
      · exact (abs_mul_div_le (by linarith [depV_nonneg p.2]) (two_depV_le_den p.1 p.2)).trans
          (abs_u_le p.1 i)
      · simp [(den_eq_zero hp).1]

/-- The smash map `Sᴺ × S^{bσ} → S^{N + bσ}`. -/
noncomputable def smashMap (N b : ℕ) : C(Sphere N × RepSphere 0 b, RepSphere N b) where
  toFun p := RepSphere.toSphere.symm ⟨vec p.1 p.2, vec_mem p.1 p.2⟩
  continuous_toFun := RepSphere.homeomorphSphere.symm.continuous.comp
    (continuous_vec.subtype_mk _)

theorem toSphere_smashMap (u : Sphere N) (v : RepSphere 0 b) :
    (RepSphere.toSphere (smashMap N b (u, v)) : RepSpace N b) = vec u v :=
  rfl

theorem smashMap_last (u : Sphere N) (v : RepSphere 0 b) :
    (RepSphere.toSphere (smashMap N b (u, v)) : RepSpace N b) (Sum.inr (Fin.last N)) =
      1 - 2 * depU u * depV v / den u v := by
  simp [toSphere_smashMap, vec]

theorem depU_eq_zero_iff (u : Sphere N) : depU u = 0 ↔ u = Sphere.pt N := by
  rw [Sphere.pt, TauCeti.eq_sphereNorthPole_iff, depU, sub_eq_zero, eq_comm]

theorem depV_eq_zero_iff (v : RepSphere 0 b) : depV v = 0 ↔ v = RepSphere.pt 0 b := by
  rw [RepSphere.eq_pt_iff, depV, sub_eq_zero, eq_comm]

/-- The smash map collapses exactly the wedge `Sᴺ ∨ S^{bσ}` to the base point. -/
theorem smashMap_eq_pt_iff (u : Sphere N) (v : RepSphere 0 b) :
    smashMap N b (u, v) = RepSphere.pt N b ↔ u = Sphere.pt N ∨ v = RepSphere.pt 0 b := by
  rw [RepSphere.eq_pt_iff, smashMap_last, sub_eq_self, ← depU_eq_zero_iff, ← depV_eq_zero_iff]
  constructor
  · intro h
    rcases div_eq_zero_iff.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    · exact Or.inl (den_eq_zero h).1
  · rintro (h | h) <;> simp [h]

theorem smashMap_smul (g : C₂) (u : Sphere N) (v : RepSphere 0 b) :
    smashMap N b (u, g • v) = g • smashMap N b (u, v) := by
  have hB : depV (g • v) = depV v := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · simp [depV, RepSphere.toSphere_smul, signRep]
  have hc (j : Fin b) : vc (g • v) j = (g : ℝ) * vc v j := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    · simp [vc, RepSphere.toSphere_smul, signRep]
  ext1
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · rw [RepSphere.toSphere_smul, toSphere_smashMap, toSphere_smashMap]
    ext s
    rcases s with j | i
    · simp [vec, signRep, hc, den, hB, neg_div]
    · simp [vec, signRep, den, hB]

/-- Stereographic coordinates determine a point off the pole: `x / B = x' / B'` with
`∑ x² = B (2 - B)`, `B > 0` (and the same for `x'`) force `B = B'` and `x = x'`. -/
theorem stereo_inj {ι : Type*} [Fintype ι] {x x' : ι → ℝ} {B B' : ℝ}
    (hx : ∑ i, x i ^ 2 = B * (2 - B)) (hx' : ∑ i, x' i ^ 2 = B' * (2 - B')) (hB : 0 < B)
    (hB' : 0 < B') (h : ∀ i, x i / B = x' i / B') : B = B' ∧ ∀ i, x i = x' i := by
  have e : ∀ {y : ι → ℝ} {C : ℝ}, ∑ i, y i ^ 2 = C * (2 - C) → 0 < C →
      ∑ i, (y i / C) ^ 2 = 2 / C - 1 := fun {y C} hy hC => by
    simp only [div_pow, ← Finset.sum_div, hy]
    field_simp
  have hs := e hx hB
  rw [show (∑ i, (x i / B) ^ 2) = ∑ i, (x' i / B') ^ 2 from Finset.sum_congr rfl fun i _ => by
    rw [h i], e hx' hB'] at hs
  have hBB : B = B' := by
    field_simp at hs
    linarith
  subst hBB
  exact ⟨rfl, fun i => by have := h i; field_simp at this; linarith⟩

/-- `2 c y / d / (2 c b / d) = y / b`. -/
theorem div_div_div_cancel {c y b d : ℝ} (hc : c ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    2 * c * y / d / (2 * c * b / d) = y / b := by
  field_simp

theorem smashMap_injOn {u u' : Sphere N} {v v' : RepSphere 0 b}
    (h : smashMap N b (u, v) = smashMap N b (u', v')) (hne : smashMap N b (u, v) ≠ RepSphere.pt N b) :
    u = u' ∧ v = v' := by
  have hw : vec u v = vec u' v' := congrArg (fun z => (RepSphere.toSphere z : RepSpace N b)) h
  have hc : 2 * depU u * depV v / den u v = 2 * depU u' * depV v' / den u' v' := by
    have := congrArg (fun z : RepSpace N b => z (Sum.inr (Fin.last N))) hw
    simp only [vec, PiLp.toLp_apply, Sum.elim_inr, ite_true] at this
    linarith
  have hc0 : 2 * depU u * depV v / den u v ≠ 0 := by
    intro h0
    apply hne
    rw [RepSphere.eq_pt_iff, smashMap_last, h0, sub_zero]
  have hc0' : 2 * depU u' * depV v' / den u' v' ≠ 0 := hc ▸ hc0
  have nz : ∀ {u : Sphere N} {v : RepSphere 0 b}, 2 * depU u * depV v / den u v ≠ 0 →
      depU u ≠ 0 ∧ depV v ≠ 0 ∧ den u v ≠ 0 := fun h0 =>
    ⟨fun h => h0 (by simp [h]), fun h => h0 (by simp [h]), fun h => h0 (by simp [h])⟩
  obtain ⟨hA, hB, hD⟩ := nz hc0
  obtain ⟨hA', hB', hD'⟩ := nz hc0'
  have pA := lt_of_le_of_ne (depU_nonneg u) (Ne.symm hA)
  have pA' := lt_of_le_of_ne (depU_nonneg u') (Ne.symm hA')
  have pB := lt_of_le_of_ne (depV_nonneg v) (Ne.symm hB)
  have pB' := lt_of_le_of_ne (depV_nonneg v') (Ne.symm hB')
  -- the stereographic coordinates of `v` and of `u` are read off the image
  have hv : ∀ j, vc v j / depV v = vc v' j / depV v' := fun j => by
    have := congrArg (fun z : RepSpace N b => z (Sum.inl j)) hw
    simp only [vec, PiLp.toLp_apply, Sum.elim_inl] at this
    rw [← div_div_div_cancel (c := depU u) (d := den u v) hA hB hD,
      ← div_div_div_cancel (c := depU u') (d := den u' v') hA' hB' hD', this, hc]
  have hu : ∀ i : Fin N, (u : 𝔼 N) i.castSucc / depU u = (u' : 𝔼 N) i.castSucc / depU u' :=
    fun i => by
    have := congrArg (fun z : RepSpace N b => z (Sum.inr i.castSucc)) hw
    simp only [vec, PiLp.toLp_apply, Sum.elim_inr, Fin.castSucc_ne_last, ite_false] at this
    have e : ∀ {u : Sphere N} {v : RepSphere 0 b}, depU u ≠ 0 → depV v ≠ 0 → den u v ≠ 0 →
        (u : 𝔼 N) i.castSucc / depU u =
          (2 * depV v * (u : 𝔼 N) i.castSucc / den u v) / (2 * depU u * depV v / den u v) :=
      fun hA hB hD => by field_simp
    rw [e hA hB hD, e hA' hB' hD', this, hc]
  obtain ⟨eB, ev⟩ := stereo_inj (sum_sq_v v) (sum_sq_v v') pB pB' hv
  obtain ⟨eA, eu⟩ := stereo_inj (sum_sq_u u) (sum_sq_u u') pA pA' hu
  refine ⟨Subtype.ext ?_, RepSphere.ext ?_⟩
  · ext i
    refine Fin.lastCases ?_ (fun i => eu i) i
    unfold depU at eA
    linarith
  · ext s
    rcases s with j | k
    · exact ev j
    · rw [show k = Fin.last 0 from Fin.fin_one_eq_zero k]
      unfold depV at eB
      linarith

/-- The inverse stereographic projection, in coordinates: `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
noncomputable def stereoInv {ι : Type*} [Fintype ι] (x : ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => 2 * x i / (∑ k, x k ^ 2 + 1), (∑ k, x k ^ 2 - 1) / (∑ k, x k ^ 2 + 1))

theorem stereoInv_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i, (stereoInv x).1 i ^ 2 + (stereoInv x).2 ^ 2 = 1 := by
  have hS : 0 < ∑ k, x k ^ 2 + 1 := by positivity
  simp only [stereoInv, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp
  ring

theorem one_sub_stereoInv_snd {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    1 - (stereoInv x).2 = 2 / (∑ k, x k ^ 2 + 1) := by
  have hS : 0 < ∑ k, x k ^ 2 + 1 := by positivity
  simp only [stereoInv]
  field_simp
  ring

theorem stereoInv_fst {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (stereoInv x).1 i = (1 - (stereoInv x).2) * x i := by
  rw [one_sub_stereoInv_snd]
  simp only [stereoInv]
  ring

/-- The point of `Sᴺ` with stereographic coordinates `x`. -/
noncomputable def sphereOfStereo (x : Fin N → ℝ) : Sphere N :=
  ⟨WithLp.toLp 2 (Fin.lastCases (stereoInv x).2 (stereoInv x).1), mem_sphere_of_sum_sq _ (by
    rw [Fin.sum_univ_castSucc]
    simpa [add_comm] using stereoInv_sum x)⟩

/-- The point of `S^{bσ}` with stereographic coordinates `y`. -/
noncomputable def repSphereOfStereo (y : Fin b → ℝ) : RepSphere 0 b :=
  RepSphere.toSphere.symm ⟨WithLp.toLp 2 (Sum.elim (stereoInv y).1 fun _ => (stereoInv y).2),
    mem_sphere_of_sum_sq _ (by simpa [Fintype.sum_sum_type] using stereoInv_sum y)⟩

theorem depU_sphereOfStereo (x : Fin N → ℝ) : depU (sphereOfStereo x) = 1 - (stereoInv x).2 := by
  simp [depU, sphereOfStereo]

theorem depV_repSphereOfStereo (y : Fin b → ℝ) :
    depV (repSphereOfStereo y) = 1 - (stereoInv y).2 := by
  simp [depV, repSphereOfStereo]

theorem vc_repSphereOfStereo (y : Fin b → ℝ) (j : Fin b) :
    vc (repSphereOfStereo y) j = depV (repSphereOfStereo y) * y j := by
  rw [depV_repSphereOfStereo, ← stereoInv_fst]
  rfl

theorem sphereOfStereo_castSucc (x : Fin N → ℝ) (i : Fin N) :
    (sphereOfStereo x : 𝔼 N) i.castSucc = depU (sphereOfStereo x) * x i := by
  rw [depU_sphereOfStereo, ← stereoInv_fst]
  simp [sphereOfStereo]

theorem smashMap_surjective : Function.Surjective (smashMap N b) := by
  intro w
  by_cases hw : w = RepSphere.pt N b
  · exact ⟨(Sphere.pt N, RepSphere.pt 0 b), by rw [hw, smashMap_eq_pt_iff]; exact Or.inl rfl⟩
  set W : RepSpace N b := (RepSphere.toSphere w : RepSpace N b) with hW_def
  have hl : W (Sum.inr (Fin.last N)) < 1 :=
    lt_of_le_of_ne (RepSphere.coord_le_one w _) fun h => hw ((RepSphere.eq_pt_iff w).2 h)
  set c := 1 - W (Sum.inr (Fin.last N)) with hc_def
  have hc : 0 < c := by linarith
  let x : Fin N → ℝ := fun i => W (Sum.inr i.castSucc) / c
  let y : Fin b → ℝ := fun j => W (Sum.inl j) / c
  refine ⟨(sphereOfStereo x, repSphereOfStereo y), ?_⟩
  set A := depU (sphereOfStereo x) with hA_def
  set B := depV (repSphereOfStereo y) with hB_def
  have hA : A * (∑ k, x k ^ 2 + 1) = 2 := by
    rw [hA_def, depU_sphereOfStereo, one_sub_stereoInv_snd]
    field_simp
  have hB : B * (∑ k, y k ^ 2 + 1) = 2 := by
    rw [hB_def, depV_repSphereOfStereo, one_sub_stereoInv_snd]
    field_simp
  have hS : (∑ k, x k ^ 2 + ∑ k, y k ^ 2) * c = 2 - c := by
    have := RepSphere.sum_sq_split w
    simp only [x, y, div_pow, ← Finset.sum_div]
    field_simp
    rw [hc_def]
    nlinarith [this]
  have hkey : 2 * A * B / den (sphereOfStereo x) (repSphereOfStereo y) = c := by
    have hD : den (sphereOfStereo x) (repSphereOfStereo y) * c = 2 * A * B := by
      rw [den, ← hA_def, ← hB_def]
      linear_combination (-c * B) * hA + (-c * A) * hB + A * B * hS
    have pA : 0 < A := by
      rw [hA_def, depU_sphereOfStereo, one_sub_stereoInv_snd]; positivity
    have pB : 0 < B := by
      rw [hB_def, depV_repSphereOfStereo, one_sub_stereoInv_snd]; positivity
    have hD0 : den (sphereOfStereo x) (repSphereOfStereo y) ≠ 0 := fun h => by
      rw [h, zero_mul] at hD
      nlinarith [mul_pos pA pB]
    rw [div_eq_iff hD0, ← hD]
    ring
  ext1
  rw [toSphere_smashMap]
  ext s
  rcases s with j | i
  · simp only [vec, PiLp.toLp_apply, Sum.elim_inl]
    rw [vc_repSphereOfStereo, ← hB_def, show 2 * A * (B * y j) / den (sphereOfStereo x) (repSphereOfStereo y) =
      2 * A * B / den (sphereOfStereo x) (repSphereOfStereo y) * y j by ring, hkey]
    simp only [y]
    field_simp
    rfl
  · simp only [vec, PiLp.toLp_apply, Sum.elim_inr, ← hA_def, ← hB_def]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ite_true, hkey, hc_def]
      ring
    · simp only [Fin.castSucc_ne_last, ite_false]
      rw [sphereOfStereo_castSucc, ← hA_def, show 2 * B * (A * x i) / den (sphereOfStereo x) (repSphereOfStereo y) =
        2 * A * B / den (sphereOfStereo x) (repSphereOfStereo y) * x i by ring, hkey]
      simp only [x]
      field_simp
      rfl

end Smash


namespace Smash

variable {N b : ℕ}

/-! ### The smash product `Sᴺ ∧ S^{bσ}` -/

variable (N b) in
/-- The wedge `Sᴺ ∨ S^{bσ}` inside `Sᴺ × S^{bσ}`. -/
def wedgeLocus : Set (Sphere N × RepSphere 0 b) :=
  {p | p.1 = Sphere.pt N ∨ p.2 = RepSphere.pt 0 b}

variable (N b) in
/-- The pair `(Sᴺ × S^{bσ}, Sᴺ ∨ S^{bσ})`. -/
abbrev smashPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (Sphere N × RepSphere 0 b)) (wedgeLocus N b)

variable (N b) in
/-- **`Sᴺ ∧ S^{bσ} ≅ S^{N+bσ}`**: the smash product, TauCeti's pointed quotient
`(Sᴺ × S^{bσ}) / (Sᴺ ∨ S^{bσ})`, is homeomorphic to the representation sphere `S^{N+bσ}` by the
map that the smash map induces (a `C₂`-map: `smashMap_smul`), the base point going to the base
point. -/
noncomputable def smashHomeomorph : (smashPair N b).ordinaryPairQuotient ≃ₜ RepSphere N b :=
  TopPair.ordinaryPairQuotientHomeomorph (smashPair N b) (Y := TopCat.of (RepSphere N b))
    (TopCat.ofHom (smashMap N b)) (RepSphere.pt N b)
    (fun p => by
      rw [TopPair.range_ofSubset_map]
      exact smashMap_eq_pt_iff p.1 p.2)
    (fun p p' hp h => by
      rw [TopPair.range_ofSubset_map] at hp
      have hne : smashMap N b p ≠ RepSphere.pt N b := fun h' => hp ((smashMap_eq_pt_iff _ _).1 h')
      obtain ⟨h1, h2⟩ := smashMap_injOn (u := p.1) (v := p.2) h hne
      exact Prod.ext h1 h2)
    (fun z _ => smashMap_surjective z)

end Smash

/-! ## The cube smash map and `[S^{a,b}, S^{p,q}]^{C₂}_*` -/

variable (N b : ℕ) in
/-- The smash map `Iᴺ × S^{bσ} → S^{N+bσ}`: TauCeti's cube map `Iᴺ → Sᴺ`, which collapses exactly
the boundary to the north pole, followed by the smash map. -/
noncomputable def cubeSmashMap : C((I^(Fin N)) × RepSphere 0 b, RepSphere N b) :=
  (Smash.smashMap N b).comp ((TauCeti.cubeToSphere N).prodMap (ContinuousMap.id _))

theorem cubeSmashMap_apply (N b : ℕ) (t : I^(Fin N)) (y : RepSphere 0 b) :
    cubeSmashMap N b (t, y) = Smash.smashMap N b (TauCeti.cubeToSphere N t, y) :=
  rfl

theorem isSmashMap_cubeSmashMap (N b : ℕ) :
    IsSmashMap C₂ (RepSphere.pt 0 b) (RepSphere.pt N b) (cubeSmashMap N b) where
  surjective w := by
    obtain ⟨⟨u, v⟩, rfl⟩ := Smash.smashMap_surjective w
    by_cases hu : u = Sphere.pt N
    · refine ⟨((fun _ => 0 : I^(Fin N)), RepSphere.pt 0 b), ?_⟩
      rw [cubeSmashMap_apply, (Smash.smashMap_eq_pt_iff _ _).2 (Or.inr rfl),
        (Smash.smashMap_eq_pt_iff _ _).2 (Or.inl hu)]
    · obtain ⟨t, ht⟩ := TauCeti.exists_cubeToSphere_eq_of_ne hu
      exact ⟨(t, v), by rw [cubeSmashMap_apply, ht]⟩
  eq_basepoint_iff t y := by
    rw [cubeSmashMap_apply, Smash.smashMap_eq_pt_iff, Sphere.pt,
      TauCeti.cubeToSphere_eq_sphereNorthPole_iff]
  injOn x x' h hne := by
    rw [cubeSmashMap_apply, cubeSmashMap_apply] at h
    rw [cubeSmashMap_apply] at hne
    obtain ⟨h1, h2⟩ := Smash.smashMap_injOn h hne
    have hu : TauCeti.cubeToSphere N x.1 ≠ Sphere.pt N := fun h' =>
      hne ((Smash.smashMap_eq_pt_iff _ _).2 (Or.inl h'))
    rcases TauCeti.cubeToSphere_eq_cubeToSphere_iff.1 h1 with h | ⟨hx, _⟩
    · exact Prod.ext h h2
    · exact absurd (TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 hx) hu
  map_smul g t y := by
    rw [cubeSmashMap_apply, cubeSmashMap_apply, Smash.smashMap_smul]

/-- **`π^{C₂}_{a,b}(S^{p,q}) = [S^{a,b}, S^{p,q}]^{C₂}_*`.** The group `C2Pi p q a b`, defined as
`π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂})`, is in bijection with the path components of the space of
based `C₂`-maps `S^{(a-b)+bσ} → S^{(p-q)+qσ}` (compact-open topology): the based `C₂`-homotopy
classes of based `C₂`-maps `S^{a,b} → S^{p,q}`. A class of generalized loops `γ` goes to the map
`S^{a,b} → S^{p,q}` that `(t, y) ↦ γ t y` induces along the cube smash map. -/
noncomputable def c2PiEquiv (p q a b : ℕ) :
    C2Pi p q a b ≃ ZerothHomotopy (BasedEquivariantMaps C₂ (RepSphere (a - b) b)
      (RepSphere.pt (a - b) b) (RepSphere (p - q) q) (RepSphere.pt (p - q) q)) :=
  (isSmashMap_cubeSmashMap (a - b) b).equivZerothHomotopy RepSphere.pt_mem_fixedPoints

/-- The bijection `c2PiEquiv` on a representative: the class of the generalized loop `γ` goes to
the class of the map that reads `γ t y` at the image of `(t, y)` under the cube smash map. -/
theorem c2PiEquiv_mk (p q a b : ℕ)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints)
    (t : I^(Fin (a - b))) (y : RepSphere 0 b) :
    ((isSmashMap_cubeSmashMap (a - b) b).loopEquiv γ).1 (cubeSmashMap (a - b) b (t, y)) =
      (γ.1 t).1 y :=
  (isSmashMap_cubeSmashMap (a - b) b).toMap_apply γ t y

end AtlasOfSpheres
