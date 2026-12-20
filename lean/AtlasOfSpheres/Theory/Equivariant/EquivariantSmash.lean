module

public import AtlasOfSpheres.Theory.Equivariant.RepSphereSmash

/-!
# `π^{C₂}_{a,b}(S^{p,q})` is the set of based `C₂`-homotopy classes `[S^{a,b}, S^{p,q}]^{C₂}_*`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
`C2Pi p q a b` is defined (`Equivariant.lean`) as the homotopy group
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

This is the case `S^{N+0σ} ∧ S^{0+bσ}` of the smash of representation spheres in
`RepSphereSmash.lean` (`RepSphere.smash`, `RepSphere.smashHomeomorph`): one formula in stereographic
coordinates, `C₂`-equivariant, sending exactly the wedge to the base point, injective off it and
onto. Precomposed with TauCeti's cube map `Iᴺ → Sᴺ`, which collapses exactly the boundary, it is a
smash map `Iᴺ × S^{bσ} → S^{N+bσ}` (`cubeSmashMap`, `cubeSmashMap_apply`, `isSmashMap_cubeSmashMap`;
in general `IsSmash.isSmashMap_comp`), and the exponential law gives `c2PiEquiv`. For `N = 0`
(`a = b`) the same map is the identity of `S^{bσ}` up to the cube point, and the statement holds as
well.

## Continued in `EquivariantHomotopy.lean`

That paths of based `G`-maps are `G`-homotopies, so that the path components are the
`G`-homotopy classes; that the group structure of `C2Pi` (concatenation along a cube coordinate) is
the pinch along a trivial coordinate of `S^{a,b}`; and the underlying map to `πₐ(Sᵖ)`.

## References

* T. tom Dieck, *Transformation groups*, de Gruyter, 1987, Chapter II.1 (equivariant homotopy).
* J. P. May et al., *Equivariant homotopy and cohomology theory*, CBMS 91, 1996, Chapter I.
* A. Hatcher, *Algebraic Topology*, Section 4.1 (`Iⁿ/∂Iⁿ = Sⁿ`, as in TauCeti's `CubeQuotient`).
-/

@[expose] public section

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
structure IsSmashMap (G : Type*) [Group G] [MulAction G Y] [MulAction G W] (y₀ : Y) (w₀ : W)
    (Ψ : C((I^N) × Y, W)) : Prop where
  surjective : Function.Surjective Ψ
  eq_basepoint_iff : ∀ t y, Ψ (t, y) = w₀ ↔ t ∈ Cube.boundary N ∨ y = y₀
  injOn : ∀ a b, Ψ a = Ψ b → Ψ a ≠ w₀ → a = b
  map_smul : ∀ (g : G) t y, Ψ (t, g • y) = g • Ψ (t, y)

variable {Ψ : C((I^N) × Y, W)} (hΨ : IsSmashMap G y₀ w₀ Ψ)

namespace IsSmashMap

include hΨ

omit [T2Space Y] [CompactSpace W] in
/-- A smash map `Iᴺ × Y → W` is a quotient map. -/
theorem isQuotientMap : IsQuotientMap Ψ :=
  (Ψ.continuous.isClosedMap).isQuotientMap Ψ.continuous hΨ.surjective

omit [T2Space Y] [CompactSpace W] in
/-- The product of the identity of `I` with a smash map is a quotient map. -/
theorem isQuotientMap_prodMap : IsQuotientMap ((ContinuousMap.id I).prodMap Ψ) :=
  ((continuous_id.prodMap Ψ.continuous).isClosedMap).isQuotientMap
    (continuous_id.prodMap Ψ.continuous) (Function.surjective_id.prodMap hΨ.surjective)

omit [CompactSpace Y] [T2Space Y] [TopologicalSpace X] [MulAction G X] [CompactSpace W]
  [T2Space W] in
/-- A map out of `Iᴺ × Y` that is `x₀` on the collapsed locus factors through `Ψ`. -/
theorem factorsThrough {h : (I^N) × Y → X}
    (hh : ∀ t y, t ∈ Cube.boundary N ∨ y = y₀ → h (t, y) = x₀) :
    Function.FactorsThrough h Ψ := by
  intro a b hab
  by_cases ha : Ψ a = w₀
  · have hb : Ψ b = w₀ := hab ▸ ha
    rw [hh a.1 a.2 ((hΨ.eq_basepoint_iff a.1 a.2).1 ha),
      hh b.1 b.2 ((hΨ.eq_basepoint_iff b.1 b.2).1 hb)]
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

/-- The uncurried loop sends `(t, y)` to `γ t y`. -/
@[simp]
theorem uncurryLoop_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^N) (y : Y) :
    uncurryLoop γ (t, y) = (γ.1 t).1 y :=
  rfl

/-- The uncurried loop is `x₀` on the boundary of the cube and on the slice `y = y₀`. -/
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
/-- The descent of the uncurried loop along `Ψ` sends `Ψ a` to the value of the loop at `a`. -/
theorem lift_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (a : (I^N) × Y) :
    hΨ.isQuotientMap.lift (uncurryLoop γ) (hΨ.factorsThrough (uncurryLoop_eq γ)) (Ψ a) =
      uncurryLoop γ a :=
  DFunLike.congr_fun (hΨ.isQuotientMap.lift_comp (uncurryLoop γ)
    (hΨ.factorsThrough (uncurryLoop_eq γ))) a

omit [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W] in
/-- The base point of `W` is the image under `Ψ` of the point `(0, y₀)`. -/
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
/-- The based `G`-map of a loop `γ` sends `Ψ (t, y)` to `γ t y`. -/
theorem toMap_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^N) (y : Y) :
    (hΨ.toMap γ).1 (Ψ (t, y)) = (γ.1 t).1 y :=
  hΨ.lift_apply γ (t, y)

/-- The generalized loop of a based `G`-map `W → X`: precomposed with `Ψ`, and curried. -/
noncomputable def ofMap (f : BasedEquivariantMaps G W w₀ X x₀) : EquivLoop G Y X y₀ x₀ N hx₀ :=
  ⟨(ContinuousMap.curry (f.1.comp Ψ)).codRestrict _ fun t =>
    ⟨by simp [(hΨ.eq_basepoint_iff t y₀).2 (Or.inr rfl), f.2.1], fun g y => by
      simp [hΨ.map_smul, f.2.2]⟩,
    fun t ht => Subtype.ext <| ContinuousMap.ext fun y => by
      refine (DFunLike.congr_fun (ContinuousMap.coe_codRestrict_apply _ _ _ t) y).trans ?_
      change f.1 (Ψ (t, y)) = x₀
      rw [(hΨ.eq_basepoint_iff t y).2 (Or.inl ht), f.2.1]⟩

omit [CompactSpace Y] [T2Space Y] [CompactSpace W] [T2Space W] in
/-- The loop of a based `G`-map `f` at `t` is the map `y ↦ f (Ψ (t, y))`. -/
@[simp]
theorem ofMap_apply (f : BasedEquivariantMaps G W w₀ X x₀) (t : I^N) (y : Y) :
    (hΨ.ofMap (hx₀ := hx₀) f t).1 y = f.1 (Ψ (t, y)) :=
  DFunLike.congr_fun (ContinuousMap.coe_codRestrict_apply _ _ _ t) y

/-- **The exponential law**, on points: generalized loops `Iᴺ → Map_*(Y, X)^G` are based `G`-maps
`W = Sᴺ ∧ Y → X`. -/
noncomputable def loopEquiv : EquivLoop G Y X y₀ x₀ N hx₀ ≃ BasedEquivariantMaps G W w₀ X x₀ where
  toFun := hΨ.toMap
  invFun := hΨ.ofMap
  left_inv γ := Subtype.ext <| ContinuousMap.ext fun t => Subtype.ext <| ContinuousMap.ext fun y =>
    (hΨ.ofMap_apply _ t y).trans (hΨ.toMap_apply γ t y)
  right_inv f := Subtype.ext <| ContinuousMap.ext fun w => by
    obtain ⟨⟨t, y⟩, rfl⟩ := hΨ.surjective w
    exact (hΨ.toMap_apply _ t y).trans (hΨ.ofMap_apply f t y)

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
  have hF : ∀ s t y, (F (s, t)).1 y = (P s).1 (Ψ (t, y)) := fun s t y =>
    DFunLike.congr_fun (ContinuousMap.coe_codRestrict_apply _ _ _ (s, t)) y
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
/-- **`π_N (Map_*(Y, X)^G) ≅ [Sᴺ ∧ Y, X]^G_*`**: for a smash map `Ψ : Iᴺ × Y → W`, the homotopy
group of the space of based `G`-maps `Y → X` is the set of path components of the space of based
`G`-maps `W → X`, the based `G`-homotopy classes. -/
noncomputable def equivZerothHomotopy :
    EquivariantHomotopyGroup G Y y₀ X x₀ N hx₀ ≃
      ZerothHomotopy (BasedEquivariantMaps G W w₀ X x₀) :=
  Quotient.congr hΨ.loopEquiv fun _ _ => ⟨hΨ.joined_of_homotopic, hΨ.homotopic_of_joined⟩

end IsSmashMap

end Smash


/-! ## The cube smash map and `[S^{a,b}, S^{p,q}]^{C₂}_*` -/

/-- A smash map `Z × Y → W` precomposed with a map `κ : Iᴺ → Z` onto `Z \ {z₀}` that collapses
exactly the boundary, injective off it, is a smash map `Iᴺ × Y → W`, provided `G` acts trivially on
`Z`. -/
theorem IsSmash.isSmashMap_comp {G : Type*} [Group G]
    {Z Y W : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace W]
    [MulAction G Z] [MulAction G Y] [MulAction G W] {z₀ : Z} {y₀ : Y} {w₀ : W} {N : Type*}
    {sm : C(Z × Y, W)} (hsm : IsSmash G z₀ y₀ w₀ sm) (hZ : ∀ (g : G) (z : Z), g • z = z)
    (κ : C(I^N, Z)) (hκ : ∀ t, κ t = z₀ ↔ t ∈ Cube.boundary N)
    (hκi : ∀ t t', κ t = κ t' → κ t ≠ z₀ → t = t') (hκs : ∀ z, z ≠ z₀ → ∃ t, κ t = z) :
    IsSmashMap G y₀ w₀ (sm.comp (κ.prodMap (ContinuousMap.id Y))) where
  surjective w := by
    obtain ⟨⟨z, y⟩, rfl⟩ := hsm.surjective w
    by_cases hz : z = z₀
    · refine ⟨((fun _ => 0 : I^N), y₀), ?_⟩
      change sm (κ _, y₀) = sm (z, y)
      rw [hsm.apply_right, hz, hsm.apply_left]
    · obtain ⟨t, ht⟩ := hκs z hz
      exact ⟨(t, y), by change sm (κ t, y) = _; rw [ht]⟩
  eq_basepoint_iff t y := by
    change sm (κ t, y) = w₀ ↔ _
    rw [hsm.eq_basepoint_iff, hκ]
  injOn a b h hne := by
    change sm (κ a.1, a.2) = sm (κ b.1, b.2) at h
    change sm (κ a.1, a.2) ≠ w₀ at hne
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hsm.injOn _ _ h hne)
    have hz : κ a.1 ≠ z₀ := fun h' => hne (by rw [h']; exact hsm.apply_left _)
    exact Prod.ext (hκi _ _ h1 hz) h2
  map_smul g t y := by
    change sm (κ t, g • y) = g • sm (κ t, y)
    rw [← hsm.map_smul, hZ]

/-- `Sᴺ ≅ S^{N + 0σ}`, base point to base point. -/
noncomputable def sphereRep (N : ℕ) : Sphere N ≃ₜ RepSphere N 0 :=
  (sphereCongr (Nat.zero_add N).symm).trans (RepSphere.underlyingHomeomorph N 0).symm

/-- The homeomorphism `Sᴺ ≅ S^{N + 0σ}` is based. -/
theorem sphereRep_pt (N : ℕ) : sphereRep N (Sphere.pt N) = RepSphere.pt N 0 := by
  rw [sphereRep, Homeomorph.trans_apply, sphereCongr_pt, Homeomorph.symm_apply_eq,
    RepSphere.underlyingHomeomorph_pt]

variable (N b : ℕ) in
/-- TauCeti's cube map `Iᴺ → Sᴺ`, read in `S^{N + 0σ}`; it collapses exactly the boundary. -/
noncomputable def cubeRep : C(I^(Fin N), RepSphere N 0) :=
  (sphereRep N).toContinuousMap.comp (TauCeti.cubeToSphere N)

/-- The cube map `Iᴺ → S^{N + 0σ}` sends a point to the base point exactly when the point lies on
the boundary of the cube. -/
theorem cubeRep_eq_pt_iff (N : ℕ) (t : I^(Fin N)) :
    cubeRep N t = RepSphere.pt N 0 ↔ t ∈ Cube.boundary (Fin N) := by
  rw [← TauCeti.cubeToSphere_eq_sphereNorthPole_iff, ← sphereRep_pt]
  exact (sphereRep N).injective.eq_iff

variable (N b : ℕ) in
/-- The smash map `S^{N + 0σ} × S^{0 + bσ} → S^{N + bσ}`, the general one of
`RepSphereSmash.lean`. -/
noncomputable def sphereSmash : C(RepSphere N 0 × RepSphere 0 b, RepSphere N b) :=
  (RepSphere.congr (Nat.add_zero N) (Nat.zero_add b)).toContinuousMap.comp
    (RepSphere.smash N 0 0 b)

/-- `sphereSmash` is a smash map of `C₂`-spaces. -/
theorem isSmash_sphereSmash (N b : ℕ) :
    IsSmash C₂ (RepSphere.pt N 0) (RepSphere.pt 0 b) (RepSphere.pt N b) (sphereSmash N b) :=
  (RepSphere.isSmash N 0 0 b).trans _ (RepSphere.congr_pt _ _) (RepSphere.congr_smul _ _)

variable (N b : ℕ) in
/-- The smash map `Iᴺ × S^{bσ} → S^{N+bσ}`: TauCeti's cube map `Iᴺ → Sᴺ = S^{N+0σ}`, which collapses
exactly the boundary to the north pole, followed by the smash map `S^{N+0σ} ∧ S^{0+bσ} ≅ S^{N+bσ}`
of `RepSphereSmash.lean` (`cubeSmashMap_apply`). -/
noncomputable def cubeSmashMap : C((I^(Fin N)) × RepSphere 0 b, RepSphere N b) :=
  (sphereSmash N b).comp ((cubeRep N).prodMap (ContinuousMap.id _))

/-- The cube smash map is the general smash map `RepSphere.smash N 0 0 b` of representation
spheres, after TauCeti's cube map and up to `N + 0 = N`, `0 + b = b`. -/
theorem cubeSmashMap_apply (N b : ℕ) (t : I^(Fin N)) (y : RepSphere 0 b) :
    cubeSmashMap N b (t, y) =
      RepSphere.congr (Nat.add_zero N) (Nat.zero_add b)
        (RepSphere.smash N 0 0 b (cubeRep N t, y)) :=
  rfl

/-- **The cube smash map `Iᴺ × S^{bσ} → S^{N+bσ}` is a smash map** in the sense of `IsSmashMap`. -/
theorem isSmashMap_cubeSmashMap (N b : ℕ) :
    IsSmashMap C₂ (RepSphere.pt 0 b) (RepSphere.pt N b) (cubeSmashMap N b) :=
  (isSmash_sphereSmash N b).isSmashMap_comp RepSphere.smul_eq_self (cubeRep N) (cubeRep_eq_pt_iff N)
    (fun t t' h hne => by
      have hne' : TauCeti.cubeToSphere N t ≠ Sphere.pt N := fun h' =>
        hne (by rw [cubeRep, ContinuousMap.comp_apply, h', Homeomorph.coe_toContinuousMap,
          sphereRep_pt])
      rcases TauCeti.cubeToSphere_eq_cubeToSphere_iff.1 ((sphereRep N).injective h) with h | ⟨ht, _⟩
      · exact h
      · exact absurd (TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 ht) hne')
    (fun z hz => by
      have hz' : (sphereRep N).symm z ≠ Sphere.pt N := fun h' =>
        hz (by rw [← sphereRep_pt, ← h', Homeomorph.apply_symm_apply])
      obtain ⟨t, ht⟩ := TauCeti.exists_cubeToSphere_eq_of_ne hz'
      exact ⟨t, by rw [cubeRep, ContinuousMap.comp_apply, ht, Homeomorph.coe_toContinuousMap,
        Homeomorph.apply_symm_apply]⟩)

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
