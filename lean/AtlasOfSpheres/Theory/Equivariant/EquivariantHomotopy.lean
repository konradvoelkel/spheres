module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSmash
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# Homotopy classes, the group law and the underlying map of `π^{C₂}_{a,b}(S^{p,q})`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
`EquivariantSmash.lean` identifies `C2Pi p q a b` with the path components of the space of
based `C₂`-maps `S^{a,b} → S^{p,q}` (`c2PiEquiv`). This file completes the identification and
adds the structure the atlas's statements and their proofs use.

## Paths of based `G`-maps are based `G`-homotopies

Two based `G`-maps `f, g : W → X` are **`G`-homotopic** (`EquivariantHomotopic`) if there is a
homotopy `H : I × W → X` from `f` to `g` through based `G`-maps; the classes are
`[W, X]^G_*` (`EquivariantHomotopyClasses`). For `W` locally compact, a path in the space of based
`G`-maps (compact-open topology) is such a homotopy and conversely, by currying
(`joined_iff_equivariantHomotopic`); so the path components are the `G`-homotopy classes
(`zerothHomotopyEquivClasses`) and

`C2Pi p q a b ≃ [S^{a,b}, S^{p,q}]^{C₂}_*` (`c2PiEquivClasses`).

## The group law is the pinch

The product of `π_N`, mathlib's concatenation of generalized loops along a cube coordinate `i`
(`GenLoop.transAt`), becomes under the exponential law the **pinch sum along `i`**
(`IsSmashMap.pinchAt`): for `W = Sᴺ ∧ Y` read through the smash map `Ψ`, the map `f + g` is `f`
on the half `tᵢ ≤ 1/2`, stretched, and `g` on the other half (`IsSmashMap.pinchAt_apply`). This is
the usual group structure of `[ΣW', X]^G_*` by pinching a suspension coordinate, the coordinate
being one of the `a - b` trivial directions of `S^{a,b}`. With mathlib's convention
`⟦p⟧ * ⟦q⟧ = ⟦transAt i q p⟧` (`HomotopyGroup.mul_spec`), the transported product is
`[f] * [g] = [g + f]` (`IsSmashMap.equivZerothHomotopy_symm_mul`, `c2PiEquivClasses_symm_mul`); the
group is abelian for `a - b ≥ 2`.

## The underlying map

For a map `κ : Iᴹ → Y` that sends `∂Iᴹ` to `y₀`, forgetting the action, a
generalized loop `γ : Iᴺ → Map_*(Y, X)^G` gives the generalized loop
`(t, s) ↦ γ t (κ s)` of `X` on `Iᴺ⁺ᴹ` (`underlyingLoop`); this respects homotopy and
concatenation, as every exterior product `(t, s) ↦ μ (κ s, γ t)` of a generalized loop with a map
`κ : Iᴹ → Z` does (`extLoop_homotopic`, `extLoop_transAt`), so it is a homomorphism
`π_N(Map_*(Y, X)^G) →* π_{N+M}(X)` (`underlyingHom`). Under the exponential law it is the
based `G`-map `f : W → X` restricted along `(t, s) ↦ Ψ (t, κ s)`
(`IsSmashMap.underlyingLoop_eq`). For `Y = S^{bσ}` and `κ` TauCeti's cube map `Iᵇ → Sᵇ = S^{bσ}`,
reindexed to `Iᵃ` and read in `Sᵖ`, this is the **underlying map**
`π^{C₂}_{a,b}(S^{p,q}) → πₐ(Sᵖ)` (`c2Underlying`, a homomorphism `c2UnderlyingHom` for `a > b`).
It is the forgetful map for the identification `Iᵃ/∂Iᵃ ≅ S^{a,b}` that the cube smash map and
TauCeti's cube maps give; another identification of the underlying spheres changes it by the
degree of a self-map of `Sᵃ`, a sign.

## References

* T. tom Dieck, *Transformation groups*, de Gruyter, 1987, Chapter II.1 (equivariant homotopy).
* J. P. May et al., *Equivariant homotopy and cohomology theory*, CBMS 91, 1996, Chapter I.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III (the group
  structure of `[ΣA, X]_*` by pinching).
-/

@[expose] public section

open MulAction Topology ContinuousMap
open scoped unitInterval

namespace AtlasOfSpheres

/-! ## Paths of based `G`-maps are based `G`-homotopies -/

section Classes

variable {G : Type*} [Group G]
  {W : Type*} [TopologicalSpace W] [MulAction G W] {w₀ : W}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}

variable (G W w₀ X x₀) in
/-- Based `G`-maps `f, g : W → X` are `G`-homotopic if there is a homotopy from `f` to `g` through
based `G`-maps. -/
def EquivariantHomotopic (f g : BasedEquivariantMaps G W w₀ X x₀) : Prop :=
  HomotopicWith f.1 g.1 (· ∈ BasedEquivariantMaps G W w₀ X x₀)

variable (G W w₀ X x₀) in
/-- Based `G`-homotopy is an equivalence relation. -/
def EquivariantHomotopic.setoid : Setoid (BasedEquivariantMaps G W w₀ X x₀) where
  r := EquivariantHomotopic G W w₀ X x₀
  iseqv := ⟨fun f => HomotopicWith.refl f.1 f.2, fun h => h.symm, fun h h' => h.trans h'⟩

variable (G W w₀ X x₀) in
/-- `[W, X]^G_*`: based `G`-homotopy classes of based `G`-maps `W → X`. -/
def EquivariantHomotopyClasses : Type _ :=
  Quotient (EquivariantHomotopic.setoid G W w₀ X x₀)

/-- The class of a based `G`-map. -/
def EquivariantHomotopyClasses.mk (f : BasedEquivariantMaps G W w₀ X x₀) :
    EquivariantHomotopyClasses G W w₀ X x₀ :=
  Quotient.mk _ f

/-- **Paths of based `G`-maps are based `G`-homotopies**: for `W` locally compact, two based
`G`-maps lie in the same path component of the space of based `G`-maps (compact-open topology)
exactly when they are `G`-homotopic. -/
theorem joined_iff_equivariantHomotopic [LocallyCompactSpace W]
    {f g : BasedEquivariantMaps G W w₀ X x₀} :
    Joined f g ↔ EquivariantHomotopic G W w₀ X x₀ f g := by
  constructor
  · rintro ⟨γ⟩
    refine ⟨{ toContinuousMap := ContinuousMap.uncurry ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C(BasedEquivariantMaps G W w₀ X x₀, C(W, X))).comp γ.toContinuousMap)
              map_zero_left := fun w => ?_, map_one_left := fun w => ?_,
              prop' := fun t => (γ t).2 }⟩
    · change (γ 0).1 w = f.1 w
      rw [γ.source]
    · change (γ 1).1 w = g.1 w
      rw [γ.target]
  · rintro ⟨F⟩
    refine ⟨⟨⟨fun t => ⟨F.toHomotopy.curry t, F.prop t⟩,
      F.toHomotopy.curry.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext
      ext w
      simp
    · apply Subtype.ext
      ext w
      simp

variable (G W w₀ X x₀) in
/-- The path components of the space of based `G`-maps are the based `G`-homotopy classes. -/
def zerothHomotopyEquivClasses [LocallyCompactSpace W] :
    ZerothHomotopy (BasedEquivariantMaps G W w₀ X x₀) ≃ EquivariantHomotopyClasses G W w₀ X x₀ :=
  Quotient.congr (Equiv.refl _) fun _ _ => joined_iff_equivariantHomotopic

end Classes

/-! ## The group law is the pinch -/

section Pinch

variable {G : Type*} [Group G]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] {y₀ : Y}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {W : Type*} [TopologicalSpace W] [CompactSpace W] [T2Space W] [MulAction G W] {w₀ : W}
  {N : Type*} [DecidableEq N]
  {Ψ : C((I^N) × Y, W)} (hΨ : IsSmashMap G y₀ w₀ Ψ) (hx₀ : x₀ ∈ fixedPoints G X)

namespace IsSmashMap

include hΨ

/-- The **pinch sum** of based `G`-maps `f, g : W → X` along the cube coordinate `i` of
`W = Sᴺ ∧ Y`: `f` on the half `tᵢ ≤ 1/2`, `g` on the other (`pinchAt_apply`). -/
noncomputable def pinchAt (i : N) (f g : BasedEquivariantMaps G W w₀ X x₀) :
    BasedEquivariantMaps G W w₀ X x₀ :=
  hΨ.loopEquiv (GenLoop.transAt i ((hΨ.loopEquiv (hx₀ := hx₀)).symm f)
    ((hΨ.loopEquiv (hx₀ := hx₀)).symm g))

omit [CompactSpace W] in
/-- The pinch sum, pointwise: at `Ψ (t, y)` it is `f` at `t` with `tᵢ` doubled if `tᵢ ≤ 1/2`, and
`g` at `t` with `tᵢ` doubled less one otherwise. -/
theorem pinchAt_apply (i : N) (f g : BasedEquivariantMaps G W w₀ X x₀) (t : I^N) (y : Y) :
    (hΨ.pinchAt hx₀ i f g).1 (Ψ (t, y)) =
      if (t i : ℝ) ≤ 1 / 2 then
        f.1 (Ψ (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)), y))
      else g.1 (Ψ (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1)), y)) := by
  change (hΨ.toMap _).1 (Ψ (t, y)) = _
  rw [toMap_apply]
  change ((GenLoop.transAt i ((hΨ.loopEquiv (hx₀ := hx₀)).symm f)
    ((hΨ.loopEquiv (hx₀ := hx₀)).symm g)) t).1 y = _
  rw [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> exact hΨ.ofMap_apply _ _ _

/-- **The group law of `π_N(Map_*(Y, X)^G)` is the pinch**: transported along the exponential law,
the product of the classes of `f` and `g` is the class of the pinch sum of `g` and `f` along any
cube coordinate `i` (mathlib's order: `⟦p⟧ * ⟦q⟧ = ⟦transAt i q p⟧`). -/
theorem equivZerothHomotopy_symm_mul [Nonempty N] (i : N)
    (f g : BasedEquivariantMaps G W w₀ X x₀) :
    (hΨ.equivZerothHomotopy hx₀).symm ⟦f⟧ * (hΨ.equivZerothHomotopy hx₀).symm ⟦g⟧ =
      (hΨ.equivZerothHomotopy hx₀).symm ⟦hΨ.pinchAt hx₀ i g f⟧ := by
  refine (HomotopyGroup.mul_spec (i := i) (p := (hΨ.loopEquiv (hx₀ := hx₀)).symm f)
    (q := (hΨ.loopEquiv (hx₀ := hx₀)).symm g)).trans ?_
  exact congrArg (fun γ => (⟦γ⟧ : EquivariantHomotopyGroup G Y y₀ X x₀ N hx₀))
    ((hΨ.loopEquiv (hx₀ := hx₀)).symm_apply_apply _).symm

end IsSmashMap

end Pinch

/-! ## Exterior products of generalized loops -/

section ExtLoop

variable {Z M M' : Type*} [TopologicalSpace Z] [TopologicalSpace M] [TopologicalSpace M']
  {z₀ : Z} {m₀ : M} {m₀' : M'} {N K : Type*}
  (μ : C(Z × M, M')) (hμ₁ : ∀ m, μ (z₀, m) = m₀') (hμ₂ : ∀ z, μ (z, m₀) = m₀')
  (κ : C(I^K, Z)) (hκ : ∀ s ∈ Cube.boundary K, κ s = z₀)

/-- The **exterior product** of a generalized loop `γ : Iᴺ → M` with a map `κ : Iᴷ → Z` that sends
`∂Iᴷ` to `z₀`, along a pairing `μ : Z × M → M'` that is based in each variable: the generalized loop
`(t, s) ↦ μ (κ s, γ t)` on `Iᴺ⁺ᴷ`. -/
def extLoop (γ : GenLoop N M m₀) : GenLoop (N ⊕ K) M' m₀' :=
  ⟨μ.comp ⟨fun t => (κ fun j => t (Sum.inr j), γ.1 fun i => t (Sum.inl i)),
      (κ.continuous.comp (continuous_pi fun j => continuous_apply (Sum.inr j))).prodMk
        (γ.1.continuous.comp (continuous_pi fun i => continuous_apply (Sum.inl i)))⟩,
    fun t ht => by
      obtain ⟨k, hk⟩ := ht
      change μ (κ _, γ.1 _) = m₀'
      rcases k with i | j
      · rw [γ.2 _ ⟨i, hk⟩]
        exact hμ₂ _
      · rw [hκ _ ⟨j, hk⟩]
        exact hμ₁ _⟩

/-- The exterior product of `γ` with `κ` at `(t, s)` is `μ (κ s, γ t)`. -/
theorem extLoop_apply (γ : GenLoop N M m₀) (t : I^(N ⊕ K)) :
    extLoop μ hμ₁ hμ₂ κ hκ γ t = μ (κ fun j => t (Sum.inr j), γ fun i => t (Sum.inl i)) :=
  rfl

/-- Homotopic generalized loops have homotopic exterior products. -/
theorem extLoop_homotopic {γ γ' : GenLoop N M m₀} (h : GenLoop.Homotopic γ γ') :
    GenLoop.Homotopic (extLoop μ hμ₁ hμ₂ κ hκ γ) (extLoop μ hμ₁ hμ₂ κ hκ γ') := by
  obtain ⟨H⟩ := h
  let L : C(I × I^(N ⊕ K), M') := μ.comp
    ⟨fun q => (κ fun j => q.2 (Sum.inr j), H (q.1, fun i => q.2 (Sum.inl i))),
      (κ.continuous.comp (continuous_pi fun j =>
        (continuous_apply (Sum.inr j)).comp continuous_snd)).prodMk
        (H.continuous.comp (continuous_fst.prodMk
          (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_snd)))⟩
  have hL : ∀ s t, L (s, t) = μ (κ fun j => t (Sum.inr j), H (s, fun i => t (Sum.inl i))) :=
    fun _ _ => rfl
  refine ⟨{ toContinuousMap := L, map_zero_left := fun t => ?_, map_one_left := fun t => ?_,
            prop' := ?_ }⟩
  · change L (0, t) = _
    rw [hL, H.apply_zero]
    rfl
  · change L (1, t) = _
    rw [hL, H.apply_one]
    rfl
  · intro s t ht
    change L (s, t) = extLoop μ hμ₁ hμ₂ κ hκ γ t
    rw [hL, extLoop_apply]
    obtain ⟨k, hk⟩ := ht
    rcases k with i | j
    · rw [H.eq_fst s ⟨i, hk⟩]
      rfl
    · rw [hκ _ ⟨j, hk⟩, hμ₁, hμ₁]

/-- Updating the coordinate `inl i` of a point of `I^(N ⊕ K)` and restricting to the `N` part is
updating the coordinate `i` of the restriction. -/
private theorem update_inl_comp_inl [DecidableEq N] [DecidableEq K] (t : I^(N ⊕ K)) (i : N)
    (v : I) :
    (fun k => Function.update t (Sum.inl i) v (Sum.inl k)) =
      Function.update (fun k => t (Sum.inl k)) i v := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- Updating a coordinate `inl i` of a point of `I^(N ⊕ K)` does not change its `K` part. -/
private theorem update_inl_comp_inr [DecidableEq N] [DecidableEq K] (t : I^(N ⊕ K)) (i : N)
    (v : I) :
    (fun j => Function.update t (Sum.inl i) v (Sum.inr j)) = fun j => t (Sum.inr j) := by
  funext j
  simp

/-- The exterior product of a concatenation along `i` is the concatenation of the exterior
products along `i`, a coordinate of `Iᴺ ⊆ Iᴺ⁺ᴷ`. -/
theorem extLoop_transAt [DecidableEq N] [DecidableEq K] (i : N) (γ δ : GenLoop N M m₀) :
    extLoop μ hμ₁ hμ₂ κ hκ (GenLoop.transAt i γ δ) =
      GenLoop.transAt (Sum.inl i) (extLoop μ hμ₁ hμ₂ κ hκ γ) (extLoop μ hμ₁ hμ₂ κ hκ δ) := by
  apply GenLoop.ext
  intro t
  rw [extLoop_apply]
  change μ (_, (GenLoop.transAt i γ δ : GenLoop _ _ _) fun k => t (Sum.inl k)) =
    (GenLoop.transAt (Sum.inl i) _ _ : GenLoop _ _ _) t
  rw [GenLoop.transAt, GenLoop.coe_copy, GenLoop.transAt, GenLoop.coe_copy]
  dsimp only
  split_ifs <;> rw [extLoop_apply, update_inl_comp_inl, update_inl_comp_inr]

/-- The exterior product on homotopy groups, `π_N(M) → π_{N+K}(M')`. -/
noncomputable def extProd : HomotopyGroup N M m₀ → HomotopyGroup (N ⊕ K) M' m₀' :=
  Quotient.map (extLoop μ hμ₁ hμ₂ κ hκ) fun _ _ h => extLoop_homotopic μ hμ₁ hμ₂ κ hκ h

/-- The exterior product of a class is the class of the exterior product of a representative. -/
theorem extProd_mk (γ : GenLoop N M m₀) :
    extProd μ hμ₁ hμ₂ κ hκ (⟦γ⟧ : HomotopyGroup N M m₀) = ⟦extLoop μ hμ₁ hμ₂ κ hκ γ⟧ :=
  rfl

/-- In positive dimensions the exterior product is a group homomorphism. -/
noncomputable def extProdHom [DecidableEq N] [DecidableEq K] [Nonempty N] :
    HomotopyGroup N M m₀ →* HomotopyGroup (N ⊕ K) M' m₀' :=
  MonoidHom.mk' (extProd μ hμ₁ hμ₂ κ hκ) fun a b => Quotient.inductionOn₂ a b fun γ δ => by
    refine (congrArg (extProd μ hμ₁ hμ₂ κ hκ) (HomotopyGroup.mul_spec (i := Classical.arbitrary N)
      (p := γ) (q := δ))).trans ?_
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := Sum.inl (Classical.arbitrary N))
      (p := extLoop μ hμ₁ hμ₂ κ hκ γ) (q := extLoop μ hμ₁ hμ₂ κ hκ δ)).symm
    exact congrArg (fun γ => (⟦γ⟧ : HomotopyGroup (N ⊕ K) M' m₀'))
      (extLoop_transAt μ hμ₁ hμ₂ κ hκ _ δ γ)

/-- The homomorphism `extProdHom` has the exterior product `extProd` as underlying map. -/
theorem coe_extHom [DecidableEq N] [DecidableEq K] [Nonempty N] :
    ⇑(extProdHom (N := N) μ hμ₁ hμ₂ κ hκ) = extProd μ hμ₁ hμ₂ κ hκ :=
  rfl

end ExtLoop

/-! ## The underlying map -/

section Underlying

variable {G : Type*} [Group G]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] {y₀ : Y}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : x₀ ∈ fixedPoints G X}
  {N M : Type*} (κ : C(I^M, Y)) (hκ : ∀ s ∈ Cube.boundary M, κ s = y₀)

variable (G Y y₀ X x₀) in
/-- Evaluation `Y × Map_*(Y, X)^G → X`, `(y, f) ↦ f y`. -/
def evalMap : C(Y × BasedEquivariantMaps G Y y₀ X x₀, X) :=
  ⟨fun p => p.2.1 p.1, continuous_eval.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
    continuous_fst)⟩

/-- The **underlying generalized loop** of a generalized loop `γ` of based `G`-maps `Y → X`, for a
map `κ : Iᴹ → Y` that collapses `∂Iᴹ` to the base point: `(t, s) ↦ γ t (κ s)` on `Iᴺ⁺ᴹ`, forgetting
the action. It is the exterior product of `γ` with `κ` along evaluation. -/
def underlyingLoop (γ : EquivLoop G Y X y₀ x₀ N hx₀) : GenLoop (N ⊕ M) X x₀ :=
  extLoop (evalMap G Y y₀ X x₀) (fun f => f.2.1) (fun _ => rfl) κ hκ γ

/-- The underlying loop at `(t, s)` is `γ t (κ s)`. -/
@[simp]
theorem underlyingLoop_apply (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^(N ⊕ M)) :
    underlyingLoop κ hκ γ t = (γ.1 fun i => t (Sum.inl i)).1 (κ fun j => t (Sum.inr j)) :=
  rfl

/-- The underlying map on homotopy groups, `π_N(Map_*(Y, X)^G) → π_{N+M}(X)`. -/
noncomputable def underlying :
    EquivariantHomotopyGroup G Y y₀ X x₀ N hx₀ → HomotopyGroup (N ⊕ M) X x₀ :=
  extProd (evalMap G Y y₀ X x₀) (fun f => f.2.1) (fun _ => rfl) κ hκ

/-- The underlying map of a class is the class of the underlying loop of a representative. -/
theorem underlying_mk (γ : EquivLoop G Y X y₀ x₀ N hx₀) :
    underlying κ hκ (⟦γ⟧ : EquivariantHomotopyGroup G Y y₀ X x₀ N hx₀) =
      ⟦underlyingLoop κ hκ γ⟧ :=
  rfl

/-- In positive dimensions the underlying map is a group homomorphism. -/
noncomputable def underlyingHom [DecidableEq N] [DecidableEq M] [Nonempty N] :
    EquivariantHomotopyGroup G Y y₀ X x₀ N hx₀ →* HomotopyGroup (N ⊕ M) X x₀ :=
  extProdHom (evalMap G Y y₀ X x₀) (fun f => f.2.1) (fun _ => rfl) κ hκ

/-- The homomorphism `underlyingHom` has the underlying map `underlying` as underlying function. -/
theorem coe_underlyingHom [DecidableEq N] [DecidableEq M] [Nonempty N] :
    ⇑(underlyingHom (hx₀ := hx₀) (N := N) κ hκ) = underlying κ hκ :=
  rfl

/-- Under the exponential law the underlying generalized loop is the based `G`-map `W → X` of `γ`,
read along `(t, s) ↦ Ψ (t, κ s)`. -/
theorem IsSmashMap.underlyingLoop_eq {W : Type*} [TopologicalSpace W] [T2Space W] [MulAction G W]
    {w₀ : W}
    {Ψ : C((I^N) × Y, W)} (hΨ : IsSmashMap G y₀ w₀ Ψ) (γ : EquivLoop G Y X y₀ x₀ N hx₀)
    (t : I^(N ⊕ M)) :
    underlyingLoop κ hκ γ t =
      (hΨ.loopEquiv γ).1 (Ψ (fun i => t (Sum.inl i), κ fun j => t (Sum.inr j))) :=
  (hΨ.toMap_apply γ _ _).symm

end Underlying

/-! ## For representation spheres -/

/-- `C2Pi p q a b ≃ [S^{a,b}, S^{p,q}]^{C₂}_*`: the based `C₂`-homotopy classes of based `C₂`-maps
`S^{(a-b)+bσ} → S^{(p-q)+qσ}`. -/
noncomputable def c2PiEquivClasses (p q a b : ℕ) :
    C2Pi p q a b ≃ EquivariantHomotopyClasses C₂ (RepSphere (a - b) b) (RepSphere.pt (a - b) b)
      (RepSphere (p - q) q) (RepSphere.pt (p - q) q) :=
  (c2PiEquiv p q a b).trans (zerothHomotopyEquivClasses _ _ _ _ _)

/-- **The group law of `C2Pi` is the pinch on `[S^{a,b}, S^{p,q}]^{C₂}_*`**, along any of the
`a - b` trivial coordinates `i` of `S^{a,b} = (I^{a-b}/∂) ∧ S^{bσ}` (mathlib's order: the product
of the classes of `f` and `g` is the class of the pinch sum of `g` and `f`). -/
theorem c2PiEquivClasses_symm_mul (p q a b : ℕ) [NeZero (a - b)] (i : Fin (a - b))
    (f g : BasedEquivariantMaps C₂ (RepSphere (a - b) b) (RepSphere.pt (a - b) b)
      (RepSphere (p - q) q) (RepSphere.pt (p - q) q)) :
    (c2PiEquivClasses p q a b).symm (.mk f) * (c2PiEquivClasses p q a b).symm (.mk g) =
      (c2PiEquivClasses p q a b).symm
        (.mk ((isSmashMap_cubeSmashMap (a - b) b).pinchAt RepSphere.pt_mem_fixedPoints i g f)) :=
  (isSmashMap_cubeSmashMap (a - b) b).equivZerothHomotopy_symm_mul RepSphere.pt_mem_fixedPoints
    i f g

/-- TauCeti's cube map `Iᵇ → Sᵇ`, read in `S^{bσ}` (whose underlying sphere is `Sᵇ`). -/
noncomputable def repCube (b : ℕ) : C(I^(Fin b), RepSphere 0 b) :=
  (RepSphere.underlyingHomeomorph 0 b).symm.toContinuousMap.comp (TauCeti.cubeToSphere b)

/-- The cube map `Iᵇ → S^{bσ}` sends the boundary to the base point. -/
theorem repCube_boundary (b : ℕ) (s : I^(Fin b)) (hs : s ∈ Cube.boundary (Fin b)) :
    repCube b s = RepSphere.pt 0 b := by
  change (RepSphere.underlyingHomeomorph 0 b).symm (TauCeti.cubeToSphere b s) = _
  rw [Homeomorph.symm_apply_eq, RepSphere.underlyingHomeomorph_pt,
    TauCeti.cubeToSphere_eq_sphereNorthPole_iff.2 hs]
  rfl

/-- `S^{p,q}`, forgetting the action, is `Sᵖ` (for `q ≤ p`). -/
noncomputable def c2UnderlyingHomeomorph (p q : ℕ) (hq : q ≤ p) :
    RepSphere (p - q) q ≃ₜ Sphere p :=
  (RepSphere.underlyingHomeomorph (p - q) q).trans (sphereCongr (Nat.add_sub_of_le hq))

/-- The homeomorphism `S^{p,q} ≅ Sᵖ` is based. -/
theorem c2UnderlyingHomeomorph_pt (p q : ℕ) (hq : q ≤ p) :
    c2UnderlyingHomeomorph p q hq (RepSphere.pt (p - q) q) = Sphere.pt p := by
  rw [c2UnderlyingHomeomorph, Homeomorph.trans_apply, RepSphere.underlyingHomeomorph_pt,
    sphereCongr_pt]

/-- The cube directions of `π^{C₂}_{a,b}`, `a - b` trivial and `b` sign ones, are the `a`
directions of `πₐ` (for `b ≤ a`). -/
def c2UnderlyingIndex (a b : ℕ) (hb : b ≤ a) : Fin (a - b) ⊕ Fin b ≃ Fin a :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hb))

/-- **The underlying map `π^{C₂}_{a,b}(S^{p,q}) → πₐ(Sᵖ)`**, forgetting the action (for `q ≤ p`,
`b ≤ a`): the class of `γ` goes to the class of `(t, s) ↦ γ t (κ s)` on `I^{a-b} × Iᵇ = Iᵃ`, with
`κ` TauCeti's cube map `Iᵇ → Sᵇ = S^{bσ}`, read in `Sᵖ`. -/
noncomputable def c2Underlying (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) :
    C2Pi p q a b → SpherePi p a :=
  HomotopyGroup.homeomorphEquivOfEq (c2UnderlyingHomeomorph p q hq)
      (c2UnderlyingHomeomorph_pt p q hq) ∘
    HomotopyGroup.congrEquiv (c2UnderlyingIndex a b hb) ∘
    underlying (repCube b) (repCube_boundary b)

/-- For `a > b` the underlying map is a group homomorphism. -/
noncomputable def c2UnderlyingHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero a] : C2Pi p q a b →* SpherePi p a :=
  (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph p q hq)
      (c2UnderlyingHomeomorph_pt p q hq)).toMonoidHom.comp
    ((HomotopyGroup.congrMulEquiv (c2UnderlyingIndex a b hb)).toMonoidHom.comp
      (underlyingHom (repCube b) (repCube_boundary b)))

/-- The homomorphism `c2UnderlyingHom` has the underlying map `c2Underlying` as underlying
function. -/
theorem coe_c2UnderlyingHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero a] : ⇑(c2UnderlyingHom p q a b hq hb) = c2Underlying p q a b hq hb :=
  funext fun x ↦ by
    simp only [c2UnderlyingHom, c2Underlying, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, coe_underlyingHom, HomotopyGroup.congrMulEquiv_apply,
      HomotopyGroup.homeomorphMulEquivOfEq_apply, HomotopyGroup.homeomorphEquivOfEq_apply]

end AtlasOfSpheres
