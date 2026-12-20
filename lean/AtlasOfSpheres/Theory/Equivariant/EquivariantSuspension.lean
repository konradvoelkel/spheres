module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantHomotopy

/-!
# Equivariant suspension of `π^{C₂}_{a,b}(S^{p,q})`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Smash maps of `G`-spaces and smashing with the identity

With the smash maps of `RepSphereSmash.lean` (`IsSmash`; `id × sm` is a quotient map for compact
factors and a Hausdorff target), for two smash maps `sY : Y × Z → W` and `sX : X × Z → X'` the based
`G`-map `f : Y → X` gives `f ∧ id_Z : W → X'`, `sY (y, z) ↦ sX (f y, z)`, continuously in `f`
(`smashRight`, `smashRight_apply`). For `Z` with the
trivial action, `(z, f) ↦ (y ↦ sX (f y, z))` are the meridians `Z × Map_*(Y, X)^G → Map_*(Y, X')^G`
(`meridian`).

## Equivariant suspension

Both suspensions are maps on `C2Pi p q a b = π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂})`, so homomorphisms
for `a > b` with the group law of `π_{a-b}`:

* the **trivial suspension** `c2Suspension : π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q})` (for
  `q ≤ p`, `b ≤ a`) sends a generalized loop `γ` to `(t, s) ↦ (y ↦ [γ t y, κ s])` on `I^{a-b+1}`,
  with `κ : I → S¹` TauCeti's cube map and `[x, z]` the smash map `S^{p,q} × S¹ → S^{p+1,q}`, which
  puts the new trivial coordinate after the old ones (`extLoop_meridian_apply`); the suspension
  coordinate is the last cube coordinate;
* the **sign suspension** `c2SignSuspension : π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1})`
  applies `f ↦ f ∧ id_{S^σ}` to every point of a generalized loop, through
  `S^{bσ} ∧ S^σ = S^{(b+1)σ}` and `S^{p,q} ∧ S^σ = S^{p+1,q+1}`.

Not formalized here: that the trivial suspension under the underlying map is TauCeti's suspension
(up to the sign of the identification of cube and sphere), the equivariant Freudenthal theorem, and
the stabilization into the stable stems of `EquivariantStable.lean`.
-/

@[expose] public section

open Metric MulAction Topology Filter ContinuousMap
open scoped unitInterval

namespace AtlasOfSpheres

/-! ## Equivariant suspension -/

section Suspension

variable {G : Type*} [Group G]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] {y₀ : Y}
  {Z : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : x₀ ∈ fixedPoints G X)
  {X' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} (hx₀' : x₀' ∈ fixedPoints G X')
  {sX : C(X × Z, X')} (hX : IsSmash G x₀ z₀ x₀' sX)

/-! ### Smashing with `Z` on both sides: `f ↦ f ∧ id_Z` -/

section SmashRight

variable {W : Type*} [TopologicalSpace W] [MulAction G W] {w₀ : W}
  {sY : C(Y × Z, W)} (hY : IsSmash G y₀ z₀ w₀ sY)

variable (sX) in
/-- `(f, y, z) ↦ sX (f y, z)`, before descending along `sY`. -/
def smashRightPre : C(BasedEquivariantMaps G Y y₀ X x₀ × (Y × Z), X') :=
  sX.comp ⟨fun p => (p.1.1 p.2.1, p.2.2),
    (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩

include hX hY

/-- The map `(f, y, z) ↦ sX (f y, z)` is constant on the fibres of `id × sY`. -/
theorem smashRightPre_factors :
    Function.FactorsThrough (smashRightPre sX)
      ((ContinuousMap.id (BasedEquivariantMaps G Y y₀ X x₀)).prodMap sY) := by
  rintro ⟨f, y, z⟩ ⟨f', y', z'⟩ hab
  simp only [ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map, Prod.mk.injEq] at hab
  obtain ⟨rfl, hab⟩ := hab
  have key : ∀ y z, sY (y, z) = w₀ → sX (f.1 y, z) = x₀' := fun y z hw => by
    rcases (hY.eq_basepoint_iff y z).1 hw with rfl | rfl
    · rw [f.2.1]
      exact hX.apply_left z
    · exact hX.apply_right _
  change sX (f.1 y, z) = sX (f.1 y', z')
  by_cases hw : sY (y, z) = w₀
  · rw [key y z hw, key y' z' (hab ▸ hw)]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hY.injOn _ _ hab hw)
    rfl

variable [CompactSpace Z] [T2Space W]

/-- The uncurried smash with `id_Z`: `(f, sY (y, z)) ↦ sX (f y, z)`. -/
noncomputable def smashRightUncurried : C(BasedEquivariantMaps G Y y₀ X x₀ × W, X') :=
  (hY.isQuotientMap_prodMap _).lift (smashRightPre sX) (smashRightPre_factors hX hY)

/-- `smashRightUncurried` sends `(f, sY (y, z))` to `sX (f y, z)`. -/
theorem smashRightUncurried_apply (f : BasedEquivariantMaps G Y y₀ X x₀) (y : Y) (z : Z) :
    smashRightUncurried hX hY (f, sY (y, z)) = sX (f.1 y, z) :=
  DFunLike.congr_fun ((hY.isQuotientMap_prodMap _).lift_comp (smashRightPre sX)
    (smashRightPre_factors hX hY)) (f, (y, z))

/-- For a based `G`-map `f`, the map `f ∧ id_Z` is again a based `G`-map. -/
theorem smashRight_mem (f : BasedEquivariantMaps G Y y₀ X x₀) :
    (smashRightUncurried hX hY).curry f ∈ BasedEquivariantMaps G W w₀ X' x₀' := by
  refine ⟨?_, fun g w => ?_⟩
  · change smashRightUncurried hX hY (f, w₀) = x₀'
    have h := smashRightUncurried_apply hX hY f y₀ z₀
    rw [hY.apply_left] at h
    rw [h, f.2.1]
    exact hX.apply_left z₀
  · obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
    change smashRightUncurried hX hY (f, g • sY (y, z)) =
      g • smashRightUncurried hX hY (f, sY (y, z))
    rw [← hY.map_smul, smashRightUncurried_apply, smashRightUncurried_apply, f.2.2, hX.map_smul]

/-- **Smashing with `id_Z`**: the based `G`-map `f : Y → X` goes to `f ∧ id_Z : Y ∧ Z → X ∧ Z`,
read through the smash maps `sY` and `sX` (`smashRight_apply`); continuous in `f`. -/
noncomputable def smashRight :
    C(BasedEquivariantMaps G Y y₀ X x₀, BasedEquivariantMaps G W w₀ X' x₀') :=
  (smashRightUncurried hX hY).curry.codRestrict _ (smashRight_mem hX hY)

/-- The map `f ∧ id_Z` sends `sY (y, z)` to `sX (f y, z)`. -/
theorem smashRight_apply (f : BasedEquivariantMaps G Y y₀ X x₀) (y : Y) (z : Z) :
    (smashRight hX hY f).1 (sY (y, z)) = sX (f.1 y, z) :=
  (DFunLike.congr_fun (ContinuousMap.coe_codRestrict_apply _ _ _ f) (sY (y, z))).trans
    (smashRightUncurried_apply hX hY f y z)

/-- Smashing the constant map with `id_Z` gives the constant map. -/
theorem smashRight_const :
    smashRight hX hY (BasedEquivariantMaps.const hx₀) = BasedEquivariantMaps.const hx₀' := by
  apply Subtype.ext
  ext w
  obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
  rw [smashRight_apply]
  exact hX.apply_left z

end SmashRight

/-! ### Suspending by a sphere with trivial action: `(t, s) ↦ [γ t, s]` -/

section Meridian

variable (hZ : ∀ (g : G) (z : Z), g • z = z)

include hX hZ

omit [CompactSpace Y] [T2Space Y] in
/-- For `z : Z` and a based `G`-map `f`, the map `y ↦ sX (f y, z)` is a based `G`-map. -/
theorem meridian_mem (p : Z × BasedEquivariantMaps G Y y₀ X x₀) :
    (sX.comp ⟨fun y => (p.2.1 y, p.1), by fun_prop⟩) ∈ BasedEquivariantMaps G Y y₀ X' x₀' := by
  refine ⟨?_, fun g y => ?_⟩
  · change sX (p.2.1 y₀, p.1) = x₀'
    rw [p.2.2.1]
    exact hX.apply_left _
  · change sX (p.2.1 (g • y), p.1) = g • sX (p.2.1 y, p.1)
    rw [p.2.2.2, ← hX.map_smul, hZ]

/-- **The meridians** `Z × Map_*(Y, X)^G → Map_*(Y, X')^G`, `(z, f) ↦ (y ↦ sX (f y, z))`, for `Z`
with the trivial action; with `Z = S¹` they suspend generalized loops, `(t, s) ↦ [γ t, s]`. -/
noncomputable def meridian :
    C(Z × BasedEquivariantMaps G Y y₀ X x₀, BasedEquivariantMaps G Y y₀ X' x₀') :=
  ((sX.comp ⟨fun q : (Z × BasedEquivariantMaps G Y y₀ X x₀) × Y => (q.1.2.1 q.2, q.1.1),
      (continuous_eval.comp
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)).prodMk (continuous_fst.comp continuous_fst)⟩).curry).codRestrict _
    fun p => meridian_mem hX hZ p

/-- The meridian `(z, f)` is the map `y ↦ sX (f y, z)`. -/
theorem meridian_apply (z : Z) (f : BasedEquivariantMaps G Y y₀ X x₀) (y : Y) :
    (meridian hX hZ (z, f)).1 y = sX (f.1 y, z) :=
  DFunLike.congr_fun (ContinuousMap.coe_codRestrict_apply _ _ _ (z, f)) y

/-- At the base point `z₀` of `Z` the meridian is the constant map. -/
theorem meridian_basepoint (f : BasedEquivariantMaps G Y y₀ X x₀) :
    meridian hX hZ (z₀, f) = BasedEquivariantMaps.const hx₀' :=
  Subtype.ext <| ContinuousMap.ext fun _ => (meridian_apply hX hZ _ _ _).trans (hX.apply_right _)

/-- The meridian of the constant map is the constant map. -/
theorem meridian_const (z : Z) :
    meridian hX hZ (z, (BasedEquivariantMaps.const hx₀ : BasedEquivariantMaps G Y y₀ X x₀)) =
      BasedEquivariantMaps.const hx₀' :=
  Subtype.ext <| ContinuousMap.ext fun _ => (meridian_apply hX hZ _ _ _).trans (hX.apply_left _)

/-- The suspension of a generalized loop `γ` of based `G`-maps by `κ : Iᴷ → Z`: at `t`, the map
`y ↦ sX (γ t y, κ s)`. -/
theorem extLoop_meridian_apply {N K : Type*} (κ : C(I^K, Z)) (hκ : ∀ s ∈ Cube.boundary K, κ s = z₀)
    (γ : EquivLoop G Y X y₀ x₀ N hx₀) (t : I^(N ⊕ K)) (y : Y) :
    (extLoop (meridian hX hZ) (meridian_basepoint hx₀' hX hZ) (meridian_const hx₀ hx₀' hX hZ) κ hκ γ
      t).1 y = sX ((γ fun i => t (Sum.inl i)).1 y, κ fun j => t (Sum.inr j)) :=
  meridian_apply hX hZ _ _ y

end Meridian

end Suspension

/-! ## Suspension of `π^{C₂}_{a,b}(S^{p,q})` -/

/-- TauCeti's cube map `I¹ → S¹`, read in `S^{1 + 0σ}`. -/
noncomputable abbrev circleCube : C(I^(Fin 1), RepSphere 1 0) := cubeRep 1

/-- The cube map `I¹ → S¹` sends the boundary to the base point. -/
theorem circleCube_boundary (s : I^(Fin 1)) (hs : s ∈ Cube.boundary (Fin 1)) :
    circleCube s = RepSphere.pt 1 0 :=
  (cubeRep_eq_pt_iff 1 s).2 hs

/-- The smash map `S^{p,q} × S¹ → S^{p+1,q}` (for `q ≤ p`). -/
noncomputable def trivSmash (p q : ℕ) (hq : q ≤ p) :
    C(RepSphere (p - q) q × RepSphere 1 0, RepSphere (p + 1 - q) q) :=
  (RepSphere.congr (by omega : p - q + 1 = p + 1 - q) (rfl : q + 0 = q)).toContinuousMap.comp
    (RepSphere.smash (p - q) q 1 0)

/-- `trivSmash` is a smash map of `C₂`-spaces. -/
theorem isSmash_trivSmash (p q : ℕ) (hq : q ≤ p) :
    IsSmash C₂ (RepSphere.pt (p - q) q) (RepSphere.pt 1 0) (RepSphere.pt (p + 1 - q) q)
      (trivSmash p q hq) :=
  (RepSphere.isSmash (p - q) q 1 0).trans _ (RepSphere.congr_pt _ _) (RepSphere.congr_smul _ _)

/-- The smash map `S^{p,q} × S^σ → S^{p+1,q+1}`. -/
noncomputable def signSmash (p q : ℕ) :
    C(RepSphere (p - q) q × RepSphere 0 1, RepSphere (p + 1 - (q + 1)) (q + 1)) :=
  (RepSphere.congr (by omega : p - q + 0 = p + 1 - (q + 1))
    (rfl : q + 1 = q + 1)).toContinuousMap.comp
    (RepSphere.smash (p - q) q 0 1)

/-- `signSmash` is a smash map of `C₂`-spaces. -/
theorem isSmash_signSmash (p q : ℕ) :
    IsSmash C₂ (RepSphere.pt (p - q) q) (RepSphere.pt 0 1) (RepSphere.pt (p + 1 - (q + 1)) (q + 1))
      (signSmash p q) :=
  (RepSphere.isSmash (p - q) q 0 1).trans _ (RepSphere.congr_pt _ _) (RepSphere.congr_smul _ _)

/-- **The trivial suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q})` (for `q ≤ p`,
`b ≤ a`): a generalized loop `γ` goes to `(t, s) ↦ [γ t, s]`, its exterior product with TauCeti's
cube map `I → S¹` along the meridians of `S^{p,q} ∧ S¹ = S^{p+1,q}`, the suspension coordinate
last. -/
noncomputable def c2Suspension (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) :
    C2Pi p q a b → C2Pi (p + 1) q (a + 1) b :=
  HomotopyGroup.congrEquiv (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b))) ∘
    extProd (meridian (isSmash_trivSmash p q hq) fun u z => RepSphere.smul_eq_self u z)
      (meridian_basepoint RepSphere.pt_mem_fixedPoints (isSmash_trivSmash p q hq) _)
      (meridian_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_trivSmash p q hq) _)
      circleCube circleCube_boundary

/-- For `a > b` the trivial suspension is a group homomorphism. -/
noncomputable def c2SuspensionHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero (a + 1 - b)] : C2Pi p q a b →* C2Pi (p + 1) q (a + 1) b :=
  (HomotopyGroup.congrMulEquiv
      (finSumFinEquiv.trans (finCongr (by omega : a - b + 1 = a + 1 - b)))).toMonoidHom.comp
    (extProdHom (meridian (isSmash_trivSmash p q hq) fun u z => RepSphere.smul_eq_self u z)
      (meridian_basepoint RepSphere.pt_mem_fixedPoints (isSmash_trivSmash p q hq) _)
      (meridian_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_trivSmash p q hq) _)
      circleCube circleCube_boundary)

/-- The homomorphism `c2SuspensionHom` has the trivial suspension `c2Suspension` as underlying
map. -/
theorem coe_c2SuspensionHom (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)]
    [NeZero (a + 1 - b)] : ⇑(c2SuspensionHom p q a b hq hb) = c2Suspension p q a b hq hb :=
  funext fun x ↦ by
    simp only [c2SuspensionHom, c2Suspension, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, coe_extHom, HomotopyGroup.congrMulEquiv_apply]

/-- **The sign suspension** `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1})`: smashing with
`id_{S^σ}`, `f ↦ f ∧ id : S^{bσ} ∧ S^σ → S^{p,q} ∧ S^σ`, on the mapping spaces (`smashRight_apply`),
with `S^{bσ} ∧ S^σ = S^{(b+1)σ}` and `S^{p,q} ∧ S^σ = S^{p+1,q+1}`. -/
noncomputable def c2SignSuspension (p q a b : ℕ) :
    C2Pi p q a b → C2Pi (p + 1) (q + 1) (a + 1) (b + 1) :=
  HomotopyGroup.congrEquiv (finCongr (by omega : a - b = a + 1 - (b + 1))) ∘
    HomotopyGroup.map (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))
      (smashRight_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))

/-- For `a > b` the sign suspension is a group homomorphism. -/
noncomputable def c2SignSuspensionHom (p q a b : ℕ) [NeZero (a - b)] [NeZero (a + 1 - (b + 1))] :
    C2Pi p q a b →* C2Pi (p + 1) (q + 1) (a + 1) (b + 1) :=
  (HomotopyGroup.congrMulEquiv (finCongr (by omega : a - b = a + 1 - (b + 1)))).toMonoidHom.comp
    (HomotopyGroup.mapHom (smashRight (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1))
      (smashRight_const RepSphere.pt_mem_fixedPoints RepSphere.pt_mem_fixedPoints
        (isSmash_signSmash p q) (RepSphere.isSmash 0 b 0 1)))

/-- The homomorphism `c2SignSuspensionHom` has the sign suspension `c2SignSuspension` as
underlying map. -/
theorem coe_c2SignSuspensionHom (p q a b : ℕ) [NeZero (a - b)] [NeZero (a + 1 - (b + 1))] :
    ⇑(c2SignSuspensionHom p q a b) = c2SignSuspension p q a b :=
  funext fun x ↦ by
    simp only [c2SignSuspensionHom, c2SignSuspension, MonoidHom.coe_comp,
      MulEquiv.coe_toMonoidHom, Function.comp_apply, HomotopyGroup.coe_mapHom,
      HomotopyGroup.congrMulEquiv_apply]

end AtlasOfSpheres
