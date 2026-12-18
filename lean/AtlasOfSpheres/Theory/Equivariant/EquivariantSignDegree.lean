import AtlasOfSpheres.Theory.Equivariant.EquivariantStableFour

/-!
# The action of `-1` on `π_*(Ω^{cσ} X)` and the row of stem `0` in every weight

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `C₂` act trivially on `X` and write `Ω^{cσ} X = Map_*(S^{cσ}, X)` with the action by
conjugation (`ConjMaps`), and `M_b = Map_*(S^{bσ}, X)^{C₂}`.

## Main results

* `conjSphereHomeomorph`: `Ω^{cσ} X` is the space `Ω^c X` of `c`-fold loops, along the cube map
  `I^c → S^{cσ}`.
* `map_tauMap_conjSphere`: **the generator of `C₂` acts on `π_M(Ω^{cσ} X)` by `z ↦ z^{(-1)^c}`.**
  On loops it is the flip of all `c` coordinates of the cube, since `-1` on `S^{cσ}` is that flip
  on the cube (`repCube_symm`), and the flip of `c` loop coordinates is the `(-1)^c`-th power
  (`HomotopyGroup.map_flipOn`). In words that Lean does not have: `-1` has the degree `(-1)^c`
  on `S^{cσ}`.
* `signFiberMapHom_conjSphere`: **the kernel of the map from the fibre.** In the fibre sequence
  `Ω Ω^σ Ω^{cσ} X → Map_*(S^σ, Ω^σ Ω^{cσ} X)^{C₂} → (Ω^σ Ω^{cσ} X)^{C₂}`, whose three terms are
  `Ω^{2+c} X → M_{2+c} → M_{1+c}`: if `π_M(M_{1+c})` and `π_{M+1}(M_c)` are trivial, the first map
  is onto on `π_M` and its kernel are the `((-1)^c - 1)`-th powers. So it is injective for even
  `c`, and its kernel are the squares for odd `c`.
* `c2Pi_zero_self_of_even`, `c2Pi_zero_self_of_odd`: **`π^{C₂}_{p,b}(S^{p,0})` is `ℤ` for even
  `b ≥ 2` and `ℤ/2` for odd `b ≥ 3`**, for `p > b`.
* `c2StablePi_zero_of_even`, `c2StablePi_zero_of_odd`: **the stable stems `π^{C₂}_{0,w}` are `ℤ`
  for even `w ≥ 2` and `ℤ/2` for odd `w ≥ 3`.**
* `c2StablePi_zero_rat_of_even`, `c2StablePi_zero_rat_of_odd`: rationally they are `ℚ` for even
  `w ≥ 2` and `0` for odd `w ≥ 1`. These are the parts of positive weight of the atlas families
  `greenlees_quigley_rational_c2_stem_zero_even` and `greenlees_quigley_rational_c2_stem_zero_odd`;
  the families include the negative weights, which are not proved.

## The argument

`M_{2+c} = Map_*(S^σ, Ω^σ W)^{C₂}` for `W = Ω^{cσ} X` (the adjunction of
`EquivariantConjMaps.lean`, twice). For any `C₂`-space `W`, the boundary map of the fibre sequence
over `(Ω^σ W)^{C₂} = Map_*(S^σ, W)^{C₂}` is the inverse of the underlying map, and on the image of
`π_{N+1}(Ω W)` it is `Γ ↦ (Γ · (τ Γ)⁻¹)⁻¹` (`EquivariantLoopFixed.lean`). With `τ Γ = Γ^{(-1)^c}`
the boundary map is the `((-1)^c - 1)`-th power there. The image of `π_{N+1}(Ω W)` is everything
if `π_{N+1}(W^{C₂}) = π_{N+1}(M_c)` is trivial. For `X = Sᵖ` and the group `π^{C₂}_{p,b}`, both
groups that have to vanish are groups `π^{C₂}_{p-1,b'}(S^{p,0})`, which are trivial
(`c2FixedPoints_bijective`), and the fibre contributes `π_p(Sᵖ) ≅ ℤ`.

In the language of cells, which Lean does not have here: `S^{bσ}/C₂` is the suspension of the
real projective space of dimension `b - 1`, and its top cell is attached with degree
`1 + (-1)^{b-1}` to the cell below, up to the sign.

## Generality

The homeomorphism `conjSphereHomeomorph` is for any `C₂`-space `X` with a fixed base point and
any `c`. The action of `-1` on the homotopy groups and the statement on the fibre sequence need
a trivial action on `X`; they hold for any such `X`, any `c` and any finite index type. The
fibre sequence is the one of the model `Map_*(S^σ, Ω^σ Ω^{cσ} X)^{C₂}`; it is not compared with the
fibre sequence of the restriction `M_{2+c} → M_{1+c}` to the equator, only the three spaces are
(`signMapsAddTwoHomeomorph`, `signMapsAddOneHomeomorph`, `conjSphereHomeomorph`).
`signLoopHomeomorph` of `EquivariantConjMaps.lean` is the case `c = 1` of `conjSphereHomeomorph`,
and `map_tauMap_signLoop`, `signFiberMap_loopLoop_of_subsingleton` of `EquivariantLoopFixed.lean`
are the case `c = 1` of the statements here.

## References

No source was read for this file. The values `ℤ` and `ℤ/2` are the top cohomology groups of the
real projective spaces with integer coefficients.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

local notation "hpt" => pt_mem_fixedPoints (m := 0) (n := 1)

/-! ## Based maps out of `S^{cσ}` are `c`-fold loops -/

section ConjSphere

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ)

local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)

/-- **Based maps out of `S^{cσ}` are `c`-fold loops**, along the cube map `I^c → S^{cσ}`: a based
map `f` goes to `f ∘ repCube`, and a loop `γ` to the map `y ↦ sphereEval (y, γ)` that it induces on
the quotient of the cube by its boundary. -/
def conjSphereHomeomorph : ConjMaps hS hx₀ ≃ₜ Ω^ (Fin c) X x₀ where
  toFun f := ⟨f.map.comp (repCube c), fun s hs ↦ by
    change f.map (repCube c s) = x₀
    rw [repCube_boundary c s hs]; exact f.map_base⟩
  invFun := conjFamily _ hx₀ ⟨fun w : Ω^ (Fin c) X x₀ × RepSphere 0 c ↦ sphereEval c (w.2, w.1),
    (sphereEval c).continuous.comp continuous_swap⟩ fun γ ↦ sphereEval_pt γ
  left_inv f := ConjMaps.ext fun y ↦ by
    change sphereEval c (y, _) = f.map y
    by_cases hy : y = pt 0 c
    · rw [hy, sphereEval_pt, f.map_base]
    · obtain ⟨s, rfl⟩ := exists_repCube_eq c y hy
      exact sphereEval_repCube s _
  right_inv γ := Subtype.ext <| ContinuousMap.ext fun s ↦ sphereEval_repCube s γ
  continuous_toFun := Continuous.subtype_mk
    ((continuous_precomp (repCube c)).comp continuous_subtypeVal) _
  continuous_invFun := ContinuousMap.continuous _

/-- The loop of a based map on `S^{cσ}` is the map after the cube map. -/
lemma conjSphereHomeomorph_apply (f : ConjMaps hS hx₀) (s : Fin c → I) :
    conjSphereHomeomorph hx₀ c f s = f.map (repCube c s) := rfl

/-- The constant map on `S^{cσ}` is the constant loop. -/
lemma conjSphereHomeomorph_const :
    conjSphereHomeomorph hx₀ c (ConjMaps.const hS hx₀) = GenLoop.const := rfl

variable [ContinuousConstSMul C₂ X] (htriv : ∀ (g : C₂) (z : X), g • z = z) {M : Type*}

include htriv in
/-- **For a trivial action on `X`, the generator of `C₂` acts on `π_M(Ω^{cσ} X)` by
`z ↦ z^{(-1)^c}`.** (In words that Lean does not have: `-1` has the degree `(-1)^c` on `S^{cσ}`.)
Proof: the generator sends a based map `f` on `S^{cσ}` to
`y ↦ f(-y)`; the cube map turns the flip `s_i ↦ 1 - s_i` of all coordinates into `-1`
(`repCube_symm`), so on the loops `Ω^c X` the generator is the flip of all `c` coordinates, which
acts by the `(-1)^c`-th power (`HomotopyGroup.map_flipOn`). -/
theorem map_tauMap_conjSphere [DecidableEq M] [Nonempty M]
    (z : HomotopyGroup M (ConjMaps hS hx₀) (ConjMaps.const hS hx₀)) :
    HomotopyGroup.map (tauMap (ConjMaps hS hx₀)) (ConjMaps.const_mem_fixedPoints hS hx₀ (-1)) z =
      z ^ ((-1 : ℤ) ^ c) := by
  let e := HomotopyGroup.homeomorphMulEquivOfEq (N := M) (conjSphereHomeomorph hx₀ c)
    (conjSphereHomeomorph_const hx₀ c)
  have key : e (HomotopyGroup.map (tauMap (ConjMaps hS hx₀))
        (ConjMaps.const_mem_fixedPoints hS hx₀ (-1)) z) =
      HomotopyGroup.map (GenLoop.flipOn Finset.univ) (GenLoop.flipOn_const _) (e z) := by
    induction z using Quotient.inductionOn with | h ζ => ?_
    change (⟦_⟧ : HomotopyGroup M (Ω^ (Fin c) X x₀) GenLoop.const) = ⟦_⟧
    refine congrArg _ (GenLoop.ext _ _ fun w ↦ GenLoop.ext _ _ fun s ↦ ?_)
    change ((-1 : C₂) • ζ w).map (repCube c s) =
      (ζ w).map (repCube c (GenLoop.flipCube Finset.univ s))
    rw [ConjMaps.smul_apply, htriv, Int.units_inv_eq_self, ← repCube_symm]
    exact congrArg _ (congrArg _ (funext fun i ↦ by
      rw [GenLoop.flipCube_apply, ite_eq_left (Finset.mem_univ i)]))
  apply e.injective
  rw [map_zpow, key, HomotopyGroup.map_flipOn, Finset.card_univ, Fintype.card_fin]

end ConjSphere

/-! ## The fibre sequence of `M_{2+c}` -/

section Tower

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ)

local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "W" => ConjMaps hS hx₀
local notation "cW" => ConjMaps.const hS hx₀
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hx₀
local notation "L" => ConjMaps hpt hW
local notation "cL" => ConjMaps.const hpt hW
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt hW

/-- **The based `C₂`-maps `S^{(2+c)σ} → X` are the based `C₂`-maps `S^σ → Ω^σ Ω^{cσ} X`**: the
adjunction for `S^σ ∧ S^σ = S^{2σ}` and then for `S^{2σ} ∧ S^{cσ} = S^{(2+c)σ}`. -/
def signMapsAddTwoHomeomorph : SignMaps L cL 1 ≃ₜ SignMaps X x₀ (2 + c) :=
  (signConjHomeomorph hpt hW (isSmash 0 1 0 1)).trans
    (signConjHomeomorph hS hx₀ (isSmash 0 2 0 c))

/-- The constant map goes to the constant map. -/
lemma signMapsAddTwoHomeomorph_const :
    signMapsAddTwoHomeomorph hx₀ c (BasedEquivariantMaps.const hL) =
      BasedEquivariantMaps.const hx₀ :=
  (congrArg (signConjHomeomorph hS hx₀ (isSmash 0 2 0 c))
    (signConjHomeomorph_const hW hpt (isSmash 0 1 0 1))).trans
    (signConjHomeomorph_const hx₀ hS (isSmash 0 2 0 c))

/-- **The fixed points of `Ω^σ Ω^{cσ} X` are the based `C₂`-maps `S^{(1+c)σ} → X`**: they are the
based `C₂`-maps `S^σ → Ω^{cσ} X` (`conjSouthHomeomorph`), and `S^σ ∧ S^{cσ} = S^{(1+c)σ}`. -/
def signMapsAddOneHomeomorph : SignMaps L cL 0 ≃ₜ SignMaps X x₀ (1 + c) :=
  (conjSouthHomeomorph hpt hW).trans (signConjHomeomorph hS hx₀ (isSmash 0 1 0 c))

/-- The constant map goes to the constant map. -/
lemma signMapsAddOneHomeomorph_const :
    signMapsAddOneHomeomorph hx₀ c (BasedEquivariantMaps.const hL) =
      BasedEquivariantMaps.const hx₀ :=
  (congrArg (signConjHomeomorph hS hx₀ (isSmash 0 1 0 c)) (conjSouthHomeomorph_const hpt hW)).trans
    (signConjHomeomorph_const hx₀ hS (isSmash 0 1 0 c))

variable (htriv : ∀ (g : C₂) (z : X), g • z = z) {M : Type*}

include htriv in
/-- **The map `π_{M+2+c}(X) → π_M(M_{2+c})` from the fibre is onto, and its kernel are the
`((-1)^c - 1)`-th powers**, if `C₂` acts trivially on `X` and `π_M(M_{1+c})` and `π_{M+1}(M_c)` are
trivial. The map is `π_M(Ω Ω^σ Ω^{cσ} X) → π_M(Map_*(S^σ, Ω^σ Ω^{cσ} X)^{C₂})`. (In words that
Lean does not have: the top cell of `S^{(2+c)σ}/C₂` is attached with a degree that is `0` for even
`c` and `±2` for odd `c`; the powers above are the multiples of `-(1 + (-1)^{c+1})`.)
Proof: the next term of the exact sequence is `π_M` of the fixed points of `Ω^σ Ω^{cσ} X`, which
are `M_{1+c}`, so the map is onto. For the kernel, `signFiberMapHom_eq_one_iff_of_tau` applies to
`W = Ω^{cσ} X`: the generator acts on `π_*(W)` by the `(-1)^c`-th power
(`map_tauMap_conjSphere`), and `π_{M+1}(Ω W) → π_{M+1}(Map_*(S^σ, W)^{C₂})` is onto because the
next term is `π_{M+1}` of the fixed points of `W`, which are `M_c`. -/
theorem signFiberMapHom_conjSphere [Finite M] [DecidableEq M] [Nonempty M]
    [Subsingleton (HomotopyGroup M (SignMaps X x₀ (1 + c)) (BasedEquivariantMaps.const hx₀))]
    [Subsingleton (HomotopyGroup (Option M) (SignMaps X x₀ c) (BasedEquivariantMaps.const hx₀))] :
    Function.Surjective (signFiberMapHom (N := M) hL 0) ∧
      ∀ h, signFiberMapHom (N := M) hL 0 h = 1 ↔ ∃ k, h = k ^ ((-1 : ℤ) ^ c - 1) := by
  have h1 : Subsingleton (HomotopyGroup M (SignMaps L cL 0) (BasedEquivariantMaps.const hL)) :=
    (HomotopyGroup.homeomorphEquivOfEq (signMapsAddOneHomeomorph hx₀ c)
      (signMapsAddOneHomeomorph_const hx₀ c)).subsingleton
  have h0 : Subsingleton (HomotopyGroup (Option M) (SignMaps W cW 0)
      (BasedEquivariantMaps.const hW)) :=
    (HomotopyGroup.homeomorphEquivOfEq (conjSouthHomeomorph hS hx₀)
      (conjSouthHomeomorph_const hS hx₀)).subsingleton
  refine ⟨fun y ↦ (mem_range_signFiberMap_iff hL 0 (a := y)).2 (Subsingleton.elim
    (α := HomotopyGroup M (SignMaps L cL 0) (BasedEquivariantMaps.const hL)) _ _), fun h ↦ ?_⟩
  exact signFiberMapHom_eq_one_iff_of_tau hW _ (fun z ↦ map_tauMap_conjSphere hx₀ c htriv z)
    (fun y ↦ (mem_range_signFiberMap_iff hW 0 (a := y)).2 (Subsingleton.elim
      (α := HomotopyGroup (Option M) (SignMaps W cW 0) (BasedEquivariantMaps.const hW)) _ _)) h

end Tower

/-! ## The spheres with trivial action -/

section Sphere

variable (p c : ℕ) {M : Type} [Fintype M]

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - 0) 0 ∈ fixedPoints C₂ (RepSphere (p - 0) 0))
local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hX
local notation "L" => ConjMaps hpt hW
local notation "cL" => ConjMaps.const hpt hW
local notation "hL" => ConjMaps.const_mem_fixedPoints hpt hW

variable (M) in
/-- **`π_M(Map_*(S^{bσ}, Sᵖ)^{C₂})` is trivial for an index type `M` with fewer than `p - b`
elements**: the form of `c2_unstable_vanishing` for a trivial action and any index type. Proof:
the fixed-point map to `π_{|M|}(Sᵖ) = 0` is bijective in this range. -/
lemma subsingleton_signMaps_of_lt (b : ℕ) (h : Fintype.card M + b < p) :
    Subsingleton (HomotopyGroup M (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) b)
      (BasedEquivariantMaps.const hX)) := by
  have := subsingleton_spherePi_of_lt (n := p - 0) (i := Fintype.card M + b - b) (by omega)
  have h' : Subsingleton (C2Pi p 0 (Fintype.card M + b) b) :=
    (c2FixedPoints_bijective (p := p) (q := 0) (a := Fintype.card M + b) (b := b)
      (Nat.zero_le _) (by omega) (.inr h)).1.subsingleton
  exact (HomotopyGroup.congrEquiv (Fintype.equivFinOfCardEq
    (by omega : Fintype.card M = Fintype.card M + b - b))).subsingleton

variable [DecidableEq M] [Nonempty M]

variable (M) in
/-- `π_M(Ω Ω^σ Ω^{cσ} Sᵖ) ≅ π_k(Sᵖ)` for an index type `M` with `k - (2 + c)` elements: the two
loop-space shifts, `Ω^{cσ} Sᵖ = Ω^c Sᵖ` and the exponential law. -/
def trivLoopLoopConjMulEquiv (k : ℕ) [NeZero k] (hk : Fintype.card M + (2 + c) = k) :
    HomotopyGroup M (Ω^ (Fin (0 + 1)) L cL) GenLoop.const ≃* SpherePi p k :=
  (loopLoopMulEquiv (N := M) hW).trans
    ((HomotopyGroup.homeomorphMulEquivOfEq (conjSphereHomeomorph hX c)
      (conjSphereHomeomorph_const hX c)).trans
      (trivLoopMulEquiv p ((M ⊕ Fin (0 + 1)) ⊕ Fin 1) c k (by simp; omega)))

/-- **`π_M(Map_*(S^{(2+c)σ}, Sᵖ)^{C₂}) ≅ ℤ` for even `c`** and an index type `M` with
`p - (2 + c) ≥ 1` elements. Proof: by `signFiberMapHom_conjSphere` the map from
`π_M(Ω^{2+c} Sᵖ) = π_p(Sᵖ) ≅ ℤ` is onto, and its kernel are the `0`-th powers, so it is
bijective; the two groups that have to vanish are `π^{C₂}_{p-1,1+c}(S^{p,0})` and
`π^{C₂}_{p-1,c}(S^{p,0})`. -/
theorem nonempty_addEquiv_signMaps_add_two_of_even (hc : Even c)
    (hM : Fintype.card M + (2 + c) = p) :
    Nonempty (Additive (HomotopyGroup M (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) (2 + c))
      (BasedEquivariantMaps.const hX)) ≃+ ℤ) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  have : NeZero p := ⟨by have := Fintype.card_pos (α := M); omega⟩
  have := subsingleton_signMaps_of_lt p M (1 + c) (by omega)
  have := subsingleton_signMaps_of_lt p (Option M) c (by rw [Fintype.card_option]; omega)
  obtain ⟨hsurj, hker⟩ := signFiberMapHom_conjSphere hX c htriv (M := M)
  have hinj : Function.Injective (signFiberMapHom (N := M) hL 0) :=
    (injective_iff_map_eq_one _).2 fun h hh ↦ by
      obtain ⟨k, rfl⟩ := (hker h).1 hh
      rw [hc.neg_one_pow, sub_self, zpow_zero]
  obtain ⟨e⟩ := spherePi_self' p (by have := Fintype.card_pos (α := M); omega)
  exact ⟨((((HomotopyGroup.homeomorphMulEquivOfEq (signMapsAddTwoHomeomorph hX c)
    (signMapsAddTwoHomeomorph_const hX c)).symm.trans
      (MulEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm).trans
        (trivLoopLoopConjMulEquiv p c M p hM)).toAdditive).trans e⟩

/-- **`π_M(Map_*(S^{(2+c)σ}, Sᵖ)^{C₂}) ≅ ℤ/2` for odd `c`** and an index type `M` with
`p - (2 + c) ≥ 1` elements. Proof: by `signFiberMapHom_conjSphere` the map from
`π_M(Ω^{2+c} Sᵖ) = π_p(Sᵖ) ≅ ℤ` is onto, and its kernel are the `(-2)`-th powers, that is the
squares; the quotient of `ℤ` by the doubles is `ℤ/2`. -/
theorem nonempty_addEquiv_signMaps_add_two_of_odd (hc : Odd c)
    (hM : Fintype.card M + (2 + c) = p) :
    Nonempty (Additive (HomotopyGroup M (SignMaps (RepSphere (p - 0) 0) (pt (p - 0) 0) (2 + c))
      (BasedEquivariantMaps.const hX)) ≃+ ZMod 2) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  have : NeZero p := ⟨by have := Fintype.card_pos (α := M); omega⟩
  have := subsingleton_signMaps_of_lt p M (1 + c) (by omega)
  have := subsingleton_signMaps_of_lt p (Option M) c (by rw [Fintype.card_option]; omega)
  obtain ⟨hsurj, hker⟩ := signFiberMapHom_conjSphere hX c htriv (M := M)
  have hk (g) : signFiberMapHom (N := M) hL 0 g = 1 ↔ ∃ h, g = h * h := by
    rw [hker, hc.neg_one_pow]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k⁻¹, by rw [show ((-1 : ℤ) - 1) = -2 from rfl, zpow_neg, zpow_two, mul_inv_rev]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h⁻¹, by
        rw [show ((-1 : ℤ) - 1) = -2 from rfl, zpow_neg, zpow_two, mul_inv_rev, inv_inv]⟩
  obtain ⟨e⟩ := spherePi_self' p (by have := Fintype.card_pos (α := M); omega)
  obtain ⟨e2⟩ := nonempty_addEquiv_zmod_two_of_ker _ hsurj hk
    ((trivLoopLoopConjMulEquiv p c M p hM).toAdditive.trans e)
  exact ⟨(HomotopyGroup.homeomorphMulEquivOfEq (signMapsAddTwoHomeomorph hX c)
    (signMapsAddTwoHomeomorph_const hX c)).symm.toAdditive.trans e2⟩

/-- **`π^{C₂}_{p,b}(S^{p,0}) ≅ ℤ` for even `b ≥ 2` and `p > b`.** -/
theorem c2Pi_zero_self_of_even (b : ℕ) (hb : 2 ≤ b) (he : Even b) (hp : b < p) [NeZero (p - b)] :
    Nonempty (Additive (C2Pi p 0 p b) ≃+ ℤ) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 + c := ⟨b - 2, by omega⟩
  exact nonempty_addEquiv_signMaps_add_two_of_even p c (M := Fin (p - (2 + c)))
    ((Nat.even_add.1 he).1 even_two) (by simp; omega)

/-- **`π^{C₂}_{p,b}(S^{p,0}) ≅ ℤ/2` for odd `b ≥ 3` and `p > b`.** -/
theorem c2Pi_zero_self_of_odd (b : ℕ) (hb : 3 ≤ b) (ho : Odd b) (hp : b < p) [NeZero (p - b)] :
    Nonempty (Additive (C2Pi p 0 p b) ≃+ ZMod 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = 2 + c := ⟨b - 2, by omega⟩
  exact nonempty_addEquiv_signMaps_add_two_of_odd p c (M := Fin (p - (2 + c)))
    (by rcases Nat.even_or_odd c with h | h
        · exact absurd (even_two.add h) (Nat.not_even_iff_odd.2 ho)
        · exact h) (by simp; omega)

end Sphere

/-! ## The stable stems of stem `0` and positive weight -/

/-- **`π^{C₂}_{0,w} ≅ ℤ` for even `w ≥ 2`.** Proof: `π^{C₂}_{w+1,w}(S^{w+1,0})` is in the stable
range. -/
theorem c2StablePi_zero_of_even (w : ℕ) (hw : 2 ≤ w) (he : Even w) :
    Nonempty (C2StablePi 0 w ≃+ ℤ) := by
  have : NeZero (w + 1 - w) := ⟨by omega⟩
  obtain ⟨e⟩ := c2Pi_zero_self_of_even (w + 1) w hw he (by omega)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := w + 1) (q := 0) (a := w + 1) (b := w) (s := 0)
    (w := w) (Nat.zero_le _) (by omega) (by simp) (by simp) ⟨by omega, by omega, by omega⟩
  exact ⟨e'.symm.trans e⟩

/-- **`π^{C₂}_{0,w} ≅ ℤ/2` for odd `w ≥ 3`.** Proof: `π^{C₂}_{w+1,w}(S^{w+1,0})` is in the stable
range. -/
theorem c2StablePi_zero_of_odd (w : ℕ) (hw : 3 ≤ w) (ho : Odd w) :
    Nonempty (C2StablePi 0 w ≃+ ZMod 2) := by
  have : NeZero (w + 1 - w) := ⟨by omega⟩
  obtain ⟨e⟩ := c2Pi_zero_self_of_odd (w + 1) w hw ho (by omega)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := w + 1) (q := 0) (a := w + 1) (b := w) (s := 0)
    (w := w) (Nat.zero_le _) (by omega) (by simp) (by simp) ⟨by omega, by omega, by omega⟩
  exact ⟨e'.symm.trans e⟩

/-! ## Rationally -/

/-- A group in which every element is killed by `2` vanishes rationally: `a ⊗ q = 2a ⊗ q/2`. -/
lemma subsingleton_tensorProduct_rat_of_add_self {A : Type*} [AddCommGroup A]
    (h : ∀ a : A, a + a = 0) : Subsingleton (TensorProduct ℤ A ℚ) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  refine TensorProduct.inductionOn x (fun a q ↦ ?_) fun x y hx hy ↦ by rw [hx, hy, add_zero]
  have hq : a ⊗ₜ[ℤ] q = (a + a) ⊗ₜ[ℤ] (q / 2) := by
    rw [TensorProduct.add_tmul, ← TensorProduct.tmul_add, add_halves]
  rw [hq, h, TensorProduct.zero_tmul]

/-- **Rationally `π^{C₂}_{0,w}` is `ℚ` for even `w ≥ 2`**: the part of positive weight of the
atlas family `greenlees_quigley_rational_c2_stem_zero_even`. -/
theorem c2StablePi_zero_rat_of_even (w : ℕ) (hw : 2 ≤ w) (he : Even w) :
    Nonempty (TensorProduct ℤ (C2StablePi 0 w) ℚ ≃+ ℚ) := by
  obtain ⟨e⟩ := c2StablePi_zero_of_even w hw he
  exact ⟨((TensorProduct.congr e.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).trans
    (TensorProduct.lid ℤ ℚ)).toAddEquiv⟩

/-- **Rationally `π^{C₂}_{0,w}` vanishes for odd `w ≥ 1`**: the part of positive weight of the
atlas family `greenlees_quigley_rational_c2_stem_zero_odd`. Proof: the group is trivial for
`w = 1` and `ℤ/2` for `w ≥ 3`, so `2` kills it. -/
theorem c2StablePi_zero_rat_of_odd (w : ℕ) (ho : Odd w) :
    Nonempty (TensorProduct ℤ (C2StablePi 0 w) ℚ ≃+ Unit) := by
  have h2 : ∀ a : C2StablePi 0 w, a + a = 0 := by
    rcases Nat.lt_or_ge w 3 with h | h
    · obtain rfl : w = 1 := by
        rcases ho with ⟨k, rfl⟩
        omega
      obtain ⟨e⟩ := c2StablePi_zero_one
      exact fun a ↦ e.injective (Subsingleton.elim _ _)
    · obtain ⟨e⟩ := c2StablePi_zero_of_odd w h ho
      exact fun a ↦ e.injective (by rw [map_add, map_zero]; exact CharTwo.add_self_eq_zero _)
  have := subsingleton_tensorProduct_rat_of_add_self h2
  exact ⟨addEquivUnitOfSubsingleton _⟩

end AtlasOfSpheres
