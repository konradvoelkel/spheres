module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantRationalSteps
public import AtlasOfSpheres.Theory.Equivariant.EquivariantDegreeRow

/-!
# The sign of the generator of $`C_2` on the homotopy of representation spheres

The generator of $`C_2` acts on $`\pi_p(S^{p,q}) \cong \mathbb{Z}` by $`(-1)^q`
(`AtlasOfSpheres.map_tauMap_repSphere`) and on $`\pi_{p-c}(\Omega^{c\sigma}S^{p,q})` by
$`(-1)^{c+q}` (`AtlasOfSpheres.tauInverts_repSphere`).

*Proof.* On $`\pi_*(\Omega^{c\sigma}X) = \pi_{*+c}(X)` the generator acts by its action on $`X` and
the reversal of the $`c` loop coordinates (`AtlasOfSpheres.conjSpherePi_tauMap`), for every $`X`.
For $`c = q` the identity of $`S^{p,q}` gives a class of $`\pi_{p-q}(\Omega^{q\sigma}S^{p,q})` that
is fixed, because it comes from $`C_2`-maps, and has infinite order. So the action on
$`\pi_p(S^{p,q}) \cong \mathbb{Z}` times $`(-1)^q` fixes an element of infinite order.

## Main definitions

* `AtlasOfSpheres.conjSpherePi`: $`\pi_M(\Omega^{c\sigma}X) \cong \pi_{M+c}(X)`.
* `AtlasOfSpheres.repSpherePi`: $`\pi_K(S^{p,q}) \cong \pi_k(S^p)` for $`k` the number of elements
  of `K`.

*Generality.* `conjSpherePi_tauMap` holds for every $`C_2`-space. The sign for the sphere is only
needed, and only true as stated, in the degree $`p`.

No source was read for this file.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

section Sign

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ) {M : Type*} [DecidableEq M] [Nonempty M]

local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)

variable (M) in
/-- `π_M(Ω^{cσ} X) ≅ π_{M + c}(X)`. -/
def conjSpherePi : HomotopyGroup M (ConjMaps hS hx₀) (ConjMaps.const hS hx₀) ≃*
    HomotopyGroup (M ⊕ Fin c) X x₀ :=
  (HomotopyGroup.homeomorphMulEquivOfEq (N := M) (conjSphereHomeomorph hx₀ c)
    (conjSphereHomeomorph_const hx₀ c)).trans HomotopyGroup.loopSpaceMulEquiv

/-- The generator of `C₂` on `π_M(Ω^{cσ} X)`. -/
theorem conjSpherePi_tauMap
    (z : HomotopyGroup M (ConjMaps hS hx₀) (ConjMaps.const hS hx₀)) :
    conjSpherePi hx₀ c M (HomotopyGroup.map (tauMap (ConjMaps hS hx₀))
      (ConjMaps.const_mem_fixedPoints hS hx₀ (-1)) z) =
      HomotopyGroup.map (tauMap X) (hx₀ (-1)) (conjSpherePi hx₀ c M z) ^ ((-1 : ℤ) ^ c) := by
  let e := HomotopyGroup.homeomorphMulEquivOfEq (N := M) (conjSphereHomeomorph hx₀ c)
    (conjSphereHomeomorph_const hx₀ c)
  have key : conjSpherePi hx₀ c M (HomotopyGroup.map (tauMap (ConjMaps hS hx₀))
      (ConjMaps.const_mem_fixedPoints hS hx₀ (-1)) z) =
      HomotopyGroup.map (tauMap X) (hx₀ (-1)) (HomotopyGroup.loopSpaceMulEquiv
        (HomotopyGroup.map (GenLoop.flipOn Finset.univ) (GenLoop.flipOn_const _) (e z))) := by
    induction z using Quotient.inductionOn with | h ζ => ?_
    refine (HomotopyGroup.loopSpaceMulEquiv_mk _).trans ?_
    refine Eq.trans ?_ (congrArg (HomotopyGroup.map (tauMap X) (hx₀ (-1)))
      (HomotopyGroup.loopSpaceMulEquiv_mk _)).symm
    refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
    erw [GenLoop.map_apply, GenLoop.genLoopGenLoopEquiv_apply, GenLoop.map_apply,
      GenLoop.map_apply, GenLoop.genLoopGenLoopEquiv_apply, GenLoop.map_apply, GenLoop.map_apply]
    change ((-1 : C₂) • ζ fun i ↦ w (Sum.inl i)).map (repCube c fun i ↦ w (Sum.inr i)) =
      (-1 : C₂) • (GenLoop.flipOn Finset.univ (conjSphereHomeomorph hx₀ c
        (ζ fun i ↦ w (Sum.inl i)))) fun i ↦ w (Sum.inr i)
    rw [ConjMaps.smul_apply, Int.units_inv_eq_self, ← repCube_symm, GenLoop.flipOn_apply]
    refine congrArg _ (congrArg _ (congrArg _ (funext fun i ↦ ?_)))
    rw [GenLoop.flipCube_apply, ite_eq_left (Finset.mem_univ i)]
  rw [key, HomotopyGroup.map_flipOn, Finset.card_univ, Fintype.card_fin, map_zpow]
  exact map_zpow (HomotopyGroup.mapHom (tauMap X) (hx₀ (-1))) _ _

end Sign

section Sphere

variable (p q : ℕ) (hq : q ≤ p)

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - q) q ∈ fixedPoints C₂ (RepSphere (p - q) q))

/-- `π_K(S^{p,q}) ≅ π_k(Sᵖ)` for an index type `K` with `k` elements. -/
def repSpherePi (K : Type*) [Fintype K] [DecidableEq K] [Nonempty K] (k : ℕ) [NeZero k]
    (hk : Fintype.card K = k) :
    HomotopyGroup K (RepSphere (p - q) q) (pt (p - q) q) ≃* SpherePi p k :=
  (HomotopyGroup.congrMulEquiv (Fintype.equivFinOfCardEq hk)).trans
    (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph p q hq)
      (c2UnderlyingHomeomorph_pt p q hq))

/-- The inclusion of the based `C₂`-maps into the based maps. -/
def signMapsIncl (b : ℕ) : C(SignMaps (RepSphere (p - q) q) (pt (p - q) q) b,
    ConjMaps (pt_mem_fixedPoints (m := 0) (n := b)) hX) :=
  ⟨fun f ↦ ⟨f.1, f.2.1⟩, continuous_subtypeVal.subtype_mk _⟩

/-- The classes of based `C₂`-maps are fixed by the generator of `C₂`. -/
lemma map_tauMap_signMapsIncl (b : ℕ) {M : Type*}
    (a : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) (RepSphere (p - q) q)
      (pt (p - q) q) M hX) :
    HomotopyGroup.map (tauMap (ConjMaps (pt_mem_fixedPoints (m := 0) (n := b)) hX))
      (ConjMaps.const_mem_fixedPoints (pt_mem_fixedPoints (m := 0) (n := b)) hX (-1))
      (HomotopyGroup.map (signMapsIncl p q b) rfl a) =
      HomotopyGroup.map (signMapsIncl p q b) rfl a := by
  induction a using Quotient.inductionOn with | h α => ?_
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  erw [GenLoop.map_apply, GenLoop.map_apply]
  refine ConjMaps.ext fun z ↦ ?_
  change (-1 : C₂) • (α w).1 ((-1 : C₂)⁻¹ • z) = (α w).1 z
  rw [← (α w).2.2, smul_inv_smul]

/-- The class of the inclusion of `C₂`-maps is the underlying class. -/
lemma conjSpherePi_signMapsIncl (b : ℕ) {M : Type*} [DecidableEq M] [Nonempty M]
    (a : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) (RepSphere (p - q) q)
      (pt (p - q) q) M hX) :
    conjSpherePi hX b M (HomotopyGroup.map (signMapsIncl p q b) rfl a) =
      underlying (repCube b) (repCube_boundary b) a := by
  induction a using Quotient.inductionOn with | h α => ?_
  refine (HomotopyGroup.loopSpaceMulEquiv_mk _).trans ?_
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  erw [GenLoop.genLoopGenLoopEquiv_apply, GenLoop.map_apply, GenLoop.map_apply,
    underlyingLoop_apply]

/-- An endomorphism of a rational line without torsion that acts on one element of infinite order
by a power acts on all elements by this power. -/
lemma map_eq_zpow_of_rationalLine {A : Type*} [CommGroup A] (e : Additive A ≃+ ℤ) (f : A →* A)
    {a : A} (ha : ¬ IsOfFinOrder a) {k : ℤ} (hf : f a = a ^ k) (x : A) : f x = x ^ k := by
  let g : Additive A →+ Additive A := f.toAdditive
  have hg (y : Additive A) : g y = e (g (e.symm 1)) • y := by
    apply e.injective
    have : y = e y • e.symm 1 := by
      rw [← map_zsmul, smul_eq_mul, mul_one, e.symm_apply_apply]
    conv_lhs => rw [this]
    rw [map_zsmul, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h1 : e (g (e.symm 1)) • e (Additive.ofMul a) = k • e (Additive.ofMul a) := by
    rw [← map_zsmul, ← hg, ← map_zsmul]
    exact congrArg e (congrArg Additive.ofMul hf)
  have h0 : e (Additive.ofMul a) ≠ 0 := fun h ↦ ha (by
    have : a = 1 := congrArg Additive.toMul ((map_eq_zero_iff e e.injective).1 h)
    rw [this]; exact .one)
  have h2 : e (g (e.symm 1)) = k := mul_right_cancel₀ h0 h1
  have := hg (Additive.ofMul x)
  rw [h2] at this
  exact congrArg Additive.toMul this

include hq in
/-- The generator of `C₂` on `π_p(S^{p,q})`, for one index type. -/
theorem map_tauMap_repSphere_aux [NeZero (p - q)]
    (hp : 2 ≤ p)
    (u : HomotopyGroup (Fin (p - q) ⊕ Fin q) (RepSphere (p - q) q) (pt (p - q) q)) :
    HomotopyGroup.map (tauMap (RepSphere (p - q) q)) (hX (-1)) u = u ^ ((-1 : ℤ) ^ q) := by
  have hp0 : NeZero p := ⟨by omega⟩
  let a : C2Pi p q p q := ⟦idLoop p q⟧
  let v := underlying (repCube q) (repCube_boundary q) a
  have hv : ¬ IsOfFinOrder v := fun h ↦ by
    have h1 := c2UnderlyingHom_idLoop_orderOf p q hq
    refine orderOf_eq_zero_iff.1 h1 ?_
    exact MonoidHom.isOfFinOrder ((HomotopyGroup.homeomorphMulEquivOfEq
      (c2UnderlyingHomeomorph p q hq) (c2UnderlyingHomeomorph_pt p q hq)).toMonoidHom.comp
      (HomotopyGroup.congrMulEquiv (c2UnderlyingIndex p q hq)).toMonoidHom) h
  have h1 := conjSpherePi_tauMap hX q (HomotopyGroup.map (signMapsIncl p q q) rfl a)
  rw [map_tauMap_signMapsIncl] at h1
  have h0 := conjSpherePi_signMapsIncl p q q a
  have h2 : HomotopyGroup.map (tauMap (RepSphere (p - q) q)) (hX (-1)) v =
      v ^ ((-1 : ℤ) ^ q) := by
    rw [h0] at h1
    have h3 := congrArg (· ^ ((-1 : ℤ) ^ q)) h1
    simp only [← zpow_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, zpow_one] at h3
    exact h3.symm.trans (congrArg (· ^ ((-1 : ℤ) ^ q)) h0)
  obtain ⟨e⟩ := spherePi_self' p hp
  let e' := repSpherePi p q hq (Fin (p - q) ⊕ Fin q) p (by simp; omega)
  have : Nontrivial (Fin (p - q) ⊕ Fin q) := Fintype.one_lt_card_iff_nontrivial.1 (by simp; omega)
  exact map_eq_zpow_of_rationalLine (e'.toAdditive.trans e)
    (HomotopyGroup.mapHom (tauMap (RepSphere (p - q) q)) (hX (-1))) hv h2 u

include hq in
/-- *The generator of `C₂` acts on `π_p(S^{p,q})` by the sign* $`(-1)^q`. -/
theorem map_tauMap_repSphere [NeZero (p - q)] (hp : 2 ≤ p) {K : Type*} [Fintype K] [DecidableEq K]
    [Nonempty K] (hK : Fintype.card K = p)
    (u : HomotopyGroup K (RepSphere (p - q) q) (pt (p - q) q)) :
    HomotopyGroup.map (tauMap (RepSphere (p - q) q)) (hX (-1)) u = u ^ ((-1 : ℤ) ^ q) := by
  let e : K ≃ Fin (p - q) ⊕ Fin q := Fintype.equivOfCardEq (by simp; omega)
  apply (HomotopyGroup.congrMulEquiv e).injective
  rw [map_zpow, ← map_tauMap_repSphere_aux p q hq hp]
  induction u using Quotient.inductionOn with | h γ => ?_
  erw [HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.map_mk,
    HomotopyGroup.congrEquiv_mk, HomotopyGroup.congrEquiv_mk, HomotopyGroup.map_mk]
  refine congrArg _ (GenLoop.ext _ _ fun w ↦ ?_)
  erw [GenLoop.map_apply, GenLoop.congr_apply, GenLoop.congr_apply, GenLoop.map_apply]
  rfl

include hq in
/-- The sign of the generator of `C₂` on `π_M(Ω^{cσ} S^{p,q})` in the degree of the sphere. -/
theorem tauInverts_repSphere [NeZero (p - q)] (hp : 2 ≤ p) (c : ℕ) {M : Type*} [Fintype M]
    [DecidableEq M] [Nonempty M] (hM : Fintype.card M + c = p) (hc : Odd (c + q)) :
    TauInverts hX c M := fun z ↦ by
  apply (conjSpherePi hX c M).injective
  rw [conjSpherePi_tauMap, map_tauMap_repSphere p q hq hp (by simpa using hM), ← zpow_mul,
    ← pow_add, add_comm q c, hc.neg_one_pow, zpow_neg_one, map_inv]

end Sphere

end AtlasOfSpheres
