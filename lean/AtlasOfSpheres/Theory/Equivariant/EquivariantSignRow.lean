import AtlasOfSpheres.Theory.Equivariant.EquivariantSignCircle
import AtlasOfSpheres.Theory.Equivariant.EquivariantRange

/-!
# The row `π^{C₂}_{p,1}(S^{p,1}) ≅ ℤ × ℤ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main results

* `c2Underlying_smul`: on the underlying sphere of `S^{p,1}` the generator of `C₂` is the
  reflection `flipFirst` in one coordinate, of determinant `-1` (`det_flipFirst`).
* `c2UnderlyingHom_signFiberMap`: **the underlying class of the image of `γ ∈ π_p(Sᵖ)` under the
  inclusion of the fibre `π_{p-1}(Ω S^{p,1}) → π^{C₂}_{p,1}(S^{p,1})` is the square of `γ`.** It is
  `[Γ] · (τ_* [Γ])⁻¹` (`underlying_signFiberMap`), and a reflection of `Sᵖ` acts on `π_p(Sᵖ)` by
  the inverse (`SphereReflection.lean`).
* `c2FixedPoints_eq_one_iff`: exactness at `π^{C₂}_{p,1}(S^{p,1})`: a class has trivial fixed-point
  class exactly if it comes from the fibre; `evalSouth_succ_eq_one_iff` is the same for
  `S^{(b+1)σ}` and any `X` that is connected enough.
* `c2_row_one`: **`π^{C₂}_{p,1}(S^{p,1}) ≅ ℤ × ℤ` for `p ≥ 4`.** The sequence
  `0 → π_p(Sᵖ) → π^{C₂}_{p,1}(S^{p,1}) → π_{p-1}(S^{p-1}) → 0` is exact: the first map is injective
  because its composition with the underlying map is the square on `π_p(Sᵖ) ≅ ℤ`
  (`injective_of_infinite_order`, `spherePi_sq_eq_one`), the second is onto
  (`c2FixedPoints_surjective`), and an extension of `ℤ` by `ℤ` is `ℤ × ℤ`
  (`nonempty_addEquiv_prod_int`).

## Generality

The row is for `C₂` and the spheres `S^{p,1}`. The exactness statements use the fibre sequence of
`EquivariantFibration.lean` through `mem_range_signFiberMap_iff`, which is derived from
`TauCeti.IsFiberSequence`.

## References

No source was read for this file.
-/

open MulAction Topology ContinuousMap Set Metric
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

/-- `sphereCongr` does not change the coordinates of a point. -/
theorem sphereCongr_apply_coord {n n' : ℕ} (h : n = n') (x : Sphere n) (k : Fin (n' + 1)) :
    (sphereCongr h x : EuclideanSpace ℝ (Fin (n' + 1))) k =
      (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.cast (by omega) k) := by
  subst h
  rfl

/-- The coordinates of a point of the underlying sphere are those of the point of the representation
sphere, reindexed by `finSumFinEquiv`. -/
theorem underlyingHomeomorph_apply_coord (m n : ℕ) (x : RepSphere m n) (k : Fin (n + (m + 1))) :
    (RepSphere.underlyingHomeomorph m n x : EuclideanSpace ℝ (Fin (n + m + 1))) k =
      (RepSphere.toSphere x : RepSpace m n) (finSumFinEquiv.symm k) := by
  rfl

section Flip

variable (n : ℕ)

/-- The unit vector `e₀`. -/
noncomputable def e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

/-- The reflection that negates the first coordinate. -/
noncomputable def flipFirst : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ℝ ∙ e0 n)ᗮ.reflection

/-- The coordinates of the reflection: `flipFirst` negates the coordinate $0$ and leaves the others
as they are. -/
theorem flipFirst_apply (v : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    flipFirst n v k = if k = 0 then -v 0 else v k := by
  have h0 : e0 n ∈ (ℝ ∙ e0 n) := Submodule.mem_span_singleton_self _
  have hv : v - v 0 • e0 n ∈ (ℝ ∙ e0 n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e0, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left]
  have h1 : flipFirst n (e0 n) = -e0 n := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h2 : flipFirst n (v - v 0 • e0 n) = v - v 0 • e0 n := Submodule.reflection_mem_subspace_eq_self hv
  have h3 : v = (v - v 0 • e0 n) + v 0 • e0 n := by abel
  have : flipFirst n v = (v - v 0 • e0 n) - v 0 • e0 n := by
    conv_lhs => rw [h3]
    rw [map_add, h2, map_smul, h1]; simp [sub_eq_add_neg]
  rw [this]
  by_cases hk : k = 0
  · subst hk; simp [e0]
  · simp [e0, hk]

/-- The reflection `flipFirst` has determinant $-1$. -/
theorem det_flipFirst : LinearMap.det (flipFirst n).toLinearEquiv.toLinearMap = -1 := by
  have h := Submodule.det_reflection (ℝ ∙ e0 n)ᗮ
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e0 n)ᗮ
  have h2 : Module.finrank ℝ (ℝ ∙ e0 n)ᗮ = n :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨by simp⟩
    Submodule.finrank_orthogonal_span_singleton (n := n) (by simp [e0])
  have h3 : Module.finrank ℝ (ℝ ∙ e0 n)ᗮᗮ = 1 := by
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  rw [h3, pow_one] at h
  exact h

end Flip

/-- The action of `-1` on `S^{(p-1) + σ}` corresponds on the underlying sphere to the coordinate
reflection `flipFirst p`. -/
theorem c2Underlying_smul (p : ℕ) (hp : 1 ≤ p) (x : RepSphere (p - 1) 1) :
    c2UnderlyingHomeomorph p 1 hp ((-1 : C₂) • x) =
      (flipFirst p).toLinearIsometry.unitSphereMap (c2UnderlyingHomeomorph p 1 hp x) := by
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  change (sphereCongr (Nat.add_sub_of_le hp) (RepSphere.underlyingHomeomorph (p - 1) 1 ((-1 : C₂) • x))
    : EuclideanSpace ℝ (Fin (p + 1))) k = (flipFirst p) (sphereCongr (Nat.add_sub_of_le hp)
    (RepSphere.underlyingHomeomorph (p - 1) 1 x) : EuclideanSpace ℝ (Fin (p + 1))) k
  rw [flipFirst_apply]
  simp only [sphereCongr_apply_coord]
  have hs : (RepSphere.toSphere ((-1 : C₂) • x) : RepSpace (p - 1) 1) =
      signRep (p - 1) 1 (-1) (RepSphere.toSphere x) := RepSphere.toSphere_smul _ _
  simp only [underlyingHomeomorph_apply_coord]
  rw [hs]
  have hneg : signRep (p - 1) 1 (-1) = signInvolution (p - 1) 1 := by simp [signRep]
  rw [hneg]
  by_cases hk : k = 0
  · subst hk
    have : (finSumFinEquiv.symm (Fin.cast (by omega) (0 : Fin (p + 1))) : Fin 1 ⊕ Fin (p - 1 + 1)) =
        Sum.inl 0 := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [ite_eq_left rfl, this, signInvolution_inl]
  · rw [ite_eq_right hk]
    have : ∃ i, (finSumFinEquiv.symm (Fin.cast (by omega) k) : Fin 1 ⊕ Fin (p - 1 + 1)) = Sum.inr i := by
      rcases h : (finSumFinEquiv.symm (Fin.cast (by omega) k) : Fin 1 ⊕ Fin (p - 1 + 1)) with j | i
      · exfalso
        apply hk
        have hj : j = 0 := Fin.ext (by omega)
        subst hj
        have := congrArg finSumFinEquiv h
        rw [Equiv.apply_symm_apply] at this
        refine Fin.ext ?_
        have := congrArg Fin.val this
        simpa using this.symm.symm
      · exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := this
    rw [hi, signInvolution_inr]

section Algebra

/-- **A split extension of `ℤ` by `ℤ`.** -/
theorem nonempty_addEquiv_prod_int {G A B : Type*} [AddCommGroup G] [AddCommGroup A]
    [AddCommGroup B] (eA : A ≃+ ℤ) (eB : B ≃+ ℤ) (i : A →+ G) (φ : G →+ B)
    (hi : Function.Injective i) (hφ : Function.Surjective φ)
    (hker : ∀ g, φ g = 0 ↔ g ∈ i.range) : Nonempty (G ≃+ ℤ × ℤ) := by
  obtain ⟨g0, hg0⟩ := hφ (eB.symm 1)
  have hz : ∀ k : ℤ, φ (k • g0) = eB.symm k := fun k ↦ by
    rw [map_zsmul, hg0, ← map_zsmul]; simp
  let f : A × B →+ G :=
    { toFun := fun x ↦ i x.1 + (eB x.2) • g0
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_smul]; abel }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h1 : φ (f x) = φ (f y) := by rw [hxy]
      have hx : φ (f x) = x.2 := by
        change φ (i x.1 + (eB x.2) • g0) = _
        rw [map_add, (hker _).2 ⟨x.1, rfl⟩, hz]; simp
      have hy : φ (f y) = y.2 := by
        change φ (i y.1 + (eB y.2) • g0) = _
        rw [map_add, (hker _).2 ⟨y.1, rfl⟩, hz]; simp
      have h2 : x.2 = y.2 := by rw [← hx, ← hy, h1]
      refine Prod.ext (hi ?_) h2
      have := hxy
      change i x.1 + (eB x.2) • g0 = i y.1 + (eB y.2) • g0 at this
      rw [h2] at this
      exact add_right_cancel this
    · intro g
      have : g - (eB (φ g)) • g0 ∈ i.range := by
        rw [← hker, map_sub, hz]; simp
      obtain ⟨a, ha⟩ := this
      exact ⟨(a, φ g), by change i a + (eB (φ g)) • g0 = g; rw [ha]; abel⟩
  exact ⟨(AddEquiv.ofBijective f hf).symm.trans (eA.prodCongr eB)⟩

/-- **Injectivity from one element of infinite order.** If `A ≅ ℤ` and the image of `i : A → G`
contains an element of infinite order, then `i` is injective (a nonzero kernel would leave a finite
quotient of `ℤ`). -/
theorem injective_of_infinite_order {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (eA : A ≃+ ℤ) (i : A →+ G) (x : G) (hx : x ∈ i.range) (hinf : ¬ IsOfFinAddOrder x) :
    Function.Injective i := by
  refine (injective_iff_map_eq_zero i).2 fun a ha ↦ ?_
  by_contra hne
  obtain ⟨b, rfl⟩ := hx
  have hk : eA a ≠ 0 := fun h ↦ hne (eA.injective (h.trans (map_zero eA).symm))
  apply hinf
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨(eA a).natAbs, Int.natAbs_pos.2 hk, ?_⟩
  have h1 : (eA a).natAbs • b = (eA b * (eA a).sign) • a := by
    apply eA.injective
    simp only [map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul]
    rcases lt_or_gt_of_ne hk with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos h.le]; ring
    · rw [Int.sign_eq_one_of_pos h, Int.natAbs_of_nonneg h.le]; ring
  rw [← map_nsmul, h1, map_zsmul, ha, smul_zero]

end Algebra

section Degree

/-- The underlying class of `i γ`, read in `π_p(S^p)`, is the square of the class of `γ`: the action
of `-1` is a reflection, hence inversion. -/
theorem c2UnderlyingHom_signFiberMap (n : ℕ) [NeZero (n + 2 - 1)]
    (a : HomotopyGroup (Fin (n + 2 - 1)) (Ω^ (Fin (0 + 1)) (RepSphere (n + 2 - 1) 1)
      (RepSphere.pt (n + 2 - 1) 1)) GenLoop.const) :
    c2UnderlyingHom (n + 2) 1 (n + 2) 1 (by omega) (by omega)
        (signFiberMap (RepSphere.pt_mem_fixedPoints) 0 a) =
      (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph (n + 2) 1 (by omega))
          (c2UnderlyingHomeomorph_pt (n + 2) 1 (by omega)))
        ((HomotopyGroup.congrMulEquiv (c2UnderlyingIndex (n + 2) 1 (by omega)))
          (HomotopyGroup.loopSpaceMulEquiv a)) ^ 2 := by
  induction a using Quotient.inductionOn with
  | h γ =>
  have hu := underlying_signFiberMap (RepSphere.pt_mem_fixedPoints (m := n + 2 - 1) (n := 1)) γ
  have hcl : HomotopyGroup.loopSpaceMulEquiv (⟦γ⟧ : HomotopyGroup (Fin (n + 2 - 1))
      (Ω^ (Fin (0 + 1)) (RepSphere (n + 2 - 1) 1) (RepSphere.pt (n + 2 - 1) 1)) GenLoop.const) =
        curryClass γ := rfl
  rw [hcl]
  let A := (HomotopyGroup.congrMulEquiv (c2UnderlyingIndex (n + 2) 1 (by omega))).trans
    (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph (n + 2) 1 (by omega))
          (c2UnderlyingHomeomorph_pt (n + 2) 1 (by omega)))
  have hL : c2UnderlyingHom (n + 2) 1 (n + 2) 1 (by omega) (by omega)
        (signFiberMap (RepSphere.pt_mem_fixedPoints) 0 ⟦γ⟧) =
      A (underlying (repCube 1) (repCube_boundary 1) (signFiberMap (RepSphere.pt_mem_fixedPoints) 0
        (⟦γ⟧ : HomotopyGroup (Fin (n + 2 - 1)) (Ω^ (Fin (0 + 1)) (RepSphere (n + 2 - 1) 1)
          (RepSphere.pt (n + 2 - 1) 1)) GenLoop.const))) := rfl
  have hR : (HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph (n + 2) 1 (by omega))
          (c2UnderlyingHomeomorph_pt (n + 2) 1 (by omega)))
        ((HomotopyGroup.congrMulEquiv (c2UnderlyingIndex (n + 2) 1 (by omega))) (curryClass γ)) =
      A (curryClass γ) := rfl
  rw [hL, hR, hu, map_mul, map_inv]
  have hτ : A (HomotopyGroup.map (tauMap (RepSphere (n + 2 - 1) 1))
      (RepSphere.pt_mem_fixedPoints (m := n + 2 - 1) (n := 1) (-1)) (curryClass γ)) =
      (A (curryClass γ))⁻¹ := by
    have hpt : (flipFirst (n + 2)).toLinearIsometry.unitSphereMap (Sphere.pt (n + 2)) =
        Sphere.pt (n + 2) := by
      refine Subtype.ext (PiLp.ext fun k ↦ ?_)
      change flipFirst (n + 2) (Sphere.pt (n + 2) : EuclideanSpace ℝ (Fin (n + 2 + 1))) k = _
      rw [flipFirst_apply]
      split_ifs with hk
      · subst hk; simp [Sphere.pt, TauCeti.sphereNorthPole]
      · rfl
    have hcomp : (⟨_, (c2UnderlyingHomeomorph (n + 2) 1 (by omega)).continuous⟩ :
          C(RepSphere (n + 2 - 1) 1, Sphere (n + 2))).comp (tauMap (RepSphere (n + 2 - 1) 1)) =
        (⟨(flipFirst (n + 2)).toLinearIsometry.unitSphereMap,
          (flipFirst (n + 2)).toLinearIsometry.continuous_unitSphereMap⟩ :
          C(Sphere (n + 2), Sphere (n + 2))).comp ⟨_, (c2UnderlyingHomeomorph (n + 2) 1
            (by omega)).continuous⟩ :=
      ContinuousMap.ext fun z ↦ c2Underlying_smul (n + 2) (by omega) z
    simp only [A, MulEquiv.trans_apply, HomotopyGroup.congrMulEquiv_apply,
      HomotopyGroup.homeomorphMulEquivOfEq_apply]
    erw [← HomotopyGroup.map_congrEquiv]
    refine ((HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((HomotopyGroup.map_congr hcomp _ (by
          change (flipFirst (n + 2)).toLinearIsometry.unitSphereMap
            (c2UnderlyingHomeomorph (n + 2) 1 _ _) = _
          rw [c2UnderlyingHomeomorph_pt]; exact hpt) _).trans
        (HomotopyGroup.map_comp_apply _ hpt _ (c2UnderlyingHomeomorph_pt _ _ _) _).symm)).trans ?_
    exact spherePi_map_unitSphereMap_eq_inv n _ (det_flipFirst (n + 2)) hpt _
  rw [hτ, inv_inv, sq]

end Degree

section Kernel

/-- **Exactness at `π_N(M_1)`**, for `S^{p,1}`: an element has trivial fixed-point class exactly
when it comes from `π_N(Ω X)`. -/
theorem c2FixedPoints_eq_one_iff (p : ℕ) (hp : 1 ≤ p) [NeZero (p - 1)] (a : C2Pi p 1 p 1) :
    c2FixedPointsHom p 1 p 1 a = 1 ↔
      a ∈ Set.range (signFiberMap (RepSphere.pt_mem_fixedPoints (m := p - 1) (n := 1)) 0
        (N := Fin (p - 1))) := by
  rw [mem_range_signFiberMap_iff]
  have hx₀ := RepSphere.pt_mem_fixedPoints (m := p - 1) (n := 1)
  have hb : Function.Bijective (HomotopyGroup.map (N := Fin (p - 1))
      (evalSouth (RepSphere (p - 1) 1) (RepSphere.pt (p - 1) 1) 0)
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨_, hx₀⟩ : fixedPoints C₂ (RepSphere (p - 1) 1)))
      rfl) :=
    (cubeLifting_evalSouth_zero (p - 1) hx₀).bijective_map (cubeLifting_evalSouth_zero (p - 1 + 1) hx₀)
      rfl
  have h1 : HomotopyGroup.map (N := Fin (p - 1))
      (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 1) RepSphere.southPole_mem_fixedPoints)
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨_, hx₀⟩ : fixedPoints C₂ (RepSphere (p - 1) 1)))
      rfl a =
      HomotopyGroup.map (evalSouth (RepSphere (p - 1) 1) (RepSphere.pt (p - 1) 1) 0)
        (x := BasedEquivariantMaps.const hx₀) (y := (⟨_, hx₀⟩ : fixedPoints C₂ (RepSphere (p - 1) 1)))
        rfl (HomotopyGroup.map (restrictEquator 0) rfl a) :=
    (HomotopyGroup.map_congr (evalSouth_succ 0) _ _ a).trans
      (HomotopyGroup.map_comp_apply _ _ _ _ a).symm
  have h2 : HomotopyGroup.map (N := Fin (p - 1))
      (evalSouth (RepSphere (p - 1) 1) (RepSphere.pt (p - 1) 1) 0)
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨_, hx₀⟩ : fixedPoints C₂ (RepSphere (p - 1) 1)))
      rfl (⟦GenLoop.const⟧ : EquivariantHomotopyGroup C₂ (RepSphere 0 0) (RepSphere.pt 0 0)
        (RepSphere (p - 1) 1) (RepSphere.pt (p - 1) 1) (Fin (p - 1)) hx₀) = 1 := rfl
  have h3 : c2FixedPointsHom p 1 p 1 a = 1 ↔
      HomotopyGroup.map (N := Fin (p - 1))
      (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 1) RepSphere.southPole_mem_fixedPoints)
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨_, hx₀⟩ : fixedPoints C₂ (RepSphere (p - 1) 1)))
      rfl a = 1 := by
    unfold c2FixedPointsHom
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]
    rfl
  rw [h3, h1, ← h2]
  exact hb.1.eq_iff

end Kernel

section Main

/-- A class of `π_p(S^p)` with trivial square is trivial. -/
theorem spherePi_sq_eq_one (n : ℕ) (g : SpherePi (n + 2) (n + 2)) (h : g ^ 2 = 1) : g = 1 := by
  obtain ⟨e⟩ := spherePi_self n
  have h2 : e (Additive.ofMul g) + e (Additive.ofMul g) = 0 := by
    rw [← map_add, ← ofMul_mul, ← sq, h]; simp
  have : e (Additive.ofMul g) = 0 := by omega
  have := e.injective (this.trans (map_zero e).symm)
  exact Additive.ofMul.injective this

/-- **`π^{C₂}_{p,1}(S^{p,1}) ≅ ℤ × ℤ`** for `p ≥ 4`. -/
theorem c2_row_one (m : ℕ) [NeZero (m + 2 + 2 - 1)] :
    Nonempty (Additive (C2Pi (m + 2 + 2) 1 (m + 2 + 2) 1) ≃+ ℤ × ℤ) := by
  haveI : Nontrivial (Fin (m + 2 + 2 - 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hx₀ := RepSphere.pt_mem_fixedPoints (m := m + 2 + 2 - 1) (n := 1)
  obtain ⟨eA⟩ := spherePi_self (m + 2)
  obtain ⟨eB⟩ := spherePi_self (m + 1)
  let i := signFiberMapHom (N := Fin (m + 2 + 2 - 1)) hx₀ 0
  let φ := c2FixedPointsHom (m + 2 + 2) 1 (m + 2 + 2) 1
  have hi : Function.Injective i := by
    refine (injective_iff_map_eq_one i).2 fun a ha ↦ ?_
    have h1 := c2UnderlyingHom_signFiberMap (m + 2) a
    have h2 : c2UnderlyingHom (m + 2 + 2) 1 (m + 2 + 2) 1 (by omega) (by omega) (i a) = 1 := by
      rw [ha, map_one]
    have h3 := spherePi_sq_eq_one (m + 2) _ (h1.symm.trans h2)
    rw [MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff] at h3
    exact h3
  have hφ : Function.Surjective φ := fun y ↦
    c2FixedPoints_surjective (p := m + 2 + 2) (q := 1) (a := m + 2 + 2) (b := 1) (by omega)
      (by omega) (Or.inr le_rfl) y
  have hker : ∀ g, φ g = 1 ↔ g ∈ i.range := fun g ↦ c2FixedPoints_eq_one_iff _ (by omega) g
  let e1 := (HomotopyGroup.loopSpaceMulEquiv (M := Fin (m + 2 + 2 - 1)) (N := Fin (0 + 1))
    (X := RepSphere (m + 2 + 2 - 1) 1) (x := RepSphere.pt (m + 2 + 2 - 1) 1))
  let e2 := (HomotopyGroup.congrMulEquiv (X := RepSphere (m + 2 + 2 - 1) 1)
    (x := RepSphere.pt (m + 2 + 2 - 1) 1) (c2UnderlyingIndex (m + 2 + 2) 1 (by omega)))
  let e3 := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (m + 2 + 2)) (c2UnderlyingHomeomorph (m + 2 + 2) 1 (by omega))
    (c2UnderlyingHomeomorph_pt (m + 2 + 2) 1 (by omega))
  let eG : HomotopyGroup (Fin (m + 2 + 2 - 1)) (Ω^ (Fin (0 + 1)) (RepSphere (m + 2 + 2 - 1) 1)
      (RepSphere.pt (m + 2 + 2 - 1) 1)) GenLoop.const ≃* SpherePi (m + 2 + 2) (m + 2 + 2) :=
    e1.trans (e2.trans e3)
  exact nonempty_addEquiv_prod_int (eG.toAdditive.trans eA) eB (MonoidHom.toAdditive i)
    (MonoidHom.toAdditive φ) hi hφ (fun g ↦ hker g)

end Main

section GeneralKernel

variable {X : Type*} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}

/-- **Exactness at `π_n(M_{b+1})` for the fixed-point map, in every degree `b`.** If
`π_j(X) = 0` for `j < n + 1 + b` (or `b = 0`), a class of `π_n(M_{b+1})` has trivial image under
evaluation at the south pole exactly when it comes from `π_n(Ω^{b+1} X)`. -/
theorem evalSouth_succ_eq_one_iff {n b : ℕ} (hx₀ : x₀ ∈ fixedPoints C₂ X)
    (hb : b = 0 ∨ ∀ j, j < n + 1 + b → ∀ x : X, Subsingleton (π_ j X x))
    (a : EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (RepSphere.pt 0 (b + 1)) X x₀
      (Fin n) hx₀) :
    HomotopyGroup.map (N := Fin n) (evalSouth X x₀ (b + 1))
        (x := BasedEquivariantMaps.const hx₀) (y := (⟨x₀, hx₀⟩ : fixedPoints C₂ X)) rfl a =
        (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fixedPoints C₂ X) ⟨x₀, hx₀⟩) ↔
      a ∈ Set.range (signFiberMap hx₀ b (N := Fin n)) := by
  rw [mem_range_signFiberMap_iff]
  have hb' : ∀ k, k ≤ n + 1 → b = 0 ∨ ∀ j, j < k + b → ∀ x : X, Subsingleton (π_ j X x) :=
    fun k hk ↦ hb.imp id fun h j hj ↦ h j (by omega)
  have hbij : Function.Injective (HomotopyGroup.map (N := Fin n) (evalSouth X x₀ b)
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨x₀, hx₀⟩ : fixedPoints C₂ X)) rfl) :=
    (cubeLifting_evalSouth hx₀ b (hb' _ le_rfl)).injective_map rfl
  have h1 : HomotopyGroup.map (N := Fin n) (evalSouth X x₀ (b + 1))
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨x₀, hx₀⟩ : fixedPoints C₂ X)) rfl a =
      HomotopyGroup.map (N := Fin n) (evalSouth X x₀ b)
        (x := BasedEquivariantMaps.const hx₀) (y := (⟨x₀, hx₀⟩ : fixedPoints C₂ X)) rfl
        (HomotopyGroup.map (restrictEquator b) rfl a) :=
    (HomotopyGroup.map_congr (evalSouth_succ b) _ _ a).trans
      (HomotopyGroup.map_comp_apply _ _ _ _ a).symm
  have h2 : HomotopyGroup.map (N := Fin n) (evalSouth X x₀ b)
      (x := BasedEquivariantMaps.const hx₀) (y := (⟨x₀, hx₀⟩ : fixedPoints C₂ X)) rfl
      (⟦GenLoop.const⟧ : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (RepSphere.pt 0 b) X x₀
        (Fin n) hx₀) = ⟦GenLoop.const⟧ := rfl
  rw [h1, ← h2]
  exact hbij.eq_iff

end GeneralKernel

end AtlasOfSpheres
