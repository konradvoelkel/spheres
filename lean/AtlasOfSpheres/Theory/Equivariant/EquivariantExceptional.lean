import AtlasOfSpheres.Theory.Equivariant.EquivariantGroups
import AtlasOfSpheres.Theory.Groups.ExceptionalGroups

/-!
# The exceptional groups with the involution of the split form

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the atlas `c2_exceptional`.

The compact groups `G₂`, `F₄`, `E₆`, `E₇`, `E₈` are those of `ExceptionalGroups.lean`. All five
involutions come from one map. An octonion is a pair of quaternions, and `(x, y) ↦ (x, -y)` is an
automorphism `γ` of the octonions. Followed by the complex conjugation `τ` of the coefficients it is
an antilinear automorphism of `𝕆 ⊗ ℂ`, whose fixed points are the *split* real octonions
(`octonionSplitConj`). It acts on every space from which the groups are made: on the complex Albert
algebra `𝔍`, on Freudenthal's space `𝔓` and on `𝔢₈^ℂ`; there it is the complex conjugation for the
real structure of the split form. The involution of the group is the conjugation by it. On `G₂` and
`F₄`, which consist of automorphisms of real algebras, this is the conjugation by `γ`.

## Main definitions

* `SplitConj V`: an antilinear involution of a complex vector space, and `SplitConj.conjEquiv`, the
  conjugation of the linear automorphisms by it.
* `albertSplitConj`, `freudenthalSplitConj`, `e8SplitConj`: the map on `𝔍`, `𝔓` and `𝔢₈^ℂ`.
* `g2Involution`, `f4Involution`, `e6Involution`, `e7Involution`, `e8Involution`, and
  `C2ExcPi n a b`, the group `π^{C₂}_{a,b}` of the group of rank `n`.

## Main results

* `albertSplitConj_mul`, `freudenthalSplitConj_cross`, `e8SplitConj_bracket`: the map respects the
  products; `det_albertSplitConj`, `freudenthalHermitian_splitConj`, `e8Hermitian_splitConj`: and
  the forms, up to complex conjugation. So the conjugation by it maps the groups to themselves.
* `exists_isotropic_splitConj`: a fixed octonion `x ≠ 0` with `x x̄ = 0`, so the fixed points
  are not the division octonions.

## What is and is not proved

Not proved: that the fixed groups are, up to finite coverings, `SO(4)`, `Sp(3) × Sp(1)`, `Sp(4)`,
`SU(8)` and the half-spin group, a quotient of `Spin(16)`, and the comparison with the complex
points of the split groups. Checked numerically, outside Lean
(`lean/numerics/split_involutions.py`): the fixed Lie algebras have the dimensions `6`, `24`, `36`,
`63` and `120`, those of the maximal compact subgroups of the split forms; for `E₈` the number comes
from the one for `E₇` and a trace computed by hand.

## Generality

`SplitConj` is for finite-dimensional complex vector spaces; the rest is for these five groups.

## References

* I. Yokota, _Exceptional Lie groups_, arXiv:0902.0431v1, for the groups; see
  `ExceptionalGroups.lean`. The involutions are written for this file, not transcribed.
-/

open TauCeti
open scoped Quaternion ComplexConjugate

noncomputable section

namespace AtlasOfSpheres

/-! ### Conjugation by an element of order two -/

/-- The conjugation by an element whose square is `1`, as an involution of a topological group. -/
def GroupInvolution.ofSquareOne {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (hg : g * g = 1) : GroupInvolution G where
  toHom := (MulAut.conj g).toMonoidHom
  invol h := by
    change g * (g * h * g⁻¹) * g⁻¹ = h
    rw [← mul_assoc, ← mul_assoc, hg, one_mul, mul_assoc, ← mul_inv_rev, hg, inv_one, mul_one]
  cont := (continuous_const.mul continuous_id).mul continuous_const

/-! ### Conjugation by an antilinear involution -/

/-- An antilinear involution of a complex vector space: a real structure. -/
structure SplitConj (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The map. -/
  toFun : V → V
  /-- It is additive. -/
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  /-- It is antilinear. -/
  map_smul : ∀ (c : ℂ) v, toFun (c • v) = conj c • toFun v
  /-- Its square is the identity. -/
  invol : ∀ v, toFun (toFun v) = v

namespace SplitConj

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (s : SplitConj V)

/-- The endomorphism `s φ s`. -/
def conjEnd (φ : Module.End ℂ V) : Module.End ℂ V where
  toFun v := s.toFun (φ (s.toFun v))
  map_add' v w := by rw [s.map_add, _root_.map_add, s.map_add]
  map_smul' c v := by
    rw [s.map_smul, _root_.map_smul, s.map_smul, Complex.conj_conj, RingHom.id_apply]

/-- The value of `s φ s`. -/
lemma conjEnd_apply (φ : Module.End ℂ V) (v : V) : s.conjEnd φ v = s.toFun (φ (s.toFun v)) := rfl

/-- `φ ↦ s φ s` respects the composition. -/
lemma conjEnd_mul (φ ψ : Module.End ℂ V) : s.conjEnd (φ * ψ) = s.conjEnd φ * s.conjEnd ψ :=
  LinearMap.ext fun v ↦ by
    simp only [conjEnd_apply, mul_apply_eq_comp, s.invol]

/-- `φ ↦ s φ s` is additive. -/
lemma conjEnd_add (φ ψ : Module.End ℂ V) : s.conjEnd (φ + ψ) = s.conjEnd φ + s.conjEnd ψ :=
  LinearMap.ext fun v ↦ by simp only [conjEnd_apply, LinearMap.add_apply, s.map_add]

/-- `φ ↦ s φ s` is antilinear. -/
lemma conjEnd_smul (c : ℂ) (φ : Module.End ℂ V) : s.conjEnd (c • φ) = conj c • s.conjEnd φ :=
  LinearMap.ext fun v ↦ by simp only [conjEnd_apply, LinearMap.smul_apply, s.map_smul]

/-- `s (s φ s) s = φ`. -/
lemma conjEnd_conjEnd (φ : Module.End ℂ V) : s.conjEnd (s.conjEnd φ) = φ :=
  LinearMap.ext fun v ↦ by simp only [conjEnd_apply, s.invol]

/-- `φ ↦ s φ s` respects the expression `φψ - ψφ + α - β`. -/
lemma conjEnd_commutator (φ ψ α β : Module.End ℂ V) :
    s.conjEnd (φ * ψ - ψ * φ + α - β) =
      s.conjEnd φ * s.conjEnd ψ - s.conjEnd ψ * s.conjEnd φ + s.conjEnd α - s.conjEnd β := by
  rw [← conjEnd_mul, ← conjEnd_mul]
  let f : Module.End ℂ V →+ Module.End ℂ V := AddMonoidHom.mk' s.conjEnd s.conjEnd_add
  change f _ = f _ - f _ + f _ - f _
  rw [_root_.map_sub, _root_.map_add, _root_.map_sub]

/-- `φ ↦ s φ s` as an antilinear involution of the endomorphisms. -/
def onEnd : SplitConj (Module.End ℂ V) :=
  ⟨s.conjEnd, s.conjEnd_add, s.conjEnd_smul, s.conjEnd_conjEnd⟩

/-- `φ ↦ s φ s` as a map of monoids. -/
def conjEndHom : Module.End ℂ V →* Module.End ℂ V where
  toFun := s.conjEnd
  map_one' := LinearMap.ext fun v ↦ s.invol v
  map_mul' := s.conjEnd_mul

/-- An antilinear involution commutes with finite sums. -/
lemma map_sum {ι : Type*} (t : Finset ι) (f : ι → V) :
    s.toFun (∑ i ∈ t, f i) = ∑ i ∈ t, s.toFun (f i) :=
  _root_.map_sum (AddMonoidHom.mk' s.toFun s.map_add) f t

variable [FiniteDimensional ℂ V]

/-- An antilinear involution is continuous for the module topology. -/
lemma continuous_toFun : @Continuous V V (moduleTopology ℂ V) (moduleTopology ℂ V) s.toFun := by
  let := moduleTopology ℂ V
  have : IsModuleTopology ℂ V := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul ℂ V
  have := IsModuleTopology.toContinuousAdd ℂ V
  let b := Module.finBasis ℂ V
  have h : s.toFun = fun v ↦ ∑ i, conj (b.equivFun v i) • s.toFun (b i) := funext fun v ↦ by
    conv_lhs => rw [← b.sum_equivFun v]
    rw [s.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ s.map_smul _ _
  rw [h]
  refine continuous_finsetSum _ fun i _ ↦ Continuous.smul (Complex.continuous_conj.comp ?_)
    continuous_const
  exact (continuous_apply i).comp
    (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)

/-- `tr(s φ s)` is the complex conjugate of `tr φ`. -/
lemma trace_conjEnd (φ : Module.End ℂ V) :
    LinearMap.trace ℂ V (s.conjEnd φ) = conj (LinearMap.trace ℂ V φ) := by
  let b := Module.finBasis ℂ V
  let c (i) : V →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ conj (b.coord i (s.toFun v))
      map_add' := fun v w ↦ by rw [s.map_add, _root_.map_add, _root_.map_add]
      map_smul' := fun c v ↦ by
        rw [s.map_smul, _root_.map_smul, smul_eq_mul, map_mul, Complex.conj_conj]; rfl }
  have h : φ = ∑ i, (b.coord i).smulRight (φ (b i)) := LinearMap.ext fun v ↦ by
    conv_lhs => rw [← b.sum_equivFun v]
    rw [_root_.map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ _root_.map_smul φ _ _
  have h' : s.conjEnd φ = ∑ i, (c i).smulRight (s.toFun (φ (b i))) := LinearMap.ext fun v ↦ by
    rw [conjEnd_apply]
    conv_lhs => rw [h]
    rw [LinearMap.sum_apply, LinearMap.sum_apply, s.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ s.map_smul _ _
  rw [h']
  conv_rhs => rw [h]
  rw [_root_.map_sum, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change conj (b.coord i (s.toFun (s.toFun (φ (b i))))) = _
  rw [s.invol]

omit [FiniteDimensional ℂ V] in
/-- The linear automorphism `s α s`. -/
def conjEquiv : (V ≃ₗ[ℂ] V) →* (V ≃ₗ[ℂ] V) where
  toFun α :=
    { s.conjEnd α.toLinearMap with
      invFun := s.conjEnd α.symm.toLinearMap
      left_inv := fun v ↦ by
        change s.toFun (α.symm (s.toFun (s.toFun (α (s.toFun v))))) = v
        rw [s.invol, α.symm_apply_apply, s.invol]
      right_inv := fun v ↦ by
        change s.toFun (α (s.toFun (s.toFun (α.symm (s.toFun v))))) = v
        rw [s.invol, α.apply_symm_apply, s.invol] }
  map_one' := LinearEquiv.ext fun v ↦ s.invol v
  map_mul' α β := LinearEquiv.ext fun v ↦ by
    change s.toFun (α (β (s.toFun v))) = s.toFun (α (s.toFun (s.toFun (β (s.toFun v)))))
    rw [s.invol]

omit [FiniteDimensional ℂ V] in
/-- The value of `s α s`. -/
lemma conjEquiv_apply (α : V ≃ₗ[ℂ] V) (v : V) : s.conjEquiv α v = s.toFun (α (s.toFun v)) := rfl

/-- The conjugation by `s`, on a group of linear automorphisms that it maps to itself. -/
def involution (H : Subgroup (V ≃ₗ[ℂ] V)) (hs : ∀ α ∈ H, s.conjEquiv α ∈ H) :
    @GroupInvolution H _ (linearAutModuleTopology ℂ H) :=
  letI := linearAutModuleTopology ℂ H
  { toHom := (s.conjEquiv.comp H.subtype).codRestrict H fun α ↦ hs α α.property
    invol := fun α ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ by
      change s.toFun (s.toFun (α.val (s.toFun (s.toFun v)))) = α.val v
      rw [s.invol, s.invol]
    cont := by
      let := moduleTopology ℂ (Module.End ℂ V)
      have h : Continuous s.conjEndHom := s.onEnd.continuous_toFun
      refine continuous_induced_rng.mpr ?_
      exact (Continuous.units_map s.conjEndHom h).comp
        (continuous_induced_dom (f := (linearAutToUnits ℂ).comp H.subtype)) }

end SplitConj

/-! ### The octonions and the Albert algebra -/

/-- The automorphism `γ` of the octonions, `(x, y) ↦ (x, -y)`. -/
def octonionSign : DivisionOctonionReal ≃ₗ[ℝ] DivisionOctonionReal where
  toFun x := ⟨x.fst, -x.snd⟩
  invFun x := ⟨x.fst, -x.snd⟩
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- `γ` is an automorphism of the octonions, an element of `G₂`. -/
lemma octonionSign_mem : octonionSign ∈ automorphismGroup ℝ DivisionOctonionReal := by
  refine mem_automorphismGroup_iff.mpr ⟨?_, fun x y ↦ ?_⟩
  · ext <;> simp [octonionSign]
  · ext <;> simp [octonionSign] <;> ring

/-- The map of the Albert algebra `H₃(𝕆)` that applies `γ` to the entries. -/
def albertSign : CompactAlbertAlgebra ℝ ≃ₗ[ℝ] CompactAlbertAlgebra ℝ where
  toFun A := ⟨A.diag, fun i ↦ octonionSign (A.offDiag i)⟩
  invFun A := ⟨A.diag, fun i ↦ octonionSign (A.offDiag i)⟩
  map_add' _ _ := CompactAlbertAlgebra.ext rfl (funext fun _ ↦ map_add octonionSign _ _)
  map_smul' c _ := CompactAlbertAlgebra.ext rfl (funext fun _ ↦ map_smul octonionSign c _)
  left_inv _ := CompactAlbertAlgebra.ext rfl (funext fun _ ↦ octonionSign.left_inv _)
  right_inv _ := CompactAlbertAlgebra.ext rfl (funext fun _ ↦ octonionSign.left_inv _)

/-- `γ` commutes with the conjugation of the octonions. -/
lemma octonionSign_star (x : DivisionOctonionReal) :
    octonionSign (star x) = star (octonionSign x) := by
  ext <;> simp [octonionSign]

/-- `γ` does not change the trace. -/
lemma trace_octonionSign (x : DivisionOctonionReal) :
    CayleyDickson.trace (octonionSign x) = CayleyDickson.trace x := rfl

/-- The map is an automorphism of the Albert algebra, an element of `F₄`. -/
lemma albertSign_mem : albertSign ∈ automorphismGroup ℝ (CompactAlbertAlgebra ℝ) := by
  have hm := (mem_automorphismGroup_iff.mp octonionSign_mem).right
  refine mem_automorphismGroup_iff.mpr ⟨?_, fun A B ↦ ?_⟩
  · exact CompactAlbertAlgebra.ext rfl (funext fun _ ↦ map_zero octonionSign)
  · refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · change (A * B).diag i = _
      simp only [CompactAlbertAlgebra.mul_diag]
      change _ = A.diag i * B.diag i + _ * (CayleyDickson.trace (octonionSign _ *
        star (octonionSign _)) + CayleyDickson.trace (octonionSign _ * star (octonionSign _)))
      rw [← octonionSign_star, ← octonionSign_star, ← hm, ← hm, trace_octonionSign,
        trace_octonionSign]
    · change octonionSign ((A * B).offDiag i) = _
      simp only [CompactAlbertAlgebra.mul_offDiag]
      rw [map_smul, map_add, map_add, map_smul, map_smul, octonionSign_star, map_add, hm, hm]
      rfl

/-- The involution of the split form on `G₂`: the conjugation by `γ`. -/
def g2Involution : GroupInvolution G2 :=
  .ofSquareOne (⟨octonionSign, octonionSign_mem⟩ : automorphismGroup ℝ DivisionOctonionReal)
    (Subtype.ext <| LinearEquiv.ext octonionSign.left_inv)

/-- The involution of the split form on `F₄`: the conjugation by `γ` on the entries. -/
def f4Involution : GroupInvolution F4 :=
  .ofSquareOne (⟨albertSign, albertSign_mem⟩ : automorphismGroup ℝ (CompactAlbertAlgebra ℝ))
    (Subtype.ext <| LinearEquiv.ext albertSign.left_inv)

/-- The antilinear map `τγ` of `𝕆 ⊗ ℂ`, `(x, y) ↦ (x̄, -ȳ)` for the complex conjugation of the
coefficients. -/
def octonionSplitConj (x : CayleyDickson ℍ[ℂ]) : CayleyDickson ℍ[ℂ] :=
  ⟨quaternionConj x.fst, -quaternionConj x.snd⟩

/-- *The fixed points of `τγ` are not a division algebra*: there is a fixed `x ≠ 0` with
`x x̄ = 0`. -/
theorem exists_isotropic_splitConj :
    ∃ x : CayleyDickson ℍ[ℂ], octonionSplitConj x = x ∧ x ≠ 0 ∧ x * star x = 0 := by
  refine ⟨⟨1, ⟨Complex.I, 0, 0, 0⟩⟩, ?_, fun h ↦ ?_, ?_⟩
  · ext <;> simp [octonionSplitConj, quaternionConj]
  · have := congrArg (fun x : CayleyDickson ℍ[ℂ] ↦ x.fst.re) h
    simp at this
  · ext <;> simp

/-- `τγ` is additive. -/
lemma octonionSplitConj_add (x y : CayleyDickson ℍ[ℂ]) :
    octonionSplitConj (x + y) = octonionSplitConj x + octonionSplitConj y := by
  refine CayleyDickson.ext ?_ ?_
  · ext <;> simp [octonionSplitConj, quaternionConj]
  · ext <;> simp [octonionSplitConj, quaternionConj] <;> ring

/-- `τγ` is antilinear. -/
lemma octonionSplitConj_smul (c : ℂ) (x : CayleyDickson ℍ[ℂ]) :
    octonionSplitConj (c • x) = conj c • octonionSplitConj x := by
  ext <;> simp [octonionSplitConj, quaternionConj]

/-- `τγ` is an involution. -/
lemma octonionSplitConj_invol (x : CayleyDickson ℍ[ℂ]) :
    octonionSplitConj (octonionSplitConj x) = x := by
  ext <;> simp [octonionSplitConj, quaternionConj]

/-- `τγ` commutes with the conjugation of the octonions. -/
lemma octonionSplitConj_star (x : CayleyDickson ℍ[ℂ]) :
    octonionSplitConj (star x) = star (octonionSplitConj x) := by
  ext <;> simp [octonionSplitConj, quaternionConj]

/-- `τγ` respects the product of the octonions. -/
lemma octonionSplitConj_mul (x y : CayleyDickson ℍ[ℂ]) :
    octonionSplitConj (x * y) = octonionSplitConj x * octonionSplitConj y := by
  ext <;> simp [octonionSplitConj, quaternionConj] <;> ring

/-- The trace of `τγ(x)` is the complex conjugate of that of `x`. -/
lemma trace_octonionSplitConj (x : CayleyDickson ℍ[ℂ]) :
    CayleyDickson.trace (octonionSplitConj x) = conj (CayleyDickson.trace x) := by
  simp [octonionSplitConj, quaternionConj, map_ofNat (starRingEnd ℂ) 2]

/-- The norm of `τγ(x)` is the complex conjugate of that of `x`. -/
lemma normSq_octonionSplitConj (x : CayleyDickson ℍ[ℂ]) :
    CayleyDickson.normSq (octonionSplitConj x) = conj (CayleyDickson.normSq x) := by
  simp [octonionSplitConj, quaternionConj, CayleyDickson.normSq_def, Quaternion.normSq_def']

/-- The antilinear map `τγ` of the complex Albert algebra. -/
def albertSplitConj : SplitConj (CompactAlbertAlgebra ℂ) where
  toFun A := ⟨fun i ↦ conj (A.diag i), fun i ↦ octonionSplitConj (A.offDiag i)⟩
  map_add _ _ := CompactAlbertAlgebra.ext (funext fun _ ↦ map_add _ _ _)
    (funext fun _ ↦ octonionSplitConj_add _ _)
  map_smul _ _ := CompactAlbertAlgebra.ext (funext fun _ ↦ map_mul _ _ _)
    (funext fun _ ↦ octonionSplitConj_smul _ _)
  invol _ := CompactAlbertAlgebra.ext (funext fun _ ↦ Complex.conj_conj _)
    (funext fun _ ↦ octonionSplitConj_invol _)

/-- `τγ` respects the product of the Albert algebra. -/
theorem albertSplitConj_mul (A B : CompactAlbertAlgebra ℂ) :
    albertSplitConj.toFun (A * B) = albertSplitConj.toFun A * albertSplitConj.toFun B := by
  have h2 : conj (⅟2 : ℂ) = ⅟2 := by simp [map_ofNat (starRingEnd ℂ) 2]
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change conj ((A * B).diag i) = _
    simp only [CompactAlbertAlgebra.mul_diag]
    change _ = conj (A.diag i) * conj (B.diag i) + _ * (CayleyDickson.trace (octonionSplitConj _ *
      star (octonionSplitConj _)) + CayleyDickson.trace (octonionSplitConj _ *
      star (octonionSplitConj _)))
    rw [← octonionSplitConj_star, ← octonionSplitConj_star, ← octonionSplitConj_mul,
      ← octonionSplitConj_mul, trace_octonionSplitConj, trace_octonionSplitConj, map_add, map_mul,
      map_mul, map_add, h2]
  · change octonionSplitConj ((A * B).offDiag i) = _
    simp only [CompactAlbertAlgebra.mul_offDiag]
    rw [octonionSplitConj_smul, octonionSplitConj_add, octonionSplitConj_add,
      octonionSplitConj_smul, octonionSplitConj_smul, octonionSplitConj_star,
      octonionSplitConj_add, octonionSplitConj_mul, octonionSplitConj_mul, map_add, map_add, h2]
    rfl

/-- `τγ` takes the determinant to its complex conjugate. -/
theorem det_albertSplitConj (A : CompactAlbertAlgebra ℂ) :
    (albertSplitConj.toFun A).det = conj A.det := by
  rw [CompactAlbertAlgebra.det_def, CompactAlbertAlgebra.det_def]
  change conj _ * conj _ * conj _ - conj _ * CayleyDickson.normSq (octonionSplitConj _) -
    conj _ * CayleyDickson.normSq (octonionSplitConj _) -
    conj _ * CayleyDickson.normSq (octonionSplitConj _) +
    CayleyDickson.trace (octonionSplitConj _ * octonionSplitConj _ * octonionSplitConj _) = _
  rw [← octonionSplitConj_mul, ← octonionSplitConj_mul, trace_octonionSplitConj,
    normSq_octonionSplitConj, normSq_octonionSplitConj, normSq_octonionSplitConj]
  simp only [map_add, map_sub, map_mul]

/-- `τγ` takes the trace to its complex conjugate. -/
lemma trace_albertSplitConj (A : CompactAlbertAlgebra ℂ) :
    (albertSplitConj.toFun A).trace = conj A.trace := by
  rw [CompactAlbertAlgebra.trace_apply, CompactAlbertAlgebra.trace_apply, map_sum]
  rfl

/-- `τγ` commutes with the complex conjugation `τ`. -/
lemma albertConj_splitConj (A : CompactAlbertAlgebra ℂ) :
    albertConj (albertSplitConj.toFun A) = albertSplitConj.toFun (albertConj A) := by
  refine CompactAlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  ext <;> simp [albertSplitConj, albertConj, octonionSplitConj, quaternionConj]

/-- `τγ` takes the Hermitian form to its complex conjugate. -/
lemma albertHermitian_splitConj (A B : CompactAlbertAlgebra ℂ) :
    albertHermitian (albertSplitConj.toFun A) (albertSplitConj.toFun B) =
      conj (albertHermitian A B) := by
  rw [albertHermitian, albertConj_splitConj, ← albertSplitConj_mul, trace_albertSplitConj,
    albertHermitian]

/-- The involution of the split form on `E₆`: the conjugation by `τγ`. -/
def e6Involution : GroupInvolution E6 :=
  albertSplitConj.involution e6Subgroup fun α hα ↦ by
    refine ⟨fun X ↦ ?_, fun X Y ↦ ?_⟩
    · rw [SplitConj.conjEquiv_apply, det_albertSplitConj, hα.left, det_albertSplitConj,
        Complex.conj_conj]
    · rw [SplitConj.conjEquiv_apply, SplitConj.conjEquiv_apply, albertHermitian_splitConj, hα.right,
        albertHermitian_splitConj, Complex.conj_conj]

/-! ### Freudenthal's space -/

/-- `τγ` takes the trace form to its complex conjugate. -/
lemma albertForm_splitConj (A B : CompactAlbertAlgebra ℂ) :
    albertForm (albertSplitConj.toFun A) (albertSplitConj.toFun B) = conj (albertForm A B) := by
  rw [albertForm, ← albertSplitConj_mul, trace_albertSplitConj, albertForm]

/-- An antilinear involution is compatible with differences. -/
lemma SplitConj.map_sub {V : Type*} [AddCommGroup V] [Module ℂ V] (s : SplitConj V) (v w : V) :
    s.toFun (v - w) = s.toFun v - s.toFun w :=
  _root_.map_sub (AddMonoidHom.mk' s.toFun s.map_add) v w

/-- `τγ` fixes the unit of the Albert algebra. -/
lemma albertSplitConj_one : albertSplitConj.toFun 1 = 1 := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · exact map_one (starRingEnd ℂ)
  · ext <;> simp [albertSplitConj, octonionSplitConj, quaternionConj]

/-- `τγ` respects Freudenthal's multiplication. -/
lemma albertSplitConj_cross (A B : CompactAlbertAlgebra ℂ) :
    albertSplitConj.toFun (albertCross A B) =
      albertCross (albertSplitConj.toFun A) (albertSplitConj.toFun B) := by
  simp only [albertCross, SplitConj.map_smul, SplitConj.map_sub, SplitConj.map_add,
    albertSplitConj_mul, albertSplitConj_one, trace_albertSplitConj, albertForm_splitConj, map_sub,
    map_mul, map_inv₀, map_ofNat]

/-- `τγ` respects the endomorphisms `A ∨ B`. -/
lemma albertSplitConj_vee (A B X : CompactAlbertAlgebra ℂ) :
    albertSplitConj.toFun (albertVee A B X) = albertVee (albertSplitConj.toFun A)
      (albertSplitConj.toFun B) (albertSplitConj.toFun X) := by
  simp only [albertVee, SplitConj.map_smul, SplitConj.map_sub, SplitConj.map_add,
    albertSplitConj_cross, albertForm_splitConj, map_mul, map_inv₀, map_ofNat]

/-- The antilinear map `τγ` of Freudenthal's space. -/
def freudenthalSplitConj : SplitConj FreudenthalSpace where
  toFun P := (albertSplitConj.toFun P.fst, albertSplitConj.toFun P.snd.fst, conj P.snd.snd.fst,
    conj P.snd.snd.snd)
  map_add P Q := by
    simp only [Prod.fst_add, Prod.snd_add, SplitConj.map_add, _root_.map_add, Prod.mk_add_mk]
  map_smul c P := by
    simp only [Prod.smul_fst, Prod.smul_snd, SplitConj.map_smul, smul_eq_mul, map_mul,
      Prod.smul_mk]
  invol P := by simp only [SplitConj.invol, Complex.conj_conj]

/-- `τγ` takes the Hermitian form of Freudenthal's space to its complex conjugate. -/
lemma freudenthalHermitian_splitConj (P Q : FreudenthalSpace) :
    freudenthalHermitian (freudenthalSplitConj.toFun P) (freudenthalSplitConj.toFun Q) =
      conj (freudenthalHermitian P Q) := by
  simp only [freudenthalHermitian, freudenthalSplitConj, albertHermitian_splitConj, map_add,
    map_mul]

/-- `τγ` takes the skew-symmetric form of Freudenthal's space to its complex conjugate. -/
lemma freudenthalSkew_splitConj (P Q : FreudenthalSpace) :
    freudenthalSkew (freudenthalSplitConj.toFun P) (freudenthalSplitConj.toFun Q) =
      conj (freudenthalSkew P Q) := by
  simp only [freudenthalSkew, freudenthalSplitConj, albertForm_splitConj, map_add, map_sub,
    map_mul]

/-- `τγ` respects Freudenthal's cross product. -/
theorem freudenthalSplitConj_cross (P Q R : FreudenthalSpace) :
    freudenthalSplitConj.toFun (freudenthalCross P Q R) =
      freudenthalCross (freudenthalSplitConj.toFun P) (freudenthalSplitConj.toFun Q)
        (freudenthalSplitConj.toFun R) := by
  simp only [freudenthalCross, freudenthalSplitConj, freudenthalA, freudenthalB, freudenthalNu,
    SplitConj.map_smul, SplitConj.map_sub, SplitConj.map_add, albertSplitConj_cross,
    albertSplitConj_vee, ← albertForm_splitConj, map_sub, map_add, map_neg, map_mul, map_inv₀,
    map_ofNat]

/-- The involution of the split form on `E₇`: the conjugation by `τγ`. -/
def e7Involution : GroupInvolution E7 :=
  freudenthalSplitConj.involution e7Subgroup fun α hα ↦ by
    refine ⟨fun P Q R ↦ ?_, fun P Q ↦ ?_⟩
    · simp only [SplitConj.conjEquiv_apply]
      rw [freudenthalSplitConj_cross, hα.left, freudenthalSplitConj_cross]
    · rw [SplitConj.conjEquiv_apply, SplitConj.conjEquiv_apply, freudenthalHermitian_splitConj,
        hα.right, freudenthalHermitian_splitConj, Complex.conj_conj]

/-! ### The Lie algebra `𝔢₈^ℂ` -/

/-- An antilinear involution takes `-v` to the negative of the value. -/
lemma SplitConj.map_neg {V : Type*} [AddCommGroup V] [Module ℂ V] (s : SplitConj V) (v : V) :
    s.toFun (-v) = -s.toFun v :=
  _root_.map_neg (AddMonoidHom.mk' s.toFun s.map_add) v

/-- `τγ (P × Q) τγ = τγP × τγQ`. -/
lemma conjEnd_freudenthalCrossEnd (P Q : FreudenthalSpace) :
    freudenthalSplitConj.conjEnd (freudenthalCrossEnd P Q) =
      freudenthalCrossEnd (freudenthalSplitConj.toFun P) (freudenthalSplitConj.toFun Q) :=
  LinearMap.ext fun R ↦ by
    rw [SplitConj.conjEnd_apply, freudenthalCrossEnd_apply, freudenthalCrossEnd_apply,
      freudenthalSplitConj_cross, SplitConj.invol]

/-- The conjugation by `τγ` maps `𝔢₇^ℂ` to itself. -/
lemma conjEnd_mem_e7Algebra {Φ : Module.End ℂ FreudenthalSpace} (hΦ : Φ ∈ e7Algebra) :
    freudenthalSplitConj.conjEnd Φ ∈ e7Algebra := by
  let s := freudenthalSplitConj
  let S : Submodule ℂ (Module.End ℂ FreudenthalSpace) :=
    { carrier := {Φ | s.conjEnd Φ ∈ e7Algebra}
      add_mem' := fun {Φ Ψ} hΦ hΨ ↦ by
        change s.conjEnd (Φ + Ψ) ∈ e7Algebra
        rw [s.conjEnd_add]; exact e7Algebra.add_mem hΦ hΨ
      zero_mem' := by
        change s.onEnd.toFun 0 ∈ e7Algebra
        rw [← sub_self (0 : Module.End ℂ FreudenthalSpace), s.onEnd.map_sub, sub_self]
        exact e7Algebra.zero_mem
      smul_mem' := fun c Φ hΦ ↦ by
        change s.conjEnd (c • Φ) ∈ e7Algebra
        rw [s.conjEnd_smul]; exact e7Algebra.smul_mem _ hΦ }
  refine Submodule.mem_sInf.mp hΦ S ⟨fun P Q ↦ ?_, fun Φ hΦ Ψ hΨ ↦ ?_⟩
  · change s.conjEnd _ ∈ e7Algebra
    rw [conjEnd_freudenthalCrossEnd]
    exact freudenthalCrossEnd_mem _ _
  · change s.onEnd.toFun (Φ * Ψ - Ψ * Φ) ∈ e7Algebra
    rw [s.onEnd.map_sub]
    change s.conjEnd (Φ * Ψ) - s.conjEnd (Ψ * Φ) ∈ e7Algebra
    rw [s.conjEnd_mul, s.conjEnd_mul]
    exact commutator_mem_e7Algebra hΦ hΨ

/-- The antilinear map `τγ` of `𝔢₈^ℂ`. -/
def e8SplitConj : SplitConj E8Space where
  toFun R := (⟨freudenthalSplitConj.conjEnd R.fst.val, conjEnd_mem_e7Algebra R.fst.property⟩,
    freudenthalSplitConj.toFun R.snd.fst, freudenthalSplitConj.toFun R.snd.snd.fst,
      conj R.snd.snd.snd.fst,
    conj R.snd.snd.snd.snd.fst, conj R.snd.snd.snd.snd.snd)
  map_add _ _ := Prod.ext (Subtype.ext (freudenthalSplitConj.conjEnd_add _ _)) <|
    Prod.ext (freudenthalSplitConj.map_add _ _) <| Prod.ext (freudenthalSplitConj.map_add _ _) <|
    Prod.ext (map_add _ _ _) <| Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul _ _ := Prod.ext (Subtype.ext (freudenthalSplitConj.conjEnd_smul _ _)) <|
    Prod.ext (freudenthalSplitConj.map_smul _ _) <| Prod.ext (freudenthalSplitConj.map_smul _ _) <|
    Prod.ext (map_mul _ _ _) <| Prod.ext (map_mul _ _ _) (map_mul _ _ _)
  invol _ := Prod.ext (Subtype.ext (freudenthalSplitConj.conjEnd_conjEnd _)) <|
    Prod.ext (freudenthalSplitConj.invol _) <| Prod.ext (freudenthalSplitConj.invol _) <|
    Prod.ext (Complex.conj_conj _) <| Prod.ext (Complex.conj_conj _) (Complex.conj_conj _)

/-- The component of `τγR` in `𝔢₇^ℂ`. -/
lemma e8SplitConj_fst_val (R : E8Space) :
    (e8SplitConj.toFun R).fst.val = freudenthalSplitConj.conjEnd R.fst.val := rfl

/-- The second component of `τγR`. -/
lemma e8SplitConj_snd (R : E8Space) :
    (e8SplitConj.toFun R).snd.fst = freudenthalSplitConj.toFun R.snd.fst := rfl

/-- The third component of `τγR`. -/
lemma e8SplitConj_third (R : E8Space) :
    (e8SplitConj.toFun R).snd.snd.fst = freudenthalSplitConj.toFun R.snd.snd.fst := rfl

/-- `τγ(ΦP) = (τγ Φ τγ)(τγP)`. -/
lemma freudenthalSplitConj_end (Φ : Module.End ℂ FreudenthalSpace) (P : FreudenthalSpace) :
    freudenthalSplitConj.toFun (Φ P) =
      freudenthalSplitConj.conjEnd Φ (freudenthalSplitConj.toFun P) := by
  rw [SplitConj.conjEnd_apply, SplitConj.invol]

/-- The component of the bracket of `𝔢₈^ℂ` in `𝔢₇^ℂ`, under `τγ`. -/
lemma conjEnd_bracket (Φ Ψ : Module.End ℂ FreudenthalSpace) (P Q P' Q' : FreudenthalSpace) :
    freudenthalSplitConj.conjEnd
        (Φ * Ψ - Ψ * Φ + freudenthalCrossEnd P Q - freudenthalCrossEnd P' Q') =
      freudenthalSplitConj.conjEnd Φ * freudenthalSplitConj.conjEnd Ψ -
          freudenthalSplitConj.conjEnd Ψ * freudenthalSplitConj.conjEnd Φ +
        freudenthalCrossEnd (freudenthalSplitConj.toFun P) (freudenthalSplitConj.toFun Q) -
      freudenthalCrossEnd (freudenthalSplitConj.toFun P') (freudenthalSplitConj.toFun Q') := by
  rw [← conjEnd_freudenthalCrossEnd, ← conjEnd_freudenthalCrossEnd]
  exact freudenthalSplitConj.conjEnd_commutator Φ Ψ _ _

/-- The coercion `𝔢₇^ℂ → End 𝔓` preserves sums. -/
private lemma coe_add_e7Algebra (Φ Ψ : e7Algebra) :
    ((Φ + Ψ : e7Algebra) : Module.End ℂ FreudenthalSpace) = Φ + Ψ := rfl

/-- The coercion `𝔢₇^ℂ → End 𝔓` preserves differences. -/
private lemma coe_sub_e7Algebra (Φ Ψ : e7Algebra) :
    ((Φ - Ψ : e7Algebra) : Module.End ℂ FreudenthalSpace) = Φ - Ψ := rfl

/-- The component of the bracket of `𝔢₈^ℂ` in `𝔢₇^ℂ`. -/
lemma e8Bracket_fst_val (R S : E8Space) :
    (e8Bracket R S).fst.val = R.fst.val * S.fst.val - S.fst.val * R.fst.val +
      freudenthalCrossEnd R.snd.fst S.snd.snd.fst - freudenthalCrossEnd S.snd.fst R.snd.snd.fst
        := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := S
  simp only [e8Bracket, coe_add_e7Algebra, coe_sub_e7Algebra]

/-- The second component of the bracket of `𝔢₈^ℂ`, under `τγ`. -/
lemma splitConj_bracket_snd (Φ Ψ : Module.End ℂ FreudenthalSpace) (P Q P' Q' : FreudenthalSpace)
    (r r' s s' : ℂ) :
    freudenthalSplitConj.toFun (Φ P' - Ψ P + r • P' - r' • P + s • Q' - s' • Q) =
      freudenthalSplitConj.conjEnd Φ (freudenthalSplitConj.toFun P') -
          freudenthalSplitConj.conjEnd Ψ (freudenthalSplitConj.toFun P) +
          conj r • freudenthalSplitConj.toFun P' - conj r' • freudenthalSplitConj.toFun P +
        conj s • freudenthalSplitConj.toFun Q' - conj s' • freudenthalSplitConj.toFun Q := by
  rw [SplitConj.map_sub, SplitConj.map_add, SplitConj.map_sub, SplitConj.map_add,
    SplitConj.map_sub, freudenthalSplitConj_end, freudenthalSplitConj_end, SplitConj.map_smul,
    SplitConj.map_smul, SplitConj.map_smul, SplitConj.map_smul]

/-- The third component of the bracket of `𝔢₈^ℂ`, under `τγ`. -/
lemma splitConj_bracket_third (Φ Ψ : Module.End ℂ FreudenthalSpace)
    (P Q P' Q' : FreudenthalSpace) (r r' t t' : ℂ) :
    freudenthalSplitConj.toFun (Φ Q' - Ψ Q - r • Q' + r' • Q + t • P' - t' • P) =
      freudenthalSplitConj.conjEnd Φ (freudenthalSplitConj.toFun Q') -
          freudenthalSplitConj.conjEnd Ψ (freudenthalSplitConj.toFun Q) -
          conj r • freudenthalSplitConj.toFun Q' + conj r' • freudenthalSplitConj.toFun Q +
        conj t • freudenthalSplitConj.toFun P' - conj t' • freudenthalSplitConj.toFun P := by
  rw [SplitConj.map_sub, SplitConj.map_add, SplitConj.map_add, SplitConj.map_sub,
    SplitConj.map_sub, freudenthalSplitConj_end, freudenthalSplitConj_end, SplitConj.map_smul,
    SplitConj.map_smul, SplitConj.map_smul, SplitConj.map_smul]

/-- The component in `𝔢₇^ℂ` of the statement that `τγ` respects the bracket. -/
lemma e8SplitConj_bracket_fst (R S : E8Space) :
    (e8SplitConj.toFun (e8Bracket R S)).fst.val =
      (e8Bracket (e8SplitConj.toFun R) (e8SplitConj.toFun S)).fst.val := by
  rw [e8SplitConj_fst_val, e8Bracket_fst_val, e8Bracket_fst_val, conjEnd_bracket,
    e8SplitConj_fst_val, e8SplitConj_fst_val, e8SplitConj_snd, e8SplitConj_snd, e8SplitConj_third,
    e8SplitConj_third]

/-- `τγ` respects the bracket of `𝔢₈^ℂ`. -/
theorem e8SplitConj_bracket (R S : E8Space) :
    e8SplitConj.toFun (e8Bracket R S) = e8Bracket (e8SplitConj.toFun R) (e8SplitConj.toFun S) := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := S
  have h₁ := e8SplitConj_bracket_fst (Φ₁, P₁, Q₁, r₁, s₁, t₁) (Φ₂, P₂, Q₂, r₂, s₂, t₂)
  have h₂ := splitConj_bracket_snd Φ₁.val Φ₂.val P₁ Q₁ P₂ Q₂ r₁ r₂ s₁ s₂
  have h₃ := splitConj_bracket_third Φ₁.val Φ₂.val P₁ Q₁ P₂ Q₂ r₁ r₂ t₁ t₂
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact h₁
  · dsimp only [e8SplitConj, e8Bracket]
    exact h₂
  · dsimp only [e8SplitConj, e8Bracket]
    exact h₃
  · change conj (-(8⁻¹ * freudenthalSkew P₁ Q₂) + 8⁻¹ * freudenthalSkew P₂ Q₁ + s₁ * t₂ -
      s₂ * t₁) = -(8⁻¹ * freudenthalSkew (freudenthalSplitConj.toFun P₁) _) +
      8⁻¹ * freudenthalSkew (freudenthalSplitConj.toFun P₂) _ + conj s₁ * conj t₂ -
      conj s₂ * conj t₁
    simp only [freudenthalSkew_splitConj, map_add, map_sub, map_neg, map_mul, map_inv₀, map_ofNat]
  · change conj (4⁻¹ * freudenthalSkew P₁ P₂ + 2 * r₁ * s₂ - 2 * r₂ * s₁) =
      4⁻¹ * freudenthalSkew (freudenthalSplitConj.toFun P₁) _ + 2 * conj r₁ * conj s₂ -
      2 * conj r₂ * conj s₁
    simp only [freudenthalSkew_splitConj, map_add, map_sub, map_mul, map_inv₀, map_ofNat]
  · change conj (-(4⁻¹ * freudenthalSkew Q₁ Q₂) - 2 * r₁ * t₂ + 2 * r₂ * t₁) =
      -(4⁻¹ * freudenthalSkew (freudenthalSplitConj.toFun Q₁) _) - 2 * conj r₁ * conj t₂ +
      2 * conj r₂ * conj t₁
    simp only [freudenthalSkew_splitConj, map_add, map_sub, map_neg, map_mul, map_inv₀, map_ofNat]

/-- `τγ` commutes with the antilinear map `τλ` of Freudenthal's space. -/
lemma freudenthalKappa_splitConj (P : FreudenthalSpace) :
    freudenthalKappa (freudenthalSplitConj.toFun P) =
      freudenthalSplitConj.toFun (freudenthalKappa P) := by
  simp only [freudenthalKappa, freudenthalSplitConj, albertConj_splitConj, SplitConj.map_smul,
    map_neg, map_one]

/-- `τγ` takes the Hermitian form of `𝔢₈^ℂ` to its complex conjugate. -/
theorem e8Hermitian_splitConj (R S : E8Space) :
    e8Hermitian (e8SplitConj.toFun R) (e8SplitConj.toFun S) = conj (e8Hermitian R S) := by
  obtain ⟨Φ₁, P₁, Q₁, r₁, s₁, t₁⟩ := R
  obtain ⟨Φ₂, P₂, Q₂, r₂, s₂, t₂⟩ := S
  have h : kappaConj (freudenthalSplitConj.conjEnd Φ₁.val) ∘ₗ
      freudenthalSplitConj.conjEnd Φ₂.val =
      freudenthalSplitConj.conjEnd (kappaConj Φ₁.val ∘ₗ Φ₂.val) := LinearMap.ext fun P ↦ by
    change freudenthalKappa (freudenthalSplitConj.toFun (Φ₁.val (freudenthalSplitConj.toFun
      (freudenthalKappa (freudenthalSplitConj.toFun _))))) = freudenthalSplitConj.toFun
      (freudenthalKappa (Φ₁.val (freudenthalKappa _)))
    rw [freudenthalKappa_splitConj, freudenthalKappa_splitConj, SplitConj.invol]
  simp only [e8SplitConj, e8Hermitian, h, SplitConj.trace_conjEnd, freudenthalHermitian_splitConj,
    map_add, map_mul, map_inv₀, map_ofNat]

/-- The involution of the split form on `E₈`: the conjugation by `τγ`. -/
def e8Involution : GroupInvolution E8 :=
  e8SplitConj.involution e8Subgroup fun α hα ↦ by
    refine ⟨fun R S ↦ ?_, fun R S ↦ ?_⟩
    · simp only [SplitConj.conjEquiv_apply]
      rw [e8SplitConj_bracket, hα.left, e8SplitConj_bracket]
    · rw [SplitConj.conjEquiv_apply, SplitConj.conjEquiv_apply, e8Hermitian_splitConj, hα.right,
        e8Hermitian_splitConj, Complex.conj_conj]

/-! ### The groups `π^{C₂}_{a,b}` -/

/-- A topological group with an involution. -/
structure GroupWithInvolution where
  /-- The group. -/
  G : Type
  /-- It is a group. -/
  [group : Group G]
  /-- It has a topology. -/
  [top : TopologicalSpace G]
  /-- The involution. -/
  θ : GroupInvolution G

/-- The compact exceptional group of rank `n` with the involution of the split form, for `n` one of
`2, 4, 6, 7, 8`; for the other `n` the trivial group, without meaning. -/
def c2Exceptional : ℕ → GroupWithInvolution
  | 2 => ⟨G2, g2Involution⟩
  | 4 => ⟨F4, f4Involution⟩
  | 6 => ⟨E6, e6Involution⟩
  | 7 => ⟨E7, e7Involution⟩
  | 8 => ⟨E8, e8Involution⟩
  | _ => ⟨PUnit, ⟨.id _, fun _ ↦ rfl, continuous_id⟩⟩

/-- $`c2Exceptional n` is a group. -/
instance (n : ℕ) : Group (c2Exceptional n).G := (c2Exceptional n).group

/-- $`c2Exceptional n` is a topological space. -/
instance (n : ℕ) : TopologicalSpace (c2Exceptional n).G := (c2Exceptional n).top

/-- `π^{C₂}_{a,b}` of the compact exceptional group of rank `n`, for the involution of the split
form. -/
abbrev C2ExcPi (n a b : ℕ) : Type := (c2Exceptional n).θ.C2GroupPi a b

/-- For `n = 2` this is `G₂` with the conjugation by `γ`. -/
lemma c2ExcPi_two (a b : ℕ) : C2ExcPi 2 a b = g2Involution.C2GroupPi a b := rfl

end AtlasOfSpheres
