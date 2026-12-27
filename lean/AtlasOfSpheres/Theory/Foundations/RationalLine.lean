module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Module

/-!
# Groups of rational rank zero and one

A commutative group $`A` is a _rational line_ if $`A \otimes \mathbb{Q} \cong \mathbb{Q}`. This file
states the property by elements (`AtlasOfSpheres.IsRationalLine`): some $`a \in A` has infinite
order, and every $`x \in A` has a nonzero power that is a power of $`a`. In this form it can be
followed through the long exact sequences of homotopy groups, which are not known to consist of
finitely generated groups.

## Main definitions

* `AtlasOfSpheres.IsRationalLine`: the property.

## Main results

* `AtlasOfSpheres.isMulTorsion_of_ker`, `AtlasOfSpheres.IsRationalLine.of_hom`: torsion groups and
  rational lines go from the target to the source of a homomorphism with torsion kernel, for the
  second if a power of every element of the target is in the image.
* `AtlasOfSpheres.IsRationalLine.nonempty_tensor`: $`A \otimes \mathbb{Q} \cong \mathbb{Q}`.

*Generality.* The groups are commutative and written multiplicatively, as homotopy groups are in
mathlib; no finiteness is assumed.

No source was read for this file.
-/

@[expose] public section

open scoped TensorProduct

namespace AtlasOfSpheres

variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]

/-- The group has rational rank one: some element $`a` has infinite order, and every element has a
nonzero power that is a power of $`a`. -/
def IsRationalLine (A : Type*) [CommGroup A] : Prop :=
  ∃ a : A, ¬ IsOfFinOrder a ∧ ∀ x : A, ∃ k : ℤ, k ≠ 0 ∧ ∃ m : ℤ, x ^ k = a ^ m

/-- An element with a nonzero power of finite order has finite order. -/
lemma isOfFinOrder_of_zpow {x : A} {k : ℤ} (hk : k ≠ 0) (h : IsOfFinOrder (x ^ k)) :
    IsOfFinOrder x := by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
  exact isOfFinOrder_iff_zpow_eq_one.2 ⟨k * n, mul_ne_zero hk hn, by rw [zpow_mul, hx]⟩

/-- A power of an element of infinite order is trivial only for the exponent zero. -/
lemma eq_zero_of_isOfFinOrder_zpow {a : A} (ha : ¬ IsOfFinOrder a) {m : ℤ}
    (h : IsOfFinOrder (a ^ m)) : m = 0 := by
  by_contra hm
  exact ha (isOfFinOrder_of_zpow hm h)

/-- A homomorphism with torsion kernel to a torsion group has a torsion source. -/
theorem isMulTorsion_of_ker (φ : A →* B) (hφ : ∀ x, φ x = 1 → IsOfFinOrder x)
    (hB : IsMulTorsion B) : IsMulTorsion A := fun x ↦ by
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_zpow_eq_one.1 (hB (φ x))
  exact isOfFinOrder_of_zpow hn (hφ _ (by rw [map_zpow, hx]))

/-- A group with an isomorphism to the integers is a rational line. -/
theorem IsRationalLine.of_addEquiv_int (e : Additive A ≃+ ℤ) : IsRationalLine A := by
  refine ⟨(e.symm 1).toMul, fun h ↦ ?_, fun x ↦ ⟨1, one_ne_zero, e (Additive.ofMul x), ?_⟩⟩
  · obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
    have h' : n • e.symm 1 = 0 := congrArg Additive.ofMul hx
    rw [← map_zsmul, map_eq_zero_iff e.symm e.symm.injective] at h'
    exact hn (by simpa using h')
  · rw [zpow_one]
    apply Additive.ofMul.injective
    change _ = e (Additive.ofMul x) • e.symm 1
    rw [← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply]

/-- *A rational line, from the target to the source*: this holds for a homomorphism with torsion
kernel such that every element of the target has a nonzero power in the image. -/
theorem IsRationalLine.of_hom (φ : A →* B) (hφ : ∀ x, φ x = 1 → IsOfFinOrder x)
    (hc : ∀ y, ∃ k : ℤ, k ≠ 0 ∧ ∃ x, φ x = y ^ k) (hB : IsRationalLine B) : IsRationalLine A := by
  obtain ⟨b, hb, hB⟩ := hB
  obtain ⟨k, hk, a, ha⟩ := hc b
  refine ⟨a, fun h ↦ hb (isOfFinOrder_of_zpow hk (ha ▸ φ.isOfFinOrder h)), fun x ↦ ?_⟩
  obtain ⟨l, hl, m, hx⟩ := hB (φ x)
  have h1 : φ (x ^ (l * k) * (a ^ m)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_zpow, map_zpow, ha, zpow_mul, hx, ← zpow_mul, ← zpow_mul,
      mul_comm m k, mul_inv_cancel]
  obtain ⟨n, hn, h2⟩ := isOfFinOrder_iff_zpow_eq_one.1 (hφ _ h1)
  refine ⟨l * k * n, mul_ne_zero (mul_ne_zero hl hk) hn, m * n, ?_⟩
  rw [mul_zpow, inv_zpow, mul_inv_eq_one] at h2
  rw [zpow_mul, h2, zpow_mul]

/-- A rational line maps to a rational line if the image of a generating element has infinite order
and every element of the target has a nonzero power in the image. -/
theorem IsRationalLine.map (φ : A →* B) (hc : ∀ y, ∃ k : ℤ, k ≠ 0 ∧ ∃ x, φ x = y ^ k)
    (hA : IsRationalLine A) (hφ : ∀ x, ¬ IsOfFinOrder x → ¬ IsOfFinOrder (φ x)) :
    IsRationalLine B := by
  obtain ⟨a, ha, hA⟩ := hA
  refine ⟨φ a, hφ a ha, fun y ↦ ?_⟩
  obtain ⟨k, hk, x, hx⟩ := hc y
  obtain ⟨l, hl, m, hm⟩ := hA x
  exact ⟨k * l, mul_ne_zero hk hl, m, by rw [zpow_mul, ← hx, ← map_zpow, hm, map_zpow]⟩

/-- $`A \otimes \mathbb{Q} \cong \mathbb{Q}` for a rational line $`A`. -/
theorem IsRationalLine.nonempty_tensor {A : Type} [CommGroup A] (h : IsRationalLine A) :
    Nonempty (Additive A ⊗[ℤ] ℚ ≃+ ℚ) := by
  obtain ⟨a, ha, hA⟩ := h
  let f : ℤ →ₗ[ℤ] Additive A := LinearMap.toSpanSingleton ℤ _ (Additive.ofMul a)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun m hm ↦
    eq_zero_of_isOfFinOrder_zpow ha (isOfFinOrder_iff_zpow_eq_one.2
      ⟨1, one_ne_zero, by rw [zpow_one]; exact congrArg Additive.toMul hm⟩)
  let g := (f.rTensor ℚ).comp (TensorProduct.lid ℤ ℚ).symm.toLinearMap
  have hg (q : ℚ) : g q = Additive.ofMul a ⊗ₜ q := by
    change f 1 ⊗ₜ q = _
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  have hinj : Function.Injective g :=
    (Module.Flat.rTensor_preserves_injective_linearMap f hf).comp
      (TensorProduct.lid ℤ ℚ).symm.injective
  have hsurj : Function.Surjective g := fun t ↦ by
    induction t with
    | add s t hs ht =>
      obtain ⟨u, rfl⟩ := hs
      obtain ⟨v, rfl⟩ := ht
      exact ⟨u + v, map_add _ _ _⟩
    | tmul x q =>
      obtain ⟨k, hk, m, hx⟩ := hA x.toMul
      have hx' : k • x = m • Additive.ofMul a := congrArg Additive.ofMul hx
      refine ⟨m • (q / k), ?_⟩
      have hq : q = k • (q / k) := by
        rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hk)]
      conv_rhs => rw [hq, ← TensorProduct.smul_tmul, hx', TensorProduct.smul_tmul]
      exact hg _
  exact ⟨(LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).symm.toAddEquiv⟩

end AtlasOfSpheres
