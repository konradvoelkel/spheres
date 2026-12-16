/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.RingTheory.Valuation.Discrete.Order
public import Mathlib.RingTheory.Valuation.Extension

/-!
# The order of vanishing along an extension of valuations

## Main results

* `Valuation.le_one_iff_zero_le_ord`, `Valuation.lt_one_iff_zero_lt_ord`: the valuation ring and its
  maximal ideal in terms of the order.
* `Valuation.ord_eq_zero_of_eq_one`, `Valuation.eq_one_of_ord_eq_zero`: the elements of order zero
  are those of value one.
* `Valuation.ord_algebraMap_eq_mul_ord`: along an extension of `ℤᵐ⁰`-valued valuations the order is
  multiplied by the ramification index, the order of a uniformizer.
* `Valuation.hasExtension_of_ord_eq_mul`: conversely, a homomorphism that multiplies the order by a
  positive number is an extension of valuations.
* `Valuation.IsEquiv.eq_of_ord_eq_one`: two equivalent valuations that both take the order one are
  equal.
-/

public section

open scoped WithZero

namespace Valuation

section

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- A non-zero element is integral exactly when its order is not negative. -/
theorem le_one_iff_zero_le_ord {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ v.ord x := by
  rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 hx), ← WithZero.exp_zero,
    WithZero.exp_le_exp]
  omega

/-- A non-zero element lies in the maximal ideal exactly when its order is positive. -/
theorem lt_one_iff_zero_lt_ord {x : F} (hx : x ≠ 0) : v x < 1 ↔ 0 < v.ord x := by
  rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 hx), ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  omega

variable {v} in
/-- An element of value one has order zero. -/
theorem ord_eq_zero_of_eq_one {x : F} (h : v x = 1) : v.ord x = 0 := by
  rw [Valuation.ord_def, h, WithZero.log_one, neg_zero]

variable {v} in
/-- A non-zero element of order zero has value one. -/
theorem eq_one_of_ord_eq_zero {x : F} (hx : x ≠ 0) (h : v.ord x = 0) : v x = 1 := by
  rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 hx), h, neg_zero, WithZero.exp_zero]

/-- If the units of a field map to elements of order zero, the field maps into the valuation
ring. -/
theorem map_le_one_of_forall_ord_eq_zero {K : Type*} [Field K] (φ : K →+* F)
    (h : ∀ a : Kˣ, v.ord (φ a) = 0) (a : K) : v (φ a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (le_one_iff_zero_le_ord v ((_root_.map_ne_zero φ).2 ha)).2 (h (Units.mk0 a ha)).ge

/-- A homomorphism of fields that multiplies the orders by a positive number is an extension of
valuations. -/
theorem hasExtension_of_ord_eq_mul {E : Type*} [Field E] [Algebra F E] (w : Valuation E ℤᵐ⁰)
    {e : ℤ} (he : 0 < e) (h : ∀ r : F, w.ord (algebraMap F E r) = e * v.ord r) :
    v.HasExtension w := by
  refine ⟨Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : algebraMap F E x ≠ 0 := (_root_.map_ne_zero _).2 hx
  rw [Valuation.comap_apply, le_one_iff_zero_le_ord v hx, le_one_iff_zero_le_ord w hx', h]
  exact ⟨fun h0 ↦ mul_nonneg he.le h0, fun h0 ↦ nonneg_of_mul_nonneg_right h0 he⟩

end

/-- If a ring maps into the elements of valuation at most one, its units have order zero. -/
theorem ord_eq_zero_of_forall_le_one {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {R : Type*}
    [CommRing R] (φ : R →+* F) (h : ∀ r, v (φ r) ≤ 1) (u : Rˣ) : v.ord (φ u) = 0 := by
  have h₃ : v (φ u) * v (φ ((u⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine ord_eq_zero_of_eq_one (le_antisymm (h _) ?_)
  rw [← h₃]
  exact mul_le_of_le_one_right' (h _)

/-- Along an extension of valuations the order is multiplied by the ramification index, the order
of a uniformizer. -/
theorem ord_algebraMap_eq_mul_ord {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ)
    (ht : v.ord (t : F) = 1) (r : F) :
    w.ord (algebraMap F E r) = w.ord (algebraMap F E (t : F)) * v.ord r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have ht0 : (t : F) ≠ 0 := t.ne_zero
  have h1 : v (r / (t : F) ^ v.ord r) = 1 :=
    eq_one_of_ord_eq_zero (div_ne_zero hr (zpow_ne_zero _ ht0)) (by
      rw [Valuation.ord_div_zpow v hr ht0, ht, mul_one, sub_self])
  have h2 : w (algebraMap F E (r / (t : F) ^ v.ord r)) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff v w _).2 h1
  have h3 : w.ord (algebraMap F E r / algebraMap F E (t : F) ^ v.ord r) = 0 := by
    rw [← map_zpow₀, ← map_div₀, ord_eq_zero_of_eq_one h2]
  rw [Valuation.ord_div_zpow w ((map_ne_zero _).2 hr) ((map_ne_zero _).2 ht0)] at h3
  linarith [mul_comm (v.ord r) (w.ord (algebraMap F E (t : F)))]

/-- Two equivalent valuations that both take the order one are equal. -/
theorem IsEquiv.eq_of_ord_eq_one {F : Type*} [Field F] {v w : Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    {s t : Fˣ} (hs : v.ord (s : F) = 1) (ht : w.ord (t : F) = 1) : v = w := by
  have : v.HasExtension w := ⟨h⟩
  have key := ord_algebraMap_eq_mul_ord v w s hs
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at key
  have hpos : 0 ≤ w.ord (s : F) := by
    rw [← le_one_iff_zero_le_ord w s.ne_zero, ← h.le_one_iff_le_one,
      le_one_iff_zero_le_ord v s.ne_zero, hs]
    exact zero_le_one
  have he : w.ord (s : F) = 1 := Int.eq_one_of_mul_eq_one_right hpos ((key t).symm.trans ht)
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero]
  rw [valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 hx),
    valuation_eq_exp_neg_ord w (w.ne_zero_iff.2 hx), key x, he, one_mul]

end Valuation
