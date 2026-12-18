/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.RingTheory.MilnorK.PolynomialFiltration.GradedPiece
public import TauCeti.RingTheory.MilnorK.Ramification
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Constant classes of `K^M_*(F(T))`: degree zero and the residue at `T`

TauCeti has Milnor's exact sequence

`0 → K^M_{n+1}(F) → K^M_{n+1}(F(T)) → ⊕_P K^M_n(F[T]/P) → 0`

(`TauCeti.MilnorK.degreeMap_ratFunc_C_injective`,
`TauCeti.MilnorK.exact_degreeMap_ratFunc_C_ratFuncTotalResidue`,
`TauCeti.MilnorK.ratFuncTotalResidue_surjective` in `TauCeti/RingTheory/MilnorK/BassTate.lean`, since
its tag `main-2026-12-17`; until then this file proved it). What is left here is what that file does
not state:

* `surjective_map_ratFuncC_degree_zero`: in degree `0` the map `K^M_0(F) → K^M_0(F(T))` is onto.
* `ratFuncResidue_X_mul_ofUnit_X`: `∂_(T)(α{T}) = α` for `α ∈ K^M_n(F)`, and
  `ratFuncResidue_X_ofUnit_X_mul`: `∂_(T)({T}α) = (-1)^n α`. The sign is that of TauCeti's residue,
  which takes the uniformizer in the last slot.
-/

@[expose] public section

universe u

open TauCeti TauCeti.MilnorK Polynomial

noncomputable section

namespace TauCeti.MilnorK

variable (F : Type u) [Field F]

/-- **Degree `0`**: `K^M_0(F) → K^M_0(F(T))` is onto (and `⊕_P K^M_{-1}` is zero). -/
theorem surjective_map_ratFuncC_degree_zero {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) 0) :
    ∃ a ∈ degree F 0, MilnorK.map (RatFunc.C : F →+* RatFunc F) a = x := by
  have h0 : x ∈ polynomialFiltration F 0 0 := by
    rw [← iSup_polynomialFiltration,
      Submodule.mem_iSup_of_directed _ (polynomialFiltration_mono 0).directed_le] at hx
    obtain ⟨d, hd⟩ := hx
    rw [polynomialFiltration_eq_pow, pow_zero] at hd ⊢
    exact hd
  rw [polynomialFiltration_zero] at h0
  obtain ⟨a, ha, e⟩ := h0
  exact ⟨a, ha, by rwa [← RatFunc.algebraMap_eq_C]⟩

/-! ### The residue at `T` -/

/-- **`∂_(T)(α{T}) = α`** for a class `α` of `K^M_n(F)`, read in `F[T]/(T)`. -/
theorem ratFuncResidue_X_mul_ofUnit_X {n : ℕ} {α : MilnorK F} (hα : α ∈ degree F n) :
    ratFuncResidue F irreducible_X (MilnorK.map (RatFunc.C : F →+* RatFunc F) α *
        ofUnit (RatFunc.polyUnit (X : F[X]) X_ne_zero)) =
      MilnorK.map ((Ideal.Quotient.mk (Ideal.span {(X : F[X])})).comp C) α := by
  rw [degree_eq_span] at hα
  induction hα using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    set c : F →+* F[X] ⧸ Ideal.span {(X : F[X])} := (Ideal.Quotient.mk _).comp C
    set f : Fˣ →* (F[X] ⧸ Ideal.span {(X : F[X])})ˣ := Units.map (c : F →* _)
    have h := ratFuncResidue_symbol_ofFn_append (F := F) irreducible_X
      (fun i : Fin l.length ↦ f l[(i : ℕ)]) (fun i ↦ C (l[(i : ℕ)] : F))
      (fun i ↦ rfl) (fun i ↦ Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom l[(i : ℕ)])
      (fun i ↦ by simp) (RatFunc.polyUnit (X : F[X]) X_ne_zero) (by simp)
    rw [map_symbol, map_symbol, ← symbol_singleton, ← symbol_append]
    have e₁ : List.ofFn (fun i : Fin l.length ↦
        Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom l[(i : ℕ)]) =
        l.map (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom) :=
      List.ofFn_getElem_eq_map l (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom)
    have e₂ : List.ofFn (fun i : Fin l.length ↦ f l[(i : ℕ)]) =
        l.map f :=
      List.ofFn_getElem_eq_map l f
    rw [e₁, e₂] at h
    exact h
  | zero => rw [map_zero, zero_mul, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add]
  | smul k x _ hx => rw [map_zsmul, smul_mul_assoc, map_zsmul, hx, map_zsmul]

/-- **`∂_(T)({T}α) = (-1)^n α`** for `α ∈ K^M_n(F)`: with the uniformizer in the first slot,
TauCeti's residue has the sign of graded commutativity. Morel's residue, with
`∂([π][u₂]⋯) = [ū₂]⋯`, is `(-1)^n` times this one. -/
theorem ratFuncResidue_X_ofUnit_X_mul {n : ℕ} {α : MilnorK F} (hα : α ∈ degree F n) :
    ratFuncResidue F irreducible_X (ofUnit (RatFunc.polyUnit (X : F[X]) X_ne_zero) *
        MilnorK.map (RatFunc.C : F →+* RatFunc F) α) =
      (-1) ^ n * MilnorK.map ((Ideal.Quotient.mk (Ideal.span {(X : F[X])})).comp C) α := by
  rw [ofUnit_mul_of_mem_degree _ (map_mem_degree _ hα), ← ratFuncResidue_X_mul_ofUnit_X F hα]
  rcases neg_one_pow_eq_or (MilnorK (RatFunc F)) n with h | h <;>
    rcases Nat.even_or_odd n with hn | hn
  · rw [h, one_mul, hn.neg_one_pow, one_mul]
  · rw [hn.neg_one_pow] at h
    rw [hn.neg_one_pow, hn.neg_one_pow, neg_one_mul, neg_one_mul, map_neg]
  · rw [hn.neg_one_pow, hn.neg_one_pow, one_mul, one_mul]
  · rw [hn.neg_one_pow, hn.neg_one_pow, neg_one_mul, neg_one_mul, map_neg]

end TauCeti.MilnorK
