import AtlasOfSpheres.Theory.Steenrod.DualSteenrod
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Bialgebra.Primitive
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The primitive elements of the dual Steenrod algebra

`x` is primitive, `Δ x = x ⊗ 1 + 1 ⊗ x`, exactly when it is a sum of the elements `ξ₁^(2ⁱ)`
(`isPrimitiveElem_iff`). Over the Steenrod algebra `Ext¹(𝔽₂, 𝔽₂)` is the space of the primitive
elements; the `ξ₁^(2ⁱ)` are the classes `hᵢ`. (That identification is not proved here.)

Let `Lₖ` be the coefficient of `ξₖ` at the origin. `(Lₖ ⊗ 1) Δ` is the partial derivative `∂ₖ`, so
the derivatives of a primitive element are constants `cₖ`, and `x = ∑ cₖ ξₖ + y²`. `(1 ⊗ L₁) Δ` is
the derivation `ξₙ ↦ ξₙ₋₁²`, and `∑ cₙ ξₙ₋₁² = c₁` leaves only `c₁`. Then `y` is primitive, of
smaller degree.
-/

namespace AtlasOfSpheres.DualSteenrod

open scoped TensorProduct
open Finset Bialgebra MvPolynomial

/-- The partial derivative in the direction of `ξₖ₊₁`. -/
noncomputable def partialD (k : ℕ) : Derivation (ZMod 2) DualSteenrod DualSteenrod :=
  (pderiv k : Derivation (ZMod 2) (MvPolynomial ℕ (ZMod 2)) (MvPolynomial ℕ (ZMod 2)))

/-- `∂ₖ ξₙ₊₁` is `1` for `n = k` and `0` otherwise. -/
theorem partialD_ξ_succ (k n : ℕ) : partialD k (ξ (n + 1)) = if n = k then 1 else 0 := by
  change pderiv k (X n : MvPolynomial ℕ (ZMod 2)) = _
  rw [pderiv_X]
  simp only [Pi.single_apply, eq_comm]
  rfl

/-- `A_*` is generated as an algebra by the `ξₙ₊₁`. -/
theorem adjoin_ξ : Algebra.adjoin (ZMod 2) (Set.range fun n ↦ ξ (n + 1)) = ⊤ :=
  MvPolynomial.adjoin_range_X (R := ZMod 2) (σ := ℕ)

/-- Derivations out of `A_*` agree if they agree on the generators. -/
theorem derivation_ext {D₁ D₂ : Derivation (ZMod 2) DualSteenrod DualSteenrod}
    (h : ∀ n, D₁ (ξ (n + 1)) = D₂ (ξ (n + 1))) : D₁ = D₂ :=
  Derivation.ext_of_adjoin_eq_top (Set.range fun n ↦ ξ (n + 1)) adjoin_ξ (by
    rintro _ ⟨n, rfl⟩; exact h n)

/-- The coefficient of `ξₖ₊₁`. -/
noncomputable def coeffξ (k : ℕ) : DualSteenrod →ₗ[ZMod 2] ZMod 2 :=
  counitAlg.toLinearMap ∘ₗ (partialD k).toLinearMap

/-- `L_{k+1}` is a derivation at the counit: `L_{k+1}(a b) = L_{k+1}(a) ε(b) + ε(a) L_{k+1}(b)`. -/
theorem coeffξ_mul (k : ℕ) (a b : DualSteenrod) :
    coeffξ k (a * b) = coeffξ k a * counitAlg b + counitAlg a * coeffξ k b := by
  simp [coeffξ, Derivation.leibniz, mul_comm, add_comm]

/-- `L_{k+1}(1) = 0`. -/
theorem coeffξ_one (k : ℕ) : coeffξ k 1 = 0 := by simp [coeffξ]

/-- `L_{k+1}(ξₙ)`, the coefficient of `ξₖ₊₁` in `ξₙ`, is `1` for `n = k + 1` and `0` otherwise. -/
theorem coeffξ_ξ (k n : ℕ) : coeffξ k (ξ n) = if n = k + 1 then 1 else 0 := by
  cases n with
  | zero => simp [coeffξ_one]
  | succ n => simp [coeffξ, partialD_ξ_succ, apply_ite counitAlg]

/-- `L_{k+1}` vanishes on the powers `a^(2^(i+1))`, which are squares. -/
theorem coeffξ_pow_two_pow_succ (k i : ℕ) (a : DualSteenrod) : coeffξ k (a ^ 2 ^ (i + 1)) = 0 := by
  rw [pow_succ, pow_mul, sq, coeffξ_mul, mul_comm, ← two_mul]
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- `(L_{k+1} ⊗ 1) Δ`. -/
noncomputable def leftD (k : ℕ) : DualSteenrod →ₗ[ZMod 2] DualSteenrod :=
  TensorProduct.lid (ZMod 2) DualSteenrod ∘ₗ (coeffξ k).rTensor DualSteenrod ∘ₗ comulAlg.toLinearMap

/-- `(1 ⊗ L_{k+1}) Δ`. -/
noncomputable def rightD (k : ℕ) : DualSteenrod →ₗ[ZMod 2] DualSteenrod :=
  TensorProduct.rid (ZMod 2) DualSteenrod ∘ₗ (coeffξ k).lTensor DualSteenrod ∘ₗ comulAlg.toLinearMap

/-- The left counit law `(ε ⊗ 1) Δ = id`, after the identification `𝔽₂ ⊗ A_* = A_*`. -/
theorem counit_left_apply (a : DualSteenrod) :
    TensorProduct.lid (ZMod 2) DualSteenrod
      (counitAlg.toLinearMap.rTensor DualSteenrod (comulAlg a)) = a := by
  have h := congrArg (Algebra.TensorProduct.lid (ZMod 2) DualSteenrod)
    (DFunLike.congr_fun counit_left a)
  exact h.trans (AlgEquiv.apply_symm_apply _ a)

/-- The right counit law `(1 ⊗ ε) Δ = id`, after the identification `A_* ⊗ 𝔽₂ = A_*`. -/
theorem counit_right_apply (a : DualSteenrod) :
    TensorProduct.rid (ZMod 2) DualSteenrod
      (counitAlg.toLinearMap.lTensor DualSteenrod (comulAlg a)) = a := by
  have h := congrArg (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) DualSteenrod)
    (DFunLike.congr_fun counit_right a)
  exact h.trans (AlgEquiv.apply_symm_apply _ a)

/-- `(L_{k+1} ⊗ 1) Δ` is a derivation. -/
theorem leftD_mul (k : ℕ) (a b : DualSteenrod) :
    leftD k (a * b) = a * leftD k b + b * leftD k a := by
  have key (u v : DualSteenrod ⊗[ZMod 2] DualSteenrod) :
      TensorProduct.lid (ZMod 2) DualSteenrod ((coeffξ k).rTensor DualSteenrod (u * v)) =
        TensorProduct.lid (ZMod 2) DualSteenrod (counitAlg.toLinearMap.rTensor DualSteenrod u) *
          TensorProduct.lid (ZMod 2) DualSteenrod ((coeffξ k).rTensor DualSteenrod v) +
        TensorProduct.lid (ZMod 2) DualSteenrod (counitAlg.toLinearMap.rTensor DualSteenrod v) *
          TensorProduct.lid (ZMod 2) DualSteenrod ((coeffξ k).rTensor DualSteenrod u) := by
    induction u with
    | add u u' h h' => simp only [add_mul, mul_add, map_add, h, h']; ring
    | tmul x y =>
      induction v with
      | add v v' h h' => simp only [mul_add, add_mul, map_add, h, h']; ring
      | tmul x' y' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, coeffξ_mul, Algebra.smul_def, map_add,
          map_mul]
        ring
  have h := key (comulAlg a) (comulAlg b)
  rw [← map_mul, counit_left_apply, counit_left_apply] at h
  exact h

/-- `(1 ⊗ L_{k+1}) Δ` is a derivation. -/
theorem rightD_mul (k : ℕ) (a b : DualSteenrod) :
    rightD k (a * b) = a * rightD k b + b * rightD k a := by
  have key (u v : DualSteenrod ⊗[ZMod 2] DualSteenrod) :
      TensorProduct.rid (ZMod 2) DualSteenrod ((coeffξ k).lTensor DualSteenrod (u * v)) =
        TensorProduct.rid (ZMod 2) DualSteenrod (counitAlg.toLinearMap.lTensor DualSteenrod u) *
          TensorProduct.rid (ZMod 2) DualSteenrod ((coeffξ k).lTensor DualSteenrod v) +
        TensorProduct.rid (ZMod 2) DualSteenrod (counitAlg.toLinearMap.lTensor DualSteenrod v) *
          TensorProduct.rid (ZMod 2) DualSteenrod ((coeffξ k).lTensor DualSteenrod u) := by
    induction u with
    | add u u' h h' => simp only [add_mul, mul_add, map_add, h, h']; ring
    | tmul x y =>
      induction v with
      | add v v' h h' => simp only [mul_add, add_mul, map_add, h, h']; ring
      | tmul x' y' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, coeffξ_mul, Algebra.smul_def, map_add,
          map_mul]
        ring
  have h := key (comulAlg a) (comulAlg b)
  rw [← map_mul, counit_right_apply, counit_right_apply] at h
  exact h

/-- `(L_{k+1} ⊗ 1) Δ` is the partial derivative. -/
theorem leftD_eq (k : ℕ) (a : DualSteenrod) : leftD k a = partialD k a := by
  have h1 : leftD k 1 = 0 := by
    simp [leftD, Algebra.TensorProduct.one_def, coeffξ_one]
  let D : Derivation (ZMod 2) DualSteenrod DualSteenrod :=
    { leftD k with
      map_one_eq_zero' := h1
      leibniz' := fun a b ↦ leftD_mul k a b }
  have : D = partialD k := derivation_ext fun n ↦ by
    rw [partialD_ξ_succ]
    change leftD k (ξ (n + 1)) = _
    simp only [leftD, LinearMap.comp_apply, AlgHom.toLinearMap_apply, comulAlg_ξ, comulξ, map_sum,
      LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
    rw [sum_eq_single (n + 1, 0)]
    · by_cases h : n = k <;> simp [coeffξ_ξ, h]
    · rintro ⟨i, j⟩ h h'
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl; simp at h; simp [h] at h')
      simp [coeffξ_pow_two_pow_succ]
    · simp
  exact DFunLike.congr_fun this a

/-- `(1 ⊗ L₁) Δ ξₙ₊₁ = ξₙ²`. -/
theorem rightD_ξ_succ (n : ℕ) : rightD 0 (ξ (n + 1)) = ξ n ^ 2 := by
  simp only [rightD, LinearMap.comp_apply, AlgHom.toLinearMap_apply, comulAlg_ξ, comulξ, map_sum,
    LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
  rw [sum_eq_single (n, 1)]
  · simp [coeffξ_ξ]
  · rintro ⟨i, j⟩ h h'
    have : j ≠ 1 := by rintro rfl; simp at h; simp [h] at h'
    simp [coeffξ_ξ, this]
  · simp

/-- `(1 ⊗ L_{k+1}) Δ` vanishes on squares, as a derivation in characteristic `2`. -/
theorem rightD_sq (k : ℕ) (a : DualSteenrod) : rightD k (a ^ 2) = 0 := by
  have := charTwo DualSteenrod
  rw [sq, rightD_mul, CharTwo.add_self_eq_zero]

/-- `A_*` is a domain, as a polynomial ring over `𝔽₂`. -/
instance : IsDomain DualSteenrod := inferInstanceAs (IsDomain (MvPolynomial ℕ (ZMod 2)))

/-! ### Primitive elements -/

/-- The coproduct of the coalgebra structure is `comulAlg`. -/
theorem comul_eq (a : DualSteenrod) : Coalgebra.comul (R := ZMod 2) a = comulAlg a := rfl

/-- The partial derivatives of a primitive element are the constants `L_{k+1}(x)`. -/
theorem leftD_of_primitive {x : DualSteenrod} (hx : IsPrimitiveElem (ZMod 2) x) (k : ℕ) :
    partialD k x = algebraMap (ZMod 2) DualSteenrod (coeffξ k x) := by
  have h := hx.comul_eq_tmul_add_tmul
  rw [comul_eq] at h
  rw [← leftD_eq]
  simp [leftD, h, coeffξ_one, Algebra.smul_def]

/-- `(1 ⊗ L_{k+1}) Δ` of a primitive element is the constant `L_{k+1}(x)`. -/
theorem rightD_of_primitive {x : DualSteenrod} (hx : IsPrimitiveElem (ZMod 2) x) (k : ℕ) :
    rightD k x = algebraMap (ZMod 2) DualSteenrod (coeffξ k x) := by
  have h := hx.comul_eq_tmul_add_tmul
  rw [comul_eq] at h
  simp [rightD, h, coeffξ_one, Algebra.smul_def]

/-- The total degree in the generators. -/
noncomputable def deg (x : DualSteenrod) : ℕ :=
  MvPolynomial.totalDegree (σ := ℕ) (R := ZMod 2) x

/-- A polynomial whose partial derivatives all vanish is a square. -/
theorem exists_sq {z : DualSteenrod} (h : ∀ k, partialD k z = 0) :
    ∃ y, z = y ^ 2 ∧ deg z = deg y * 2 := by
  let z' : MvPolynomial ℕ (ZMod 2) := z
  have even : ∀ m ∈ z'.support, ∀ k, 2 ∣ m k := by
    intro m hm k
    by_contra hk
    have hk1 : m k ≠ 0 := by rintro h0; simp [h0] at hk
    have hm' : m - Finsupp.single k 1 + Finsupp.single k 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk1))
    have h0 : (pderiv k z').coeff (m - Finsupp.single k 1) = 0 := by
      have : pderiv k z' = 0 := h k
      rw [this]; rfl
    rw [coeff_pderiv, hm'] at h0
    have h1 : (((m - Finsupp.single k 1 : ℕ →₀ ℕ) k : ZMod 2) + 1) = 1 := by
      have : (m - Finsupp.single k 1 : ℕ →₀ ℕ) k = m k - 1 := by simp
      rw [this]
      have e : ((m k - 1 : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by omega)
      rw [e, zero_add]
    rw [h1, mul_one] at h0
    exact (mem_support_iff.1 hm) h0
  let y : MvPolynomial ℕ (ZMod 2) :=
    ∑ m ∈ z'.support, monomial (m.mapRange (· / 2) rfl) (z'.coeff m)
  have hy : expand 2 y = z' := by
    conv_rhs => rw [z'.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [expand_monomial]
    refine congrArg (monomial · _) (Finsupp.ext fun k ↦ ?_)
    simpa using Nat.mul_div_cancel' (even m hm k)
  refine ⟨y, ?_, ?_⟩
  · exact hy.symm.trans (expand_zmod y)
  · exact (congrArg totalDegree hy.symm).trans (totalDegree_expand y)

/-- `A_* ⊗ A_*` is a domain, as a polynomial ring over `𝔽₂`. -/
instance : IsDomain (DualSteenrod ⊗[ZMod 2] DualSteenrod) :=
  (MvPolynomial.tensorEquivSum (ZMod 2) ℕ ℕ (ZMod 2) : _ ≃ₐ[ZMod 2] _).toMulEquiv.isDomain _

/-- An element whose square is primitive is primitive, since squaring is injective on `A_* ⊗ A_*`.
-/
theorem isPrimitive_of_sq {y : DualSteenrod} (h : IsPrimitiveElem (ZMod 2) (y ^ 2)) :
    IsPrimitiveElem (ZMod 2) y := by
  rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul, comul_eq] at h ⊢
  have := charTwo (DualSteenrod ⊗[ZMod 2] DualSteenrod)
  have e : (comulAlg y - (1 ⊗ₜ y + y ⊗ₜ 1)) ^ 2 = 0 := by
    rw [sub_pow_char, add_pow_char, ← map_pow, h]
    simp
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e)

/-- `ξ₁^(2ⁱ)` is primitive. -/
theorem isPrimitiveElem_ξ_one_pow (i : ℕ) : IsPrimitiveElem (ZMod 2) (ξ 1 ^ 2 ^ i) := by
  have := charTwo (DualSteenrod ⊗[ZMod 2] DualSteenrod)
  rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul, comul_eq, map_pow, comulAlg_ξ]
  simp [comulξ, Nat.antidiagonal_succ, add_pow_char_pow]

/-- The coefficients of the generators are almost all zero. -/
theorem exists_bound (x : DualSteenrod) : ∃ N, ∀ k, N ≤ k → coeffξ k x = 0 := by
  let x' : MvPolynomial ℕ (ZMod 2) := x
  refine ⟨x'.vars.sup id + 1, fun k hk ↦ ?_⟩
  have h : pderiv k x' = 0 := pderiv_eq_zero_of_notMem_vars fun hm ↦ by
    have := le_sup (f := id) hm
    simp only [id] at this
    omega
  change counitAlg (pderiv k x' : DualSteenrod) = 0
  rw [h]
  exact map_zero _

/-- A primitive element is `c ξ₁` plus a square. -/
theorem exists_sq_of_primitive {x : DualSteenrod} (hx : IsPrimitiveElem (ZMod 2) x) :
    ∃ y, x - coeffξ 0 x • ξ 1 = y ^ 2 ∧ deg (x - coeffξ 0 x • ξ 1) = deg y * 2 := by
  obtain ⟨N, hN⟩ := exists_bound x
  -- the part of `x` in the derivatives
  have hz : ∀ k, partialD k (x - ∑ n ∈ range N, coeffξ n x • ξ (n + 1)) = 0 := by
    intro k
    rw [map_sub, leftD_of_primitive hx, map_sum]
    simp only [Derivation.map_smul, partialD_ξ_succ, smul_ite, smul_zero, sum_ite_eq', mem_range]
    split_ifs with h
    · simp [Algebra.smul_def]
    · simp [hN k (not_lt.1 h)]
  obtain ⟨y, hy, -⟩ := exists_sq hz
  -- the derivation `ξₙ ↦ ξₙ₋₁²` gives `∑ cₙ ξₙ² = c₀`
  have hr : ∑ n ∈ range N, coeffξ n x • ξ n ^ 2 =
      algebraMap (ZMod 2) DualSteenrod (coeffξ 0 x) := by
    have h := rightD_sq 0 y
    rw [← hy, map_sub, rightD_of_primitive hx, map_sum, sub_eq_zero] at h
    simpa only [map_smul, rightD_ξ_succ] using h.symm
  have h0 : ∀ m, coeffξ (m + 1) x = 0 := by
    intro m
    by_cases hm : m + 1 < N
    · have sq : (∑ n ∈ range N, coeffξ n x • ξ n - algebraMap (ZMod 2) DualSteenrod
          (coeffξ 0 x)) ^ 2 = 0 := by
        have := charTwo DualSteenrod
        have id2 (c : ZMod 2) : c ^ 2 = c := ZMod.pow_card c
        rw [sub_pow_char, sum_pow_char, ← map_pow, id2, sub_eq_zero]
        simpa only [smul_pow, id2] using hr
      have := congrArg (coeffξ m) (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 sq))
      rw [map_sum, Algebra.algebraMap_eq_smul_one, map_smul, coeffξ_one] at this
      simpa [coeffξ_ξ, hm] using this
    · exact hN _ (not_lt.1 hm)
  refine exists_sq fun k ↦ ?_
  have h1 : partialD k (ξ 1) = if 0 = k then 1 else 0 := partialD_ξ_succ k 0
  rw [map_sub, leftD_of_primitive hx, Derivation.map_smul, h1]
  cases k with
  | zero => simp [Algebra.smul_def]
  | succ k => simp [h0 k]

/-- A primitive element of degree `≤ n` is a sum of the `ξ₁^(2ⁱ)`, by induction on `n`. -/
theorem mem_span_of_deg_le (n : ℕ) : ∀ x : DualSteenrod, IsPrimitiveElem (ZMod 2) x → deg x ≤ n →
    x ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ ↦ ξ 1 ^ 2 ^ i) := by
  have := charTwo DualSteenrod
  induction n with
  | zero =>
    intro x hx hd
    have hc := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hd)
    obtain ⟨c, rfl⟩ : ∃ c, x = algebraMap (ZMod 2) DualSteenrod c := ⟨_, hc⟩
    have h0 := hx.counit_eq_zero
    rw [Bialgebra.counit_algebraMap] at h0
    simp [h0]
  | succ n ih =>
    intro x hx hd
    obtain ⟨y, hy, hdeg⟩ := exists_sq_of_primitive hx
    have hξ : IsPrimitiveElem (ZMod 2) (ξ 1) := by simpa using isPrimitiveElem_ξ_one_pow 0
    have hp : IsPrimitiveElem (ZMod 2) y := isPrimitive_of_sq (hy ▸ hx.sub (hξ.smul _))
    have hdy : deg y ≤ n := by
      have h1 : deg (x - coeffξ 0 x • ξ 1) ≤ max (deg x) 1 :=
        (totalDegree_sub _ _).trans (max_le_max le_rfl
          ((totalDegree_smul_le _ _).trans (totalDegree_X (R := ZMod 2) 0).le))
      omega
    have hys := ih y hp hdy
    have hsq : y ^ 2 ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ ↦ ξ 1 ^ 2 ^ i) := by
      clear hy hdeg hp hdy
      induction hys using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact Submodule.subset_span ⟨i + 1, by simp only [pow_succ, pow_mul]⟩
      | zero => simp
      | add a b _ _ ha hb => rw [add_pow_char]; exact add_mem ha hb
      | smul c a _ ha => rw [smul_pow]; exact Submodule.smul_mem _ _ ha
    rw [← sub_add_cancel x (coeffξ 0 x • ξ 1), hy]
    exact add_mem hsq (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))

/-- **The primitive elements of `A_*` are the sums of the `ξ₁^(2ⁱ)`.** -/
theorem isPrimitiveElem_iff {x : DualSteenrod} : IsPrimitiveElem (ZMod 2) x ↔
    x ∈ Submodule.span (ZMod 2) (Set.range fun i : ℕ ↦ ξ 1 ^ 2 ^ i) := by
  refine ⟨fun h ↦ mem_span_of_deg_le _ x h le_rfl, fun h ↦ ?_⟩
  induction h using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact isPrimitiveElem_ξ_one_pow i
  | zero => exact Coalgebra.IsSkewPrimitiveElem.zero
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha => exact ha.smul c

end AtlasOfSpheres.DualSteenrod
