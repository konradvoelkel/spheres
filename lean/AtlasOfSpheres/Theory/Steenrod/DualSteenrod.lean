import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The dual Steenrod algebra at the prime 2

`A_* = 𝔽₂[ξ₁, ξ₂, …]`, `|ξₙ| = 2ⁿ - 1`, with Milnor's coproduct
`Δ ξₙ = ∑ᵢ ξₙ₋ᵢ^(2ⁱ) ⊗ ξᵢ` (`ξ₀ = 1`), as a bialgebra over `𝔽₂` (Milnor, *The Steenrod algebra and
its dual*, 1958). It is defined by these formulas, not as the dual of the algebra of stable
operations; that the two agree is Milnor's theorem, which is not used and not claimed.

Coassociativity is checked on the generators, where it is
`(Δ ⊗ 1) Δ ξₙ = ∑_{i+j+k=n} ξₖ^(2^(i+j)) ⊗ ξⱼ^(2ⁱ) ⊗ ξᵢ = (1 ⊗ Δ) Δ ξₙ`, by the Frobenius.
-/

namespace AtlasOfSpheres

open scoped TensorProduct
open Finset

/-- The dual Steenrod algebra at `2`: the polynomial ring on `ξₙ₊₁`, `n : ℕ`. -/
def DualSteenrod : Type := MvPolynomial ℕ (ZMod 2)

namespace DualSteenrod

/-- `A_*` is a commutative ring, as a polynomial ring. -/
noncomputable instance : CommRing DualSteenrod :=
  inferInstanceAs (CommRing (MvPolynomial ℕ (ZMod 2)))

/-- `A_*` is an algebra over `𝔽₂`. -/
noncomputable instance : Algebra (ZMod 2) DualSteenrod :=
  inferInstanceAs (Algebra (ZMod 2) (MvPolynomial ℕ (ZMod 2)))

/-- `A_*` is nontrivial. -/
instance : Nontrivial DualSteenrod := inferInstanceAs (Nontrivial (MvPolynomial ℕ (ZMod 2)))

/-- `A_*` is a free `𝔽₂`-module, on the monomials. -/
instance : Module.Free (ZMod 2) DualSteenrod :=
  inferInstanceAs (Module.Free (ZMod 2) (MvPolynomial ℕ (ZMod 2)))

/-- The generators, with `ξ₀ = 1`. -/
noncomputable def ξ : ℕ → DualSteenrod
  | 0 => 1
  | n + 1 => (MvPolynomial.X n : MvPolynomial ℕ (ZMod 2))

/-- `ξ₀ = 1`, by convention. -/
@[simp] theorem ξ_zero : ξ 0 = 1 := rfl

/-- Algebra maps out of `A_*` are families of elements. -/
noncomputable def lift {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (f : ℕ → B) :
    DualSteenrod →ₐ[ZMod 2] B :=
  (MvPolynomial.aeval f : MvPolynomial ℕ (ZMod 2) →ₐ[ZMod 2] B)

/-- `lift f` sends `ξₙ₊₁` to `f n`. -/
@[simp] theorem lift_ξ_succ {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (f : ℕ → B) (n : ℕ) :
    lift f (ξ (n + 1)) = f n :=
  MvPolynomial.aeval_X f n

/-- Algebra maps out of `A_*` agree if they agree on the generators `ξₙ₊₁`. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra (ZMod 2) B]
    {f g : DualSteenrod →ₐ[ZMod 2] B} (h : ∀ n, f (ξ (n + 1)) = g (ξ (n + 1))) : f = g :=
  MvPolynomial.algHom_ext (A := B) (f := f) (g := g) h

/-- Milnor's formula for `Δ ξₙ`. -/
noncomputable def comulξ (n : ℕ) : DualSteenrod ⊗[ZMod 2] DualSteenrod :=
  ∑ p ∈ antidiagonal n, (ξ p.1 ^ 2 ^ p.2) ⊗ₜ ξ p.2

/-- The coproduct. -/
noncomputable def comulAlg : DualSteenrod →ₐ[ZMod 2] DualSteenrod ⊗[ZMod 2] DualSteenrod :=
  lift fun n ↦ comulξ (n + 1)

/-- The counit: `ξₙ ↦ 0` for `n ≥ 1`. -/
noncomputable def counitAlg : DualSteenrod →ₐ[ZMod 2] ZMod 2 := lift fun _ ↦ 0

/-- The coproduct of `ξₙ` is given by Milnor's formula. -/
@[simp] theorem comulAlg_ξ (n : ℕ) : comulAlg (ξ n) = comulξ n := by
  cases n with
  | zero => simp [comulξ, Algebra.TensorProduct.one_def]
  | succ n => exact lift_ξ_succ _ n

/-- The counit sends `ξ₀ = 1` to `1` and every `ξₙ`, `n ≥ 1`, to `0`. -/
theorem counitAlg_ξ (n : ℕ) : counitAlg (ξ n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => exact (lift_ξ_succ _ n).trans (by simp)

/-- A nontrivial `𝔽₂`-algebra has characteristic `2`. -/
theorem charTwo (B : Type*) [CommRing B] [Algebra (ZMod 2) B] [Nontrivial B] : CharP B 2 :=
  (Algebra.charP_iff (ZMod 2) B 2).1 inferInstance

/-- The Frobenius on sums of pure tensors. -/
theorem sum_tmul_pow {ι B C : Type*} [CommRing B] [Algebra (ZMod 2) B] [CommRing C]
    [Algebra (ZMod 2) C] [Nontrivial (B ⊗[ZMod 2] C)] (s : Finset ι) (f : ι → B) (g : ι → C)
    (k : ℕ) : (∑ i ∈ s, f i ⊗ₜ[ZMod 2] g i) ^ 2 ^ k = ∑ i ∈ s, (f i ^ 2 ^ k) ⊗ₜ (g i ^ 2 ^ k) := by
  have := charTwo (B ⊗[ZMod 2] C)
  rw [sum_pow_char_pow]
  simp

/-- `A_* ⊗ A_*` is nontrivial. -/
instance : Nontrivial (DualSteenrod ⊗[ZMod 2] DualSteenrod) :=
  ((Algebra.TensorProduct.lmul' (S := ZMod 2) (ZMod 2)).comp
    (Algebra.TensorProduct.map counitAlg counitAlg)).toRingHom.domain_nontrivial

/-- **Coassociativity**: `(Δ ⊗ 1) Δ = (1 ⊗ Δ) Δ`, checked on the generators by the Frobenius. -/
theorem comul_coassoc : (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2)
    DualSteenrod DualSteenrod DualSteenrod).toAlgHom.comp
      ((Algebra.TensorProduct.map comulAlg (.id (ZMod 2) DualSteenrod)).comp comulAlg) =
    (Algebra.TensorProduct.map (.id (ZMod 2) DualSteenrod) comulAlg).comp comulAlg := by
  refine algHom_ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, comulAlg_ξ]
  generalize n + 1 = m
  have l : (Algebra.TensorProduct.assoc (ZMod 2) (ZMod 2) (ZMod 2) DualSteenrod DualSteenrod
      DualSteenrod) ((Algebra.TensorProduct.map comulAlg (.id (ZMod 2) DualSteenrod)) (comulξ m)) =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1,
        (ξ q.1 ^ 2 ^ (q.2 + p.2)) ⊗ₜ[ZMod 2] ((ξ q.2 ^ 2 ^ p.2) ⊗ₜ[ZMod 2] ξ p.2) := by
    simp only [comulξ, map_sum, Algebra.TensorProduct.map_tmul, map_pow, comulAlg_ξ, sum_tmul_pow,
      TensorProduct.sum_tmul, AlgHom.id_apply, Algebra.TensorProduct.assoc_tmul, ← pow_mul,
      ← pow_add]
  have r : (Algebra.TensorProduct.map (.id (ZMod 2) DualSteenrod) comulAlg) (comulξ m) =
      ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2,
        (ξ p.1 ^ 2 ^ p.2) ⊗ₜ[ZMod 2] ((ξ q.1 ^ 2 ^ q.2) ⊗ₜ[ZMod 2] ξ q.2) := by
    simp only [comulξ, map_sum, Algebra.TensorProduct.map_tmul, comulAlg_ξ,
      TensorProduct.tmul_sum, AlgHom.id_apply]
  refine l.trans (Eq.trans ?_ r.symm)
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    constructor <;> grind
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    constructor <;> grind
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2]
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp [h.2]
  · rintro ⟨⟨a, b⟩, c, d⟩ _
    rfl

/-- The left counit law `(ε ⊗ 1) Δ = id`. -/
theorem counit_left : (Algebra.TensorProduct.map counitAlg (.id (ZMod 2) DualSteenrod)).comp
    comulAlg = (Algebra.TensorProduct.lid (ZMod 2) DualSteenrod).symm := by
  refine algHom_ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, comulAlg_ξ]
  generalize n + 1 = m
  simp only [comulξ, map_sum, Algebra.TensorProduct.map_tmul, map_pow, counitAlg_ξ,
    AlgHom.id_apply]
  rw [sum_eq_single (0, m)]
  · simp
  · rintro ⟨i, j⟩ h h'
    have : i ≠ 0 := by rintro rfl; simp at h; simp [h] at h'
    simp [this]
  · simp

/-- The right counit law `(1 ⊗ ε) Δ = id`. -/
theorem counit_right : (Algebra.TensorProduct.map (.id (ZMod 2) DualSteenrod) counitAlg).comp
    comulAlg = (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) DualSteenrod).symm := by
  refine algHom_ext fun n ↦ ?_
  simp only [AlgHom.comp_apply, comulAlg_ξ]
  generalize n + 1 = m
  simp only [comulξ, map_sum, Algebra.TensorProduct.map_tmul, counitAlg_ξ, AlgHom.id_apply]
  rw [sum_eq_single (m, 0)]
  · simp
  · rintro ⟨i, j⟩ h h'
    have : j ≠ 0 := by rintro rfl; simp at h; simp [h] at h'
    simp [this]
  · simp

/-- The dual Steenrod algebra as a bialgebra. -/
noncomputable instance : Bialgebra (ZMod 2) DualSteenrod :=
  Bialgebra.ofAlgHom comulAlg counitAlg comul_coassoc counit_left counit_right

end DualSteenrod

end AtlasOfSpheres
