import AtlasOfSpheres.Theory.Motivic.MotivicSpin
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Homomorphisms into the split spin groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. The common part of the maps
`SL₂ → Spin₃`, `Sp₄ → Spin₅`, `SL₄ → Spin₆` (`SpinCoincidences.lean`) and `G₂ → Spin₇`
(`SplitG2Spin.lean`).

A representation of the split Clifford algebra is an algebra homomorphism `φ : C → A`. If it is
injective on the even and on the odd part, a homomorphism `ρ : G → A` lifts to `Spinₙ` as soon as
every `ρ g` is the value of an even element, normalizes the vectors, and the reversal of the
element is mapped to `ρ g⁻¹`.

* `spinLift`: this lift, with `spinLift_spec : φ (spinLift g) = ρ g`; it is the only one
  (`splitSpin_ext`).
* `apply_reverse_of_anti`: the reversal, read on `A` as an anti-automorphism.
* `eq_zero_of_even`, `eq_zero_of_odd`: `φ` is injective on both parts if it maps each of them onto
  `A` and the rank of `A` is half the rank of the Clifford algebra (`n` odd).
* `injective_of_surjective_clifford`: `φ` is injective if it is onto and the ranks agree (`n` even).

## Generality

The algebra `A` and the group `G` are arbitrary; the ring is any commutative ring, `2` need not be
invertible. No source was read for this file.
-/

universe u

open CliffordAlgebra Module

noncomputable section

namespace AtlasOfSpheres

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The rank of the split form of rank `n`. -/
lemma finrank_splitModule [Nontrivial R] : finrank R (SplitModule R n) = n := by
  simp only [SplitModule, finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

variable {A : Type u} [Ring A] [Algebra R A] (φ : SplitClifford R n →ₐ[R] A)

section Injective

variable [Free R A] [Module.Finite R A]

/-- A surjective linear map between finite free modules of the same rank is injective. -/
lemma injective_of_surjective_of_finrank [Nontrivial R] {M N : Type*} [AddCommGroup M] [Module R M]
    [Free R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (h : finrank R M = finrank R N) :
    Function.Injective f := by
  let e := LinearEquiv.ofFinrankEq M N h
  have := OrzechProperty.injective_of_surjective_endomorphism (e.symm.toLinearMap ∘ₗ f)
    (e.symm.surjective.comp hf)
  exact fun x y hxy ↦ this (congrArg e.symm hxy)

/-- A representation that is onto, on an algebra of the rank of the Clifford algebra, is
injective. -/
theorem injective_of_surjective_clifford (hs : Function.Surjective φ)
    (hr : ∀ [Nontrivial R], finrank R A = 2 ^ n) : Function.Injective φ := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (SplitClifford R n)
    exact Function.injective_of_subsingleton _
  refine injective_of_surjective_of_finrank φ.toLinearMap hs ?_
  rw [CliffordAlgebra.finrank_eq_two_pow, finrank_splitModule, hr]

variable (h₀ : ∀ a, ∃ x ∈ evenOdd (splitForm R n) 0, φ x = a)
  (h₁ : ∀ a, ∃ x ∈ evenOdd (splitForm R n) 1, φ x = a)
  (hr : ∀ [Nontrivial R], 2 * finrank R A = 2 ^ n)

include h₀ h₁ hr in
/-- The representation on the even and on the odd part together. -/
lemma injective_evenOdd : Function.Injective
    ((φ.toLinearMap ∘ₗ (evenOdd (splitForm R n) 0).subtype).prodMap
      (φ.toLinearMap ∘ₗ (evenOdd (splitForm R n) 1).subtype)) := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (evenOdd (splitForm R n) 0 × evenOdd (splitForm R n) 1)
    exact Function.injective_of_subsingleton _
  let e := Submodule.prodEquivOfIsCompl _ _ (evenOdd_isCompl (splitForm R n))
  have hinj := injective_of_surjective_of_finrank
    ((φ.toLinearMap ∘ₗ (evenOdd (splitForm R n) 0).subtype).prodMap
      (φ.toLinearMap ∘ₗ (evenOdd (splitForm R n) 1).subtype) ∘ₗ e.symm.toLinearMap) (by
    rintro ⟨a, b⟩
    obtain ⟨x, hx, rfl⟩ := h₀ a
    obtain ⟨y, hy, rfl⟩ := h₁ b
    exact ⟨e (⟨x, hx⟩, ⟨y, hy⟩), by simp⟩) (by
    rw [CliffordAlgebra.finrank_eq_two_pow, finrank_splitModule, finrank_prod, ← hr, two_mul])
  intro x y hxy
  exact e.injective (hinj (by simpa using hxy))

include h₀ h₁ hr in
/-- The representation is injective on the even part. -/
theorem eq_zero_of_even {x : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 0)
    (h : φ x = 0) : x = 0 := by
  have := @injective_evenOdd _ _ _ _ _ _ φ _ _ h₀ h₁ hr (⟨x, hx⟩, 0) 0 (by simp [h])
  exact congrArg Subtype.val (congrArg Prod.fst this)

include h₀ h₁ hr in
/-- The representation is injective on the odd part. -/
theorem eq_zero_of_odd {x : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 1)
    (h : φ x = 0) : x = 0 := by
  have := @injective_evenOdd _ _ _ _ _ _ φ _ _ h₀ h₁ hr (0, ⟨x, hx⟩) 0 (by simp [h])
  exact congrArg Subtype.val (congrArg Prod.snd this)

end Injective

/-! ### The lift -/

/-- A product of even elements is even. -/
lemma clifford_mul_even {x y : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 0)
    (hy : y ∈ evenOdd (splitForm R n) 0) : x * y ∈ evenOdd (splitForm R n) 0 := by
  simpa using SetLike.GradedMul.mul_mem (A := evenOdd (splitForm R n)) hx hy

/-- An even element times a vector is odd. -/
lemma clifford_mul_ι_odd {x : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 0)
    (v : SplitModule R n) : x * ι _ v ∈ evenOdd (splitForm R n) 1 := by
  simpa using SetLike.GradedMul.mul_mem (A := evenOdd (splitForm R n)) hx (ι_mem_evenOdd_one _ v)

/-- A vector times an even element is odd. -/
lemma clifford_ι_mul_odd {x : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 0)
    (v : SplitModule R n) : ι _ v * x ∈ evenOdd (splitForm R n) 1 := by
  simpa using SetLike.GradedMul.mul_mem (A := evenOdd (splitForm R n)) (ι_mem_evenOdd_one _ v) hx

/-! ### Tools for representations -/

section Tools

variable {φ}

/-- If a vector acts as an involution, every value on the odd part comes from one on the even
part. -/
lemma exists_odd_of_even {e : SplitModule R n} (he : splitForm R n e = 1) {a : A}
    (h : ∃ x ∈ evenOdd (splitForm R n) 0, φ x = a * φ (ι _ e)) :
    ∃ x ∈ evenOdd (splitForm R n) 1, φ x = a := by
  obtain ⟨x, hx, hxa⟩ := h
  refine ⟨x * ι _ e, clifford_mul_ι_odd hx e, ?_⟩
  rw [map_mul, hxa, mul_assoc, ← map_mul, ι_sq_scalar, he, map_one, map_one, mul_one]

variable (φ) in
/-- The values of the representation on the even part. -/
def evenValues : Submodule R A := (evenOdd (splitForm R n) 0).map φ.toLinearMap

lemma mem_evenValues {a : A} :
    a ∈ evenValues φ ↔ ∃ x ∈ evenOdd (splitForm R n) 0, φ x = a := Iff.rfl

lemma one_mem_evenValues : (1 : A) ∈ evenValues φ :=
  ⟨1, SetLike.GradedOne.one_mem, map_one φ⟩

/-- The values on the even part are closed under products. -/
lemma mul_mem_evenValues {a b : A} (ha : a ∈ evenValues φ) (hb : b ∈ evenValues φ) :
    a * b ∈ evenValues φ := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x * y, clifford_mul_even hx hy, map_mul φ x y⟩

/-- The product of the values of two vectors is a value on the even part. -/
lemma vec_mul_vec_mem (v w : SplitModule R n) :
    φ (ι _ v) * φ (ι _ w) ∈ evenValues φ :=
  ⟨_, ι_mul_ι_mem_evenOdd_zero _ v w, map_mul φ _ _⟩

/-- An anti-automorphism that multiplies the values of the vectors by a sign is the reversal, on
the values of the even part. -/
lemma apply_reverse_of_anti (τ : A →ₗ[R] A) (h₁ : τ 1 = 1) (hm : ∀ a b, τ (a * b) = τ b * τ a)
    {ε : R} (hε : ε * ε = 1) (hv : ∀ v, τ (φ (ι _ v)) = ε • φ (ι _ v)) {x : SplitClifford R n}
    (hx : x ∈ evenOdd (splitForm R n) 0) : φ (reverse x) = τ (φ x) := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, h₁]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul_ι_mul v w x _ hx =>
    rw [reverse.map_mul, reverse.map_mul, reverse_ι, reverse_ι, map_mul φ, map_mul φ, map_mul φ,
      map_mul φ, hm, hm, hx, hv, hv, smul_mul_smul_comm, hε, one_smul]

/-- A space of matrices that is closed under products and contains one diagonal matrix unit, the
units of its column and those of its row, contains the others. -/
lemma single_mem_of_corner {I : Type*} [Fintype I] [DecidableEq I] {S : Submodule R (Matrix I I R)}
    (hm : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {i₀ : I} {i j : I}
    (hi : Matrix.single i i₀ 1 ∈ S) (hj : Matrix.single i₀ j 1 ∈ S) (r : R) :
    Matrix.single i j r ∈ S := by
  have h := S.smul_mem r (hm _ _ hi hj)
  rwa [Matrix.single_mul_single_same, mul_one, Matrix.smul_single, smul_eq_mul, mul_one] at h

end Tools

/-- The values of an element of `Spinₙ` and of its reversal are inverse to each other. -/
lemma apply_mul_apply_reverse (u : splitSpin R n) :
    φ ((u : (SplitClifford R n)ˣ) : SplitClifford R n) *
      φ (reverse ((u : (SplitClifford R n)ˣ) : SplitClifford R n)) = 1 := by
  rw [← map_mul, u.property.2.2.2, map_one]

/-- What a homomorphism `ρ : G → A` needs to lift to `Spinₙ` along the representation `φ`. -/
structure SpinLiftData {G : Type*} [Group G] (ρ : G →* A) : Prop where
  even_inj : ∀ x ∈ evenOdd (splitForm R n) 0, φ x = 0 → x = 0
  odd_inj : ∀ x ∈ evenOdd (splitForm R n) 1, φ x = 0 → x = 0
  exists_even : ∀ g, ∃ x ∈ evenOdd (splitForm R n) 0, φ x = ρ g
  normalizes : ∀ g v, ∃ w, ρ g * φ (ι _ v) = φ (ι _ w) * ρ g
  reverse_eq : ∀ g, ∀ x ∈ evenOdd (splitForm R n) 0, φ x = ρ g → φ (reverse x) = ρ g⁻¹

namespace SpinLiftData

variable {φ} {G : Type*} [Group G] {ρ : G →* A} (D : SpinLiftData φ ρ)
include D

/-- Even elements with the same value are equal. -/
lemma even_ext {x y : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 0)
    (hy : y ∈ evenOdd (splitForm R n) 0) (h : φ x = φ y) : x = y :=
  sub_eq_zero.1 (D.even_inj _ (sub_mem hx hy) (by rw [map_sub, h, sub_self]))

/-- Odd elements with the same value are equal. -/
lemma odd_ext {x y : SplitClifford R n} (hx : x ∈ evenOdd (splitForm R n) 1)
    (hy : y ∈ evenOdd (splitForm R n) 1) (h : φ x = φ y) : x = y :=
  sub_eq_zero.1 (D.odd_inj _ (sub_mem hx hy) (by rw [map_sub, h, sub_self]))

/-- The lift as a homomorphism to the Clifford algebra. -/
def toClifford : G →* SplitClifford R n where
  toFun g := (D.exists_even g).choose
  map_one' := D.even_ext (D.exists_even 1).choose_spec.1 SetLike.GradedOne.one_mem (by
    rw [(D.exists_even 1).choose_spec.2, map_one, map_one])
  map_mul' g h := D.even_ext (D.exists_even (g * h)).choose_spec.1
    (clifford_mul_even (D.exists_even g).choose_spec.1 (D.exists_even h).choose_spec.1) (by
      rw [(D.exists_even (g * h)).choose_spec.2, map_mul, map_mul,
        (D.exists_even g).choose_spec.2, (D.exists_even h).choose_spec.2])

/-- The lift is even. -/
lemma toClifford_even (g : G) : D.toClifford g ∈ evenOdd (splitForm R n) 0 :=
  (D.exists_even g).choose_spec.1

/-- The lift is over `ρ`. -/
lemma apply_toClifford (g : G) : φ (D.toClifford g) = ρ g :=
  (D.exists_even g).choose_spec.2

/-- The lift normalizes the vectors. -/
lemma exists_mul_ι (g : G) (v : SplitModule R n) :
    ∃ w, D.toClifford g * ι _ v = ι _ w * D.toClifford g := by
  obtain ⟨w, hw⟩ := D.normalizes g v
  exact ⟨w, D.odd_ext (clifford_mul_ι_odd (D.toClifford_even g) v)
    (clifford_ι_mul_odd (D.toClifford_even g) w)
    (by rw [map_mul, map_mul, D.apply_toClifford, hw])⟩

/-- *The lift* `G → Spinₙ(R)` of `ρ : G → A` along the representation `φ`. -/
def spinLift : G →* splitSpin R n :=
  D.toClifford.toHomUnits.codRestrict _ fun g ↦ by
    refine ⟨D.toClifford_even g, D.exists_mul_ι g, fun v ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := D.exists_mul_ι g⁻¹ v
      refine ⟨w, ?_⟩
      have h₁ : D.toClifford g * D.toClifford g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have h₂ : D.toClifford g⁻¹ * D.toClifford g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc ι _ v * D.toClifford g
          = D.toClifford g * (D.toClifford g⁻¹ * ι _ v) * D.toClifford g := by
            rw [← mul_assoc, h₁, one_mul]
        _ = D.toClifford g * ι _ w := by rw [hw, mul_assoc, mul_assoc, h₂, mul_one]
    · refine D.even_ext (clifford_mul_even (D.toClifford_even g)
        ((reverse_mem_evenOdd_iff _).2 (D.toClifford_even g))) SetLike.GradedOne.one_mem ?_
      change φ (D.toClifford g * reverse (D.toClifford g)) = φ 1
      rw [map_mul, D.reverse_eq g _ (D.toClifford_even g) (D.apply_toClifford g),
        D.apply_toClifford, ← map_mul, mul_inv_cancel, map_one, map_one]

/-- The lift is over `ρ`. -/
lemma apply_spinLift (g : G) :
    φ ((D.spinLift g : (SplitClifford R n)ˣ) : SplitClifford R n) = ρ g :=
  D.apply_toClifford g

/-- Two elements of `Spinₙ` with the same value under `φ` are equal. -/
lemma splitSpin_ext {u v : splitSpin R n}
    (h : φ ((u : (SplitClifford R n)ˣ) : SplitClifford R n) = φ ((v : (SplitClifford R n)ˣ) :)) :
    u = v :=
  Subtype.ext (Units.ext (D.even_ext u.property.1 v.property.1 h))

/-- If every value of `φ` on `Spinₙ` is a value of `ρ`, and `ρ` is injective, the lift is an
isomorphism. -/
lemma spinLift_bijective (hρ : Function.Injective ρ)
    (hs : ∀ u : splitSpin R n, ∃ g, ρ g = φ ((u : (SplitClifford R n)ˣ) : SplitClifford R n)) :
    Function.Bijective D.spinLift := by
  refine ⟨fun g h hgh ↦ hρ ?_, fun u ↦ ?_⟩
  · rw [← D.apply_spinLift, hgh, D.apply_spinLift]
  · obtain ⟨g, hg⟩ := hs u
    exact ⟨g, D.splitSpin_ext (by rw [D.apply_spinLift, hg])⟩

end SpinLiftData

end AtlasOfSpheres

end
