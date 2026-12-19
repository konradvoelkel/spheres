import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent
import TauCeti.Algebra.MonoidAlgebra.Units

/-!
# Units of polynomial and Laurent polynomial rings over a reduced ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `A` be a reduced ring. What the first values of the motivic homotopy sheaves of `𝔾ₘ` need
(`MotivicGm.lean`):

* A unit of `A[X]` with value `1` at `0` is `1` (`Polynomial.eq_one_of_isUnit_of_eval_zero`).
* A unit `f` of `A[T;T⁻¹]` with value `1` at `1` is locally on `Spec A` a power of `T`: the
  coefficients `fₙ` of `f` have no common zero (`LaurentPolynomial.exists_coeff_notMem`), and
  `fₙ f = fₙ Tⁿ` (`LaurentPolynomial.C_coeff_mul`).
* A unit of `A[T;T⁻¹][S;S⁻¹]` that is `1` for `T = 1` and for `S = 1` is `1`
  (`LaurentPolynomial.eq_one_of_isUnit_of_evalOne`).

All three are proved modulo every prime ideal of `A`, where a unit of the Laurent polynomial ring
is a unit times a power of `T`.
-/

open LaurentPolynomial

/-- An element of a reduced ring that vanishes modulo every prime ideal is zero. -/
lemma eq_zero_of_forall_prime {A : Type*} [CommRing A] [IsReduced A] {a : A}
    (h : ∀ p : Ideal A, p.IsPrime → Ideal.Quotient.mk p a = 0) : a = 0 :=
  (nilpotent_iff_mem_prime.2 fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.1 (h p hp)).eq_zero

/-- A unit of `A[X]`, for a reduced ring `A`, with value `1` at `0` is `1`. -/
theorem Polynomial.eq_one_of_isUnit_of_eval_zero {A : Type*} [CommRing A] [IsReduced A]
    {f : Polynomial A} (hf : IsUnit f) (h : f.eval 0 = 1) : f = 1 := by
  have h' := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 hf).2
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Polynomial.coeff_zero_eq_eval_zero, h, AddMonoidAlgebra.coeff_one_zero]
  · rw [(h' i hi).eq_zero, Polynomial.coeff_one, ite_eq_right hi]

namespace LaurentPolynomial

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The value of a Laurent polynomial at `1`. -/
noncomputable def evalOne (A : Type*) [CommRing A] : A[T;T⁻¹] →+* A := eval₂ (RingHom.id A) 1

/-- A constant takes its value at `1`. -/
@[simp] lemma evalOne_C (a : A) : evalOne A (C a) = a := eval₂_C _ _ _

/-- `Tⁿ` is `1` at `1`. -/
@[simp] lemma evalOne_T (n : ℤ) : evalOne A (T n) = 1 := by simp [evalOne]

/-- The map of Laurent polynomial rings of a ring homomorphism. -/
noncomputable abbrev mapHom (φ : A →+* B) : A[T;T⁻¹] →+* B[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ φ

/-- `mapHom φ` sends a constant to a constant. -/
lemma mapHom_C (φ : A →+* B) (a : A) : mapHom φ (C a) = C (φ a) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

/-- `mapHom φ` fixes `Tⁿ`. -/
lemma mapHom_T (φ : A →+* B) (n : ℤ) : mapHom φ (T n) = T n :=
  (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)

/-- `mapHom φ` applies `φ` to the coefficients. -/
lemma coeff_mapHom (φ : A →+* B) (f : A[T;T⁻¹]) (n : ℤ) :
    (mapHom φ f).coeff n = φ (f.coeff n) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

/-- The value at `1` commutes with `mapHom φ`. -/
lemma evalOne_mapHom (φ : A →+* B) (f : A[T;T⁻¹]) :
    evalOne B (mapHom φ f) = φ (evalOne A f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m a => rw [map_mul, map_mul, mapHom_C, mapHom_T]; simp

/-- Two ring homomorphisms from the Laurent polynomials agree if they agree on constants and on
`T`. -/
lemma ringHom_ext_C_T {R : Type*} [CommRing R] {φ ψ : A[T;T⁻¹] →+* R}
    (h : ∀ a, φ (C a) = ψ (C a)) (h' : φ (T 1) = ψ (T 1)) : φ = ψ := by
  refine RingHom.ext fun f ↦ ?_
  have hT (n : ℕ) : φ (T n) = ψ (T n) := by
    rw [← one_mul (n : ℤ), mul_comm, ← T_pow, map_pow, map_pow, h']
  have hT' (n : ℕ) : φ (T (-n)) = ψ (T (-n)) := by
    have hφ : φ (T (-n)) * ψ (T n) = 1 := by rw [← hT, ← map_mul, ← T_add]; simp
    have hψ : ψ (T n) * ψ (T (-n)) = 1 := by rw [← map_mul, ← T_add]; simp
    exact left_inv_eq_right_inv hφ hψ
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, h]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [hT]
    · rw [hT']

/-- The unit `T`. -/
noncomputable def unitT (A : Type*) [CommRing A] : A[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

/-- The powers of the unit `T` are the monomials `Tⁿ`. -/
lemma val_unitT_zpow (n : ℤ) : (unitT A ^ n).val = T n := by
  have h := eval₂_T (C : A →+* A[T;T⁻¹]) (unitT A) n
  have e : eval₂ (C : A →+* A[T;T⁻¹]) (unitT A) = RingHom.id _ :=
    ringHom_ext_C_T (fun a ↦ eval₂_C _ _ _) ((eval₂_T _ _ _).trans (by rw [zpow_one]; rfl))
  rw [← h, e, RingHom.id_apply]

/-- Over a domain, a unit with value `1` at `1` is a power of `T`. -/
lemma exists_eq_T [IsDomain A] {f : A[T;T⁻¹]} (hf : IsUnit f) (h : evalOne A f = 1) :
    ∃ n : ℤ, f = T n := by
  obtain ⟨n, r, -, -, rfl⟩ := (AddMonoidAlgebra.isUnit_iff_exists_single f).1 hf
  refine ⟨n, ?_⟩
  have e : (AddMonoidAlgebra.single n r : A[T;T⁻¹]) = C r * T n := single_eq_C_mul_T r n
  rw [e] at h ⊢
  rw [map_mul, evalOne_C, evalOne_T, mul_one] at h
  rw [h, map_one, one_mul]

/-- The coefficients of a monomial. -/
lemma coeff_T (n m : ℤ) : (T n : A[T;T⁻¹]).coeff m = if n = m then 1 else 0 := by
  simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The coefficients of a unit with value `1` at `1` have no common zero. -/
theorem exists_coeff_notMem {f : A[T;T⁻¹]} (hf : IsUnit f) (h : evalOne A f = 1)
    (p : Ideal A) [p.IsPrime] : ∃ n : ℤ, f.coeff n ∉ p := by
  obtain ⟨n, hn⟩ := exists_eq_T (hf.map (mapHom (Ideal.Quotient.mk p)))
    (by rw [evalOne_mapHom, h, map_one])
  refine ⟨n, fun hp ↦ ?_⟩
  have e := coeff_mapHom (Ideal.Quotient.mk p) f n
  rw [hn, coeff_T, ite_eq_left rfl, Ideal.Quotient.eq_zero_iff_mem.2 hp] at e
  exact one_ne_zero e

/-- Over a reduced ring, a unit `f` with value `1` at `1` is `Tⁿ` where its `n`-th coefficient is
invertible. -/
theorem C_coeff_mul [IsReduced A] {f : A[T;T⁻¹]} (hf : IsUnit f) (h : evalOne A f = 1) (n : ℤ) :
    C (f.coeff n) * f = C (f.coeff n) * T n := by
  rw [← sub_eq_zero]
  refine LaurentPolynomial.ext fun m ↦ eq_zero_of_forall_prime fun p hp ↦ ?_
  obtain ⟨l, hl⟩ := exists_eq_T (hf.map (mapHom (Ideal.Quotient.mk p)))
    (by rw [evalOne_mapHom, h, map_one])
  have e : Ideal.Quotient.mk p (f.coeff n) = if l = n then 1 else 0 := by
    rw [← coeff_mapHom, hl, coeff_T]
  rw [← coeff_mapHom, map_sub, map_mul, map_mul, mapHom_C, mapHom_T, hl, e]
  split_ifs with hln
  · rw [hln, sub_self]; rfl
  · rw [map_zero, zero_mul, zero_mul, sub_self]; rfl

/-- Over a reduced ring, a unit `F(S, T)` with `F(1, T) = 1` and `F(S, 1) = 1` is `1`. -/
theorem eq_one_of_isUnit_of_evalOne [IsReduced A] {F : (A[T;T⁻¹])[T;T⁻¹]} (hF : IsUnit F)
    (h₁ : evalOne _ F = 1) (h₂ : mapHom (evalOne A) F = 1) : F = 1 := by
  rw [← sub_eq_zero]
  refine LaurentPolynomial.ext fun m ↦ LaurentPolynomial.ext fun l ↦
    eq_zero_of_forall_prime fun p hp ↦ ?_
  let π := Ideal.Quotient.mk p
  obtain ⟨n, hn⟩ := exists_eq_T (hF.map (mapHom (mapHom π)))
    (by rw [evalOne_mapHom, h₁, map_one])
  have h₃ : mapHom (evalOne (A ⧸ p)) (mapHom (mapHom π) F) = 1 := by
    refine Eq.trans (LaurentPolynomial.ext fun i ↦ ?_)
      ((congrArg (mapHom π) h₂).trans (map_one _))
    rw [coeff_mapHom, coeff_mapHom, coeff_mapHom, coeff_mapHom, evalOne_mapHom]
  have h₀ : n = 0 := by
    rw [hn, mapHom_T] at h₃
    by_contra hne
    have := congrArg (fun g : (A ⧸ p)[T;T⁻¹] ↦ g.coeff n) h₃
    simp only [← T_zero, coeff_T, ite_eq_left, ite_eq_right (Ne.symm hne)] at this
    exact one_ne_zero this
  rw [← coeff_mapHom, ← coeff_mapHom, map_sub, hn, h₀, map_one, T_zero, sub_self]
  rfl

end LaurentPolynomial
