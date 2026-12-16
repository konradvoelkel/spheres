import AtlasOfSpheres.MorelDivisor
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.RingTheory.StableRange

/-!
# The restriction along a flag of smooth divisors does not depend on the flag

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Lemma 1.13 (*`𝔸¹`-algebraic topology over a field*, manuscript, pp. 26–28), for a
regular local ring `A` of any dimension `n` that is essentially of finite type over a perfect
field `k`, and an `UnramifiedDatum` over `k`.

* `IsRegularParameters x`: `x : Fin n → A` generates the maximal ideal and `n = dim A`.
* `UnramifiedDatum.flag x hx F χ : M(A) →+ M(K)`, for `χ : A → K` onto a field: the restriction
  to the divisor `x 0 = 0`, then to `x 1 = 0` in it, and so on down to the closed point. Morel
  writes the sequence in the other order, the first divisor last.
* `flag_succ`: the first step of the flag may be computed with any model `A → A'` of `A ⧸ (x 0)`.
* `flag_congr`: the flag commutes with isomorphisms; `map_flag`: with maps of `K`.
* `flag_eq_of_span`: the flag depends only on the ideals `(x 0, …, x (j-1))`.
* **`flag_eq_flag`: Lemma 1.13**, the restriction does not depend on the parameters.

The proof is Morel's: (A4) (ii) swaps the first two parameters, hence any two neighbours, hence
permutes them; a matrix between two systems of parameters is invertible, a unit does not change
the flag, `SL_n = E_n` over a local ring (TauCeti), and an elementary operation does not change
the flag.
-/

universe u

open TauCeti IsLocalRing Matrix


noncomputable section

namespace AtlasOfSpheres

/-! ### Regular systems of parameters -/

/-- **A regular system of parameters** of a local ring: `n = dim A` elements that generate the
maximal ideal. -/
structure IsRegularParameters {A : Type*} [CommRing A] [IsLocalRing A] {n : ℕ} (x : Fin n → A) :
    Prop where
  span_eq : Ideal.span (Set.range x) = maximalIdeal A
  ringKrullDim_eq : ringKrullDim A = n

namespace IsRegularParameters

variable {A : Type*} [CommRing A] {n : ℕ}

theorem mem_maximalIdeal [IsLocalRing A] {x : Fin n → A} (hx : IsRegularParameters x)
    (i : Fin n) : x i ∈ maximalIdeal A :=
  hx.span_eq ▸ Ideal.subset_span ⟨i, rfl⟩

/-- A ring with a regular system of parameters is regular. -/
theorem isRegularLocalRing [IsLocalRing A] [IsNoetherianRing A] {x : Fin n → A}
    (hx : IsRegularParameters x) : IsRegularLocalRing A := by
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A ?_
  have h : (maximalIdeal A).spanFinrank ≤ n := by
    rw [← hx.span_eq]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)).trans ?_
    exact (Set.ncard_le_ncard (Set.image_univ (f := x)).ge).trans
      ((Set.ncard_image_le Set.finite_univ).trans (by simp))
  rw [hx.ringKrullDim_eq]
  exact_mod_cast h

/-- A regular local ring has a regular system of parameters. -/
theorem exists_of_isRegularLocalRing [IsRegularLocalRing A] (hn : ringKrullDim A = n) :
    ∃ x : Fin n → A, IsRegularParameters x := by
  have hfg : (maximalIdeal A).FG := (maximalIdeal A).fg_of_isNoetherianRing
  have h : (maximalIdeal A).spanFinrank = n := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    rw [hn] at h
    exact_mod_cast h
  obtain ⟨g, hg⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg n).1 h.le
  exact ⟨g, hg, hn⟩

/-- The dimension is at most the number of generators of the maximal ideal. -/
theorem _root_.AtlasOfSpheres.ringKrullDim_le_of_span_eq [IsLocalRing A] [IsNoetherianRing A]
    (s : Finset A) (hs : Ideal.span (s : Set A) = maximalIdeal A) :
    ringKrullDim A ≤ s.card := by
  refine (ringKrullDim_le_spanFinrank_maximalIdeal A).trans ?_
  have h : (maximalIdeal A).spanFinrank ≤ s.card := by
    rw [← hs]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
  exact_mod_cast h

/-- No parameter is redundant: in a relation among them the coefficients are not units. -/
theorem coeff_mem_maximalIdeal [IsLocalRing A] [IsNoetherianRing A] {x : Fin n → A}
    (hx : IsRegularParameters x) {c : Fin n → A} (hc : ∑ i, c i * x i = 0) (i : Fin n) :
    c i ∈ maximalIdeal A := by
  classical
  by_contra h
  have hu : IsUnit (c i) := notMem_maximalIdeal.1 h
  set s : Finset A := (Finset.univ.erase i).image x with hs
  have hmem : ∀ j, j ≠ i → x j ∈ Ideal.span (s : Set A) := fun j hj ↦
    Ideal.subset_span (Finset.mem_image_of_mem x (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩))
  have hi : x i ∈ Ideal.span (s : Set A) := by
    rw [← Ideal.unit_mul_mem_iff_mem _ hu]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
    rw [eq_neg_of_add_eq_zero_left hc]
    exact neg_mem (sum_mem fun j hj ↦
      Ideal.mul_mem_left _ _ (hmem j (Finset.ne_of_mem_erase hj)))
  have hspan : Ideal.span (s : Set A) = maximalIdeal A := by
    refine le_antisymm (Ideal.span_le.2 fun a ha ↦ ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact hx.mem_maximalIdeal j
    · rw [← hx.span_eq, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rcases eq_or_ne j i with rfl | hj
      exacts [hi, hmem j hj]
  have h1 := ringKrullDim_le_of_span_eq s hspan
  rw [hx.ringKrullDim_eq, Nat.cast_le] at h1
  have h2 : s.card ≤ n - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have := i.pos
  omega

section Succ

variable [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] {x : Fin (n + 1) → A}
  (hx : IsRegularParameters x)

include hx

omit [IsDomain A] in
theorem apply_ne_zero (i : Fin (n + 1)) : x i ≠ 0 := fun h ↦ by
  classical
  have h1 := hx.coeff_mem_maximalIdeal (c := Pi.single i 1) (by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), h, mul_zero]) i
  rw [Pi.single_eq_same] at h1
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- **The other parameters are a regular system of `A' = A ⧸ (x 0)`**, for any model `f` of the
quotient. -/
theorem tail {A' : Type*} [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {x 0}) :
    IsRegularParameters fun i : Fin n ↦ f (x i.succ) := by
  have hmax : (maximalIdeal A).map f = maximalIdeal A' := by
    have : IsLocalHom f := hf.isLocalHom
    exact IsLocalRing.map_maximalIdeal_of_surjective f hf
  have hf0 : f (x 0) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  refine ⟨?_, ?_⟩
  · rw [← hmax, ← hx.span_eq, Ideal.map_span]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨i.succ, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [hf0]
        exact zero_mem _
      · exact Ideal.subset_span ⟨j, rfl⟩
  · let e : A ⧸ Ideal.span {x 0} ≃+* A' :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
    have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (hx.apply_ne_zero 0)) (hx.mem_maximalIdeal 0)
    rw [ringKrullDim_eq_of_ringEquiv e, hx.ringKrullDim_eq] at h
    revert h
    induction ringKrullDim A' with
    | bot =>
      intro h
      rw [WithBot.bot_add] at h
      exact absurd h WithBot.bot_ne_coe
    | coe d =>
      induction d with
      | top =>
        intro h
        rw [show ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) from rfl] at h
        exact absurd (WithBot.coe_injective h) (ENat.top_ne_natCast _)
      | coe d =>
        intro h
        have h' : d + 1 = n + 1 := by exact_mod_cast h
        exact_mod_cast Nat.add_right_cancel h'

/-- `A ⧸ (x 0)` is local, with the other parameters as a regular system. -/
theorem quotient : ∃ _ : IsLocalRing (A ⧸ Ideal.span {x 0}),
    IsRegularParameters fun i : Fin n ↦ Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ) := by
  have : Nontrivial (A ⧸ Ideal.span {x 0}) := Ideal.Quotient.nontrivial_iff.2 fun h ↦
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h ▸
      (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)))
  have : IsLocalRing (A ⧸ Ideal.span {x 0}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact ⟨this, hx.tail _ Ideal.Quotient.mk_surjective Ideal.mk_ker⟩

end Succ

end IsRegularParameters

/-! ### The flag -/

namespace UnramifiedDatum

variable {k : Type u} [Field k] [PerfectField k] (S : UnramifiedDatum k)

/-- The point of the first divisor of a regular system of parameters, given by a model
`f : A → A'` of the quotient. -/
def divisorPoint {A A' : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing A']
    [IsDomain A'] (f : A →+* A') {π : A} (hker : RingHom.ker f = Ideal.span {π}) (hπ : π ≠ 0) :
    HeightOnePoint A :=
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  HeightOnePoint.ofSpan (RingHom.ker f) π hker hπ

/-- One step of the flag: `M(A) → M(A')` for a model `f : A → A'` of `A ⧸ (π)`. -/
def step {A A' F F' : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [Algebra k A]
    [Algebra.EssFiniteType k A] [CommRing A'] [IsDomain A'] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field F'] [Algebra A' F'] [IsFractionRing A' F'] (f : A →+* A')
    (hf : Function.Surjective f) {π : A} (hker : RingHom.ker f = Ideal.span {π}) (hπ : π ≠ 0) :
    S.unramifiedOn A F →+ S.unramifiedOn A' F' :=
  (S.restrict (divisorPoint f hker hπ) F f hf rfl F').codRestrict _ fun α ↦
    S.restrict_mem_unramifiedOn (K := F') (divisorPoint f hker hπ) f hf rfl α

theorem coe_step {A A' F F' : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing A'] [IsDomain A'] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field F'] [Algebra A' F'] [IsFractionRing A' F'] (f : A →+* A')
    (hf : Function.Surjective f) {π : A} (hker : RingHom.ker f = Ideal.span {π}) (hπ : π ≠ 0)
    (α : S.unramifiedOn A F) :
    (S.step (F' := F') f hf hker hπ α : S.obj F') =
      S.restrict (divisorPoint f hker hπ) F f hf rfl F' α :=
  rfl

/-- The step commutes with isomorphisms. -/
theorem map_step {A₁ A₂ A₁' A₂' F₁ F₂ F₁' F₂' : Type u} [CommRing A₁] [IsRegularLocalRing A₁]
    [IsDomain A₁] [Algebra k A₁] [Algebra.EssFiniteType k A₁] [CommRing A₂]
    [IsRegularLocalRing A₂] [IsDomain A₂] [Algebra k A₂] [Algebra.EssFiniteType k A₂]
    [CommRing A₁'] [IsDomain A₁'] [CommRing A₂'] [IsDomain A₂'] [Field F₁] [Algebra A₁ F₁]
    [IsFractionRing A₁ F₁] [Field F₂] [Algebra A₂ F₂] [IsFractionRing A₂ F₂] [Field F₁']
    [Algebra A₁' F₁'] [IsFractionRing A₁' F₁'] [Field F₂'] [Algebra A₂' F₂']
    [IsFractionRing A₂' F₂'] (f₁ : A₁ →+* A₁') (hf₁ : Function.Surjective f₁) {π₁ : A₁}
    (hker₁ : RingHom.ker f₁ = Ideal.span {π₁}) (hπ₁ : π₁ ≠ 0) (f₂ : A₂ →+* A₂')
    (hf₂ : Function.Surjective f₂) {π₂ : A₂} (hker₂ : RingHom.ker f₂ = Ideal.span {π₂})
    (hπ₂ : π₂ ≠ 0) (e : A₁ ≃+* A₂) (e' : A₁' ≃+* A₂') (he : ∀ a, f₂ (e a) = e' (f₁ a))
    (ε : F₁ ≃+* F₂) (hε : ∀ a, ε (algebraMap A₁ F₁ a) = algebraMap A₂ F₂ (e a)) (ε' : F₁' ≃+* F₂')
    (hε' : ∀ a, ε' (algebraMap A₁' F₁' a) = algebraMap A₂' F₂' (e' a))
    (α₁ : S.unramifiedOn A₁ F₁) (α₂ : S.unramifiedOn A₂ F₂) (hα : S.map ε.toRingHom α₁.1 = α₂.1) :
    S.map ε'.toRingHom (S.step (F' := F₁') f₁ hf₁ hker₁ hπ₁ α₁).1 =
      (S.step (F' := F₂') f₂ hf₂ hker₂ hπ₂ α₂).1 :=
  S.map_restrict (divisorPoint f₁ hker₁ hπ₁) (divisorPoint f₂ hker₂ hπ₂) f₁ hf₁ rfl f₂ hf₂ rfl
    e e' he ε hε ε' hε' α₁ α₂ hα

/-- **The restriction along the flag of a regular system of parameters**, `M(A) → M(K)` for
`χ : A → K` onto a field: restriction to `x 0 = 0`, then to `x 1 = 0` in it, and so on. -/
def flag : ∀ {n : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A] [Algebra k A]
    [Algebra.EssFiniteType k A] (x : Fin n → A), IsRegularParameters x → ∀ (F : Type u) [Field F]
    [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K] (χ : A →+* K),
    Function.Surjective χ → (S.unramifiedOn A F →+ S.obj K)
  | 0, A, _, _, _, _, _, x, hx, F, _, _, _, K, _, χ, hχ =>
    have h0 : maximalIdeal A = ⊥ := by
      rw [← hx.span_eq, Set.range_eq_empty, Ideal.span_empty]
    have hA : IsField A := isField_iff_maximalIdeal_eq.2 h0
    have hF : Function.Surjective (algebraMap A F) :=
      letI := hA.toField
      fun z ↦ by
        obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective A z
        exact ⟨a / b, by rw [map_div₀, e]⟩
    let e : A ≃+* F := RingEquiv.ofBijective (algebraMap A F)
      ⟨IsFractionRing.injective A F, hF⟩
    (S.map (χ.comp e.symm.toRingHom)).comp (S.unramifiedOn A F).subtype
  | n + 1, A, _, _, _, _, _, x, hx, F, _, _, _, K, _, χ, hχ =>
    have hπ : x 0 ≠ 0 := hx.apply_ne_zero 0
    have hle : Ideal.span {x 0} ≤ maximalIdeal A :=
      (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
    have : Nontrivial (A ⧸ Ideal.span {x 0}) := Ideal.Quotient.nontrivial_iff.2
      fun h ↦ (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h ▸ hle))
    have : IsLocalRing (A ⧸ Ideal.span {x 0}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have hx' := hx.tail (Ideal.Quotient.mk (Ideal.span {x 0})) Ideal.Quotient.mk_surjective
      Ideal.mk_ker
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
    have hχker : Ideal.span {x 0} ≤ RingHom.ker χ := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
      exact hle
    (flag (fun i : Fin n ↦ Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) hx'
      (FractionRing (A ⧸ Ideal.span {x 0}))
      (Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha)
      (Ideal.Quotient.lift_surjective_of_surjective _ _ hχ)).comp
      (S.step (F' := FractionRing (A ⧸ Ideal.span {x 0})) (Ideal.Quotient.mk _)
        Ideal.Quotient.mk_surjective Ideal.mk_ker hπ)

/-- The flag depends on `x` and on `χ` only, not on the proofs. -/
theorem flag_heq {n : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] {x y : Fin n → A} (h : x = y)
    (hx : IsRegularParameters x) (hy : IsRegularParameters y) (F : Type u) [Field F]
    [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K] (χ : A →+* K)
    (hχ : Function.Surjective χ) : S.flag x hx F χ hχ = S.flag y hy F χ hχ := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **The flag commutes with isomorphisms** of the ring and of the fraction field. -/
theorem flag_congr {n : ℕ} : ∀ {A₁ A₂ : Type u} [CommRing A₁] [IsDomain A₁]
    [IsRegularLocalRing A₁] [Algebra k A₁] [Algebra.EssFiniteType k A₁] [CommRing A₂]
    [IsDomain A₂] [IsRegularLocalRing A₂] [Algebra k A₂] [Algebra.EssFiniteType k A₂]
    (e : A₁ ≃+* A₂) (x₁ : Fin n → A₁) (hx₁ : IsRegularParameters x₁) (x₂ : Fin n → A₂)
    (hx₂ : IsRegularParameters x₂) (_ : ∀ i, x₂ i = e (x₁ i)) (F₁ F₂ : Type u) [Field F₁]
    [Algebra A₁ F₁] [IsFractionRing A₁ F₁] [Field F₂] [Algebra A₂ F₂] [IsFractionRing A₂ F₂]
    (ε : F₁ ≃+* F₂) (_ : ∀ a, ε (algebraMap A₁ F₁ a) = algebraMap A₂ F₂ (e a)) {K : Type u}
    [Field K] (χ₁ : A₁ →+* K) (hχ₁ : Function.Surjective χ₁) (χ₂ : A₂ →+* K)
    (hχ₂ : Function.Surjective χ₂) (_ : ∀ a, χ₂ (e a) = χ₁ a) (α₁ : S.unramifiedOn A₁ F₁)
    (α₂ : S.unramifiedOn A₂ F₂) (_ : S.map ε.toRingHom α₁.1 = α₂.1),
    S.flag x₁ hx₁ F₁ χ₁ hχ₁ α₁ = S.flag x₂ hx₂ F₂ χ₂ hχ₂ α₂ := by
  induction n with
  | zero =>
    intro A₁ A₂ _ _ _ _ _ _ _ _ _ _ e x₁ hx₁ x₂ hx₂ _ F₁ F₂ _ _ _ _ _ _ ε hε K _ χ₁ hχ₁ χ₂ hχ₂
      hχ α₁ α₂ hα
    simp only [flag, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
    rw [← hα, S.toUnramifiedTheory.map_map]
    refine congrArg (fun φ ↦ S.map φ α₁.1) (RingHom.ext fun z ↦ ?_)
    have h1 : Function.Surjective (algebraMap A₁ F₁) := by
      have h0 : maximalIdeal A₁ = ⊥ := by
        rw [← hx₁.span_eq, Set.range_eq_empty, Ideal.span_empty]
      let := (isField_iff_maximalIdeal_eq.2 h0).toField
      intro w
      obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective A₁ w
      exact ⟨a / b, by rw [map_div₀, e]⟩
    obtain ⟨a, rfl⟩ := h1 z
    have h₂ : ∀ h : Function.Bijective (algebraMap A₂ F₂),
        (RingEquiv.ofBijective _ h).symm (ε (algebraMap A₁ F₁ a)) = e a := fun h ↦ by
      rw [RingEquiv.symm_apply_eq]
      exact hε a
    refine Eq.trans ?_ ((congrArg χ₂ (h₂ _)).trans (hχ a)).symm
    exact congrArg χ₁ ((RingEquiv.ofBijective (algebraMap A₁ F₁) _).symm_apply_apply a)
  | succ n ih =>
    intro A₁ A₂ _ _ _ _ _ _ _ _ _ _ e x₁ hx₁ x₂ hx₂ hx F₁ F₂ _ _ _ _ _ _ ε hε K _ χ₁ hχ₁ χ₂ hχ₂
      hχ α₁ α₂ hα
    have hI : Ideal.span {x₂ 0} = (Ideal.span {x₁ 0}).map (e : A₁ →+* A₂) := by
      rw [Ideal.map_span, Set.image_singleton, hx]
      rfl
    let e' : A₁ ⧸ Ideal.span {x₁ 0} ≃+* A₂ ⧸ Ideal.span {x₂ 0} :=
      Ideal.quotientEquiv _ _ e hI
    have he' : ∀ a, e' (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (e a) := fun _ ↦ rfl
    simp only [flag, AddMonoidHom.comp_apply]
    obtain ⟨_, hy₁⟩ := hx₁.quotient
    obtain ⟨_, hy₂⟩ := hx₂.quotient
    have : IsRegularLocalRing (A₁ ⧸ Ideal.span {x₁ 0}) := hy₁.isRegularLocalRing
    have : IsRegularLocalRing (A₂ ⧸ Ideal.span {x₂ 0}) := hy₂.isRegularLocalRing
    have : IsDomain (A₁ ⧸ Ideal.span {x₁ 0}) := TauCeti.IsRegularLocalRing.isDomain
    have : IsDomain (A₂ ⧸ Ideal.span {x₂ 0}) := TauCeti.IsRegularLocalRing.isDomain
    let ε' : FractionRing (A₁ ⧸ Ideal.span {x₁ 0}) ≃+* FractionRing (A₂ ⧸ Ideal.span {x₂ 0}) :=
      IsFractionRing.ringEquivOfRingEquiv e'
    have hε' : ∀ a, ε' (algebraMap _ _ a) = algebraMap _ _ (e' a) := fun a ↦
      IsFractionRing.ringEquivOfRingEquiv_algebraMap e' a
    refine ih e' _ _ _ _ (fun i ↦ ?_) _ _ ε' hε' _ _ _ _ (fun a ↦ ?_) _ _ ?_
    · exact congrArg _ (hx i.succ)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [he', Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, hχ]
    · exact S.map_step _ _ _ _ _ _ _ _ e e' (fun a ↦ (he' a).symm) ε hε ε' hε' α₁ α₂ hα

set_option backward.isDefEq.respectTransparency.types false in
/-- **The first step of the flag, with any model** `f : A → A'` of `A ⧸ (x 0)`. -/
theorem flag_succ {n : ℕ} {A A' : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing A'] [IsDomain A'] [IsRegularLocalRing A']
    [Algebra k A'] [Algebra.EssFiniteType k A'] (x : Fin (n + 1) → A) (hx : IsRegularParameters x)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K]
    (χ : A →+* K) (hχ : Function.Surjective χ) (f : A →+* A') (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {x 0}) (F' : Type u) [Field F'] [Algebra A' F']
    [IsFractionRing A' F'] (χ' : A' →+* K) (hχ' : Function.Surjective χ')
    (hχf : ∀ a, χ' (f a) = χ a) (α : S.unramifiedOn A F) :
    S.flag x hx F χ hχ α =
      S.flag (fun i : Fin n ↦ f (x i.succ)) (hx.tail f hf hker) F' χ' hχ'
        (S.step (F' := F') f hf hker (hx.apply_ne_zero 0) α) := by
  obtain ⟨_, hx'⟩ := hx.quotient
  have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
  have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
  let e : A ⧸ Ideal.span {x 0} ≃+* A' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have he : ∀ a, e (Ideal.Quotient.mk _ a) = f a := fun _ ↦ rfl
  let ε : FractionRing (A ⧸ Ideal.span {x 0}) ≃+* F' := IsFractionRing.ringEquivOfRingEquiv e
  have hε : ∀ a, ε (algebraMap _ _ a) = algebraMap _ _ (e a) := fun a ↦
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e a
  simp only [flag, AddMonoidHom.comp_apply]
  refine S.flag_congr e _ _ _ _ (fun i ↦ (he _).symm) _ _ ε hε _ _ _ _ (fun a ↦ ?_) _ _ ?_
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [he, hχf, Ideal.Quotient.lift_mk]
  · refine S.map_step _ _ _ _ _ _ _ _ (RingEquiv.refl A) e (fun a ↦ (he a).symm)
      (RingEquiv.refl F) (fun _ ↦ rfl) ε hε α α ?_
    exact S.toUnramifiedTheory.map_id_apply _

/-- The flag commutes with maps of the target field. -/
theorem map_flag {n : ℕ} : ∀ {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x : Fin n → A) (hx : IsRegularParameters x)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {K L : Type u} [Field K] [Field L]
    (χ : A →+* K) (hχ : Function.Surjective χ) (j : K →+* L)
    (hj : Function.Surjective (j.comp χ)) (α : S.unramifiedOn A F),
    S.map j (S.flag x hx F χ hχ α) = S.flag x hx F (j.comp χ) hj α := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ x hx F _ _ _ K L _ _ χ hχ j hj α
    simp only [flag, AddMonoidHom.comp_apply]
    rw [S.toUnramifiedTheory.map_map]
    rfl
  | succ n ih =>
    intro A _ _ _ _ _ x hx F _ _ _ K L _ _ χ hχ j hj α
    obtain ⟨_, hx'⟩ := hx.quotient
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
    have hχker : Ideal.span {x 0} ≤ RingHom.ker χ := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
      exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
    let χ' : A ⧸ Ideal.span {x 0} →+* K := Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha
    have hχ' : Function.Surjective χ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
    have hj' : Function.Surjective (j.comp χ') := fun b ↦ by
      obtain ⟨a, ha⟩ := hj b
      exact ⟨Ideal.Quotient.mk _ a, ha⟩
    rw [S.flag_succ x hx F χ hχ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
        (FractionRing (A ⧸ Ideal.span {x 0})) χ' hχ' (fun _ ↦ rfl),
      S.flag_succ x hx F (j.comp χ) hj (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
        Ideal.mk_ker (FractionRing (A ⧸ Ideal.span {x 0})) (j.comp χ') hj' (fun _ ↦ rfl)]
    exact ih _ hx' _ χ' hχ' j hj' _

/-- **The flag depends only on the ideals** `(x 0, …, x (j-1))`. -/
theorem flag_eq_of_span {n : ℕ} : ∀ {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x y : Fin n → A) (hx : IsRegularParameters x)
    (hy : IsRegularParameters y)
    (_ : ∀ j : ℕ, Ideal.span (x '' {i | (i : ℕ) < j}) = Ideal.span (y '' {i | (i : ℕ) < j}))
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K]
    (χ : A →+* K) (hχ : Function.Surjective χ), S.flag x hx F χ hχ = S.flag y hy F χ hχ := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ x y hx hy _ F _ _ _ K _ χ hχ
    exact S.flag_heq (Subsingleton.elim x y) hx hy F χ hχ
  | succ n ih =>
    intro A _ _ _ _ _ x y hx hy h F _ _ _ K _ χ hχ
    refine AddMonoidHom.ext fun α ↦ ?_
    have h1 : ∀ z : Fin (n + 1) → A, z '' {i | (i : ℕ) < 1} = {z 0} := fun z ↦ by
      have : {i : Fin (n + 1) | (i : ℕ) < 1} = {0} := by
        ext i
        exact Nat.lt_one_iff.trans Fin.val_eq_zero_iff
      rw [this, Set.image_singleton]
    have h01 : Ideal.span {x 0} = Ideal.span {y 0} := by
      have := h 1
      rwa [h1, h1] at this
    obtain ⟨_, -⟩ := hx.quotient
    set f := Ideal.Quotient.mk (Ideal.span {x 0}) with hf
    have hfs : Function.Surjective f := Ideal.Quotient.mk_surjective
    have hkx : RingHom.ker f = Ideal.span {x 0} := Ideal.mk_ker
    have hky : RingHom.ker f = Ideal.span {y 0} := hkx.trans h01
    have hx' := hx.tail f hfs hkx
    have hy' := hy.tail f hfs hky
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
    have hχker : Ideal.span {x 0} ≤ RingHom.ker χ := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
      exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
    let χ' : A ⧸ Ideal.span {x 0} →+* K := Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha
    have hχ' : Function.Surjective χ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
    rw [S.flag_succ x hx F χ hχ f hfs hkx (FractionRing (A ⧸ Ideal.span {x 0})) χ' hχ'
        (fun _ ↦ rfl),
      S.flag_succ y hy F χ hχ f hfs hky (FractionRing (A ⧸ Ideal.span {x 0})) χ' hχ'
        (fun _ ↦ rfl)]
    have hstep : S.step (F' := FractionRing (A ⧸ Ideal.span {x 0})) f hfs hkx
          (hx.apply_ne_zero 0) α =
        S.step (F' := FractionRing (A ⧸ Ideal.span {x 0})) f hfs hky (hy.apply_ne_zero 0) α :=
      rfl
    rw [hstep]
    refine DFunLike.congr_fun (ih _ _ hx' hy' (fun j ↦ ?_) _ χ' hχ') _
    -- the images of the ideals
    have key : ∀ z : Fin (n + 1) → A, f (z 0) = 0 →
        Ideal.span ((fun i : Fin n ↦ f (z i.succ)) '' {i | (i : ℕ) < j}) =
          (Ideal.span (z '' {i | (i : ℕ) < j + 1})).map f := fun z hz ↦ by
      rw [Ideal.map_span]
      refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, ⟨i.succ, Nat.succ_lt_succ hi, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        induction i using Fin.cases with
        | zero =>
          rw [hz]
          exact zero_mem _
        | succ i => exact Ideal.subset_span ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩
    have hz : ∀ z : Fin (n + 1) → A, RingHom.ker f = Ideal.span {z 0} → f (z 0) = 0 :=
      fun z hz ↦ by
        rw [← RingHom.mem_ker, hz]
        exact Ideal.mem_span_singleton_self _
    rw [key x (hz x hkx), key y (hz y hky), h (j + 1)]

/-! ### Permutations -/

omit [PerfectField k] in
/-- A permutation of a regular system of parameters is one. -/
theorem _root_.AtlasOfSpheres.IsRegularParameters.comp_equiv {A : Type*} [CommRing A]
    [IsLocalRing A] {n : ℕ} {x : Fin n → A} (hx : IsRegularParameters x)
    (σ : Equiv.Perm (Fin n)) : IsRegularParameters (x ∘ σ) :=
  ⟨by rw [σ.surjective.range_comp]; exact hx.span_eq, hx.ringKrullDim_eq⟩

/-- **Swapping the first two parameters** does not change the flag: (A4) (ii). -/
theorem flag_swap_zero_one {n : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x : Fin (n + 2) → A) (hx : IsRegularParameters x)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K]
    (χ : A →+* K) (hχ : Function.Surjective χ) :
    S.flag x hx F χ hχ =
      S.flag (x ∘ Equiv.swap 0 1) (hx.comp_equiv _) F χ hχ := by
  refine AddMonoidHom.ext fun α ↦ ?_
  set y := x ∘ Equiv.swap (0 : Fin (n + 2)) 1 with hydef
  have hy : IsRegularParameters y := hx.comp_equiv _
  have y0 : y 0 = x 1 := by simp [hydef]
  have y1 : y 1 = x 0 := by simp [hydef]
  have y2 : ∀ i : Fin n, y i.succ.succ = x i.succ.succ := fun i ↦ by
    have h1 : i.succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
    simp [hydef, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
  -- the models of the quotients
  obtain ⟨_, hx₀⟩ := hx.quotient
  obtain ⟨_, hy₀⟩ := hy.quotient
  have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx₀.isRegularLocalRing
  have : IsRegularLocalRing (A ⧸ Ideal.span {y 0}) := hy₀.isRegularLocalRing
  have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
  have : IsDomain (A ⧸ Ideal.span {y 0}) := TauCeti.IsRegularLocalRing.isDomain
  set C := A ⧸ Ideal.span {x 0, x 1} with hC
  have h0C : Ideal.span {x 0} ≤ Ideal.span {x 0, x 1} := Ideal.span_mono (by simp)
  have h1C : Ideal.span {y 0} ≤ Ideal.span {x 0, x 1} := by
    rw [y0]
    exact Ideal.span_mono (by simp)
  let g₀ : A ⧸ Ideal.span {x 0} →+* C := Ideal.Quotient.factor h0C
  let g₁ : A ⧸ Ideal.span {y 0} →+* C := Ideal.Quotient.factor h1C
  have hg₀ : Function.Surjective g₀ := Ideal.Quotient.factor_surjective h0C
  have hg₁ : Function.Surjective g₁ := Ideal.Quotient.factor_surjective h1C
  have hkg₀ : RingHom.ker g₀ = Ideal.span {Ideal.Quotient.mk (Ideal.span {x 0}) (x 1)} := by
    rw [Ideal.Quotient.factor_ker, Ideal.span_insert, Ideal.map_sup, Ideal.map_quotient_self,
      bot_sup_eq, Ideal.map_span, Set.image_singleton]
  have hkg₁ : RingHom.ker g₁ = Ideal.span {Ideal.Quotient.mk (Ideal.span {y 0}) (y 1)} := by
    rw [Ideal.Quotient.factor_ker, y1, Ideal.span_insert, ← y0, Ideal.map_sup,
      Ideal.map_quotient_self, sup_bot_eq, Ideal.map_span, Set.image_singleton]
  have hIle : Ideal.span {x 0, x 1} ≤ maximalIdeal A := by
    rw [Ideal.span_le]
    rintro a (rfl | rfl)
    exacts [hx.mem_maximalIdeal 0, hx.mem_maximalIdeal 1]
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.2 fun h ↦
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (h ▸ hIle))
  have : IsLocalRing C :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hxC : IsRegularParameters fun i : Fin n ↦ g₀ (Ideal.Quotient.mk _ (x i.succ.succ)) :=
    hx₀.tail g₀ hg₀ hkg₀
  have : IsRegularLocalRing C := hxC.isRegularLocalRing
  have : IsDomain C := TauCeti.IsRegularLocalRing.isDomain
  have hχker : Ideal.span {x 0, x 1} ≤ RingHom.ker χ := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
    exact hIle
  let χC : C →+* K := Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha
  have hχC : Function.Surjective χC := Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
  have hχ₀ : Function.Surjective (χC.comp g₀) := hχC.comp hg₀
  have hχ₁ : Function.Surjective (χC.comp g₁) := hχC.comp hg₁
  have hx01 : Ideal.Quotient.mk (Ideal.span {x 0}) (x 1) ≠ 0 := hx₀.apply_ne_zero 0
  have hy01 : Ideal.Quotient.mk (Ideal.span {y 0}) (y 1) ≠ 0 := hy₀.apply_ne_zero 0
  -- two steps on each side
  rw [S.flag_succ x hx F χ hχ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
      (FractionRing (A ⧸ Ideal.span {x 0})) (χC.comp g₀) hχ₀ (fun _ ↦ rfl),
    S.flag_succ y hy F χ hχ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
      (FractionRing (A ⧸ Ideal.span {y 0})) (χC.comp g₁) hχ₁ (fun _ ↦ rfl),
    S.flag_succ _ hx₀ (FractionRing (A ⧸ Ideal.span {x 0})) (χC.comp g₀) hχ₀ g₀ hg₀ hkg₀
      (FractionRing C) χC hχC (fun _ ↦ rfl),
    S.flag_succ _ hy₀ (FractionRing (A ⧸ Ideal.span {y 0})) (χC.comp g₁) hχ₁ g₁ hg₁ hkg₁
      (FractionRing C) χC hχC (fun _ ↦ rfl)]
  have htail : (fun i : Fin n ↦ g₀ (Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ.succ))) =
      fun i : Fin n ↦ g₁ (Ideal.Quotient.mk (Ideal.span {y 0}) (y i.succ.succ)) :=
    funext fun i ↦ by
      rw [y2]
      rfl
  refine (DFunLike.congr_fun (S.flag_heq htail _ (htail ▸ hxC) (FractionRing C) χC hχC) _).trans
    (congrArg _ (Subtype.ext ?_))
  -- the two composites of two restrictions
  exact S.restrict_restrict_eq (divisorPoint (Ideal.Quotient.mk (Ideal.span {x 0})) Ideal.mk_ker
      (hx.apply_ne_zero 0))
    (divisorPoint (Ideal.Quotient.mk (Ideal.span {y 0})) Ideal.mk_ker (hy.apply_ne_zero 0))
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl
    (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl
    (divisorPoint g₀ hkg₀ hx01) g₀ hg₀ rfl (divisorPoint g₁ hkg₁ hy01) g₁ hg₁ rfl rfl α

/-- **Permuting the parameters** does not change the flag. -/
theorem flag_perm {n : ℕ} : ∀ {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x : Fin n → A) (hx : IsRegularParameters x)
    (σ : Equiv.Perm (Fin n)) (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    {K : Type u} [Field K] (χ : A →+* K) (hχ : Function.Surjective χ),
    S.flag x hx F χ hχ = S.flag (x ∘ σ) (hx.comp_equiv σ) F χ hχ := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ x hx σ F _ _ _ K _ χ hχ
    exact S.flag_heq (Subsingleton.elim _ _) _ _ F χ hχ
  | succ n ih =>
    intro A _ _ _ _ _ x hx σ F _ _ _ K _ χ hχ
    -- the adjacent transpositions generate
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    revert x
    induction hσ using Submonoid.closure_induction with
    | one => intro x hx; rfl
    | mul σ τ _ _ h₁ h₂ =>
      intro x hx
      rw [h₁ x hx, h₂ (x ∘ σ) (hx.comp_equiv σ)]
      rfl
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      intro x hx
      cases n with
      | zero => exact i.elim0
      | succ m =>
        induction i using Fin.cases with
        | zero => exact S.flag_swap_zero_one x hx F χ hχ
        | succ i =>
          refine AddMonoidHom.ext fun α ↦ ?_
          obtain ⟨_, -⟩ := hx.quotient
          set f := Ideal.Quotient.mk (Ideal.span {x 0}) with hf
          have hfs : Function.Surjective f := Ideal.Quotient.mk_surjective
          have hkx : RingHom.ker f = Ideal.span {x 0} := Ideal.mk_ker
          set τ := Equiv.swap i.succ.castSucc i.succ.succ with hτ
          have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne
            (Fin.castSucc_succ i ▸ (Fin.succ_ne_zero _).symm) (Fin.succ_ne_zero _).symm
          have hτs : ∀ j : Fin (m + 1), τ j.succ = (Equiv.swap i.castSucc i.succ j).succ :=
            fun j ↦ by
              rw [hτ, ← Fin.succ_castSucc]
              exact (Fin.succ_injective _).swap_apply _ _ _
          have hky : RingHom.ker f = Ideal.span {(x ∘ τ) 0} := by
            rw [Function.comp_apply, hτ0, hkx]
          have hx' := hx.tail f hfs hkx
          have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
          have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
          have hχker : Ideal.span {x 0} ≤ RingHom.ker χ := by
            rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
            exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
          let χ' : A ⧸ Ideal.span {x 0} →+* K :=
            Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha
          have hχ' : Function.Surjective χ' :=
            Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
          rw [S.flag_succ x hx F χ hχ f hfs hkx (FractionRing (A ⧸ Ideal.span {x 0})) χ' hχ'
              (fun _ ↦ rfl),
            S.flag_succ (x ∘ τ) (hx.comp_equiv τ) F χ hχ f hfs hky
              (FractionRing (A ⧸ Ideal.span {x 0})) χ' hχ' (fun _ ↦ rfl)]
          have htail : (fun j : Fin (m + 1) ↦ f ((x ∘ τ) j.succ)) =
              (fun j : Fin (m + 1) ↦ f (x j.succ)) ∘ Equiv.swap i.castSucc i.succ :=
            funext fun j ↦ by rw [Function.comp_apply, hτs]; rfl
          have hstep : S.step (F' := FractionRing (A ⧸ Ideal.span {x 0})) f hfs hkx
                (hx.apply_ne_zero 0) α =
              S.step (F' := FractionRing (A ⧸ Ideal.span {x 0})) f hfs hky
                ((hx.comp_equiv τ).apply_ne_zero 0) α :=
            Subtype.ext (by
              rw [S.coe_step, S.coe_step]
              rfl)
          rw [← hstep, S.flag_heq htail _ (hx'.comp_equiv _)]
          exact DFunLike.congr_fun (ih _ hx' _ _ χ' hχ') _

/-! ### Lemma 1.13 -/

/-- A matrix between two regular systems of parameters is invertible. -/
theorem _root_.AtlasOfSpheres.IsRegularParameters.isUnit_det {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {n : ℕ} {x y : Fin n → A} (hx : IsRegularParameters x)
    (hy : IsRegularParameters y) {M : Matrix (Fin n) (Fin n) A} (hM : M *ᵥ x = y) :
    IsUnit M.det := by
  have hmem : ∀ i, x i ∈ Ideal.span (Set.range y) := fun i ↦ by
    rw [hy.span_eq]
    exact hx.mem_maximalIdeal i
  choose N hN using fun i ↦ Ideal.mem_span_range_iff_exists_fun.1 (hmem i)
  have hNy : Matrix.of N *ᵥ y = x := funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using hN i
  have h0 : (1 - Matrix.of N * M) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hM, hNy, sub_self]
  have h1 : (residue A).mapMatrix (Matrix.of N * M) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have h := hx.coeff_mem_maximalIdeal (c := fun j ↦ (1 - Matrix.of N * M) i j)
      (congrFun h0 i) j
    rw [← residue_eq_zero_iff, Matrix.sub_apply, map_sub, sub_eq_zero] at h
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← h]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have h2 : IsUnit (Matrix.of N * M).det := by
    have : IsUnit (residue A (Matrix.of N * M).det) := by
      rw [RingHom.map_det, h1, Matrix.det_one]
      exact isUnit_one
    exact isUnit_of_map_unit (residue A) _ this
  rw [Matrix.det_mul] at h2
  exact isUnit_of_mul_isUnit_right h2

omit [PerfectField k] in
/-- An invertible matrix takes a regular system of parameters to one. -/
theorem _root_.AtlasOfSpheres.IsRegularParameters.mulVec {A : Type*} [CommRing A]
    [IsLocalRing A] {n : ℕ} {x : Fin n → A} (hx : IsRegularParameters x)
    (g : GL (Fin n) A) : IsRegularParameters ((g : Matrix (Fin n) (Fin n) A) *ᵥ x) := by
  have key : ∀ (M : Matrix (Fin n) (Fin n) A) (z : Fin n → A),
      Ideal.span (Set.range (M *ᵥ z)) ≤ Ideal.span (Set.range z) := fun M z ↦ by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ∑ j, M i j * z j ∈ Ideal.span (Set.range z)
    exact sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨?_, hx.ringKrullDim_eq⟩
  rw [← hx.span_eq]
  refine le_antisymm (key _ x) ?_
  have h := key ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)
    ((g : Matrix (Fin n) (Fin n) A) *ᵥ x)
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at h

section Lemma113

variable {n : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A] [Algebra k A]
  [Algebra.EssFiniteType k A] (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  {K : Type u} [Field K] (χ : A →+* K) (hχ : Function.Surjective χ)

/-- The flag does not change when a multiple of an earlier parameter is added to a later one, or
a parameter is multiplied by a unit. -/
theorem flag_eq_of_triangular (x y : Fin n → A) (hx : IsRegularParameters x)
    (hy : IsRegularParameters y) (i₀ : Fin n) (u : Aˣ) (a : A) (j₀ : Fin n) (hj : j₀ < i₀)
    (h₀ : y i₀ = u * x i₀ + a * x j₀) (h : ∀ i, i ≠ i₀ → y i = x i) :
    S.flag x hx F χ hχ = S.flag y hy F χ hχ := by
  refine S.flag_eq_of_span x y hx hy (fun j ↦ ?_) F χ hχ
  have key : ∀ (z w : Fin n → A), (∀ i, i ≠ i₀ → w i = z i) →
      ((i₀ : ℕ) < j → w i₀ ∈ Ideal.span (z '' {i | (i : ℕ) < j})) →
      Ideal.span (w '' {i | (i : ℕ) < j}) ≤ Ideal.span (z '' {i | (i : ℕ) < j}) := by
    intro z w hw h₀
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · exact h₀ hi
    · rw [hw i hne]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
  have hjx : y j₀ = x j₀ := h j₀ hj.ne
  refine le_antisymm (key y x (fun i hi ↦ (h i hi).symm) fun hi ↦ ?_)
    (key x y h fun hi ↦ ?_)
  · have hj' : (j₀ : ℕ) < j := lt_trans (by exact_mod_cast hj) hi
    have e : x i₀ = (↑u⁻¹ : A) * (y i₀ - a * y j₀) := by
      rw [h₀, hjx, add_sub_cancel_right, ← mul_assoc, u.inv_mul, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨i₀, hi, rfl⟩)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j₀, hj', rfl⟩)))
  · have hj' : (j₀ : ℕ) < j := lt_trans (by exact_mod_cast hj) hi
    rw [h₀]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, hi, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j₀, hj', rfl⟩))

/-- Multiplying a parameter by a unit does not change the flag. -/
theorem flag_update_unit (x : Fin n → A) (hx : IsRegularParameters x) (i₀ : Fin n) (u : Aˣ)
    (hy : IsRegularParameters (Function.update x i₀ (u * x i₀))) :
    S.flag x hx F χ hχ = S.flag (Function.update x i₀ (u * x i₀)) hy F χ hχ := by
  refine S.flag_eq_of_span _ _ hx hy (fun j ↦ ?_) F χ hχ
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨i, hi, rfl⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ u.isUnit]
      exact Ideal.subset_span ⟨i, hi, Function.update_self ..⟩
    · exact Ideal.subset_span ⟨i, hi, Function.update_of_ne hne ..⟩
  · rintro _ ⟨i, hi, rfl⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · rw [Function.update_self]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · rw [Function.update_of_ne hne]
      exact Ideal.subset_span ⟨i, hi, rfl⟩

/-- An elementary operation `x i ↦ x i + a x j` does not change the flag. -/
theorem flag_transvection (x : Fin n → A) (hx : IsRegularParameters x) {i j : Fin n}
    (hij : i ≠ j) (a : A)
    (hy : IsRegularParameters (Function.update x i (x i + a * x j))) :
    S.flag x hx F χ hχ = S.flag (Function.update x i (x i + a * x j)) hy F χ hχ := by
  -- bring `j` before `i`
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), σ.symm j < σ.symm i := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨Equiv.swap i j, by simpa using h⟩
    · exact ⟨Equiv.refl _, h⟩
  set y := Function.update x i (x i + a * x j) with hydef
  rw [S.flag_perm x hx σ F χ hχ, S.flag_perm y hy σ F χ hχ]
  refine S.flag_eq_of_triangular F χ hχ _ _ _ _ (σ.symm i) 1 a (σ.symm j) hσ ?_ fun l hl ↦ ?_
  · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, σ.apply_symm_apply,
      σ.apply_symm_apply, hydef, Function.update_self, Units.val_one, one_mul]
  · rw [Function.comp_apply, Function.comp_apply, hydef, Function.update_of_ne]
    exact fun h ↦ hl (by rw [← h, σ.symm_apply_apply])

/-- A matrix of determinant one does not change the flag: `SL_n = E_n` over a local ring. -/
theorem flag_mulVec_of_det_eq_one (x : Fin n → A) (hx : IsRegularParameters x)
    (g : GL (Fin n) A) (hg : (g : Matrix (Fin n) (Fin n) A).det = 1) :
    S.flag x hx F χ hχ = S.flag _ (hx.mulVec g) F χ hχ := by
  have hmem : g ∈ TauCeti.elementarySubgroup (Fin n) A := by
    rw [TauCeti.elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one
      (TauCeti.hasStableRangeLE_one_of_isLocalRing A), MonoidHom.mem_ker]
    exact Units.ext hg
  clear hg
  rw [TauCeti.elementarySubgroup_def] at hmem
  revert x
  induction hmem using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hij, a, rfl⟩ := hg
    intro x hx
    have e : ((TauCeti.transvectionUnit hij a : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ x =
        Function.update x i (x i + a * x j) := by
      rw [TauCeti.coe_transvectionUnit]
      refine funext fun l ↦ ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [Function.update_self, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Matrix.single_mulVec]
        simp
      · rw [Function.update_of_ne hl, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Matrix.single_mulVec]
        simp [hl]
    have hy : IsRegularParameters (Function.update x i (x i + a * x j)) := e ▸ hx.mulVec _
    rw [S.flag_heq e _ hy]
    exact S.flag_transvection F χ hχ x hx hij a hy
  | one =>
    intro x hx
    exact S.flag_heq (by rw [Units.val_one, Matrix.one_mulVec]) _ _ F χ hχ
  | mul g h _ _ ihg ihh =>
    intro x hx
    rw [ihh x hx, ihg _ (hx.mulVec h)]
    exact S.flag_heq (by rw [Matrix.mulVec_mulVec, ← Units.val_mul]) _ _ F χ hχ
  | inv g _ ih =>
    intro x hx
    have h := ih _ (hx.mulVec g⁻¹)
    rw [h]
    exact S.flag_heq (by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]) _ _ F χ hχ

/-- **Morel's Lemma 1.13: the restriction along a flag of smooth divisors down to the closed
point does not depend on the flag.** -/
theorem flag_eq_flag (x y : Fin n → A) (hx : IsRegularParameters x)
    (hy : IsRegularParameters y) : S.flag x hx F χ hχ = S.flag y hy F χ hχ := by
  cases n with
  | zero => exact S.flag_heq (Subsingleton.elim x y) hx hy F χ hχ
  | succ n =>
    have hmem : ∀ i, y i ∈ Ideal.span (Set.range x) := fun i ↦ by
      rw [hx.span_eq]
      exact hy.mem_maximalIdeal i
    choose M hM using fun i ↦ Ideal.mem_span_range_iff_exists_fun.1 (hmem i)
    have hMx : Matrix.of M *ᵥ x = y := funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using hM i
    obtain ⟨u, hu⟩ := hx.isUnit_det hy hMx
    -- scale the first parameter by the determinant
    set D : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
      Matrix.diagonal (Function.update 1 0 (u : A)) with hD
    set D' : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
      Matrix.diagonal (Function.update 1 0 (↑u⁻¹ : A)) with hD'
    have hD'D : D' * D = 1 := by
      rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine congrArg _ (funext fun i ↦ ?_)
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self, Function.update_self, u.inv_mul]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.one_apply, one_mul]
    have hDx : D *ᵥ x = Function.update x 0 (u * x 0) := funext fun i ↦ by
      rw [hD, Matrix.mulVec_diagonal]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.one_apply, one_mul]
    have hdetD' : D'.det = ↑u⁻¹ := by
      rw [hD', Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ 0)]
      simp
    have hdet : (Matrix.of M * D').det = 1 := by
      rw [Matrix.det_mul, hdetD', ← hu, u.mul_inv]
    let g : GL (Fin (n + 1)) A :=
      (Matrix.isUnit_iff_isUnit_det _).2 (hdet ▸ isUnit_one) |>.unit
    have hg : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) = Matrix.of M * D' := rfl
    have hgx : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ Function.update x 0 (u * x 0) = y := by
      rw [hg, ← hDx, Matrix.mulVec_mulVec, Matrix.mul_assoc, hD'D, Matrix.mul_one, hMx]
    have hz : IsRegularParameters (Function.update x 0 (u * x 0)) := by
      have h := hy.mulVec g⁻¹
      rwa [← hgx, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec] at h
    rw [S.flag_update_unit F χ hχ x hx 0 u hz,
      S.flag_mulVec_of_det_eq_one F χ hχ _ hz g (hg ▸ hdet)]
    exact S.flag_heq hgx _ _ F χ hχ

end Lemma113

end UnramifiedDatum

end AtlasOfSpheres

end
