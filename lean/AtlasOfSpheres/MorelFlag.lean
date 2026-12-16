import AtlasOfSpheres.MorelDivisor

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

open TauCeti IsLocalRing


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

/-- **A parameter in front**: if `A ⧸ (π)` is regular with regular system `y`, and `x i.succ`
lifts `y i`, then `(π, x 1, …)` is a regular system of `A`. -/
theorem IsRegularParameters.of_quotient {A A' : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing A'] [IsLocalRing A'] {n : ℕ} (f : A →+* A')
    (hf : Function.Surjective f) (x : Fin (n + 1) → A) (hker : RingHom.ker f = Ideal.span {x 0})
    (h0 : x 0 ≠ 0) (hy : IsRegularParameters fun i : Fin n ↦ f (x i.succ)) :
    IsRegularParameters x := by
  have : IsLocalHom f := hf.isLocalHom
  have hx0 : x 0 ∈ maximalIdeal A := by
    have : RingHom.ker f ≤ maximalIdeal A := le_maximalIdeal (RingHom.ker_ne_top f)
    exact this (hker ▸ Ideal.mem_span_singleton_self _)
  have hmax : (maximalIdeal A).map f = maximalIdeal A' :=
    IsLocalRing.map_maximalIdeal_of_surjective f hf
  have hle : ∀ i, x i ∈ maximalIdeal A := fun i ↦ by
    induction i using Fin.cases with
    | zero => exact hx0
    | succ i =>
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      exact (IsLocalRing.mem_maximalIdeal _).1 (hy.mem_maximalIdeal i) (hu.map f)
  have hspan : Ideal.span (Set.range x) = maximalIdeal A := by
    refine le_antisymm (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hle i)) fun a ha ↦ ?_
    have h1 : f a ∈ (Ideal.span (Set.range x)).map f := by
      have : f a ∈ maximalIdeal A' := hmax ▸ Ideal.mem_map_of_mem f ha
      rw [← hy.span_eq] at this
      refine Ideal.span_le.2 ?_ this
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem f (Ideal.subset_span ⟨i.succ, rfl⟩)
    obtain ⟨b, hb, e⟩ := (Ideal.mem_map_iff_of_surjective f hf).1 h1
    have h2 : a - b ∈ Ideal.span (Set.range x) := by
      have : a - b ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, e, sub_self]
      rw [hker] at this
      exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self 0)) this
    simpa using add_mem h2 hb
  refine ⟨hspan, ?_⟩
  let e : A ⧸ Ideal.span {x 0} ≃+* A' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h0) hx0
  rw [ringKrullDim_eq_of_ringEquiv e, hy.ringKrullDim_eq] at h
  exact h.symm.trans (by push_cast; rfl)

/-- in dimension at least two there is a parameter transversal to two given ones -/
theorem IsRegularParameters.exists_transversal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {n : ℕ} {x y : Fin (n + 2) → A} (hx : IsRegularParameters x)
    (hy : IsRegularParameters y) : ∃ z ∈ maximalIdeal A,
      z ∉ maximalIdeal A ^ 2 ⊔ Ideal.span {x 0} ∧ z ∉ maximalIdeal A ^ 2 ⊔ Ideal.span {y 0} := by
  have key : ∀ {x : Fin (n + 2) → A}, IsRegularParameters x →
      ¬ maximalIdeal A ≤ maximalIdeal A ^ 2 ⊔ Ideal.span {x 0} := fun {x} hx h ↦ by
    have h1 : maximalIdeal A ≤ Ideal.span {x 0} := by
      refine Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal A)
        (maximalIdeal A).fg_of_isNoetherianRing (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      rwa [smul_eq_mul, ← pow_two, sup_comm]
    have h2 := ringKrullDim_le_of_span_eq {x 0} (by
      rw [Finset.coe_singleton]
      exact le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)) h1)
    rw [hx.ringKrullDim_eq, Finset.card_singleton, Nat.cast_le] at h2
    omega
  by_contra! h
  rcases Ideal.subset_union.1 (fun z hz ↦ or_iff_not_imp_left.2 (h z hz) :
    (maximalIdeal A : Set A) ⊆ _ ∪ _) with h | h
  exacts [key hx h, key hy h]

/-- a system that starts with a given parameter and a given transversal one -/
theorem IsRegularParameters.exists_of_transversal {A : Type*} [CommRing A] [IsRegularLocalRing A]
    [IsDomain A] {n : ℕ} {x : Fin (n + 2) → A} (hx : IsRegularParameters x) {z : A}
    (hz : z ∈ maximalIdeal A) (hz' : z ∉ maximalIdeal A ^ 2 ⊔ Ideal.span {x 0}) :
    ∃ w : Fin (n + 2) → A, IsRegularParameters w ∧ w 0 = x 0 ∧ w 1 = z := by
  obtain ⟨_, hx'⟩ := hx.quotient
  have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
  have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
  let f := Ideal.Quotient.mk (Ideal.span {x 0})
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalHom f := hf.isLocalHom
  have hm := IsLocalRing.map_maximalIdeal_of_surjective f hf
  have h1 : f z ∈ maximalIdeal _ := hm ▸ Ideal.mem_map_of_mem f hz
  have h2 : f z ∉ maximalIdeal (A ⧸ Ideal.span {x 0}) ^ 2 := by
    rwa [← hm, ← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' f hf,
      Ideal.mk_ker]
  have : IsRegularLocalRing ((A ⧸ Ideal.span {x 0}) ⧸ Ideal.span {f z}) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton h1 h2
  have hdim : ringKrullDim ((A ⧸ Ideal.span {x 0}) ⧸ Ideal.span {f z}) = n := by
    have h := TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
      (x := f z) fun h ↦ h2 (h ▸ zero_mem _)
    have h3 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Ideal.span {x 0})
    rw [hx'.ringKrullDim_eq] at h3
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    have h3' : (maximalIdeal (A ⧸ Ideal.span {x 0})).spanFinrank = n + 1 := by exact_mod_cast h3
    exact_mod_cast Nat.add_right_cancel (h.trans h3')
  obtain ⟨t, ht⟩ := IsRegularParameters.exists_of_isRegularLocalRing hdim
  choose t' ht' using fun i ↦ Ideal.Quotient.mk_surjective (t i)
  choose s hs using fun i ↦ hf (t' i)
  have hz0 : f z ≠ 0 := fun h ↦ h2 (h ▸ zero_mem _)
  refine ⟨Fin.cons (x 0) (Fin.cons z s), ?_, rfl, rfl⟩
  refine IsRegularParameters.of_quotient f hf _ Ideal.mk_ker (hx.apply_ne_zero 0) ?_
  refine IsRegularParameters.of_quotient (Ideal.Quotient.mk (Ideal.span {f z}))
    Ideal.Quotient.mk_surjective _ Ideal.mk_ker hz0 ?_
  convert ht using 2 with i
  exact (congrArg _ (hs i)).trans (ht' i)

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
  (S.restrict (divisorPoint f hker hπ) F f rfl F').codRestrict _ fun α ↦
    S.restrict_mem_unramifiedOn (K := F') (divisorPoint f hker hπ) f hf rfl α

theorem coe_step {A A' F F' : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing A'] [IsDomain A'] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field F'] [Algebra A' F'] [IsFractionRing A' F'] (f : A →+* A')
    (hf : Function.Surjective f) {π : A} (hker : RingHom.ker f = Ideal.span {π}) (hπ : π ≠ 0)
    (α : S.unramifiedOn A F) :
    (S.step (F' := F') f hf hker hπ α : S.obj F') =
      S.restrict (divisorPoint f hker hπ) F f rfl F' α :=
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
  (S.restrict_map (divisorPoint f₁ hker₁ hπ₁) (divisorPoint f₂ hker₂ hπ₂) f₁ rfl f₂ rfl
    e.toRingHom ε.toRingHom hε ε'.toRingHom
    (fun a ↦ (congrArg _ (he a)).trans (hε' _).symm) α₁ α₂ hα.symm).symm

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
    (divisorPoint g₀ hkg₀ hx01) g₀ rfl (divisorPoint g₁ hkg₁ hy01) g₁ rfl rfl α

/-- **Lemma 1.13 without permutations, matrices and `SL_n = E_n`.** -/
private theorem flag_eq_flag_aux {n : ℕ} : ∀ {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x y : Fin n → A) (hx : IsRegularParameters x)
    (hy : IsRegularParameters y) (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    {K : Type u} [Field K] (χ : A →+* K) (hχ : Function.Surjective χ),
    S.flag x hx F χ hχ = S.flag y hy F χ hχ := by
  induction n with
  | zero =>
    intro A _ _ _ _ _ x y hx hy F _ _ _ K _ χ hχ
    exact S.flag_heq (Subsingleton.elim x y) hx hy F χ hχ
  | succ n ih =>
    intro A _ _ _ _ _ x y hx hy F _ _ _ K _ χ hχ
    -- flags with the same first divisor
    have head : ∀ (x y : Fin (n + 1) → A) (hx : IsRegularParameters x) (hy : IsRegularParameters y),
        Ideal.span {x 0} = Ideal.span {y 0} → S.flag x hx F χ hχ = S.flag y hy F χ hχ := by
      intro x y hx hy h
      refine AddMonoidHom.ext fun α ↦ ?_
      obtain ⟨_, hx'⟩ := hx.quotient
      have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
      have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
      have hχker : Ideal.span {x 0} ≤ RingHom.ker χ := by
        rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
        exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
      let f := Ideal.Quotient.mk (Ideal.span {x 0})
      have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
      have hχ' := Ideal.Quotient.lift_surjective_of_surjective (Ideal.span {x 0})
        (fun a ha ↦ hχker ha) hχ
      rw [S.flag_succ x hx F χ hχ f hf Ideal.mk_ker (FractionRing (A ⧸ Ideal.span {x 0})) _ hχ' (fun _ ↦ rfl),
        S.flag_succ y hy F χ hχ f hf (Ideal.mk_ker.trans h) (FractionRing (A ⧸ Ideal.span {x 0})) _ hχ' (fun _ ↦ rfl)]
      exact DFunLike.congr_fun (ih _ _ _ _ _ _ _) _
    cases n with
    | zero =>
      refine head x y hx hy ?_
      have h : ∀ z : Fin 1 → A, Set.range z = {z 0} := fun z ↦ by simp [Set.range_unique]
      rw [← h, ← h, hx.span_eq, hy.span_eq]
    | succ n =>
      obtain ⟨z, hz, hzx, hzy⟩ := hx.exists_transversal hy
      obtain ⟨w, hw, w0, w1⟩ := hx.exists_of_transversal hz hzx
      obtain ⟨v, hv, v0, v1⟩ := hy.exists_of_transversal hz hzy
      rw [head x w hx hw (by rw [w0]), head y v hy hv (by rw [v0]),
        S.flag_swap_zero_one w hw, S.flag_swap_zero_one v hv]
      exact head _ _ _ _ (by simp [w1, v1])

/-- **Morel's Lemma 1.13: the restriction along a flag of smooth divisors down to the closed
point does not depend on the flag.** -/
theorem flag_eq_flag {n : ℕ} {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (F : Type u) [Field F] [Algebra A F]
    [IsFractionRing A F] {K : Type u} [Field K] (χ : A →+* K) (hχ : Function.Surjective χ)
    (x y : Fin n → A) (hx : IsRegularParameters x) (hy : IsRegularParameters y) :
    S.flag x hx F χ hχ = S.flag y hy F χ hχ := S.flag_eq_flag_aux x y hx hy F χ hχ

end UnramifiedDatum

end AtlasOfSpheres

end
