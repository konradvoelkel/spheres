/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import TauCeti.Algebra.Module.SpanRank
public import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Regular systems of parameters

A regular system of parameters of a local ring `A` is a family `x : Fin n → A` with `n = dim A` that
generates the maximal ideal.

## Main results

* `TauCeti.IsRegularParameters`: the definition. A noetherian local ring with such a system is
  regular (`isRegularLocalRing`), and a regular local ring has one (`exists_of_isRegularLocalRing`).
* `TauCeti.IsRegularParameters.tail`, `TauCeti.IsRegularParameters.of_quotient`: passing to the
  quotient by the first parameter, and back.
* `TauCeti.IsRegularParameters.exists_transversal`,
  `TauCeti.IsRegularParameters.exists_of_transversal`: in dimension at least two there is a
  parameter transversal to two given ones, and a system that contains it.
-/

public section

open IsLocalRing

namespace TauCeti

/-- **A regular system of parameters** of a local ring: `n = dim A` elements that generate the
maximal ideal. -/
structure IsRegularParameters {A : Type*} [CommRing A] [IsLocalRing A] {n : ℕ} (x : Fin n → A) :
    Prop where
  span_eq : Ideal.span (Set.range x) = maximalIdeal A
  ringKrullDim_eq : ringKrullDim A = n

namespace IsRegularParameters

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Each member of a regular system of parameters lies in the maximal ideal. -/
theorem mem_maximalIdeal [IsLocalRing A] {x : Fin n → A} (hx : IsRegularParameters x)
    (i : Fin n) : x i ∈ maximalIdeal A :=
  hx.span_eq ▸ Ideal.subset_span ⟨i, rfl⟩

/-- A homomorphism onto a field kills the parameters. -/
theorem span_singleton_le_ker [IsLocalRing A] {x : Fin n → A} (hx : IsRegularParameters x)
    {K : Type*} [Field K] {χ : A →+* K} (hχ : Function.Surjective χ) (i : Fin n) :
    Ideal.span {x i} ≤ RingHom.ker χ := by
  rw [ker_eq_maximalIdeal χ hχ]
  exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal i)

/-- A local ring whose empty family is a regular system of parameters is a field. -/
theorem isField [IsLocalRing A] {x : Fin 0 → A} (hx : IsRegularParameters x) : IsField A :=
  isField_iff_maximalIdeal_eq.2 (by rw [← hx.span_eq, Set.range_eq_empty, Ideal.span_empty])

/-- An isomorphism carries a regular system of parameters to one. -/
theorem map_ringEquiv [IsLocalRing A] {B : Type*} [CommRing B] [IsLocalRing B] {x : Fin n → A}
    (hx : IsRegularParameters x) (e : A ≃+* B) : IsRegularParameters fun i ↦ e (x i) := by
  refine ⟨?_, (ringKrullDim_eq_of_ringEquiv e).symm.trans hx.ringKrullDim_eq⟩
  have : IsLocalHom (e : A →+* B) := ⟨fun a h ↦ by simpa using h.map e.symm⟩
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (e : A →+* B) e.surjective, ← hx.span_eq,
    Ideal.map_span, ← Set.range_comp]
  rfl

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
theorem _root_.TauCeti.ringKrullDim_le_of_span_eq [IsLocalRing A] [IsNoetherianRing A]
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
/-- No member of a regular system of parameters is zero. -/
theorem apply_ne_zero (i : Fin (n + 1)) : x i ≠ 0 := fun h ↦ by
  classical
  have h1 := hx.coeff_mem_maximalIdeal (c := Pi.single i 1) (by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), h, mul_zero]) i
  rw [Pi.single_eq_same] at h1
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- **The other parameters are a regular system of `A' = A ⧸ (x 0)`**, for any model `f` of the
quotient. -/
theorem tail {A' : Type*} [CommRing A'] [IsLocalRing A'] (f : A →+* A')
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

/-- The quotient by a non-zero element of the maximal ideal of a local domain has one parameter
less. -/
theorem IsRegularParameters.succ_eq_of_quotient {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] {n m : ℕ} {x : Fin n → A} (hx : IsRegularParameters x)
    {π : A} (hπ : π ∈ maximalIdeal A) (hπ0 : π ≠ 0) [IsLocalRing (A ⧸ Ideal.span {π})]
    {y : Fin m → A ⧸ Ideal.span {π}} (hy : IsRegularParameters y) : m + 1 = n := by
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hπ0) hπ
  rw [hy.ringKrullDim_eq, hx.ringKrullDim_eq] at h
  exact_mod_cast h

/-- In dimension at least two there is a parameter transversal to two given ones. -/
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

/-- A system that starts with a given parameter and a given transversal one. -/
theorem IsRegularParameters.exists_of_transversal {A : Type*} [CommRing A] [IsRegularLocalRing A]
    {n : ℕ} {x : Fin (n + 2) → A} (hx : IsRegularParameters x) {z : A}
    (hz : z ∈ maximalIdeal A) (hz' : z ∉ maximalIdeal A ^ 2 ⊔ Ideal.span {x 0}) :
    ∃ w : Fin (n + 2) → A, IsRegularParameters w ∧ w 0 = x 0 ∧ w 1 = z := by
  obtain ⟨_, hx'⟩ := hx.quotient
  have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
  let f := Ideal.Quotient.mk (Ideal.span {x 0})
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalHom f := hf.isLocalHom
  have hm := IsLocalRing.map_maximalIdeal_of_surjective f hf
  have h1 : f z ∈ maximalIdeal _ := hm ▸ Ideal.mem_map_of_mem f hz
  have h2 : f z ∉ maximalIdeal (A ⧸ Ideal.span {x 0}) ^ 2 := by
    rwa [← hm, ← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' f hf,
      Ideal.mk_ker]
  have : IsRegularLocalRing ((A ⧸ Ideal.span {x 0}) ⧸ Ideal.span {f z}) :=
    _root_.TauCeti.IsRegularLocalRing.quotient_span_singleton h1 h2
  have hdim : ringKrullDim ((A ⧸ Ideal.span {x 0}) ⧸ Ideal.span {f z}) = n := by
    have h :=
      _root_.TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one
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

/-- A permutation of a regular system of parameters is one. -/
theorem IsRegularParameters.comp_equiv {A : Type*} [CommRing A]
    [IsLocalRing A] {n : ℕ} {x : Fin n → A} (hx : IsRegularParameters x)
    (σ : Equiv.Perm (Fin n)) : IsRegularParameters (x ∘ σ) :=
  ⟨by rw [σ.surjective.range_comp]; exact hx.span_eq, hx.ringKrullDim_eq⟩

end TauCeti
