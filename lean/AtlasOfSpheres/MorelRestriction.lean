import AtlasOfSpheres.MorelFlag
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Restriction of unramified classes along a surjection of regular local rings

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's restriction `s(i)` along a closed immersion of smooth schemes of any codimension (*`𝔸¹`-
algebraic topology over a field*, manuscript, p. 26 and p. 28, the proof of Lemma 1.12) for local
rings, over a perfect field `k` (Morel's base field is perfect).

For a surjection `f : A →+* B` of regular local rings essentially of finite type over `k` and a
class `α ∈ M(A)`, `UnramifiedDatum.restrictAlong f α` is a class of `M(Frac B)`: the restriction
along a flag of smooth divisors of the local ring of `A` at `ker f`, down to its residue field
`Frac B` (`restrictAlong_eq`; independent of the flag by Lemma 1.13). Defining it at the generic
point, instead of gluing flags over an open covering as Morel does, is ours.

* `restrictAlong_comp_step`: the first divisor of a flag may be split off.
* **`restrictAlong_mem`**: the restriction lies in `M(B)` (from (A4) (i), one divisor at a time).
* **`restrictAlong_comp`**: restrictions compose.
-/

universe u

open TauCeti IsLocalRing

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Parameters -/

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

/-- A regular local ring has a regular system of parameters of some length. -/
theorem exists_isRegularParameters (A : Type*) [CommRing A] [IsRegularLocalRing A] :
    ∃ (n : ℕ) (x : Fin n → A), IsRegularParameters x := by
  refine ⟨(maximalIdeal A).spanFinrank, IsRegularParameters.exists_of_isRegularLocalRing ?_⟩
  exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm

/-- A proper regular quotient of a regular local ring factors through the quotient by one
parameter. -/
theorem exists_parameter_mem_ker {A B : Type*} [CommRing A] [IsRegularLocalRing A] [CommRing B]
    [IsRegularLocalRing B] (f : A →+* B) (hf : Function.Surjective f) (h : RingHom.ker f ≠ ⊥) :
    ∃ π ∈ RingHom.ker f, π ≠ 0 ∧ ∃ _ : IsLocalRing (A ⧸ Ideal.span {π}),
      IsRegularLocalRing (A ⧸ Ideal.span {π}) := by
  have := TauCeti.IsRegularLocalRing.isDomain (R := A)
  have : IsRegularLocalRing (A ⧸ RingHom.ker f) :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf).symm
  obtain ⟨size, count, z, hle, hspan, hsize, hI⟩ :=
    Ideal.exists_regularSystem_of_quotient (RingHom.ker f)
  have hz : IsRegularParameters z :=
    ⟨hspan, by rw [← hsize]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm⟩
  have hcount : 0 < count := by
    refine Nat.pos_of_ne_zero fun h0 ↦ h ?_
    have : z '' {i | (i : ℕ) < count} = ∅ := by
      refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun i hi ↦ ?_)
      simp [h0] at hi
    rw [hI, this, Ideal.span_empty]
  obtain ⟨n, rfl⟩ : ∃ n, size = n + 1 := ⟨size - 1, by omega⟩
  refine ⟨z 0, ?_, hz.apply_ne_zero 0, ?_⟩
  · rw [hI]
    exact Ideal.subset_span ⟨0, hcount, rfl⟩
  · obtain ⟨hl, hy⟩ := hz.quotient
    exact ⟨hl, hy.isRegularLocalRing⟩

/-! ### Transport along an isomorphism -/

/-- **Unramified classes of a ring go to unramified classes along an isomorphism.** -/
theorem UnramifiedTheory.map_mem_unramifiedOn (T : UnramifiedTheory.{u}) {A B F K : Type u}
    [CommRing A] [IsRegularLocalRing A] [IsDomain A] [CommRing B] [IsRegularLocalRing B]
    [IsDomain B] [Field F] [Algebra A F] [IsFractionRing A F] [Field K] [Algebra B K]
    [IsFractionRing B K] (e : A ≃+* B) (θ : F →+* K)
    (hθ : ∀ a, θ (algebraMap A F a) = algebraMap B K (e a)) {α : T.obj F}
    (hα : α ∈ T.unramifiedOn A F) : T.map θ α ∈ T.unramifiedOn B K := by
  refine (T.mem_unramifiedOn_iff _).2 fun z ↦ ?_
  obtain ⟨τ, hτ, hz⟩ := z.exists_prime_asIdeal_eq_span
  have hπ : Prime (e.symm τ) :=
    (MulEquiv.prime_iff (e.symm : B ≃* A)).2 hτ
  let y : HeightOnePoint A := HeightOnePoint.ofPrime (e.symm τ) hπ
  have hy : ∀ a, a ∈ y.asIdeal ↔ e a ∈ z.asIdeal := fun a ↦ by
    change a ∈ Ideal.span {e.symm τ} ↔ _
    rw [hz, Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff e,
      e.apply_symm_apply]
  have hτ0 : θ (algebraMap A F (e.symm τ)) = algebraMap B K τ := by rw [hθ, e.apply_symm_apply]
  have hv : (z.valuation K).comap θ = y.valuation F := by
    have h0 : algebraMap A F (e.symm τ) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hπ.ne_zero
    refine y.eq_valuation F _ (fun a ↦ ?_) (fun a ↦ ?_) (Units.mk0 _ h0) ?_
    · change z.valuation K (θ (algebraMap A F a)) ≤ 1
      rw [hθ]
      exact z.valuation_algebraMap_le_one K _
    · change z.valuation K (θ (algebraMap A F a)) < 1 ↔ _
      rw [hθ, z.valuation_algebraMap_lt_one_iff, hy]
    · change (z.valuation K).ord (θ (algebraMap A F (e.symm τ))) = 1
      rw [hτ0]
      exact z.ord_algebraMap_generator K hz
  let := θ.toAlgebra
  have : (y.valuation F).HasExtension (z.valuation K) := by
    refine ⟨?_⟩
    rw [show (z.valuation K).comap (algebraMap F K) = y.valuation F from hv]
    exact Valuation.IsEquiv.refl
  obtain ⟨t, ht⟩ := y.exists_ord_eq_one F
  exact T.map_mem (y.valuation F) (z.valuation K) t ht ((T.mem_unramifiedOn_iff _).1 hα y)

/-! ### The restriction along a surjection -/

namespace UnramifiedDatum

variable {k : Type u} [Field k] [PerfectField k] (S : UnramifiedDatum k)

section Def

variable {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] (f : A →+* B)
  (hf : Function.Surjective f) (C K : Type u) [CommRing C] [Algebra A C] [Field K] [Algebra B K]
  [IsFractionRing B K]

include hf in
/-- The map from the local ring at `ker f` onto the fraction field of `B`. -/
theorem exists_residueMap (P : Ideal A) [P.IsPrime] (hP : P = RingHom.ker f) [IsLocalRing C]
    [IsLocalization.AtPrime C P] :
    ∃ χ : C →+* K, Function.Surjective χ ∧
      ∀ a, χ (algebraMap A C a) = algebraMap B K (f a) := by
  subst hP
  have hu : ∀ s : (RingHom.ker f).primeCompl, IsUnit ((algebraMap B K).comp f s) := fun s ↦
    isUnit_iff_ne_zero.2 <| (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 fun h ↦ s.2 h
  refine ⟨IsLocalization.lift (M := (RingHom.ker f).primeCompl) hu, fun z ↦ ?_,
    fun a ↦ IsLocalization.lift_eq hu a⟩
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective B z
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨s, rfl⟩ := hf t
  have hs : s ∈ (RingHom.ker f).primeCompl := fun h ↦ nonZeroDivisors.ne_zero ht h
  refine ⟨IsLocalization.mk' C a ⟨s, hs⟩, ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  change algebraMap B K (f a) = algebraMap B K (f s) * _
  rw [mul_div_cancel₀]
  exact (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 (nonZeroDivisors.ne_zero ht)

end Def

variable {A B : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [Algebra k A]
  [Algebra.EssFiniteType k A] [CommRing B] [IsDomain B] (f : A →+* B)
  (hf : Function.Surjective f) (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
  (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]

/-- What there is to choose for `restrictAlong`: the local ring of `A` at `ker f` and a regular
system of parameters of it. -/
theorem exists_parameters_atPrime (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    [Algebra.EssFiniteType k A] (P : Ideal A) [P.IsPrime] :
    ∃ (n : ℕ) (x : Fin n → Localization.AtPrime P), IsRegularParameters x :=
  have := isRegularLocalRing_atPrime k A P
  exists_isRegularParameters _

/-- **The restriction along a surjection** `f : A → B` of regular local rings,
`M(A) → M(Frac B)`: the restriction along a flag of smooth divisors of the local ring of `A` at
`ker f`, down to its residue field (Morel's `s(i)`, Lemma 1.12, at the generic point). -/
def restrictAlong : S.unramifiedOn A F →+ S.obj K :=
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  letI := localizationAlgebra (F := F) (RingHom.ker f)
  have := localization_isScalarTower (F := F) (RingHom.ker f)
  have := localization_isFractionRing (F := F) (RingHom.ker f)
  have := isRegularLocalRing_atPrime k A (RingHom.ker f)
  have : IsDomain (Localization.AtPrime (RingHom.ker f)) := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k (Localization.AtPrime (RingHom.ker f)) :=
    Algebra.EssFiniteType.comp k A _
  have hx := (exists_parameters_atPrime k (RingHom.ker f)).choose_spec.choose_spec
  have hχ := (exists_residueMap f hf (Localization.AtPrime (RingHom.ker f)) K (RingHom.ker f)
    rfl).choose_spec
  (S.flag _ hx F _ hχ.1).comp
    (AddSubgroup.inclusion fun _ h ↦
      mem_unramifiedOn_localization S.toUnramifiedTheory (RingHom.ker f) _ h)

/-- **The restriction may be computed with any model** `C` of the local ring of `A` at `ker f` and
any regular system of parameters of it. -/
theorem restrictAlong_eq {C : Type u} [CommRing C] [IsDomain C] [IsRegularLocalRing C]
    [Algebra k C] [Algebra.EssFiniteType k C] [Algebra A C] [Algebra C F] [IsScalarTower A C F]
    [IsFractionRing C F] (P : Ideal A) [P.IsPrime] (hP : P = RingHom.ker f)
    [IsLocalization.AtPrime C P] (χ : C →+* K) (hχ : Function.Surjective χ)
    (hχf : ∀ a, χ (algebraMap A C a) = algebraMap B K (f a)) {n : ℕ} (x : Fin n → C)
    (hx : IsRegularParameters x) (α : S.unramifiedOn A F) :
    S.restrictAlong f hf F K α = S.flag x hx F χ hχ
      ⟨α.1, mem_unramifiedOn_localization S.toUnramifiedTheory P C α.2⟩ := by
  subst hP
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let := localizationAlgebra (F := F) (RingHom.ker f)
  have := localization_isScalarTower (F := F) (RingHom.ker f)
  have := localization_isFractionRing (F := F) (RingHom.ker f)
  have := isRegularLocalRing_atPrime k A (RingHom.ker f)
  have : IsDomain (Localization.AtPrime (RingHom.ker f)) := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k (Localization.AtPrime (RingHom.ker f)) :=
    Algebra.EssFiniteType.comp k A _
  have hc := exists_parameters_atPrime k (RingHom.ker f)
  have hχ' := exists_residueMap f hf (Localization.AtPrime (RingHom.ker f)) K (RingHom.ker f)
    rfl
  let e := IsLocalization.algEquiv (RingHom.ker f).primeCompl
    (Localization.AtPrime (RingHom.ker f)) C
  have hx' : IsRegularParameters fun i ↦ e (hc.choose_spec.choose i) := by
    refine ⟨?_, ?_⟩
    · have : (maximalIdeal (Localization.AtPrime (RingHom.ker f))).map e.toRingEquiv =
          maximalIdeal C :=
        have : IsLocalHom (e.toRingEquiv : Localization.AtPrime (RingHom.ker f) →+* C) :=
          ⟨fun a h ↦ by simpa using h.map e.toRingEquiv.symm⟩
        IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective
      rw [← this, ← hc.choose_spec.choose_spec.span_eq, Ideal.map_span, ← Set.range_comp]
      rfl
    · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
      exact hc.choose_spec.choose_spec.ringKrullDim_eq
  obtain ⟨m, hm⟩ : ∃ m, m = hc.choose := ⟨_, rfl⟩
  have hn : n = hc.choose := by
    have h := hx.ringKrullDim_eq.symm.trans hx'.ringKrullDim_eq
    exact_mod_cast h
  subst hn
  rw [S.flag_eq_flag F χ hχ x _ hx hx']
  refine S.flag_congr e.toRingEquiv _ hc.choose_spec.choose_spec _ hx' (fun _ ↦ rfl) F F
    (RingEquiv.refl F) (fun a ↦ ?_) _ hχ'.choose_spec.1 χ hχ (fun a ↦ ?_) _ _ ?_
  · have h : (algebraMap C F).comp e.toRingEquiv.toRingHom =
        algebraMap (Localization.AtPrime (RingHom.ker f)) F := by
      refine IsLocalization.ringHom_ext (RingHom.ker f).primeCompl (RingHom.ext fun b ↦ ?_)
      change algebraMap C F (e (algebraMap A (Localization.AtPrime (RingHom.ker f)) b)) =
        algebraMap (Localization.AtPrime (RingHom.ker f)) F
          (algebraMap A (Localization.AtPrime (RingHom.ker f)) b)
      rw [e.commutes, ← IsScalarTower.algebraMap_apply A C F,
        ← IsScalarTower.algebraMap_apply A (Localization.AtPrime (RingHom.ker f)) F]
    exact (DFunLike.congr_fun h a).symm
  · have h : χ.comp e.toRingEquiv.toRingHom = hχ'.choose := by
      refine IsLocalization.ringHom_ext (RingHom.ker f).primeCompl (RingHom.ext fun b ↦ ?_)
      change χ (e (algebraMap A (Localization.AtPrime (RingHom.ker f)) b)) =
        hχ'.choose (algebraMap A (Localization.AtPrime (RingHom.ker f)) b)
      rw [e.commutes, hχf, hχ'.choose_spec.2]
    exact DFunLike.congr_fun h a
  · exact S.toUnramifiedTheory.map_id_apply _

/-- **The restriction to a residue field** `χ : A → K` is the flag of `A`. -/
theorem restrictAlong_field (χ : A →+* K) (hχ : Function.Surjective χ) {n : ℕ} (x : Fin n → A)
    (hx : IsRegularParameters x) (α : S.unramifiedOn A F) :
    S.restrictAlong χ hχ F K α = S.flag x hx F χ hχ α := by
  have hmax : maximalIdeal A = RingHom.ker χ :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)).symm
  have : IsLocalization.AtPrime A (maximalIdeal A) :=
    IsLocalization.self fun y hy ↦ notMem_maximalIdeal.1 hy
  exact S.restrictAlong_eq χ hχ F K (C := A) (maximalIdeal A) hmax χ hχ (fun _ ↦ rfl) x hx α

/-- The restriction along an isomorphism is the map of the fraction fields. -/
theorem restrictAlong_of_injective (hi : Function.Injective f) (θ : F →+* K)
    (hθ : ∀ a, θ (algebraMap A F a) = algebraMap B K (f a)) (α : S.unramifiedOn A F) :
    S.restrictAlong f hf F K α = S.map θ α.1 := by
  have hker : RingHom.ker f = ⊥ := (RingHom.injective_iff_ker_eq_bot f).1 hi
  have : IsLocalization.AtPrime F (⊥ : Ideal A) := by
    refine IsLocalization.of_le (S := F) (M := nonZeroDivisors A) (N := (⊥ : Ideal A).primeCompl)
      (fun a ha h ↦ nonZeroDivisors.ne_zero ha (Ideal.mem_bot.1 h)) fun a ha ↦ ?_
    exact IsLocalization.map_units F ⟨a, mem_nonZeroDivisors_of_ne_zero fun h ↦
      ha (Ideal.mem_bot.2 h)⟩
  let : Algebra k F := ((algebraMap A F).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType A F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors A)
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k A F
  have hx : IsRegularParameters (A := F) (Fin.elim0 : Fin 0 → F) :=
    ⟨by rw [Set.range_eq_empty, Ideal.span_empty,
      (IsLocalRing.isField_iff_maximalIdeal_eq).1 (Field.toIsField F)],
      by rw [ringKrullDim_eq_zero_of_field]; rfl⟩
  have hθs : Function.Surjective θ := fun z ↦ by
    obtain ⟨b, t, -, rfl⟩ := IsFractionRing.div_surjective B z
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨s, rfl⟩ := hf t
    exact ⟨algebraMap A F a / algebraMap A F s, by rw [map_div₀, hθ, hθ]⟩
  rw [S.restrictAlong_eq f hf F K (C := F) ⊥ hker.symm θ hθs hθ _ hx α]
  simp only [flag, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
  refine congrArg (fun φ ↦ S.map φ α.1) (RingHom.ext fun z ↦ congrArg θ ?_)
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
  rfl

/-- The restriction commutes with an isomorphism of the source. -/
theorem restrictAlong_comp_equiv {A B C : Type u} [CommRing A] [IsRegularLocalRing A]
    [IsDomain A] [Algebra k A] [Algebra.EssFiniteType k A] [CommRing B] [IsRegularLocalRing B]
    [IsDomain B] [Algebra k B] [Algebra.EssFiniteType k B] [CommRing C] [IsDomain C]
    (e : A ≃+* B) (g : B →+* C) (hg : Function.Surjective g) (F F' K : Type u) [Field F]
    [Algebra A F] [IsFractionRing A F] [Field F'] [Algebra B F'] [IsFractionRing B F'] [Field K]
    [Algebra C K] [IsFractionRing C K] (θ : F ≃+* F')
    (hθ : ∀ a, θ (algebraMap A F a) = algebraMap B F' (e a))
    (hf : Function.Surjective (g.comp e.toRingHom)) (α : S.unramifiedOn A F)
    (β : S.unramifiedOn B F') (hβ : β.1 = S.map θ.toRingHom α.1) :
    S.restrictAlong (g.comp e.toRingHom) hf F K α = S.restrictAlong g hg F' K β := by
  set P := RingHom.ker (g.comp e.toRingHom) with hP
  set Q := RingHom.ker g with hQ
  have : P.IsPrime := RingHom.ker_isPrime _
  have : Q.IsPrime := RingHom.ker_isPrime _
  let C₁ := Localization.AtPrime P
  let C₂ := Localization.AtPrime Q
  let := localizationAlgebra (F := F) P
  have := localization_isScalarTower (F := F) P
  have := localization_isFractionRing (F := F) P
  have : IsRegularLocalRing C₁ := isRegularLocalRing_atPrime k A P
  have : IsDomain C₁ := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k C₁ := Algebra.EssFiniteType.comp k A _
  let := localizationAlgebra (F := F') Q
  have := localization_isScalarTower (F := F') Q
  have := localization_isFractionRing (F := F') Q
  have : IsRegularLocalRing C₂ := isRegularLocalRing_atPrime k B Q
  have : IsDomain C₂ := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k C₂ := Algebra.EssFiniteType.comp k B _
  have hmap : P.primeCompl.map e.toMonoidHom = Q.primeCompl := by
    ext b
    refine ⟨?_, fun hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · change ¬ g (e (e.symm b)) = 0
      rw [e.apply_symm_apply]
      exact hb
  let E : C₁ ≃+* C₂ := IsLocalization.ringEquivOfRingEquiv C₁ C₂ e hmap
  have hE : ∀ a, E (algebraMap A C₁ a) = algebraMap B C₂ (e a) := fun a ↦
    IsLocalization.ringEquivOfRingEquiv_eq hmap a
  obtain ⟨n, x, hx⟩ := exists_isRegularParameters C₁
  have hx' : IsRegularParameters fun i ↦ E (x i) := by
    refine ⟨?_, ?_⟩
    · have : IsLocalHom (E : C₁ →+* C₂) := ⟨fun a h ↦ by simpa using h.map E.symm⟩
      have h : (maximalIdeal C₁).map (E : C₁ →+* C₂) = maximalIdeal C₂ :=
        IsLocalRing.map_maximalIdeal_of_surjective _ E.surjective
      rw [← h, ← hx.span_eq, Ideal.map_span, ← Set.range_comp]
      rfl
    · rw [← ringKrullDim_eq_of_ringEquiv E]
      exact hx.ringKrullDim_eq
  obtain ⟨χ₁, hχ₁, hχ₁f⟩ := exists_residueMap (g.comp e.toRingHom) hf C₁ K P hP
  obtain ⟨χ₂, hχ₂, hχ₂f⟩ := exists_residueMap g hg C₂ K Q hQ
  rw [S.restrictAlong_eq (g.comp e.toRingHom) hf F K P hP χ₁ hχ₁ hχ₁f x hx α,
    S.restrictAlong_eq g hg F' K Q hQ χ₂ hχ₂ hχ₂f _ hx' β]
  refine S.flag_congr E x hx _ hx' (fun _ ↦ rfl) F F' θ (fun c ↦ ?_) χ₁ hχ₁ χ₂ hχ₂
    (fun c ↦ ?_) _ _ hβ.symm
  · have h : θ.toRingHom.comp (algebraMap C₁ F) = (algebraMap C₂ F').comp E.toRingHom := by
      refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun a ↦ ?_)
      change θ (algebraMap C₁ F (algebraMap A C₁ a)) = algebraMap C₂ F' (E (algebraMap A C₁ a))
      rw [hE, ← IsScalarTower.algebraMap_apply A C₁ F, ← IsScalarTower.algebraMap_apply B C₂ F',
        hθ]
    exact DFunLike.congr_fun h c
  · have h : χ₂.comp E.toRingHom = χ₁ := by
      refine IsLocalization.ringHom_ext P.primeCompl (RingHom.ext fun a ↦ ?_)
      change χ₂ (E (algebraMap A C₁ a)) = χ₁ (algebraMap A C₁ a)
      rw [hE, hχ₂f, hχ₁f]
      rfl
    exact DFunLike.congr_fun h c

/-! ### Splitting off the first divisor -/

/-- **The restriction to a divisor may be computed in a local ring of `A`**: `C` a local ring of
`A` whose points include the divisor, `C'` the local ring of the divisor. -/
theorem restrict_localization {A A' C C' F K : Type u} [CommRing A] [IsDomain A] [CommRing A']
    [IsDomain A'] [CommRing C] [IsDomain C] [CommRing C'] [IsDomain C'] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra C F] [IsFractionRing C F] [Algebra A C] [IsScalarTower A C F]
    [Field K] [Algebra A' K] [IsFractionRing A' K] [Algebra C' K] [IsFractionRing C' K]
    (y : HeightOnePoint A) (f : A →+* A') (hf : Function.Surjective f)
    (hker : RingHom.ker f = y.asIdeal) (z : HeightOnePoint C) (g : C →+* C')
    (hg : Function.Surjective g) (hkg : RingHom.ker g = z.asIdeal)
    (hfg : ∀ a, algebraMap C' K (g (algebraMap A C a)) = algebraMap A' K (f a))
    (α : S.unramifiedOn A F) (αC : S.unramifiedOn C F) (hα : αC.1 = α.1) :
    S.restrict z F g hg hkg K αC = S.restrict y F f hf hker K α := by
  have hmem : ∀ a, algebraMap A C a ∈ z.asIdeal ↔ a ∈ y.asIdeal := fun a ↦ by
    rw [← hkg, ← hker, RingHom.mem_ker, RingHom.mem_ker,
      ← map_eq_zero_iff _ (IsFractionRing.injective C' K), hfg,
      map_eq_zero_iff _ (IsFractionRing.injective A' K)]
  have hval : z.valuation F = y.valuation F := by
    obtain ⟨t, ht⟩ := z.exists_ord_eq_one F
    refine y.eq_valuation F _ (fun a ↦ ?_) (fun a ↦ ?_) t ht
    · rw [IsScalarTower.algebraMap_apply A C F]
      exact z.valuation_algebraMap_le_one F _
    · rw [IsScalarTower.algebraMap_apply A C F, z.valuation_algebraMap_lt_one_iff, hmem]
  obtain ⟨ρ, _, hρ⟩ := exists_isReduction y F f K hf hker
  obtain ⟨ρC, _, hρC⟩ := exists_isReduction z F g K hg hkg
  rw [S.restrict_eq_specializeTo z F g hg hkg K ρC hρC,
    S.restrict_eq_specializeTo y F f hf hker K ρ hρ]
  have hαy : αC.1 ∈ S.unramified (y.valuation F) :=
    hα ▸ (S.mem_unramifiedOn_iff _).1 α.2 y
  refine (S.specializeTo_congr _ _ ρC _ hval _ ρ (fun x w hxw ↦ ?_) _ hαy).trans
    (congrArg _ (Subtype.ext hα))
  -- the two reductions agree
  obtain ⟨a, s, a', s', hs, ha, hs', h⟩ := exists_fraction w
  have h0 : algebraMap A' K (f s) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A' K), ← RingHom.mem_ker, hker]
    exact hs
  have hw : ∀ (b : A) (b' : (y.valuation F).valuationSubring), (b' : F) = algebraMap A F b →
      ∃ c : (z.valuation F).valuationSubring, (c : F) = b' ∧ ρC c = algebraMap A' K (f b) :=
    fun b b' hb ↦ by
      refine ⟨⟨(b' : F), ?_⟩, rfl, ?_⟩
      · change z.valuation F b' ≤ 1
        rw [hval]
        exact b'.2
      · rw [hρC (algebraMap A C b) _ (hb.trans (IsScalarTower.algebraMap_apply A C F b)), hfg]
  obtain ⟨wa, hwa, ra⟩ := hw a a' ha
  obtain ⟨ws, hws, rs⟩ := hw s s' hs'
  have hmul : x * ws = wa := Subtype.ext <| by
    change (x : F) * ws = wa
    rw [hxw, hws, hwa]
    exact congrArg Subtype.val h
  have e1 := congrArg ρC hmul
  have e2 := congrArg ρ h
  rw [map_mul, rs, ra] at e1
  rw [map_mul, hρ s s' hs', hρ a a' ha] at e2
  exact mul_right_cancel₀ h0 (e1.trans e2.symm)

section Comp

variable {A A' B : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [Algebra k A]
  [Algebra.EssFiniteType k A] [CommRing A'] [IsRegularLocalRing A'] [IsDomain A'] [Algebra k A']
  [Algebra.EssFiniteType k A'] [CommRing B] [IsDomain B]
  (F F' K : Type u) [Field F] [Algebra A F] [IsFractionRing A F] [Field F'] [Algebra A' F']
  [IsFractionRing A' F'] [Field K] [Algebra B K] [IsFractionRing B K]

/-- **The first divisor of a flag may be split off**: restriction along `A → A ⧸ (π) → B` is the
step to `A ⧸ (π)` followed by the restriction along `A ⧸ (π) → B`. -/
theorem restrictAlong_comp_step (f₀ : A →+* A') (hf₀ : Function.Surjective f₀) {π : A}
    (hker : RingHom.ker f₀ = Ideal.span {π}) (hπ : π ≠ 0) (h : A' →+* B)
    (hh : Function.Surjective h) (α : S.unramifiedOn A F) :
    S.restrictAlong (h.comp f₀) (hh.comp hf₀) F K α =
      S.restrictAlong h hh F' K (S.step (F' := F') f₀ hf₀ hker hπ α) := by
  set P := RingHom.ker (h.comp f₀) with hP
  set Q := RingHom.ker h with hQ
  have : P.IsPrime := RingHom.ker_isPrime _
  have : Q.IsPrime := RingHom.ker_isPrime _
  -- the two local rings
  let C := Localization.AtPrime P
  let C' := Localization.AtPrime Q
  let := localizationAlgebra (F := F) P
  have := localization_isScalarTower (F := F) P
  have := localization_isFractionRing (F := F) P
  have : IsRegularLocalRing C := isRegularLocalRing_atPrime k A P
  have : IsDomain C := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k C := Algebra.EssFiniteType.comp k A _
  let := localizationAlgebra (F := F') Q
  have := localization_isScalarTower (F := F') Q
  have := localization_isFractionRing (F := F') Q
  have : IsRegularLocalRing C' := isRegularLocalRing_atPrime k A' Q
  have : IsDomain C' := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k C' := Algebra.EssFiniteType.comp k A' _
  have hPQ : ∀ a, a ∈ P ↔ f₀ a ∈ Q := fun _ ↦ Iff.rfl
  have hinj' : Function.Injective (algebraMap A' C') :=
    IsLocalization.injective C' Q.primeCompl_le_nonZeroDivisors
  -- the map of the local rings
  have hu : ∀ s : P.primeCompl, IsUnit ((algebraMap A' C').comp f₀ s) := fun s ↦
    IsLocalization.map_units C' (M := Q.primeCompl) ⟨f₀ s, s.2⟩
  let g : C →+* C' := IsLocalization.lift (M := P.primeCompl) hu
  have hga : ∀ a, g (algebraMap A C a) = algebraMap A' C' (f₀ a) := fun a ↦
    IsLocalization.lift_eq hu a
  have hgmk : ∀ (a : A) (s : P.primeCompl), g (IsLocalization.mk' C a s) =
      IsLocalization.mk' C' (f₀ a) (⟨f₀ s, s.2⟩ : Q.primeCompl) := fun a s ↦ by
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← hga, ← hga, ← map_mul,
      IsLocalization.mk'_spec]
  have hg : Function.Surjective g := fun c ↦ by
    obtain ⟨⟨a', s'⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl c
    obtain ⟨a, rfl⟩ := hf₀ a'
    obtain ⟨s, hs⟩ := hf₀ s'
    have hsP : s ∈ P.primeCompl := fun hc ↦ s'.2 (hs ▸ (hPQ s).1 hc)
    refine ⟨IsLocalization.mk' C a ⟨s, hsP⟩, (hgmk a ⟨s, hsP⟩).trans ?_⟩
    exact congrArg (IsLocalization.mk' C' (f₀ a)) (Subtype.ext hs)
  have hkg : RingHom.ker g = Ideal.span {algebraMap A C π} := by
    refine le_antisymm (fun c hc ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
      rw [RingHom.mem_ker, hgmk, IsLocalization.mk'_eq_zero_iff] at hc
      obtain ⟨m, hm⟩ := hc
      have hm0 : (m : A') ≠ 0 := fun h0 ↦ m.2 (h0 ▸ zero_mem _)
      have ha : a ∈ Ideal.span {π} := by
        rw [← hker]
        exact (mul_eq_zero.1 hm).resolve_left hm0
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      change IsLocalization.mk' C (π * b) s ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · have hπ' : f₀ π = 0 := by
        rw [← RingHom.mem_ker, hker]
        exact Ideal.mem_span_singleton_self _
      rw [RingHom.mem_ker, hga, hπ', map_zero]
  have hπC : algebraMap A C π ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective C P.primeCompl_le_nonZeroDivisors)).2 hπ
  -- a regular system of `C` that starts with `π`
  obtain ⟨n, y, hy⟩ := exists_isRegularParameters C'
  choose z hz using fun i ↦ hg (y i)
  let x : Fin (n + 1) → C := Fin.cons (algebraMap A C π) z
  have hxs : (fun i : Fin n ↦ g (x i.succ)) = y := funext fun i ↦ by simp [x, hz]
  have hx : IsRegularParameters x :=
    IsRegularParameters.of_quotient g hg x (by simpa [x] using hkg) (by simpa [x] using hπC)
      (hxs ▸ hy)
  -- the maps to `K`
  obtain ⟨χ', hχ', hχ'f⟩ := exists_residueMap h hh C' K Q hQ
  let χ : C →+* K := χ'.comp g
  have hχ : Function.Surjective χ := hχ'.comp hg
  have hχf : ∀ a, χ (algebraMap A C a) = algebraMap B K (h.comp f₀ a) := fun a ↦ by
    change χ' (g (algebraMap A C a)) = _
    rw [hga, hχ'f]
    rfl
  rw [S.restrictAlong_eq (h.comp f₀) (hh.comp hf₀) F K P hP χ hχ hχf x hx α,
    S.restrictAlong_eq h hh F' K Q hQ χ' hχ' hχ'f y hy,
    S.flag_succ x hx F χ hχ g hg (by simpa [x] using hkg) F' χ' hχ' (fun _ ↦ rfl)]
  refine (DFunLike.congr_fun (S.flag_heq hxs _ hy F' χ' hχ') _).trans (congrArg _ (Subtype.ext ?_))
  change S.restrict _ F g hg rfl F' _ = S.restrict _ F f₀ hf₀ rfl F' α
  refine S.restrict_localization _ f₀ hf₀ _ _ g hg _ (fun a ↦ ?_) α _ rfl
  rw [hga, ← IsScalarTower.algebraMap_apply A' C' F']

end Comp

/-! ### The restriction is unramified, and restrictions compose -/

section Induction

/-- **(A4) (i) in every codimension: the restriction of a class of `M(A)` along a surjection
`A → B` of regular local rings lies in `M(B)`.** -/
theorem restrictAlong_mem {A B F K : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing B] [IsRegularLocalRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Surjective f) [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra B K] [IsFractionRing B K] (α : S.unramifiedOn A F) :
    S.restrictAlong f hf F K α ∈ S.unramifiedOn B K := by
  obtain ⟨n, x, hx⟩ := exists_isRegularParameters A
  induction n using Nat.strong_induction_on generalizing A F with
  | _ n ih =>
  by_cases h0 : RingHom.ker f = ⊥
  · have hi : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).2 h0
    let e : A ≃+* B := RingEquiv.ofBijective f ⟨hi, hf⟩
    let θ : F ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
    have hθ : ∀ a, θ (algebraMap A F a) = algebraMap B K (e a) := fun a ↦
      IsFractionRing.ringEquivOfRingEquiv_algebraMap e a
    rw [S.restrictAlong_of_injective f hf F K hi θ.toRingHom hθ]
    exact S.toUnramifiedTheory.map_mem_unramifiedOn e θ.toRingHom hθ α.2
  · obtain ⟨π, hπf, hπ, _, _⟩ := exists_parameter_mem_ker f hf h0
    have : IsDomain (A ⧸ Ideal.span {π}) := TauCeti.IsRegularLocalRing.isDomain
    have hle : Ideal.span {π} ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).2 hπf
    let h : A ⧸ Ideal.span {π} →+* B := Ideal.Quotient.lift _ f fun a ha ↦ hle ha
    have hh : Function.Surjective h := Ideal.Quotient.lift_surjective_of_surjective _ _ hf
    obtain ⟨m, y, hy⟩ := exists_isRegularParameters (A ⧸ Ideal.span {π})
    have hm : m < n := by
      have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hπ)
        (le_maximalIdeal (RingHom.ker_ne_top f) hπf)
      rw [hy.ringKrullDim_eq, hx.ringKrullDim_eq] at hdim
      have : m + 1 = n := by exact_mod_cast hdim
      omega
    have key := S.restrictAlong_comp_step F (FractionRing (A ⧸ Ideal.span {π})) K
      (Ideal.Quotient.mk (Ideal.span {π})) Ideal.Quotient.mk_surjective Ideal.mk_ker hπ h hh α
    change S.restrictAlong f hf F K α = _ at key
    rw [key]
    exact ih m hm h hh _ y hy

/-- **Restrictions compose.** -/
theorem restrictAlong_comp {A B C F F' K : Type u} [CommRing A] [IsRegularLocalRing A]
    [IsDomain A] [Algebra k A] [Algebra.EssFiniteType k A] [CommRing B] [IsRegularLocalRing B]
    [IsDomain B] [Algebra k B] [Algebra.EssFiniteType k B] [CommRing C] [IsDomain C]
    (f : A →+* B) (hf : Function.Surjective f) (g : B →+* C) (hg : Function.Surjective g)
    [Field F] [Algebra A F] [IsFractionRing A F] [Field F'] [Algebra B F'] [IsFractionRing B F']
    [Field K] [Algebra C K] [IsFractionRing C K] (α : S.unramifiedOn A F) :
    S.restrictAlong (g.comp f) (hg.comp hf) F K α =
      S.restrictAlong g hg F' K
        ⟨S.restrictAlong f hf F F' α, S.restrictAlong_mem f hf α⟩ := by
  obtain ⟨n, x, hx⟩ := exists_isRegularParameters A
  induction n using Nat.strong_induction_on generalizing A F with
  | _ n ih =>
  by_cases h0 : RingHom.ker f = ⊥
  · have hi : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).2 h0
    let e : A ≃+* B := RingEquiv.ofBijective f ⟨hi, hf⟩
    let θ : F ≃+* F' := IsFractionRing.ringEquivOfRingEquiv e
    have hθ : ∀ a, θ (algebraMap A F a) = algebraMap B F' (e a) := fun a ↦
      IsFractionRing.ringEquivOfRingEquiv_algebraMap e a
    have h1 : (⟨S.restrictAlong f hf F F' α, S.restrictAlong_mem f hf α⟩ :
        S.unramifiedOn B F') = ⟨S.map θ.toRingHom α.1,
          S.toUnramifiedTheory.map_mem_unramifiedOn e θ.toRingHom hθ α.2⟩ :=
      Subtype.ext (S.restrictAlong_of_injective f hf F F' hi θ.toRingHom hθ α)
    rw [h1]
    exact S.restrictAlong_comp_equiv e g hg F F' K θ hθ _ α _ rfl
  · obtain ⟨π, hπf, hπ, _, _⟩ := exists_parameter_mem_ker f hf h0
    have : IsDomain (A ⧸ Ideal.span {π}) := TauCeti.IsRegularLocalRing.isDomain
    have hle : Ideal.span {π} ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).2 hπf
    let h : A ⧸ Ideal.span {π} →+* B := Ideal.Quotient.lift _ f fun a ha ↦ hle ha
    have hh : Function.Surjective h := Ideal.Quotient.lift_surjective_of_surjective _ _ hf
    obtain ⟨m, y, hy⟩ := exists_isRegularParameters (A ⧸ Ideal.span {π})
    have hm : m < n := by
      have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hπ)
        (le_maximalIdeal (RingHom.ker_ne_top f) hπf)
      rw [hy.ringKrullDim_eq, hx.ringKrullDim_eq] at hdim
      have : m + 1 = n := by exact_mod_cast hdim
      omega
    let F₁ := FractionRing (A ⧸ Ideal.span {π})
    have k1 := S.restrictAlong_comp_step F F₁ K (Ideal.Quotient.mk (Ideal.span {π}))
      Ideal.Quotient.mk_surjective Ideal.mk_ker hπ (g.comp h) (hg.comp hh) α
    have k2 := S.restrictAlong_comp_step F F₁ F' (Ideal.Quotient.mk (Ideal.span {π}))
      Ideal.Quotient.mk_surjective Ideal.mk_ker hπ h hh α
    change S.restrictAlong (g.comp f) (hg.comp hf) F K α = _ at k1
    change S.restrictAlong f hf F F' α = _ at k2
    rw [k1, ih m hm h hh _ y hy]
    exact congrArg _ (Subtype.ext k2.symm)

end Induction

end UnramifiedDatum

end AtlasOfSpheres

end
