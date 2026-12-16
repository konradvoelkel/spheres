import AtlasOfSpheres.MorelSpecializationDatum
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.Smooth.Regular

/-!
# Restriction of unramified classes to a smooth divisor, over a ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's restriction `s(i)` along a closed immersion of codimension one (*`𝔸¹`-algebraic topology
over a field*, manuscript, p. 26, the proof of Lemma 1.12) for a local ring, and its axiom (A4)
(p. 25) as it is used there and in Lemma 1.13. A smooth divisor of `Spec A` is given by a
surjection `f : A →+* A'` onto a regular local ring whose kernel is a point `y` of codimension
one.

* `UnramifiedTheory.map_mem_unramifiedOn_of_flat`: unramified classes stay unramified along a flat
  homomorphism of regular local rings.
* `IsReduction y F f ρ`: `ρ : 𝒪_y → K` extends `f`; there is exactly one such `ρ`
  (`exists_isReduction`, `IsReduction.unique`).
* `UnramifiedDatum.restrict y F f hf hker K : M(A) →+ M(K)`, for a fraction field `K` of `A'`:
  the specialization at `y`, read in `K`. It commutes with isomorphisms (`map_restrict`).
* `restrict_mem_unramifiedOn`: for `k` perfect and `A` essentially of finite type over `k`, the
  restriction of a class of `M(A)` lies in `M(A')` ((A4) (i)).
* `restrict_restrict_eq`: two smooth divisors of each other's restrictions that meet in the same
  `Spec C` give the same composite `M(A) → M(Frac C)` ((A4) (ii)), the case `d = 2` of
  Lemma 1.13 at any point.

Both apply (A4) to the local ring of `A` at a prime of height two (`exists_point_localization`).
The base field is taken perfect so that these local rings, and the quotients `A'`, are again
essentially smooth with a separable residue field.
-/

universe u

open TauCeti IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### Essentially smooth local rings over a perfect field -/

/-- Over a perfect field a regular local ring that is essentially of finite type is formally
smooth. -/
theorem formallySmooth_of_perfectField (k : Type u) [Field k] [PerfectField k] (A : Type u)
    [CommRing A] [IsRegularLocalRing A] [Algebra k A] [Algebra.EssFiniteType k A] :
    Algebra.FormallySmooth k A := by
  have : Algebra.EssFiniteType k (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k A (ResidueField A))
      IsLocalRing.residue_surjective
  exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- A local ring of a regular local ring that is essentially of finite type over a perfect field
is regular. -/
theorem isRegularLocalRing_atPrime (k : Type u) [Field k] [PerfectField k] (A : Type u)
    [CommRing A] [IsRegularLocalRing A] [Algebra k A] [Algebra.EssFiniteType k A] (P : Ideal A)
    [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  have := formallySmooth_of_perfectField k A
  have : Algebra.FormallySmooth A (Localization.AtPrime P) :=
    Algebra.FormallySmooth.of_isLocalization P.primeCompl
  have : Algebra.FormallySmooth k (Localization.AtPrime P) :=
    Algebra.FormallySmooth.comp k A _
  have : Algebra.EssFiniteType k (Localization.AtPrime P) := Algebra.EssFiniteType.comp k A _
  exact TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)

/-! ### The reduction of a smooth divisor -/

section Reduction

variable {A : Type u} [CommRing A] [IsDomain A] (y : HeightOnePoint A) (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F] {A' : Type u} [CommRing A'] (f : A →+* A')
  {K : Type u} [Field K] [Algebra A' K]

/-- `ρ : 𝒪_y → K` **is the reduction** along `f`: it extends `A → A' → K`. -/
def IsReduction (ρ : (y.valuation F).valuationSubring →+* K) : Prop :=
  ∀ (a : A) (x : (y.valuation F).valuationSubring), (x : F) = algebraMap A F a →
    ρ x = algebraMap A' K (f a)

variable {y F f}

/-- An element of the local ring of `y` as a fraction. -/
theorem exists_fraction (x : (y.valuation F).valuationSubring) :
    ∃ (a s : A) (a' s' : (y.valuation F).valuationSubring), s ∉ y.asIdeal ∧
      (a' : F) = algebraMap A F a ∧ (s' : F) = algebraMap A F s ∧ x * s' = a' := by
  obtain ⟨a, s, hs, e⟩ := (y.valuation_le_one_iff F x.1).1 x.2
  exact ⟨a, s, ⟨_, y.valuation_algebraMap_le_one F a⟩, ⟨_, y.valuation_algebraMap_le_one F s⟩,
    hs, rfl, rfl, Subtype.ext e⟩

variable [IsDomain A'] [IsFractionRing A' K]

omit [IsDomain A'] in
/-- There is only one reduction. -/
theorem IsReduction.unique (hker : RingHom.ker f = y.asIdeal)
    {ρ ρ' : (y.valuation F).valuationSubring →+* K} (h : IsReduction y F f ρ)
    (h' : IsReduction y F f ρ') : ρ = ρ' := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, s, a', s', hs, ha, hs', e⟩ := exists_fraction x
  have h0 : algebraMap A' K (f s) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A' K), ← RingHom.mem_ker, hker]
    exact hs
  have e1 := congrArg ρ e
  have e2 := congrArg ρ' e
  rw [map_mul, h s s' hs', h a a' ha] at e1
  rw [map_mul, h' s s' hs', h' a a' ha] at e2
  exact mul_right_cancel₀ h0 (e1.trans e2.symm)

omit [IsDomain A'] in
variable (y F f K) in
/-- **The reduction exists**, for `f` onto `A'` with kernel the prime of `y`. -/
theorem exists_isReduction (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) :
    ∃ ρ : (y.valuation F).valuationSubring →+* K, IsLocalHom ρ ∧ IsReduction y F f ρ := by
  let e : A ⧸ y.asIdeal ≃+* A' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  have he : ∀ a, e (Ideal.Quotient.mk _ a) = f a := fun _ ↦ rfl
  let θ : y.ResidueField F ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
  refine ⟨θ.toRingHom.comp (IsLocalRing.residue _), inferInstance, fun a x hx ↦ ?_⟩
  change θ (IsLocalRing.residue _ x) = _
  rw [← y.toResidueField_eq_residue F a x hx, ← HeightOnePoint.algebraMap_quotient_mk, ← he]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e _

end Reduction

/-! ### Flat local homomorphisms -/

/-- **Unramified classes stay unramified along a flat local homomorphism**: a point of codimension
one of `C` lies over a point of codimension at most one of `A` (going down). -/
theorem UnramifiedTheory.map_mem_unramifiedOn_of_flat (T : UnramifiedTheory.{u})
    {A C F E : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [CommRing C]
    [IsRegularLocalRing C] [IsDomain C] [Algebra A C] [Module.Flat A C] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field E] [Algebra C E] [IsFractionRing C E] (φ : F →+* E)
    (hφ : ∀ a, φ (algebraMap A F a) = algebraMap C E (algebraMap A C a)) {α : T.obj F}
    (hα : α ∈ T.unramifiedOn A F) : T.map φ α ∈ T.unramifiedOn C E := by
  refine (T.mem_unramifiedOn_iff _).2 fun z ↦ ?_
  set p : Ideal A := z.asIdeal.under A with hp
  have : p.IsPrime := z.isPrime.under A
  have : z.asIdeal.LiesOver p := ⟨rfl⟩
  have hle : p.height ≤ 1 := by
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p z.asIdeal
    rw [z.height_asIdeal] at h
    exact h ▸ self_le_add_right _ _
  have hmem : ∀ a, a ∈ p ↔ algebraMap A C a ∈ z.asIdeal := fun _ ↦ Iff.rfl
  rcases eq_or_lt_of_le hle with h1 | h0
  · let y : HeightOnePoint A := HeightOnePoint.ofHeight p h1
    let := φ.toAlgebra
    have := y.hasExtension F z (algebraMap A C) hφ rfl
    obtain ⟨t, ht⟩ := y.exists_ord_eq_one F
    exact T.map_mem (y.valuation F) (z.valuation E) t ht ((T.mem_unramifiedOn_iff _).1 hα y)
  · have h0' : p = ⊥ := by
      have : p.height = 0 := Order.lt_one_iff.1 h0
      have h1 := Ideal.height_eq_zero_iff.1 this
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at h1
      exact h1
    refine T.map_mem_of_ord_eq_zero φ _ (fun u ↦ ?_) α
    have hu : ∀ x : F, x ≠ 0 → z.valuation E (φ x) ≤ 1 := fun x _ ↦ by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
      have hb' : algebraMap A C b ∉ z.asIdeal := fun h ↦ by
        have : b ∈ p := (hmem b).2 h
        rw [h0', Ideal.mem_bot] at this
        exact nonZeroDivisors.ne_zero hb this
      rw [map_div₀, hφ, hφ, map_div₀, z.valuation_algebraMap_eq_one E hb', div_one]
      exact z.valuation_algebraMap_le_one E _
    have h1 := hu _ u.ne_zero
    have h2 := hu _ (inv_ne_zero u.ne_zero)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : z.valuation E (φ u) = 1 := by
      have h4 : 0 < z.valuation E (φ u) :=
        (Valuation.pos_iff _).2 ((map_ne_zero _).2 u.ne_zero)
      exact le_antisymm h1 ((inv_le_one₀ h4).1 h2)
    simp [Valuation.ord_def, h3]

/-! ### The restriction to a smooth divisor -/

namespace UnramifiedDatum

variable {k : Type u} [Field k] (S : UnramifiedDatum k)

section Restrict

variable {A : Type u} [CommRing A] [IsDomain A] (y : HeightOnePoint A) (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F] {A' : Type u} [CommRing A'] [IsDomain A'] (f : A →+* A')
  (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (K : Type u) [Field K]
  [Algebra A' K] [IsFractionRing A' K]

/-- **The restriction to a smooth divisor** `M(A) → M(K)`, `K` a fraction field of `A'`: the
specialization at the point of the divisor. -/
def restrict : S.unramifiedOn A F →+ S.obj K :=
  have := (exists_isReduction y F f K hf hker).choose_spec.1
  (S.specializeTo (y.valuation F) (y.exists_ord_eq_one F)
    (exists_isReduction y F f K hf hker).choose).comp
    (AddSubgroup.inclusion fun _ hx ↦ (S.mem_unramifiedOn_iff _).1 hx y)

omit [IsDomain A'] in
theorem restrict_eq_specializeTo (ρ : (y.valuation F).valuationSubring →+* K) [IsLocalHom ρ]
    (hρ : IsReduction y F f ρ) (α : S.unramifiedOn A F) :
    S.restrict y F f hf hker K α = S.specializeTo (y.valuation F) (y.exists_ord_eq_one F) ρ
      ⟨α.1, (S.mem_unramifiedOn_iff _).1 α.2 y⟩ := by
  have h := (exists_isReduction y F f K hf hker).choose_spec
  have := h.1
  obtain rfl := h.2.unique hker hρ
  rfl

end Restrict

/-- **The restriction commutes with isomorphisms** of the rings and of the fraction fields. -/
theorem map_restrict {A₁ A₂ A₁' A₂' F₁ F₂ K₁ K₂ : Type u} [CommRing A₁] [IsDomain A₁]
    [CommRing A₂] [IsDomain A₂] [CommRing A₁'] [IsDomain A₁'] [CommRing A₂'] [IsDomain A₂']
    [Field F₁] [Algebra A₁ F₁] [IsFractionRing A₁ F₁] [Field F₂] [Algebra A₂ F₂]
    [IsFractionRing A₂ F₂] [Field K₁] [Algebra A₁' K₁] [IsFractionRing A₁' K₁] [Field K₂]
    [Algebra A₂' K₂] [IsFractionRing A₂' K₂] (y₁ : HeightOnePoint A₁) (y₂ : HeightOnePoint A₂)
    (f₁ : A₁ →+* A₁') (hf₁ : Function.Surjective f₁) (hker₁ : RingHom.ker f₁ = y₁.asIdeal)
    (f₂ : A₂ →+* A₂') (hf₂ : Function.Surjective f₂) (hker₂ : RingHom.ker f₂ = y₂.asIdeal)
    (e : A₁ ≃+* A₂) (e' : A₁' ≃+* A₂') (he : ∀ a, f₂ (e a) = e' (f₁ a)) (ε : F₁ ≃+* F₂)
    (hε : ∀ a, ε (algebraMap A₁ F₁ a) = algebraMap A₂ F₂ (e a)) (ε' : K₁ ≃+* K₂)
    (hε' : ∀ a, ε' (algebraMap A₁' K₁ a) = algebraMap A₂' K₂ (e' a))
    (α₁ : S.unramifiedOn A₁ F₁) (α₂ : S.unramifiedOn A₂ F₂)
    (hα : S.map ε.toRingHom α₁.1 = α₂.1) :
    S.map ε'.toRingHom (S.restrict y₁ F₁ f₁ hf₁ hker₁ K₁ α₁) =
      S.restrict y₂ F₂ f₂ hf₂ hker₂ K₂ α₂ := by
  let := ε.toRingHom.toAlgebra
  have hmem : ∀ a : A₁, a ∈ y₁.asIdeal ↔ e a ∈ y₂.asIdeal := fun a ↦ by
    rw [← hker₁, ← hker₂, RingHom.mem_ker, RingHom.mem_ker, he, e'.map_eq_zero_iff]
  have := y₁.hasExtension F₁ y₂ e.toRingHom hε (Ideal.ext fun a ↦ (hmem a).symm)
  obtain ⟨ρ₁, _, hρ₁⟩ := exists_isReduction y₁ F₁ f₁ K₁ hf₁ hker₁
  obtain ⟨ρ₂, _, hρ₂⟩ := exists_isReduction y₂ F₂ f₂ K₂ hf₂ hker₂
  rw [S.restrict_eq_specializeTo y₁ F₁ f₁ hf₁ hker₁ K₁ ρ₁ hρ₁,
    S.restrict_eq_specializeTo y₂ F₂ f₂ hf₂ hker₂ K₂ ρ₂ hρ₂]
  have hα₂ : S.map (algebraMap F₁ F₂) α₁.1 ∈ S.unramified (y₂.valuation F₂) := by
    rw [show S.map (algebraMap F₁ F₂) α₁.1 = α₂.1 from hα]
    exact (S.mem_unramifiedOn_iff _).1 α₂.2 y₂
  refine (S.specializeTo_map_algebraMap (y₁.valuation F₁) (y₁.exists_ord_eq_one F₁) ρ₁
    (y₂.valuation F₂) (y₂.exists_ord_eq_one F₂) ρ₂ ε'.toRingHom (fun x z hxz ↦ ?_)
    ⟨α₁.1, (S.mem_unramifiedOn_iff _).1 α₁.2 y₁⟩ hα₂).symm.trans
    (congrArg _ (Subtype.ext hα))
  obtain ⟨a, s, a', s', hs, ha, hs', h⟩ := exists_fraction x
  have h0 : algebraMap A₂' K₂ (f₂ (e s)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A₂' K₂), ← RingHom.mem_ker, hker₂,
      ← hmem]
    exact hs
  have key : ∀ (b : A₁) (b' : (y₁.valuation F₁).valuationSubring),
      (b' : F₁) = algebraMap A₁ F₁ b → ε' (ρ₁ b') = algebraMap A₂' K₂ (f₂ (e b)) :=
    fun b b' hb ↦ by rw [hρ₁ b b' hb, hε', he]
  have hz : ∀ (b : A₁) (b' : (y₁.valuation F₁).valuationSubring),
      (b' : F₁) = algebraMap A₁ F₁ b →
        ∃ w : (y₂.valuation F₂).valuationSubring, (w : F₂) = ε b' ∧
          ρ₂ w = algebraMap A₂' K₂ (f₂ (e b)) := fun b b' hb ↦ by
    refine ⟨⟨_, y₂.valuation_algebraMap_le_one F₂ (e b)⟩, ?_, hρ₂ _ _ rfl⟩
    rw [hb, hε]
  obtain ⟨wa, hwa, ra⟩ := hz a a' ha
  obtain ⟨ws, hws, rs⟩ := hz s s' hs'
  have hmul : z * ws = wa := Subtype.ext <| by
    change (z : F₂) * ws = wa
    rw [hxz, hws, hwa]
    change ε (x : F₁) * ε s' = ε a'
    rw [← map_mul]
    exact congrArg (fun w : (y₁.valuation F₁).valuationSubring ↦ ε (w : F₁)) h
  have e1 := congrArg ρ₂ hmul
  have e2 := congrArg (fun w ↦ ε' (ρ₁ w)) h
  simp only [map_mul] at e1 e2
  rw [rs, ra] at e1
  rw [key s s' hs', key a a' ha] at e2
  exact mul_right_cancel₀ h0 (e1.trans e2.symm)

/-! ### The local ring at a point of the divisor -/

/-- **The local ring at a point of a smooth divisor.** For the divisor `f : A → A'` and a point
`q` of codimension one of `A'`, the local ring `B` of `A` at the prime below `q` has dimension
two, the divisor is a point `y₀` of `B` with the same valuation, `B ⧸ p₀` is a discrete valuation
ring, and its closed valuation is that of `q`. -/
theorem exists_point_localization {A A' F K : Type u} [CommRing A] [IsRegularLocalRing A]
    [IsDomain A] [CommRing A'] [IsDomain A'] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra A' K] [IsFractionRing A' K] (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (q : HeightOnePoint A')
    (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [IsNoetherianRing B] [IsLocalRing B]
    [IsLocalization.AtPrime B (q.asIdeal.comap f)] [Algebra B F] [IsScalarTower A B F]
    [IsFractionRing B F] :
    ∃ y₀ : HeightOnePoint B, ∃ _ : IsDiscreteValuationRing (B ⧸ y₀.asIdeal),
      y₀.valuation F = y.valuation F ∧ ringKrullDim B = 2 ∧
      ∃ θ : y₀.ResidueField F ≃+* K,
        (∀ (a : A) (x : (y₀.valuation F).valuationSubring), (x : F) = algebraMap A F a →
          θ (IsLocalRing.residue _ x) = algebraMap A' K (f a)) ∧
        (q.valuation K).comap θ.toRingHom = y₀.closedValuation F := by
  set P : Ideal A := q.asIdeal.comap f
  have hyP : y.asIdeal ≤ P := fun a ha ↦ by
    rw [← hker, RingHom.mem_ker] at ha
    change f a ∈ q.asIdeal
    rw [ha]
    exact zero_mem _
  have hinj : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B P.primeCompl_le_nonZeroDivisors
  have hdisj : Disjoint (P.primeCompl : Set A) (y.asIdeal : Set A) :=
    Set.disjoint_left.2 fun _ ha h ↦ ha (hyP h)
  obtain ⟨π, hπ, hyπ⟩ := y.exists_prime_asIdeal_eq_span
  have hp₀ : y.asIdeal.map (algebraMap A B) = Ideal.span {algebraMap A B π} := by
    rw [hyπ, Ideal.map_span, Set.image_singleton]
  have : (y.asIdeal.map (algebraMap A B)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl B _ y.isPrime hdisj
  have hπ0 : algebraMap A B π ≠ 0 := fun h ↦ hπ.ne_zero (hinj (by rw [h, map_zero]))
  let y₀ : HeightOnePoint B := HeightOnePoint.ofSpan (y.asIdeal.map (algebraMap A B)) _ hp₀ hπ0
  have hy₀ : y₀.asIdeal = y.asIdeal.map (algebraMap A B) := rfl
  have hmem₀ : ∀ a : A, algebraMap A B a ∈ y₀.asIdeal ↔ a ∈ y.asIdeal := fun a ↦ by
    rw [hy₀]
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mem_map_of_mem _ h⟩
    rw [← IsLocalization.under_map_of_isPrime_disjoint P.primeCompl B (I := y.asIdeal)
      y.isPrime hdisj]
    exact h
  -- `B ⧸ p₀` is the local ring of `A'` at `q`
  let C := Localization.AtPrime q.asIdeal
  have hunit : ∀ s : P.primeCompl, IsUnit ((algebraMap A' C).comp f s) := fun s ↦
    IsLocalization.map_units C (M := q.asIdeal.primeCompl) ⟨f s, s.2⟩
  let φ : B →+* C := IsLocalization.lift (M := P.primeCompl) hunit
  have hφ : ∀ a, φ (algebraMap A B a) = algebraMap A' C (f a) := fun a ↦
    IsLocalization.lift_eq hunit a
  have hφmk : ∀ (a : A) (s : P.primeCompl),
      φ (IsLocalization.mk' B a s) = IsLocalization.mk' C (f a) (⟨f s, s.2⟩ :
        q.asIdeal.primeCompl) := fun a s ↦ by
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← hφ, ← hφ, ← map_mul,
      IsLocalization.mk'_spec]
  have hφsurj : Function.Surjective φ := fun c ↦ by
    obtain ⟨⟨a', s'⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl c
    obtain ⟨a, rfl⟩ := hf a'
    obtain ⟨s, hs⟩ := hf s'
    have hsP : s ∈ P.primeCompl := fun h ↦ s'.2 (hs ▸ h)
    refine ⟨IsLocalization.mk' B a ⟨s, hsP⟩, (hφmk a ⟨s, hsP⟩).trans ?_⟩
    exact congrArg (IsLocalization.mk' C (f a)) (Subtype.ext hs)
  have hφker : RingHom.ker φ = y₀.asIdeal := by
    refine le_antisymm (fun b hb ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
    · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
      rw [RingHom.mem_ker, hφmk, IsLocalization.mk'_eq_zero_iff] at hb
      obtain ⟨m, hm⟩ := hb
      have hm0 : (m : A') ≠ 0 := fun h ↦ m.2 (h ▸ zero_mem _)
      have ha : a ∈ y.asIdeal := by
        rw [← hker]
        exact (mul_eq_zero.1 hm).resolve_left hm0
      change IsLocalization.mk' B a s ∈ y₀.asIdeal
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ ((hmem₀ a).2 ha)
    · rw [Ideal.mem_comap, RingHom.mem_ker, hφ]
      rw [← hker, RingHom.mem_ker] at ha
      rw [ha, map_zero]
  let e : B ⧸ y₀.asIdeal ≃+* C :=
    (Ideal.quotEquivOfEq hφker.symm).trans (RingHom.quotientKerEquivOfSurjective hφsurj)
  have he : ∀ b, e (Ideal.Quotient.mk _ b) = φ b := fun _ ↦ rfl
  have hdvr : IsDiscreteValuationRing (B ⧸ y₀.asIdeal) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  have hval : y₀.valuation F = y.valuation F := by
    obtain ⟨t, ht⟩ := y₀.exists_ord_eq_one F
    refine y.eq_valuation F _ (fun a ↦ ?_) (fun a ↦ ?_) t ht
    · rw [IsScalarTower.algebraMap_apply A B F]
      exact y₀.valuation_algebraMap_le_one F _
    · rw [IsScalarTower.algebraMap_apply A B F, y₀.valuation_algebraMap_lt_one_iff, hmem₀]
  have hdim : ringKrullDim B = 2 := by
    have hreg : algebraMap A B π ∈ nonZeroDivisors B := mem_nonZeroDivisors_of_ne_zero hπ0
    have hmax : algebraMap A B π ∈ maximalIdeal B := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff B P]
      exact hyP (hyπ ▸ Ideal.mem_span_singleton_self π)
    have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hreg hmax
    rw [← h, ← hp₀, ← hy₀, ringKrullDim_eq_of_ringEquiv e,
      IsDiscreteValuationRing.ringKrullDim_eq_one C]
    rfl
  refine ⟨y₀, hdvr, hval, hdim, ?_⟩
  -- the residue fields
  have hCK : ∀ s : q.asIdeal.primeCompl, IsUnit (algebraMap A' K s) := fun s ↦
    isUnit_iff_ne_zero.2 <| (map_ne_zero_iff _ (IsFractionRing.injective A' K)).2
      fun h ↦ s.2 (h ▸ zero_mem _)
  let : Algebra C K := (IsLocalization.lift (M := q.asIdeal.primeCompl) hCK).toAlgebra
  have : IsScalarTower A' C K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq hCK a).symm
  have : IsFractionRing C K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl C K
  let θ : y₀.ResidueField F ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
  have hθ : ∀ b : B, θ (algebraMap (B ⧸ y₀.asIdeal) (y₀.ResidueField F)
      (Ideal.Quotient.mk _ b)) = algebraMap C K (φ b) := fun b ↦
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e _
  have hθA : ∀ a' : A', θ.symm (algebraMap A' K a') =
      algebraMap (B ⧸ y₀.asIdeal) (y₀.ResidueField F) (e.symm (algebraMap A' C a')) :=
    fun a' ↦ by
      rw [θ.symm_apply_eq, IsScalarTower.algebraMap_apply A' C K]
      obtain ⟨b, hb⟩ := hφsurj (algebraMap A' C a')
      rw [← hb, show e.symm (φ b) = Ideal.Quotient.mk _ b by rw [← he, e.symm_apply_apply], hθ]
  refine ⟨θ, fun a x hx ↦ ?_, ?_⟩
  · rw [← y₀.toResidueField_eq_residue F (algebraMap A B a) x
      (hx.trans (IsScalarTower.algebraMap_apply A B F a)),
      ← HeightOnePoint.algebraMap_quotient_mk, hθ, hφ, ← IsScalarTower.algebraMap_apply A' C K]
  · let c : HeightOnePoint (B ⧸ y₀.asIdeal) := HeightOnePoint.closed _
    have hq : (y₀.closedValuation F).comap θ.symm.toRingHom = q.valuation K := by
      obtain ⟨t, ht⟩ := c.exists_ord_eq_one (y₀.ResidueField F)
      refine q.eq_valuation K _ (fun a' ↦ ?_) (fun a' ↦ ?_)
        (Units.map (θ.toRingHom : y₀.ResidueField F →* K) t) ?_
      · change y₀.closedValuation F (θ.symm (algebraMap A' K a')) ≤ 1
        rw [hθA]
        exact c.valuation_algebraMap_le_one _ _
      · change y₀.closedValuation F (θ.symm (algebraMap A' K a')) < 1 ↔ _
        rw [hθA]
        refine (c.valuation_algebraMap_lt_one_iff _ _).trans ?_
        change e.symm (algebraMap A' C a') ∈ maximalIdeal (B ⧸ y₀.asIdeal) ↔ _
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff C q.asIdeal, mem_maximalIdeal,
          mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, MulEquiv.isUnit_map]
      · rw [Valuation.ord_def] at ht ⊢
        change -WithZero.log (y₀.closedValuation F (θ.symm (θ (t : y₀.ResidueField F)))) = 1
        rw [θ.symm_apply_apply]
        exact ht
    refine Valuation.ext fun x ↦ ?_
    change q.valuation K (θ x) = y₀.closedValuation F x
    rw [← hq]
    change y₀.closedValuation F (θ.symm (θ x)) = _
    rw [θ.symm_apply_apply]

/-- The points of codimension one of a local ring of `A` are points of `A`: a class of `M(A)` is
unramified on the local ring. -/
theorem mem_unramifiedOn_localization (T : UnramifiedTheory.{u}) {A F : Type u} [CommRing A]
    [IsRegularLocalRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    (P : Ideal A) [P.IsPrime] (B : Type u) [CommRing B] [IsDomain B] [Algebra A B]
    [IsLocalization.AtPrime B P] [Algebra B F] [IsScalarTower A B F] [IsFractionRing B F]
    {α : T.obj F} (hα : α ∈ T.unramifiedOn A F) : α ∈ T.unramifiedOn B F := by
  refine (T.mem_unramifiedOn_iff _).2 fun y' ↦ ?_
  have hp : (y'.asIdeal.under A).height = 1 := by
    rw [IsLocalization.height_under P.primeCompl y'.asIdeal]
    exact y'.height_asIdeal
  let y : HeightOnePoint A := HeightOnePoint.ofHeight (y'.asIdeal.under A) hp
  have := y.hasExtension F y' (algebraMap A B)
    (fun a ↦ IsScalarTower.algebraMap_apply A B F a) rfl
  obtain ⟨t, ht⟩ := y.exists_ord_eq_one F
  have h := T.map_mem (y.valuation F) (y'.valuation F) t ht ((T.mem_unramifiedOn_iff _).1 hα y)
  rwa [Algebra.algebraMap_self, T.map_id_apply] at h

/-! ### The consequences of (A4) -/

section Consequences

variable [PerfectField k] {A F : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A]
  [Algebra k A] [Algebra.EssFiniteType k A] [Field F] [Algebra A F] [IsFractionRing A F]

omit [IsDomain A] [Algebra A F] [IsFractionRing A F] in
/-- The setup of the two consequences: (A4) applies to the local ring of `A` at a prime `P`, when
it has dimension two. -/
theorem a4At_localization (P : Ideal A) [P.IsPrime] [IsDomain (Localization.AtPrime P)]
    [Algebra (Localization.AtPrime P) F] [IsFractionRing (Localization.AtPrime P) F]
    [IsLocalRing (Localization.AtPrime P)] (hdim : ringKrullDim (Localization.AtPrime P) = 2) :
    S.A4At (Localization.AtPrime P) F := by
  have := isRegularLocalRing_atPrime k A P
  have : Algebra.EssFiniteType k (Localization.AtPrime P) := Algebra.EssFiniteType.comp k A _
  have := formallySmooth_of_perfectField k (Localization.AtPrime P)
  have : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime P)) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k (Localization.AtPrime P)
      (ResidueField (Localization.AtPrime P))) IsLocalRing.residue_surjective
  exact S.a4 (Localization.AtPrime P) F hdim inferInstance

/-- The local ring of `A` at `P` inside the fraction field. -/
@[instance_reducible]
def localizationAlgebra (P : Ideal A) [P.IsPrime] : Algebra (Localization.AtPrime P) F :=
  (IsLocalization.lift (M := P.primeCompl) (g := algebraMap A F) fun s ↦
    isUnit_iff_ne_zero.2 <| (map_ne_zero_iff _ (IsFractionRing.injective A F)).2
      fun h ↦ s.2 (h ▸ zero_mem _)).toAlgebra

omit [IsRegularLocalRing A] [IsDomain A] in
theorem localization_isScalarTower (P : Ideal A) [P.IsPrime] :
    letI := localizationAlgebra (F := F) P
    IsScalarTower A (Localization.AtPrime P) F :=
  letI := localizationAlgebra (F := F) P
  IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq _ a).symm

omit [IsRegularLocalRing A] in
theorem localization_isFractionRing (P : Ideal A) [P.IsPrime] :
    letI := localizationAlgebra (F := F) P
    IsFractionRing (Localization.AtPrime P) F :=
  letI := localizationAlgebra (F := F) P
  have := localization_isScalarTower (F := F) P
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl
    (Localization.AtPrime P) F

variable {A' K : Type u} [CommRing A'] [IsDomain A'] [Field K] [Algebra A' K]
  [IsFractionRing A' K]

omit [PerfectField k] in
/-- The specialization at the point `y₀` of a local ring of `A`, read in `K` by `θ`, is the
restriction to the divisor. -/
theorem map_specializeAt {A F A' : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [CommRing A'] [IsDomain A'] (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (K : Type u) [Field K]
    [Algebra A' K] [IsFractionRing A' K] {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [Algebra B F]
    [IsFractionRing B F] (y₀ : HeightOnePoint B) (hval : y₀.valuation F = y.valuation F)
    (θ : y₀.ResidueField F ≃+* K)
    (hθ : ∀ (a : A) (x : (y₀.valuation F).valuationSubring), (x : F) = algebraMap A F a →
      θ (IsLocalRing.residue _ x) = algebraMap A' K (f a))
    (α : S.unramifiedOn A F) (αB : S.unramifiedOn B F) (hαB : αB.1 = α.1) :
    S.map θ.toRingHom (S.specializeAt B F y₀ αB) = S.restrict y F f hf hker K α := by
  let ρ₀ : (y₀.valuation F).valuationSubring →+* K :=
    θ.toRingHom.comp (IsLocalRing.residue _)
  have : IsLocalHom ρ₀ :=
    inferInstanceAs (IsLocalHom (θ.toRingHom.comp (IsLocalRing.residue
      (y₀.valuation F).valuationSubring)))
  have h1 : S.map θ.toRingHom (S.specializeAt B F y₀ αB) =
      S.specializeTo (y₀.valuation F) (y₀.exists_ord_eq_one F) ρ₀
        ⟨α.1, hαB ▸ (S.mem_unramifiedOn_iff _).1 αB.2 y₀⟩ := by
    refine Eq.trans ?_ (S.map_specializeTo (y₀.valuation F) (y₀.exists_ord_eq_one F)
      (IsLocalRing.residue _) θ.toRingHom _)
    rw [S.specializeTo_residue]
    exact congrArg (fun z ↦ S.map θ.toRingHom (S.specialization _ _ z)) (Subtype.ext hαB)
  obtain ⟨ρ, _, hρ⟩ := exists_isReduction y F f K hf hker
  rw [h1, S.restrict_eq_specializeTo y F f hf hker K ρ hρ]
  refine S.specializeTo_congr _ _ ρ₀ _ hval _ ρ (fun x z hxz ↦ ?_) _ _
  obtain ⟨a, s, a', s', hs, ha, hs', h⟩ := exists_fraction z
  have h0 : algebraMap A' K (f s) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A' K), ← RingHom.mem_ker, hker]
    exact hs
  have hw : ∀ (b : A) (b' : (y.valuation F).valuationSubring), (b' : F) = algebraMap A F b →
      ∃ w : (y₀.valuation F).valuationSubring, (w : F) = b' ∧ ρ₀ w = algebraMap A' K (f b) :=
    fun b b' hb ↦ by
      refine ⟨⟨(b' : F), ?_⟩, rfl, hθ b _ hb⟩
      change y₀.valuation F b' ≤ 1
      rw [hval]
      exact b'.2
  obtain ⟨wa, hwa, ra⟩ := hw a a' ha
  obtain ⟨ws, hws, rs⟩ := hw s s' hs'
  have hmul : x * ws = wa := Subtype.ext <| by
    change (x : F) * ws = wa
    rw [hxz, hws, hwa]
    exact congrArg Subtype.val h
  have e1 := congrArg ρ₀ hmul
  have e2 := congrArg ρ h
  rw [map_mul, rs, ra] at e1
  rw [map_mul, hρ s s' hs', hρ a a' ha] at e2
  exact mul_right_cancel₀ h0 (e1.trans e2.symm)

/-- **(A4) (i): the restriction to a smooth divisor is unramified on the divisor.** -/
theorem restrict_mem_unramifiedOn (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (α : S.unramifiedOn A F) :
    S.restrict y F f hf hker K α ∈ S.unramifiedOn A' K := by
  refine (S.mem_unramifiedOn_iff _).2 fun q ↦ ?_
  let := localizationAlgebra (F := F) (q.asIdeal.comap f)
  have := localization_isScalarTower (F := F) (q.asIdeal.comap f)
  have := localization_isFractionRing (F := F) (q.asIdeal.comap f)
  obtain ⟨y₀, _, hval, hdim, θ, hθ, hq⟩ := exists_point_localization (F := F) (K := K) y f hf
    hker q (Localization.AtPrime (q.asIdeal.comap f))
  have h4 := S.a4At_localization (F := F) (q.asIdeal.comap f) hdim
  let αB : S.unramifiedOn (Localization.AtPrime (q.asIdeal.comap f)) F :=
    ⟨α.1, mem_unramifiedOn_localization S.toUnramifiedTheory (q.asIdeal.comap f) _ α.2⟩
  have hm := h4.mem y₀ αB
  let := θ.toRingHom.toAlgebra
  have : (y₀.closedValuation F).HasExtension (q.valuation K) := by
    refine ⟨?_⟩
    rw [show (q.valuation K).comap (algebraMap (y₀.ResidueField F) K) = y₀.closedValuation F
      from hq]
    exact Valuation.IsEquiv.refl
  obtain ⟨t, ht⟩ := (HeightOnePoint.closed
    (Localization.AtPrime (q.asIdeal.comap f) ⧸ y₀.asIdeal)).exists_ord_eq_one
    (y₀.ResidueField F)
  have key := S.map_mem (y₀.closedValuation F) (q.valuation K) t ht hm
  refine Eq.mp (congrArg (· ∈ S.unramified (q.valuation K)) ?_) key
  exact S.map_specializeAt y f hf hker K y₀ hval θ hθ α αB rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [PerfectField k] in
/-- Two restrictions in a row, `A → A' → C`, are the composite of (A4) (ii) in the local ring of
`A` at the prime of `Spec C`. -/
theorem restrict_restrict_eq_closed {A F A' C K L B : Type u} [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] [CommRing A'] [IsDomain A'] [CommRing C]
    [IsDomain C] [Field K] [Algebra A' K] [IsFractionRing A' K] [Field L] [Algebra C L]
    [IsFractionRing C L] [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] [IsFractionRing B F] (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (q : HeightOnePoint A')
    (g : A' →+* C) (hg : Function.Surjective g) (hkg : RingHom.ker g = q.asIdeal)
    (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime B P] (y₀ : HeightOnePoint B)
    [IsDiscreteValuationRing (B ⧸ y₀.asIdeal)] (hval : y₀.valuation F = y.valuation F)
    (θ : y₀.ResidueField F ≃+* K)
    (hθ : ∀ (a : A) (x : (y₀.valuation F).valuationSubring), (x : F) = algebraMap A F a →
      θ (IsLocalRing.residue _ x) = algebraMap A' K (f a))
    (hq : (q.valuation K).comap θ.toRingHom = y₀.closedValuation F)
    (χ : B →+* L) [IsLocalHom χ]
    (hχ : ∀ a, χ (algebraMap A B a) = algebraMap C L (g (f a)))
    (α : S.unramifiedOn A F) (αB : S.unramifiedOn B F) (hαB : αB.1 = α.1)
    (hm : S.specializeAt B F y₀ αB ∈ S.unramified (y₀.closedValuation F))
    (hβ : S.restrict y F f hf hker K α ∈ S.unramifiedOn A' K) :
    S.restrict q K g hg hkg L ⟨_, hβ⟩ =
      S.map (ResidueField.lift χ) (S.map (y₀.closedResidueEquiv F).symm.toRingHom
        (S.specializeClosed B F y₀ ⟨_, hm⟩)) := by
  obtain ⟨ρ, _, hρ⟩ := exists_isReduction q K g L hg hkg
  rw [S.restrict_eq_specializeTo q K g hg hkg L ρ hρ]
  let := θ.toRingHom.toAlgebra
  have : (y₀.closedValuation F).HasExtension (q.valuation K) := by
    refine ⟨?_⟩
    rw [show (q.valuation K).comap (algebraMap (y₀.ResidueField F) K) = y₀.closedValuation F
      from hq]
    exact Valuation.IsEquiv.refl
  let c : HeightOnePoint (B ⧸ y₀.asIdeal) := HeightOnePoint.closed _
  let j : ResidueField (y₀.closedValuation F).valuationSubring →+* L :=
    (ResidueField.lift χ).comp (y₀.closedResidueEquiv F).symm.toRingHom
  let ρ' : (y₀.closedValuation F).valuationSubring →+* L := j.comp (IsLocalRing.residue _)
  have : IsLocalHom ρ' :=
    inferInstanceAs (IsLocalHom (j.comp
      (IsLocalRing.residue (y₀.closedValuation F).valuationSubring)))
  have hmem : S.map θ.toRingHom (S.specializeAt B F y₀ αB) ∈ S.unramified (q.valuation K) := by
    rw [S.map_specializeAt y f hf hker K y₀ hval θ hθ α αB hαB]
    exact (S.mem_unramifiedOn_iff _).1 hβ q
  have key := S.specializeTo_map_algebraMap (y₀.closedValuation F)
    (c.exists_ord_eq_one (y₀.ResidueField F)) ρ' (q.valuation K) (q.exists_ord_eq_one K) ρ
    (RingHom.id L) (fun x z hxz ↦ ?_) ⟨_, hm⟩ hmem
  · refine (congrArg _ (Subtype.ext ?_)).trans (key.trans ?_)
    · exact (S.map_specializeAt y f hf hker K y₀ hval θ hθ α αB hαB).symm
    rw [S.toUnramifiedTheory.map_id_apply, S.specializeTo_apply,
      S.toUnramifiedTheory.map_map]
    refine congrArg (fun φ ↦ S.map φ (S.specializeClosed B F y₀ ⟨_, hm⟩))
      (RingHom.ext fun r ↦ ?_)
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    rfl
  -- the two reductions of the closed point agree
  obtain ⟨b, hb⟩ : ∃ b : B, (x : y₀.ResidueField F) =
      algebraMap (B ⧸ y₀.asIdeal) (y₀.ResidueField F) (Ideal.Quotient.mk _ b) := by
    obtain ⟨u, v, hv, e⟩ := (c.valuation_le_one_iff (y₀.ResidueField F) x.1).1 x.2
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (notMem_maximalIdeal.1 hv)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u * w)
    refine ⟨b, ?_⟩
    rw [hb, map_mul, ← e, mul_assoc, ← map_mul, hw, map_one, mul_one]
  have hρ' : ρ' x = χ b := by
    have h1 : IsLocalRing.residue _ x = y₀.closedResidueEquiv F (IsLocalRing.residue B b) := by
      rw [HeightOnePoint.closedResidueEquiv_residue]
      exact (c.toResidueField_eq_residue (y₀.ResidueField F) _ x hb).symm
    change ResidueField.lift χ ((y₀.closedResidueEquiv F).symm (IsLocalRing.residue _ x)) = _
    rw [h1, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨⟨a, s⟩, hbs⟩ := IsLocalization.surj P.primeCompl b
  have hfield : ∀ a : A, θ (algebraMap (B ⧸ y₀.asIdeal) (y₀.ResidueField F)
      (Ideal.Quotient.mk _ (algebraMap A B a))) = algebraMap A' K (f a) := fun a ↦ by
    have hint : y₀.valuation F (algebraMap B F (algebraMap A B a)) ≤ 1 :=
      y₀.valuation_algebraMap_le_one F _
    rw [HeightOnePoint.algebraMap_quotient_mk,
      y₀.toResidueField_eq_residue F _ ⟨_, hint⟩ rfl]
    exact hθ a _ (IsScalarTower.algebraMap_apply A B F a).symm
  have hρa : ∀ a : A, ∃ w : (q.valuation K).valuationSubring,
      (w : K) = algebraMap A' K (f a) ∧ ρ w = χ (algebraMap A B a) := fun a ↦
    ⟨⟨_, q.valuation_algebraMap_le_one K (f a)⟩, rfl, by rw [hχ]; exact hρ _ _ rfl⟩
  obtain ⟨wa, hwa, ra⟩ := hρa a
  obtain ⟨ws, hws, rs⟩ := hρa s
  have hmul : z * ws = wa := Subtype.ext <| by
    change (z : K) * ws = wa
    rw [hxz, hws, hwa, ← hfield, ← hfield]
    change θ x * θ _ = θ _
    rw [← map_mul, hb, ← map_mul, ← map_mul, hbs]
  have h0 : χ (algebraMap A B s) ≠ 0 := by
    have hu : IsUnit (algebraMap A B s) := IsLocalization.map_units B s
    exact (hu.map χ).ne_zero
  have e1 := congrArg ρ hmul
  rw [map_mul, rs, ra, ← hbs, map_mul] at e1
  rw [RingHom.id_apply, hρ']
  exact mul_right_cancel₀ h0 e1

/-- **(A4) (ii): two flags of length two with the same end give the same restriction.** `f₀`, `f₁`
are two smooth divisors of `Spec A`, and `g₀`, `g₁` divisors of them that are the same
`Spec C ⊆ Spec A`. -/
theorem restrict_restrict_eq {A₀ A₁ C K₀ K₁ L : Type u} [CommRing A₀] [IsDomain A₀]
    [CommRing A₁] [IsDomain A₁] [CommRing C] [IsDomain C] [Field K₀] [Algebra A₀ K₀]
    [IsFractionRing A₀ K₀] [Field K₁] [Algebra A₁ K₁] [IsFractionRing A₁ K₁] [Field L]
    [Algebra C L] [IsFractionRing C L] (y₀ y₁ : HeightOnePoint A) (f₀ : A →+* A₀)
    (hf₀ : Function.Surjective f₀) (hker₀ : RingHom.ker f₀ = y₀.asIdeal) (f₁ : A →+* A₁)
    (hf₁ : Function.Surjective f₁) (hker₁ : RingHom.ker f₁ = y₁.asIdeal)
    (q₀ : HeightOnePoint A₀) (g₀ : A₀ →+* C) (hg₀ : Function.Surjective g₀)
    (hkg₀ : RingHom.ker g₀ = q₀.asIdeal) (q₁ : HeightOnePoint A₁) (g₁ : A₁ →+* C)
    (hg₁ : Function.Surjective g₁) (hkg₁ : RingHom.ker g₁ = q₁.asIdeal)
    (hgf : g₀.comp f₀ = g₁.comp f₁) (α : S.unramifiedOn A F) :
    S.restrict q₀ K₀ g₀ hg₀ hkg₀ L
        ⟨_, S.restrict_mem_unramifiedOn (K := K₀) y₀ f₀ hf₀ hker₀ α⟩ =
      S.restrict q₁ K₁ g₁ hg₁ hkg₁ L
        ⟨_, S.restrict_mem_unramifiedOn (K := K₁) y₁ f₁ hf₁ hker₁ α⟩ := by
  set P : Ideal A := q₀.asIdeal.comap f₀ with hP
  have hP₁ : P = q₁.asIdeal.comap f₁ := by
    ext a
    rw [hP, ← hkg₀, ← hkg₁, Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker,
      show g₀ (f₀ a) = g₁ (f₁ a) from DFunLike.congr_fun hgf a]
  let := localizationAlgebra (F := F) P
  have := localization_isScalarTower (F := F) P
  have := localization_isFractionRing (F := F) P
  have : IsLocalization.AtPrime (Localization.AtPrime P) (q₀.asIdeal.comap f₀) :=
    inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime P) P)
  have : IsLocalization.AtPrime (Localization.AtPrime P) (q₁.asIdeal.comap f₁) := by
    have h : P.primeCompl = (q₁.asIdeal.comap f₁).primeCompl :=
      SetLike.ext fun a ↦ not_congr (by rw [hP₁])
    change IsLocalization (q₁.asIdeal.comap f₁).primeCompl (Localization.AtPrime P)
    rw [← h]
    infer_instance
  obtain ⟨z₀, _, hval₀, hdim, θ₀, hθ₀, hq₀⟩ := exists_point_localization (F := F) (K := K₀) y₀
    f₀ hf₀ hker₀ q₀ (Localization.AtPrime P)
  obtain ⟨z₁, _, hval₁, -, θ₁, hθ₁, hq₁⟩ := exists_point_localization (F := F) (K := K₁) y₁
    f₁ hf₁ hker₁ q₁ (Localization.AtPrime P)
  have h4 := S.a4At_localization (F := F) P hdim
  let αB : S.unramifiedOn (Localization.AtPrime P) F :=
    ⟨α.1, mem_unramifiedOn_localization S.toUnramifiedTheory P _ α.2⟩
  have hu : ∀ s : P.primeCompl, IsUnit ((algebraMap C L).comp (g₀.comp f₀) s) := fun s ↦ by
    refine isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective C L)).2 fun h ↦ ?_)
    refine s.2 ?_
    change f₀ s ∈ q₀.asIdeal
    have h' : f₀ s ∈ RingHom.ker g₀ := RingHom.mem_ker.2 h
    rwa [hkg₀] at h'
  let χ : Localization.AtPrime P →+* L := IsLocalization.lift (M := P.primeCompl) hu
  have hχ₀ : ∀ a, χ (algebraMap A _ a) = algebraMap C L (g₀ (f₀ a)) := fun a ↦
    IsLocalization.lift_eq hu a
  have hχ₁ : ∀ a, χ (algebraMap A _ a) = algebraMap C L (g₁ (f₁ a)) := fun a ↦ by
    rw [hχ₀, show g₀ (f₀ a) = g₁ (f₁ a) from DFunLike.congr_fun hgf a]
  have : IsLocalHom χ := by
    refine ⟨fun b hb ↦ ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    rw [IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P]
    intro ha
    have h0 : χ (algebraMap A _ a) = 0 := by
      change f₀ a ∈ q₀.asIdeal at ha
      rw [← hkg₀, RingHom.mem_ker] at ha
      rw [hχ₀, ha, map_zero]
    rw [← IsLocalization.mk'_spec (Localization.AtPrime P) a s, map_mul] at h0
    exact (hb.ne_zero) ((mul_eq_zero.1 h0).resolve_right
      ((IsLocalization.map_units _ s).map χ).ne_zero)
  rw [S.restrict_restrict_eq_closed y₀ f₀ hf₀ hker₀ q₀ g₀ hg₀ hkg₀ P z₀ hval₀ θ₀ hθ₀ hq₀ χ hχ₀
      α αB rfl (h4.mem z₀ αB),
    S.restrict_restrict_eq_closed y₁ f₁ hf₁ hker₁ q₁ g₁ hg₁ hkg₁ P z₁ hval₁ θ₁ hθ₁ hq₁ χ hχ₁
      α αB rfl (h4.mem z₁ αB), h4.eq z₀ z₁ αB (h4.mem z₀ αB) (h4.mem z₁ αB)]

end Consequences

end UnramifiedDatum

end AtlasOfSpheres

end
