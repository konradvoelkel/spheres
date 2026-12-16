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
* `UnramifiedDatum.restrict y F f hker K : M(A) →+ M(K)`, for a fraction field `K` of `A'`:
  the specialization at `y`, read in `K`, that is the value along `A → A' → K`
  (`SpecializationTheory.evalAt`). It is natural in the ring and the divisor (`restrict_map`).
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

/-- **The restriction to a smooth divisor** `M(A) → M(K)`, `K` a fraction field of `A'`: the
specialization at the point of the divisor, the value along `A → A' → K`. -/
def restrict {A : Type u} [CommRing A] [IsDomain A] (y : HeightOnePoint A) (F : Type u) [Field F]
    [Algebra A F] [IsFractionRing A F] {A' : Type u} [CommRing A'] (f : A →+* A')
    (hker : RingHom.ker f = y.asIdeal) (K : Type u) [Field K] [Algebra A' K]
    [IsFractionRing A' K] : S.unramifiedOn A F →+ S.obj K :=
  S.evalAt y F ((algebraMap A' K).comp f)
    ((RingHom.ker_comp_of_injective f (IsFractionRing.injective A' K)).trans hker)

/-- **The restriction to a smooth divisor is natural** ((A3) (i)): it commutes with a homomorphism
`e : A₁ → A₂` and compatible maps of the fraction fields of the rings and of the divisors. -/
theorem restrict_map {A₁ A₂ A₁' A₂' F₁ F₂ K₁ K₂ : Type u} [CommRing A₁] [IsDomain A₁]
    [CommRing A₂] [IsDomain A₂] [CommRing A₁'] [CommRing A₂'] [Field F₁] [Algebra A₁ F₁]
    [IsFractionRing A₁ F₁] [Field F₂] [Algebra A₂ F₂] [IsFractionRing A₂ F₂] [Field K₁]
    [Algebra A₁' K₁] [IsFractionRing A₁' K₁] [Field K₂] [Algebra A₂' K₂] [IsFractionRing A₂' K₂]
    (y₁ : HeightOnePoint A₁) (y₂ : HeightOnePoint A₂) (f₁ : A₁ →+* A₁')
    (hker₁ : RingHom.ker f₁ = y₁.asIdeal) (f₂ : A₂ →+* A₂')
    (hker₂ : RingHom.ker f₂ = y₂.asIdeal) (e : A₁ →+* A₂) (ε : F₁ →+* F₂)
    (hε : ∀ a, ε (algebraMap A₁ F₁ a) = algebraMap A₂ F₂ (e a)) (ε' : K₁ →+* K₂)
    (hε' : ∀ a, algebraMap A₂' K₂ (f₂ (e a)) = ε' (algebraMap A₁' K₁ (f₁ a)))
    (α₁ : S.unramifiedOn A₁ F₁) (α₂ : S.unramifiedOn A₂ F₂) (hα : α₂.1 = S.map ε α₁.1) :
    S.restrict y₂ F₂ f₂ hker₂ K₂ α₂ = S.map ε' (S.restrict y₁ F₁ f₁ hker₁ K₁ α₁) :=
  S.evalAt_map y₁ F₁ _ _ y₂ _ _ e ε hε ε' hε' α₁ α₂ hα

/-! ### The local ring at a point of the divisor -/

/-- Localizing a surjection `f : A → A'` at a prime of `A'` gives a surjection, with the kernel of
`f` extended. -/
theorem _root_.AtlasOfSpheres.exists_localization_surjective {A A' B C : Type*} [CommRing A]
    [CommRing A'] [CommRing B] [CommRing C] (f : A →+* A') (hf : Function.Surjective f)
    (Q : Ideal A') [Q.IsPrime] [Algebra A B] [Algebra A' C] [IsLocalization.AtPrime B (Q.comap f)]
    [IsLocalization.AtPrime C Q] :
    ∃ g : B →+* C, (∀ a, g (algebraMap A B a) = algebraMap A' C (f a)) ∧ Function.Surjective g ∧
      RingHom.ker g = (RingHom.ker f).map (algebraMap A B) := by
  have hM : (Q.comap f).primeCompl.map f = Q.primeCompl := by
    ext b
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · obtain ⟨a, rfl⟩ := hf b
      exact ⟨a, hb, rfl⟩
  have : IsLocalization ((Q.comap f).primeCompl.map f) C := by
    rw [hM]
    infer_instance
  exact ⟨IsLocalization.map C f (Q.comap f).primeCompl.le_comap_map,
    fun a ↦ IsLocalization.map_eq _ a, IsLocalization.map_surjective_of_surjective _ _ _ hf,
    IsLocalization.ker_map C f rfl⟩

/-- **The local ring at a point of a smooth divisor.** For the divisor `f : A → A'` and a point
`q` of codimension one of `A'`, the local ring `B` of `A` at the prime below `q` has dimension
two, the divisor is a point `y₀` of `B`, and `B ⧸ p₀` is the local ring of `A'` at `q`: a discrete
valuation ring with `K = Frac A'` as fraction field. -/
theorem exists_point_localization {A A' F K : Type u} [CommRing A] [IsRegularLocalRing A]
    [IsDomain A] [CommRing A'] [IsDomain A'] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra A' K] [IsFractionRing A' K] (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (q : HeightOnePoint A')
    (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [IsNoetherianRing B] [IsLocalRing B]
    [IsLocalization.AtPrime B (q.asIdeal.comap f)] [Algebra B F] [IsFractionRing B F] :
    ∃ (y₀ : HeightOnePoint B) (_ : IsDiscreteValuationRing (B ⧸ y₀.asIdeal))
      (e : A' →+* B ⧸ y₀.asIdeal) (θ : K ≃+* y₀.ResidueField F), ringKrullDim B = 2 ∧
      (∀ a, e (f a) = Ideal.Quotient.mk _ (algebraMap A B a)) ∧
      (maximalIdeal (B ⧸ y₀.asIdeal)).comap e = q.asIdeal ∧
      ∀ a, θ (algebraMap A' K a) = algebraMap _ (y₀.ResidueField F) (e a) := by
  let C := Localization.AtPrime q.asIdeal
  obtain ⟨g, hg, hgs, hgk⟩ := exists_localization_surjective (B := B) (C := C) f hf q.asIdeal
  obtain ⟨π, hπ, hyπ⟩ := y.exists_prime_asIdeal_eq_span
  have hπ0 : algebraMap A B π ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective B
    (q.asIdeal.comap f).primeCompl_le_nonZeroDivisors)).2 hπ.ne_zero
  have hspan : RingHom.ker g = Ideal.span {algebraMap A B π} := by
    rw [hgk, hker, hyπ, Ideal.map_span, Set.image_singleton]
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  let y₀ : HeightOnePoint B := HeightOnePoint.ofSpan (RingHom.ker g) _ hspan hπ0
  let e₀ : C ≃+* B ⧸ y₀.asIdeal := (RingHom.quotientKerEquivOfSurjective hgs).symm
  have hdvr : IsDiscreteValuationRing (B ⧸ y₀.asIdeal) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e₀
  have hCK : ∀ s : q.asIdeal.primeCompl, IsUnit (algebraMap A' K s) := fun s ↦
    isUnit_iff_ne_zero.2 <| (map_ne_zero_iff _ (IsFractionRing.injective A' K)).2
      fun h ↦ s.2 (h ▸ zero_mem _)
  let : Algebra C K := (IsLocalization.lift (M := q.asIdeal.primeCompl) hCK).toAlgebra
  have : IsScalarTower A' C K :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq hCK a).symm
  have : IsFractionRing C K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl C K
  refine ⟨y₀, hdvr, e₀.toRingHom.comp (algebraMap A' C), IsFractionRing.ringEquivOfRingEquiv e₀,
    ?_, fun a ↦ ?_, ?_, fun a ↦ ?_⟩
  · have hmax : algebraMap A B π ∈ maximalIdeal B :=
      le_maximalIdeal (RingHom.ker_ne_top g) (hspan ▸ Ideal.mem_span_singleton_self _)
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hπ0) hmax, ← hspan,
      show ringKrullDim (B ⧸ RingHom.ker g) = 1 from
        IsDiscreteValuationRing.ringKrullDim_eq_one (B ⧸ y₀.asIdeal)]
    rfl
  · exact (RingHom.quotientKerEquivOfSurjective hgs).symm_apply_eq.2 (hg a).symm
  · have : IsLocalHom e₀.toRingHom := ⟨fun c hc ↦ by simpa using hc.map e₀.symm⟩
    rw [← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap]
    exact IsLocalization.AtPrime.under_maximalIdeal C q.asIdeal
  · rw [IsScalarTower.algebraMap_apply A' C K]
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e₀ _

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
/-- The specialization at the point `y₀` of a local ring `B` of `A` is the restriction to the
divisor, read in the residue field of `y₀` by `θ`. -/
theorem specializeAt_localization {A F A' : Type u} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F] [IsFractionRing A F] [CommRing A'] (y : HeightOnePoint A) (f : A →+* A')
    (hker : RingHom.ker f = y.asIdeal) (K : Type u) [Field K] [Algebra A' K]
    [IsFractionRing A' K] {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra A B]
    [Algebra B F] [IsScalarTower A B F] [IsFractionRing B F] (y₀ : HeightOnePoint B)
    (e : A' →+* B ⧸ y₀.asIdeal) (he : ∀ a, e (f a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (θ : K →+* y₀.ResidueField F)
    (hθ : ∀ a, θ (algebraMap A' K a) = algebraMap _ (y₀.ResidueField F) (e a))
    (α : S.unramifiedOn A F) (αB : S.unramifiedOn B F) (hαB : αB.1 = α.1) :
    S.specializeAt B F y₀ αB = S.map θ (S.restrict y F f hker K α) := by
  rw [S.specializeAt_eq_evalAt]
  refine S.evalAt_map y F _ _ y₀ _ _ (algebraMap A B) (RingHom.id F)
    (IsScalarTower.algebraMap_apply A B F) θ (fun a ↦ ?_) α αB
    (hαB.trans (S.toUnramifiedTheory.map_id_apply _).symm)
  rw [RingHom.comp_apply, hθ, he, HeightOnePoint.algebraMap_quotient_mk]

/-- **(A4) (i): the restriction to a smooth divisor is unramified on the divisor.** -/
theorem restrict_mem_unramifiedOn (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (α : S.unramifiedOn A F) :
    S.restrict y F f hker K α ∈ S.unramifiedOn A' K := by
  refine (S.mem_unramifiedOn_iff _).2 fun q ↦ ?_
  let := localizationAlgebra (F := F) (q.asIdeal.comap f)
  have := localization_isScalarTower (F := F) (q.asIdeal.comap f)
  have := localization_isFractionRing (F := F) (q.asIdeal.comap f)
  obtain ⟨y₀, _, e, θ, hdim, he, hq, hθ⟩ := exists_point_localization (F := F) (K := K) y f hf
    hker q (Localization.AtPrime (q.asIdeal.comap f))
  let αB : S.unramifiedOn (Localization.AtPrime (q.asIdeal.comap f)) F :=
    ⟨α.1, mem_unramifiedOn_localization S.toUnramifiedTheory (q.asIdeal.comap f) _ α.2⟩
  have hm := (S.a4At_localization (F := F) (q.asIdeal.comap f) hdim).mem y₀ αB
  rw [S.specializeAt_localization y f hker K y₀ e he θ.toRingHom hθ α αB rfl] at hm
  -- `K ≅ κ(y₀)`, and the two valuations are equivalent
  have hext : (q.valuation K).IsEquiv ((y₀.closedValuation F).comap θ.toRingHom) :=
    let := θ.toRingHom.toAlgebra
    (q.hasExtension K (HeightOnePoint.closed _) e hθ hq).val_isEquiv_comap
  let := θ.symm.toRingHom.toAlgebra
  have : (y₀.closedValuation F).HasExtension (q.valuation K) := by
    refine ⟨?_⟩
    have h := (hext.comap θ.symm.toRingHom).symm
    rwa [← Valuation.comap_comp, θ.toRingHom_comp_symm_toRingHom, Valuation.comap_id] at h
  obtain ⟨t, ht⟩ := (HeightOnePoint.closed
    (Localization.AtPrime (q.asIdeal.comap f) ⧸ y₀.asIdeal)).exists_ord_eq_one
    (y₀.ResidueField F)
  have key := S.map_mem (y₀.closedValuation F) (q.valuation K) t ht hm
  rw [S.toUnramifiedTheory.map_map, show (algebraMap (y₀.ResidueField F) K).comp θ.toRingHom =
    RingHom.id K from θ.symm_toRingHom_comp_toRingHom, S.toUnramifiedTheory.map_id_apply] at key
  exact key

omit [PerfectField k] in
/-- Two restrictions in a row, `A → A' → C`, are the composite of (A4) (ii) in the local ring `B`
of `A` at the prime of `Spec C`. -/
theorem restrict_restrict_eq_closed {A F A' C K L B : Type u} [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] [CommRing A'] [IsDomain A'] [CommRing C]
    [Field K] [Algebra A' K] [IsFractionRing A' K] [Field L] [Algebra C L]
    [IsFractionRing C L] [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] [IsFractionRing B F] (y : HeightOnePoint A) (f : A →+* A')
    (hf : Function.Surjective f) (hker : RingHom.ker f = y.asIdeal) (q : HeightOnePoint A')
    (g : A' →+* C) (hkg : RingHom.ker g = q.asIdeal) (y₀ : HeightOnePoint B)
    [IsDiscreteValuationRing (B ⧸ y₀.asIdeal)]
    (e : A' →+* B ⧸ y₀.asIdeal) (he : ∀ a, e (f a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (θ : K →+* y₀.ResidueField F)
    (hθ : ∀ a, θ (algebraMap A' K a) = algebraMap _ (y₀.ResidueField F) (e a))
    (χ : B →+* L) [IsLocalHom χ]
    (hχ : ∀ a, χ (algebraMap A B a) = algebraMap C L (g (f a)))
    (α : S.unramifiedOn A F) (αB : S.unramifiedOn B F) (hαB : αB.1 = α.1)
    (hm : S.specializeAt B F y₀ αB ∈ S.unramified (y₀.closedValuation F))
    (hβ : S.restrict y F f hker K α ∈ S.unramifiedOn A' K) :
    S.restrict q K g hkg L ⟨_, hβ⟩ =
      S.map (ResidueField.lift χ) (S.map (y₀.closedResidueEquiv F).symm.toRingHom
        (S.specializeClosed B F y₀ ⟨_, hm⟩)) := by
  rw [S.map_specializeClosed, S.map_evalAt _ _ _ _ _
    ((RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans y₀.ker_quotientResidue)]
  refine (S.toUnramifiedTheory.map_id_apply _).symm.trans (S.evalAt_map q K _ _ _ _ _ e θ hθ
    (RingHom.id L) (fun a ↦ ?_) ⟨_, hβ⟩ _
    (S.specializeAt_localization y f hker K y₀ e he θ hθ α αB hαB)).symm
  obtain ⟨a, rfl⟩ := hf a
  rw [he]
  exact hχ a

/-- **(A4) (ii): two flags of length two with the same end give the same restriction.** `f₀`, `f₁`
are two smooth divisors of `Spec A`, and `g₀`, `g₁` divisors of them that are the same
`Spec C ⊆ Spec A`. -/
theorem restrict_restrict_eq {A₀ A₁ C K₀ K₁ L : Type u} [CommRing A₀] [IsDomain A₀]
    [CommRing A₁] [IsDomain A₁] [CommRing C] [IsDomain C] [Field K₀] [Algebra A₀ K₀]
    [IsFractionRing A₀ K₀] [Field K₁] [Algebra A₁ K₁] [IsFractionRing A₁ K₁] [Field L]
    [Algebra C L] [IsFractionRing C L] (y₀ y₁ : HeightOnePoint A) (f₀ : A →+* A₀)
    (hf₀ : Function.Surjective f₀) (hker₀ : RingHom.ker f₀ = y₀.asIdeal) (f₁ : A →+* A₁)
    (hf₁ : Function.Surjective f₁) (hker₁ : RingHom.ker f₁ = y₁.asIdeal)
    (q₀ : HeightOnePoint A₀) (g₀ : A₀ →+* C) (hkg₀ : RingHom.ker g₀ = q₀.asIdeal)
    (q₁ : HeightOnePoint A₁) (g₁ : A₁ →+* C) (hkg₁ : RingHom.ker g₁ = q₁.asIdeal)
    (hgf : g₀.comp f₀ = g₁.comp f₁) (α : S.unramifiedOn A F) :
    S.restrict q₀ K₀ g₀ hkg₀ L
        ⟨_, S.restrict_mem_unramifiedOn (K := K₀) y₀ f₀ hf₀ hker₀ α⟩ =
      S.restrict q₁ K₁ g₁ hkg₁ L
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
  obtain ⟨z₀, _, e₀, θ₀, hdim, he₀, -, hθ₀⟩ := exists_point_localization (F := F) (K := K₀) y₀
    f₀ hf₀ hker₀ q₀ (Localization.AtPrime P)
  obtain ⟨z₁, _, e₁, θ₁, -, he₁, -, hθ₁⟩ := exists_point_localization (F := F) (K := K₁) y₁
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
  rw [S.restrict_restrict_eq_closed y₀ f₀ hf₀ hker₀ q₀ g₀ hkg₀ z₀ e₀ he₀ θ₀.toRingHom hθ₀ χ hχ₀
      α αB rfl (h4.mem z₀ αB),
    S.restrict_restrict_eq_closed y₁ f₁ hf₁ hker₁ q₁ g₁ hkg₁ z₁ e₁ he₁ θ₁.toRingHom hθ₁ χ hχ₁
      α αB rfl (h4.mem z₁ αB), h4.eq z₀ z₁ αB (h4.mem z₀ αB) (h4.mem z₁ αB)]

end Consequences

end UnramifiedDatum

end AtlasOfSpheres

end
