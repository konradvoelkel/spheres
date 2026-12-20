import AtlasOfSpheres.Theory.Morel.MorelDatum

/-!
# Morel's complex of a local ring of dimension two

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's (1.5), (1.7), the surjectivity of Lemma 1.43 and the axiom (B5) (*`𝔸¹`-algebraic topology
over a field*, manuscript, pp. 52–55; the groups `H¹_y`, p. 31), phrased with rings: his local
smooth `k`-scheme `X` of dimension two is `Spec A` for a regular local ring `A` of dimension two
that is essentially of finite type and formally smooth over `k`.

* `HeightOnePoint A`: a prime `p` of a domain `A` whose local ring is a discrete valuation ring
  (for a noetherian factorial domain: a height one prime, `HeightOnePoint.ofHeight`,
  `HeightOnePoint.height_asIdeal`). `y.valuation F` is its valuation on a fraction field `F`, and
  `A ⧸ p` has `y.ResidueField F` as fraction field. Points over points have valuations over
  valuations (`HeightOnePoint.hasExtension`).
* `HeightOnePoint.reduction y F χ : 𝒪_y → K`: the extension of `χ : A → K` with kernel `p`, for a
  field `K`; `𝒪_y`, the valuation ring, is the localization of `A` at `p`.
* `UnramifiedTheory.unramifiedOn A F`: `M(A) = ⋂_y M(O_y)`; `unramifiedAway y₀ F`, the same
  without `y₀`.
* `ResidueTheory.H1 y F n = M_n(F) / M_n(O_y)`, isomorphic to `M_{n-1}(κ(y))` by a residue
  (`H1Equiv`); `residueSum`, the sum of the residues; `H2`, its cokernel; so
  `0 → M(A) → M(F) → ⊕_y H¹_y → H² → 0` is exact (**(1.5)**; `ker_residueSum`,
  `exact_residueSum_boundarySum`, `boundarySum_surjective`).
* `ResidueTheory.residueSumAway y₀`: **(1.7)**, on `M(F)` (its kernel contains `M(A)`).
* `ResidueTheory.Lemma143At`, `ResidueTheory.B5At`: the surjectivity of (1.7), and (B5), for one
  ring `A`; `ResidueTheory.Lemma143 k`, `ResidueTheory.B5 k`: for all `A` over `k` as above.
  All four are `Prop`s, neither proved nor assumed here.

**Two points where the statements differ from the manuscript** (p. 55):

* (B5) says "choose a uniformizing element `π` of `y₀` (in `O_{X,y₀}`)". Here `π` is a generator
  of the prime ideal of `y₀` **in `A`**. For another element `π' = u π` of order one the residue is
  multiplied by `⟨ū⟩` with `ū` a non-zero element of `κ(y₀)`, which need not be a unit of
  `O_{y₀,z}`, and `⟨ū⟩` need not preserve the unramified classes. The reading here is mine.
* `Lemma143 k` and `B5 k` ask only for those `A` whose residue field is formally smooth
  (separable) over `k`. Morel states both for every local smooth `k`-scheme of dimension two. Over
  a perfect `k` the condition always holds; over an imperfect `k` the route of the presentation
  lemma needs it, and Theorem 1.46 needs no other rings.

## Generality

The points `HeightOnePoint A` and their valuations are about any domain `A` with a fraction field
`F`; finiteness (`finite_setOf_mem`) needs `A` noetherian, `HeightOnePoint.ofHeight` also factorial.
The complex (1.5) and the map (1.7) are for any `ResidueTheory` and any such `A`. Only
`Lemma143` and `B5` ask for a regular local `A` of dimension two over a field `k`; the atlas
needs them for Milnor–Witt and Milnor K-theory.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: (1.5) and (1.7), pp. 52–55; the groups
`H¹_y`, p. 31; Lemma 1.43 and the axiom (B5), pp. 54–55. The phrasing with rings is ours.
-/

universe u

open TauCeti IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### The points of codimension one -/

/-- **A point of codimension one** of `Spec A` with a discrete valuation ring as local ring: a
prime `p` of the domain `A` with `A_p` a discrete valuation ring. -/
structure HeightOnePoint (A : Type*) [CommRing A] [IsDomain A] where
  /-- The prime ideal. -/
  asIdeal : Ideal A
  [isPrime : asIdeal.IsPrime]
  [isDiscreteValuationRing : IsDiscreteValuationRing (Localization.AtPrime asIdeal)]

namespace HeightOnePoint

attribute [instance] isPrime isDiscreteValuationRing

variable {A : Type*} [CommRing A] [IsDomain A]

/-- A point of codimension one is determined by its prime ideal. -/
theorem asIdeal_injective : Function.Injective (asIdeal : HeightOnePoint A → Ideal A) := by
  rintro ⟨p⟩ ⟨q⟩ (rfl : p = q)
  rfl

/-- Two points of codimension one with the same prime ideal are equal. -/
@[ext]
theorem ext {y y' : HeightOnePoint A} (h : y.asIdeal = y'.asIdeal) : y = y' :=
  asIdeal_injective h

/-- The prime ideal of a point of codimension one is not zero. -/
theorem asIdeal_ne_bot (y : HeightOnePoint A) : y.asIdeal ≠ ⊥ := fun h ↦ by
  apply IsDiscreteValuationRing.not_a_field (Localization.AtPrime y.asIdeal)
  have e := IsLocalization.AtPrime.map_eq_maximalIdeal y.asIdeal (Localization.AtPrime y.asIdeal)
  exact e.symm.trans ((congrArg (Ideal.map _) h).trans Ideal.map_bot)

/-- A point of codimension one has no point strictly between it and the generic point. -/
theorem eq_asIdeal_of_le (y : HeightOnePoint A) (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥)
    (h : q ≤ y.asIdeal) : q = y.asIdeal := by
  have hdisj : Disjoint (y.asIdeal.primeCompl : Set A) q :=
    Set.disjoint_left.2 fun _ ha haq ↦ ha (h haq)
  have hprime : (q.map (algebraMap A (Localization.AtPrime y.asIdeal))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint y.asIdeal.primeCompl _ q inferInstance hdisj
  have hne : q.map (algebraMap A (Localization.AtPrime y.asIdeal)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective _
      y.asIdeal.primeCompl_le_nonZeroDivisors)]
    exact hq
  have hmax := IsLocalRing.eq_maximalIdeal (hprime.isMaximal hne)
  rw [← IsLocalization.under_map_of_isPrime_disjoint y.asIdeal.primeCompl
      (Localization.AtPrime y.asIdeal) (I := q) inferInstance hdisj, hmax]
  exact IsLocalization.AtPrime.under_maximalIdeal _ _

/-- The prime ideal of a point of codimension one has height one. -/
theorem height_asIdeal (y : HeightOnePoint A) : y.asIdeal.height = 1 := by
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal
    (Localization.AtPrime y.asIdeal)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one (Localization.AtPrime y.asIdeal)] at h
  exact_mod_cast h.symm

/-! #### Constructions -/

/-- A non-zero principal prime of a noetherian domain. -/
def ofSpan [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] (π : A) (hp : p = Ideal.span {π})
    (hπ : π ≠ 0) : HeightOnePoint A where
  asIdeal := p
  isDiscreteValuationRing := by
    have : IsNoetherianRing (Localization.AtPrime p) :=
      IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
    have hmax : maximalIdeal (Localization.AtPrime p) =
        Ideal.span {algebraMap A (Localization.AtPrime p) π} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
      conv_lhs => arg 2; rw [hp]
      rw [Ideal.map_span, Set.image_singleton]
    have hfield : ¬ IsField (Localization.AtPrime p) := by
      rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot,
        map_eq_zero_iff _ (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)]
      exact hπ
    exact ((IsDiscreteValuationRing.TFAE _ hfield).out 1 5).2 (by rw [hmax]; infer_instance)

/-- The point of a prime element of a noetherian domain. -/
def ofPrime [IsNoetherianRing A] (π : A) (hπ : Prime π) : HeightOnePoint A :=
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  ofSpan (Ideal.span {π}) π rfl hπ.ne_zero

/-- The prime ideal of the point of a prime element `π` is the principal ideal generated by `π`. -/
@[simp]
theorem asIdeal_ofPrime [IsNoetherianRing A] (π : A) (hπ : Prime π) :
    (ofPrime π hπ).asIdeal = Ideal.span {π} :=
  rfl

/-- The closed point of a discrete valuation ring. -/
def closed (B : Type*) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] : HeightOnePoint B :=
  ofSpan (maximalIdeal B) (IsDiscreteValuationRing.exists_irreducible B).choose
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
      (IsDiscreteValuationRing.exists_irreducible B).choose_spec)
    (IsDiscreteValuationRing.exists_irreducible B).choose_spec.ne_zero

/-- The prime ideal of the closed point of a discrete valuation ring is its maximal ideal. -/
@[simp]
theorem asIdeal_closed (B : Type*) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] :
    (closed B).asIdeal = maximalIdeal B :=
  rfl

/-- In a factorial domain the prime of a point of codimension one is principal. -/
theorem exists_prime_asIdeal_eq_span [UniqueFactorizationMonoid A] (y : HeightOnePoint A) :
    ∃ π : A, Prime π ∧ y.asIdeal = Ideal.span {π} := by
  obtain ⟨π, hmem, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot y.isPrime y.asIdeal_ne_bot
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  refine ⟨π, hπ, (y.eq_asIdeal_of_le _ ?_ ?_).symm⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero
  · rwa [Ideal.span_le, Set.singleton_subset_iff]

/-- A height one prime of a noetherian factorial domain is a point of codimension one. -/
def ofHeight [IsNoetherianRing A] [UniqueFactorizationMonoid A] (p : Ideal A) [p.IsPrime]
    (hp : p.height = 1) : HeightOnePoint A :=
  have h : ∃ π : A, Prime π ∧ p = Ideal.span {π} := by
    have hbot : p ≠ ⊥ := fun h ↦ by
      rw [h, Ideal.height_bot] at hp
      exact zero_ne_one hp
    obtain ⟨π, hmem, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance hbot
    have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
    have hle : Ideal.span {π} ≤ p := by rwa [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨π, hπ, (hle.eq_or_lt.resolve_right fun hlt ↦ ?_).symm⟩
    have : (Ideal.span {π}).FiniteHeight :=
      Ideal.finiteHeight_of_isNoetherianRing _
    have h1 := Ideal.height_strict_mono_of_isPrime hlt
    have h2 : (ofPrime π hπ).asIdeal.height = 1 := height_asIdeal _
    rw [asIdeal_ofPrime] at h2
    rw [h2, hp] at h1
    exact lt_irrefl _ h1
  ofSpan p h.choose h.choose_spec.2 h.choose_spec.1.ne_zero

/-- The prime ideal of the point given by a height one prime `p` is `p`. -/
@[simp]
theorem asIdeal_ofHeight [IsNoetherianRing A] [UniqueFactorizationMonoid A] (p : Ideal A)
    [p.IsPrime] (hp : p.height = 1) : (ofHeight p hp).asIdeal = p :=
  rfl

/-- Only finitely many points of codimension one lie on the divisor of `a ≠ 0`. -/
theorem finite_setOf_mem [IsNoetherianRing A] {a : A} (ha : a ≠ 0) :
    {y : HeightOnePoint A | a ∈ y.asIdeal}.Finite := by
  refine Set.Finite.of_finite_image (f := asIdeal) ?_ asIdeal_injective.injOn
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {a})).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨⟨y.isPrime, ?_⟩, fun q ⟨hq, haq⟩ hle ↦ ?_⟩
  · rwa [Ideal.span_le, Set.singleton_subset_iff]
  · have hbot : q ≠ ⊥ := fun h ↦ ha <| by
      rw [h] at haq
      exact (Submodule.mem_bot A).1 (haq (Ideal.mem_span_singleton_self a))
    exact (y.eq_asIdeal_of_le q hbot hle).ge

/-! ### The valuation of a point -/

section Valuation

variable (y : HeightOnePoint A) (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The local ring of the point, inside the fraction field. -/
def localRing : Subalgebra A F :=
  Localization.subalgebra.ofField F y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors

/-- The local ring of a point inside `F` is the localization of `A` at its prime. -/
instance : IsLocalization.AtPrime (y.localRing F) y.asIdeal :=
  Localization.subalgebra.isLocalization_ofField F _ y.asIdeal.primeCompl_le_nonZeroDivisors

/-- The local ring of a point inside `F` is a discrete valuation ring. -/
instance : IsDiscreteValuationRing (y.localRing F) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      (y.localRing F)).toRingEquiv

/-- `F` is the fraction field of the local ring of a point. -/
instance : IsFractionRing (y.localRing F) F :=
  Localization.subalgebra.isFractionRing_ofField F _ y.asIdeal.primeCompl_le_nonZeroDivisors

/-- **The valuation of a point of codimension one** on the fraction field, with values in `ℤ`. -/
def valuation : Valuation F ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal (y.localRing F)).valuation F

/-- The valuation ring is the local ring. -/
theorem valuation_le_one_iff_mem_localRing (x : F) : y.valuation F x ≤ 1 ↔ x ∈ y.localRing F := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact a.property
  · intro h
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (⟨x, h⟩ : y.localRing F)

/-- Elements of `A` are integral for the valuation of a point. -/
theorem valuation_algebraMap_le_one (a : A) : y.valuation F (algebraMap A F a) ≤ 1 :=
  (y.valuation_le_one_iff_mem_localRing F _).2 ((y.localRing F).algebraMap_mem a)

/-- An element of `A` has value less than one for the valuation of a point iff it lies in its
prime. -/
theorem valuation_algebraMap_lt_one_iff (a : A) :
    y.valuation F (algebraMap A F a) < 1 ↔ a ∈ y.asIdeal := by
  rw [show algebraMap A F a = algebraMap (y.localRing F) F (algebraMap A (y.localRing F) a) from
      rfl]
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (y.localRing F) y.asIdeal a)

/-- An element of `A` outside the prime of a point has value one. -/
theorem valuation_algebraMap_eq_one {s : A} (hs : s ∉ y.asIdeal) :
    y.valuation F (algebraMap A F s) = 1 :=
  le_antisymm (y.valuation_algebraMap_le_one F s)
    (not_lt.1 fun h ↦ hs ((y.valuation_algebraMap_lt_one_iff F s).1 h))

/-- An integral element of `F` is a fraction with a denominator outside the prime. -/
theorem valuation_le_one_iff (x : F) : y.valuation F x ≤ 1 ↔
    ∃ a s : A, s ∉ y.asIdeal ∧ x * algebraMap A F s = algebraMap A F a := by
  constructor
  · intro h
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj y.asIdeal.primeCompl
      (⟨x, (y.valuation_le_one_iff_mem_localRing F x).1 h⟩ : y.localRing F)
    exact ⟨a, s, s.property, congrArg Subtype.val e⟩
  · rintro ⟨a, s, hs, e⟩
    have h := congrArg (y.valuation F) e
    rw [map_mul, y.valuation_algebraMap_eq_one F hs, mul_one] at h
    exact h ▸ y.valuation_algebraMap_le_one F a

/-- An element of `A` outside the prime of a point has order zero. -/
theorem ord_algebraMap_eq_zero {s : A} (hs : s ∉ y.asIdeal) :
    (y.valuation F).ord (algebraMap A F s) = 0 :=
  Valuation.ord_eq_zero_of_eq_one (y.valuation_algebraMap_eq_one F hs)

/-- A generator of the prime has order one. -/
theorem ord_algebraMap_generator {π : A} (hπ : y.asIdeal = Ideal.span {π}) :
    (y.valuation F).ord (algebraMap A F π) = 1 := by
  have h0 : π ≠ 0 := fun h ↦ y.asIdeal_ne_bot (by rw [hπ, h, Ideal.span_singleton_eq_bot])
  have h0' : algebraMap A (y.localRing F) π ≠ 0 := fun h ↦
    h0 (IsFractionRing.injective A F (by rw [map_zero]; exact congrArg Subtype.val h))
  have hmax : maximalIdeal (y.localRing F) =
      Ideal.span {algebraMap A (y.localRing F) π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal y.asIdeal (y.localRing F)]
    conv_lhs => arg 2; rw [hπ]
    rw [Ideal.map_span, Set.image_singleton]
  rw [Valuation.ord_def, valuation,
    show algebraMap A F π = algebraMap (y.localRing F) F (algebraMap A (y.localRing F) π) from
      rfl,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
      (IsDiscreteValuationRing.maximalIdeal (y.localRing F)) h0' hmax, WithZero.log_exp, neg_neg]

/-- A generator of the prime, as a unit of the fraction field. -/
def unit (π : A) (hπ : y.asIdeal = Ideal.span {π}) : Fˣ :=
  Units.mk0 (algebraMap A F π) <| (map_ne_zero_iff _ (IsFractionRing.injective A F)).2
    fun h ↦ y.asIdeal_ne_bot (by rw [hπ, h, Ideal.span_singleton_eq_bot])

/-- The generator `π` of the prime, as a unit of `F`, is `π`. -/
@[simp]
theorem val_unit (π : A) (hπ : y.asIdeal = Ideal.span {π}) :
    (y.unit F π hπ : F) = algebraMap A F π :=
  rfl

/-- The generator `π` of the prime, as a unit of `F`, has order one. -/
theorem ord_unit (π : A) (hπ : y.asIdeal = Ideal.span {π}) :
    (y.valuation F).ord (y.unit F π hπ : F) = 1 :=
  y.ord_algebraMap_generator F hπ

/-- The valuation of a point has an element of order one. -/
theorem exists_ord_eq_one : ∃ t : Fˣ, (y.valuation F).ord (t : F) = 1 := by
  obtain ⟨x, hx⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer F
    (IsDiscreteValuationRing.maximalIdeal (y.localRing F))
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  refine ⟨Units.mk0 x h0, ?_⟩
  change (y.valuation F).ord x = 1
  rw [Valuation.ord_def, valuation, hx, WithZero.log_exp, neg_neg]

/-- **Recognition of the valuation**: a valuation with values in `ℤ` that is integral on `A`, is
smaller than one exactly on the prime, and takes the order one, is the valuation of the point. -/
theorem eq_valuation (w : Valuation F ℤᵐ⁰) (h1 : ∀ a : A, w (algebraMap A F a) ≤ 1)
    (h2 : ∀ a : A, w (algebraMap A F a) < 1 ↔ a ∈ y.asIdeal) (t : Fˣ) (ht : w.ord (t : F) = 1) :
    w = y.valuation F := by
  have hone : ∀ s : A, s ∉ y.asIdeal → w (algebraMap A F s) = 1 := fun s hs ↦
    le_antisymm (h1 s) (not_lt.1 fun h ↦ hs ((h2 s).1 h))
  have hint : ∀ x : F, y.valuation F x ≤ 1 → w x ≤ 1 := fun x hx ↦ by
    obtain ⟨a, s, hs, e⟩ := (y.valuation_le_one_iff F x).1 hx
    have h := congrArg w e
    rw [map_mul, hone s hs, mul_one] at h
    exact h ▸ h1 a
  have hunit : ∀ x : F, y.valuation F x = 1 → w x = 1 := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ by
      rw [h, map_zero] at hx
      exact zero_ne_one hx
    have ha := hint x hx.le
    have hb := hint x⁻¹ (by rw [map_inv₀, hx, inv_one])
    rw [map_inv₀] at hb
    exact le_antisymm ha
      ((inv_le_one₀ (pos_iff_ne_zero.2 (w.ne_zero_iff.2 hx0))).1 hb)
  obtain ⟨ϖ, hϖ⟩ := y.exists_ord_eq_one F
  -- every non-zero element is `ϖ ^ n` up to a unit of both
  have key : ∀ x : F, x ≠ 0 → w.ord x = (y.valuation F).ord x * w.ord (ϖ : F) := fun x hx ↦ by
    set n : ℤ := (y.valuation F).ord x with hn
    set r : F := x * (ϖ : F) ^ (-n) with hr
    have hr0 : r ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ ϖ.ne_zero)
    have hro : (y.valuation F).ord r = 0 := by
      rw [hr, Valuation.ord_mul _ ((y.valuation F).ne_zero_iff.2 hx)
        ((y.valuation F).ne_zero_iff.2 (zpow_ne_zero _ ϖ.ne_zero)), Valuation.ord_zpow, hϖ, ← hn]
      ring
    have hwr : w.ord r = 0 :=
      Valuation.ord_eq_zero_of_eq_one (hunit r (Valuation.eq_one_of_ord_eq_zero hr0 hro))
    have hxr : x = r * (ϖ : F) ^ n := by
      rw [hr, mul_assoc, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [hxr]
    rw [Valuation.ord_mul _ (w.ne_zero_iff.2 hr0) (w.ne_zero_iff.2 (zpow_ne_zero _ ϖ.ne_zero)),
      Valuation.ord_zpow, hwr, zero_add]
  have hpos : 0 ≤ w.ord (ϖ : F) := by
    have h := hint (ϖ : F)
      ((Valuation.le_one_iff_zero_le_ord _ ϖ.ne_zero).2 (hϖ.symm ▸ zero_le_one))
    rwa [Valuation.le_one_iff_zero_le_ord w ϖ.ne_zero] at h
  have he : w.ord (ϖ : F) = 1 := by
    have h := key t t.ne_zero
    rw [ht] at h
    exact Int.eq_one_of_mul_eq_one_left hpos h.symm
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero]
  rw [Valuation.valuation_eq_exp_neg_ord w (w.ne_zero_iff.2 hx),
    Valuation.valuation_eq_exp_neg_ord _ ((y.valuation F).ne_zero_iff.2 hx), key x hx, he,
    mul_one]

/-- **A point over a point**: if `z` lies over `y` along `e : A → B`, the valuation of `z` on
`Frac B` extends that of `y` on `Frac A`, whatever the ramification index. -/
theorem hasExtension {B E : Type*} [CommRing B] [IsDomain B] [Field E] [Algebra B E]
    [IsFractionRing B E] [Algebra F E] (z : HeightOnePoint B) (e : A →+* B)
    (he : ∀ a, algebraMap F E (algebraMap A F a) = algebraMap B E (e a))
    (hyz : z.asIdeal.comap e = y.asIdeal) : (y.valuation F).HasExtension (z.valuation E) := by
  have hmem : ∀ a, e a ∈ z.asIdeal ↔ a ∈ y.asIdeal := fun a ↦ by rw [← hyz, Ideal.mem_comap]
  have h1 : ∀ x : F, y.valuation F x ≤ 1 → z.valuation E (algebraMap F E x) ≤ 1 := fun x hx ↦ by
    obtain ⟨a, s, hs, e'⟩ := (y.valuation_le_one_iff F x).1 hx
    exact (z.valuation_le_one_iff E _).2 ⟨e a, e s, fun h ↦ hs ((hmem s).1 h), by
      rw [← he, ← map_mul, e', he]⟩
  refine ⟨Valuation.isEquiv_iff_val_lt_one.2 fun {x} ↦ ?_⟩
  change y.valuation F x < 1 ↔ z.valuation E (algebraMap F E x) < 1
  by_cases hx : y.valuation F x ≤ 1
  · obtain ⟨a, s, hs, e'⟩ := (y.valuation_le_one_iff F x).1 hx
    have e1 := congrArg (y.valuation F) e'
    have e2 := congrArg (z.valuation E) (congrArg (algebraMap F E) e')
    rw [map_mul, y.valuation_algebraMap_eq_one F hs, mul_one] at e1
    rw [map_mul, map_mul, he, he, z.valuation_algebraMap_eq_one E (fun h ↦ hs ((hmem s).1 h)),
      mul_one] at e2
    rw [e1, e2, y.valuation_algebraMap_lt_one_iff, z.valuation_algebraMap_lt_one_iff, hmem]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h2 := h1 x⁻¹ (by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.1 hx).le)
    rw [map_inv₀, map_inv₀] at h2
    have h4 : 0 < z.valuation E (algebraMap F E x) :=
      (Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 hx0)
    exact iff_of_false (fun h ↦ hx h.le) (not_lt.2 ((inv_le_one₀ h4).1 h2))

/-- For a unit `f` of the fraction field, `ord f = 0` at all but finitely many points. -/
theorem finite_setOf_ord_ne_zero [IsNoetherianRing A] (f : Fˣ) :
    {y : HeightOnePoint A | (y.valuation F).ord (f : F) ≠ 0}.Finite := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective A (f : F)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at e
    exact f.ne_zero e.symm
  refine ((finite_setOf_mem ha0).union (finite_setOf_mem hb0)).subset fun y hy ↦ ?_
  by_contra h
  rw [Set.mem_union, not_or] at h
  have ha' := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ha0
  have hb' := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hb0
  apply hy
  rw [← e, Valuation.ord_div (y.valuation F) ha' hb', y.ord_algebraMap_eq_zero F h.1,
    y.ord_algebraMap_eq_zero F h.2, sub_zero]

/-! #### The residue field -/

/-- The residue field `κ(y)`, as that of the valuation. -/
abbrev ResidueField : Type _ := IsLocalRing.ResidueField (y.valuation F).valuationSubring

/-- `A → κ(y)`. -/
def toResidueField : A →+* y.ResidueField F :=
  (IsLocalRing.residue (y.valuation F).valuationSubring).comp
    ((algebraMap A F).codRestrict (y.valuation F).valuationSubring.toSubring
      (y.valuation_algebraMap_le_one F))

/-- The image in `κ(y)` of `a ∈ A` is the residue of any element of the valuation ring equal to
`a`. -/
theorem toResidueField_eq_residue (a : A) (x : (y.valuation F).valuationSubring)
    (h : (x : F) = algebraMap A F a) : y.toResidueField F a = IsLocalRing.residue _ x :=
  congrArg _ (Subtype.ext h.symm)

/-- An element of `A` maps to zero in `κ(y)` iff it lies in the prime of `y`. -/
theorem toResidueField_eq_zero_iff (a : A) : y.toResidueField F a = 0 ↔ a ∈ y.asIdeal := by
  rw [← y.valuation_algebraMap_lt_one_iff F]
  exact (IsLocalRing.residue_eq_zero_iff _).trans (Valuation.mem_maximalIdeal_iff _ _)

/-- Two elements of `A` have the same image in `κ(y)` iff their difference lies in the prime of
`y`. -/
theorem toResidueField_eq_iff (a b : A) :
    y.toResidueField F a = y.toResidueField F b ↔ a - b ∈ y.asIdeal := by
  rw [← y.toResidueField_eq_zero_iff F, map_sub, sub_eq_zero]

/-- `κ(y)` is an algebra over `A ⧸ p`. -/
instance : Algebra (A ⧸ y.asIdeal) (y.ResidueField F) :=
  (Ideal.Quotient.lift y.asIdeal (y.toResidueField F)
    fun a ha ↦ (y.toResidueField_eq_zero_iff F a).2 ha).toAlgebra

/-- The structure map `A ⧸ p → κ(y)` sends the class of `a` to the image of `a`. -/
theorem algebraMap_quotient_mk (a : A) :
    algebraMap (A ⧸ y.asIdeal) (y.ResidueField F) (Ideal.Quotient.mk _ a) =
      y.toResidueField F a :=
  rfl

/-- **`κ(y)` is the fraction field of `A ⧸ p`.** -/
instance : IsFractionRing (A ⧸ y.asIdeal) (y.ResidueField F) := by
  have : FaithfulSMul (A ⧸ y.asIdeal) (y.ResidueField F) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 ?_)
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((y.toResidueField_eq_zero_iff F a).1 hz)
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, s, hs, e⟩ := (y.valuation_le_one_iff F x).1 hx
  refine ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ s, ?_⟩
  have hs0 : y.toResidueField F s ≠ 0 := fun h ↦ hs ((y.toResidueField_eq_zero_iff F s).1 h)
  rw [algebraMap_quotient_mk, algebraMap_quotient_mk, eq_div_iff hs0]
  let s' : (y.valuation F).valuationSubring := ⟨_, y.valuation_algebraMap_le_one F s⟩
  rw [y.toResidueField_eq_residue F s s' rfl, ← map_mul]
  exact (y.toResidueField_eq_residue F a (⟨x, hx⟩ * s') e).symm

end Valuation

/-! #### Reduction along a homomorphism to a field -/

section Reduction

variable (y : HeightOnePoint A) (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The valuation ring of `y` is an algebra over `A`. -/
instance : Algebra A (y.valuation F).valuationSubring :=
  ((algebraMap A F).codRestrict (y.valuation F).valuationSubring.toSubring
    (y.valuation_algebraMap_le_one F)).toAlgebra

/-- **The valuation ring of `y` is the localization of `A` at `y`.** -/
instance : IsLocalization.AtPrime (y.valuation F).valuationSubring y.asIdeal := by
  let e : y.localRing F ≃ₐ[A] (y.valuation F).valuationSubring :=
    AlgEquiv.ofCommutes
      { toFun := fun x ↦ ⟨x.val, (y.valuation_le_one_iff_mem_localRing F x.val).2 x.property⟩
        invFun := fun x ↦ ⟨x.val, (y.valuation_le_one_iff_mem_localRing F x.val).1 x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl } fun _ ↦ rfl
  exact IsLocalization.isLocalization_of_algEquiv y.asIdeal.primeCompl e

variable {K : Type*} [Field K] (χ : A →+* K) (hχ : RingHom.ker χ = y.asIdeal)

/-- **The reduction along `χ`**: the extension to `𝒪_y` of a homomorphism `χ : A → K` to a field
with kernel the prime of `y`. -/
def reduction : (y.valuation F).valuationSubring →+* K :=
  IsLocalization.lift (M := y.asIdeal.primeCompl) (g := χ) fun s ↦
    isUnit_iff_ne_zero.2 fun h ↦ s.property (hχ.le (RingHom.mem_ker.2 h))

/-- The reduction along `χ` extends `χ`: it sends `a ∈ A` to `χ a`. -/
theorem reduction_algebraMap (a : A) : y.reduction F χ hχ (algebraMap A _ a) = χ a :=
  IsLocalization.lift_eq _ a

/-- The reduction along `χ` is a local homomorphism. -/
instance : IsLocalHom (y.reduction F χ hχ) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq y.asIdeal.primeCompl x
  rw [IsLocalization.AtPrime.isUnit_mk'_iff _ y.asIdeal]
  intro ha
  rw [reduction, IsLocalization.lift_mk', show χ a = 0 from RingHom.mem_ker.1 (hχ.ge ha),
    zero_mul] at hx
  exact not_isUnit_zero hx

/-- `y` is the kernel of `A → κ(y)`. -/
theorem ker_toResidueField : RingHom.ker (y.toResidueField F) = y.asIdeal :=
  Ideal.ext fun a ↦ RingHom.mem_ker.trans (y.toResidueField_eq_zero_iff F a)

/-- The reduction along `A → κ(y)` is the residue map. -/
theorem reduction_toResidueField :
    y.reduction F (y.toResidueField F) (y.ker_toResidueField F) = IsLocalRing.residue _ :=
  IsLocalization.ringHom_ext y.asIdeal.primeCompl <| RingHom.ext fun a ↦
    y.reduction_algebraMap F _ (y.ker_toResidueField F) a

end Reduction


/-! ### The closed point of a divisor -/

/-- The residue field of a local ring maps isomorphically onto a field onto which the ring
maps. -/
def _root_.AtlasOfSpheres.residueFieldEquivOfSurjective {R K : Type*} [CommRing R]
    [IsLocalRing R] [Field K] (f : R →+* K) (hf : Function.Surjective f) :
    IsLocalRing.ResidueField R ≃+* K :=
  (Ideal.quotEquivOfEq (IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective f hf)).symm).trans
    (RingHom.quotientKerEquivOfSurjective hf)

section Closed

/-- A discrete valuation ring has one point of codimension one. -/
theorem eq_closed {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (y : HeightOnePoint B) : y = closed B :=
  ext ((closed B).eq_asIdeal_of_le _ y.asIdeal_ne_bot (le_maximalIdeal y.isPrime.ne_top))

/-- `A ⧸ p → κ(A)`, the residue map of the divisor `A ⧸ p`. -/
def quotientResidue [IsLocalRing A] (y : HeightOnePoint A) :
    A ⧸ y.asIdeal →+* IsLocalRing.ResidueField A :=
  Ideal.Quotient.lift _ (IsLocalRing.residue A) fun a ha ↦
    (IsLocalRing.residue_eq_zero_iff a).2 (le_maximalIdeal y.isPrime.ne_top ha)

/-- The kernel of `A ⧸ p → κ(A)` is the maximal ideal of the discrete valuation ring `A ⧸ p`. -/
theorem ker_quotientResidue [IsLocalRing A] (y : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y.asIdeal)] :
    RingHom.ker y.quotientResidue = (closed (A ⧸ y.asIdeal)).asIdeal :=
  IsLocalRing.ker_eq_maximalIdeal _
    (Ideal.Quotient.lift_surjective_of_surjective _ _ IsLocalRing.residue_surjective)

/-- For a discrete valuation ring `B` with fraction field `L`: the residue field of the closed
point is that of `B`. -/
theorem toResidueField_closed_surjective (B : Type*) [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L] :
    Function.Surjective ((closed B).toResidueField L) := by
  intro z
  have : (closed B).asIdeal.IsMaximal := by
    rw [asIdeal_closed]
    infer_instance
  let := Ideal.Quotient.field (closed B).asIdeal
  obtain ⟨c, d, hd, e⟩ := IsFractionRing.div_surjective (B ⧸ (closed B).asIdeal) z
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (c / d)
  refine ⟨a, ?_⟩
  rw [← algebraMap_quotient_mk, ha, map_div₀, e]

variable (y₀ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]

/-- **The valuation of `κ(y₀)` at the closed point of the divisor** `Spec A ⧸ p₀`, when `A ⧸ p₀`
is a discrete valuation ring; its unramified classes are `M(O_{y₀,z})`. -/
def closedValuation : Valuation (y₀.ResidueField F) ℤᵐ⁰ :=
  (closed (A ⧸ y₀.asIdeal)).valuation (y₀.ResidueField F)

/-- `A → κ(z)`, through the divisor. -/
def toClosedResidueField :
    A →+* IsLocalRing.ResidueField (y₀.closedValuation F).valuationSubring :=
  ((closed (A ⧸ y₀.asIdeal)).toResidueField (y₀.ResidueField F)).comp
    (Ideal.Quotient.mk y₀.asIdeal)

/-- **The residue field of `A` is the residue field of the closed point of the divisor**, whatever
the divisor. -/
def closedResidueEquiv [IsLocalRing A] :
    IsLocalRing.ResidueField A ≃+*
      IsLocalRing.ResidueField (y₀.closedValuation F).valuationSubring :=
  residueFieldEquivOfSurjective (y₀.toClosedResidueField F)
    ((toResidueField_closed_surjective (A ⧸ y₀.asIdeal) (y₀.ResidueField F)).comp
      Ideal.Quotient.mk_surjective)

/-- The isomorphism `κ(A) ≅ κ(closed point)` sends the residue of `a` to the image of `a`. -/
theorem closedResidueEquiv_residue [IsLocalRing A] (a : A) :
    y₀.closedResidueEquiv F (IsLocalRing.residue A a) = y₀.toClosedResidueField F a :=
  rfl

end Closed

end HeightOnePoint

/-! ### The unramified classes over a ring -/

namespace UnramifiedTheory

variable (S : UnramifiedTheory.{u}) {A : Type*} [CommRing A] [IsDomain A] (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F]

variable (A) in
/-- **`M(A) = ⋂_y M(O_y)`**: the classes of the fraction field that are unramified at every point
of codimension one of `Spec A`. -/
def unramifiedOn : AddSubgroup (S.obj F) :=
  ⨅ y : HeightOnePoint A, S.unramified (y.valuation F)

/-- The classes unramified at every point of codimension one other than `y₀`. -/
def unramifiedAway (y₀ : HeightOnePoint A) : AddSubgroup (S.obj F) :=
  ⨅ y : {y : HeightOnePoint A // y ≠ y₀}, S.unramified (y.val.valuation F)

variable {F}

/-- A class lies in `M(A)` iff it is unramified at every point of codimension one. -/
theorem mem_unramifiedOn_iff (x : S.obj F) :
    x ∈ S.unramifiedOn A F ↔ ∀ y : HeightOnePoint A, x ∈ S.unramified (y.valuation F) :=
  AddSubgroup.mem_iInf

/-- A class is unramified away from `y₀` iff it is unramified at every point other than `y₀`. -/
theorem mem_unramifiedAway_iff (y₀ : HeightOnePoint A) (x : S.obj F) :
    x ∈ S.unramifiedAway F y₀ ↔
      ∀ y : HeightOnePoint A, y ≠ y₀ → x ∈ S.unramified (y.valuation F) :=
  AddSubgroup.mem_iInf.trans Subtype.forall

/-- The classes in `M(A)` are unramified away from any point `y₀`. -/
theorem unramifiedOn_le_unramifiedAway (y₀ : HeightOnePoint A) :
    S.unramifiedOn A F ≤ S.unramifiedAway F y₀ := fun x hx ↦
  (S.mem_unramifiedAway_iff y₀ x).2 fun y _ ↦ (S.mem_unramifiedOn_iff x).1 hx y

end UnramifiedTheory

/-! ### The complex -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- The unramified classes are the kernel of any residue. -/
theorem unramified_eq_ker {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n : ℤ} (h : m + 1 = n) :
    T.unramified v n = (T.residue v t ht h).ker := by
  obtain rfl : m = n - 1 := by omega
  exact AddSubgroup.ext fun x ↦ T.mem_unramified_iff v t ht x

variable {A : Type u} [CommRing A] [IsDomain A] (F : Type u) [Field F] [Algebra A F]
  [IsFractionRing A F]

/-- **`H¹_y = M_n(F) / M_n(O_y)`** (p. 31). -/
abbrev H1 (y : HeightOnePoint A) (n : ℤ) : Type u :=
  T.obj F n ⧸ T.unramified (y.valuation F) n

/-- `H¹_y ≅ M_{n-1}(κ(y))`, by the residue of an element of order one. -/
def H1Equiv (y : HeightOnePoint A) (t : Fˣ) (ht : (y.valuation F).ord (t : F) = 1) {m n : ℤ}
    (h : m + 1 = n) : T.H1 F y n ≃+ T.obj (y.ResidueField F) m :=
  (QuotientAddGroup.quotientAddEquivOfEq (T.unramified_eq_ker _ t ht h)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (T.residue_surjective _ t ht h))

/-- The isomorphism `H¹_y ≅ M_{n-1}(κ(y))` sends the class of `x` to its residue. -/
@[simp]
theorem H1Equiv_mk (y : HeightOnePoint A) (t : Fˣ) (ht : (y.valuation F).ord (t : F) = 1)
    {m n : ℤ} (h : m + 1 = n) (x : T.obj F n) :
    T.H1Equiv F y t ht h (QuotientAddGroup.mk x) = T.residue (y.valuation F) t ht h x :=
  rfl

variable [IsNoetherianRing A]

/-- A class is unramified at all but finitely many points of codimension one ((B1)). -/
theorem finite_setOf_notMem_unramified {n : ℤ} (x : T.obj F n) :
    {y : HeightOnePoint A | x ∉ T.unramified (y.valuation F) n}.Finite := by
  choose t ht using fun y : HeightOnePoint A ↦ y.exists_ord_eq_one F
  refine (T.finite_residue_ne_zero (fun y : HeightOnePoint A ↦ y.valuation F) t ht
    (fun f ↦ HeightOnePoint.finite_setOf_ord_ne_zero F f) (sub_add_cancel n 1) x).subset
    fun y hy h ↦ hy ?_
  exact (T.mem_unramified_iff _ (t y) (ht y) x).2 h

open Classical in
/-- **The sum of the residues** `M_n(F) → ⊕_y H¹_y`. -/
def residueSum (n : ℤ) : T.obj F n →+ Π₀ y : HeightOnePoint A, T.H1 F y n where
  toFun x := DFinsupp.mk (T.finite_setOf_notMem_unramified F x).toFinset
    fun y ↦ QuotientAddGroup.mk x
  map_zero' := by
    refine DFinsupp.ext fun y ↦ ?_
    rw [DFinsupp.mk_apply, DFinsupp.zero_apply]
    split_ifs <;> rfl
  map_add' a b := by
    have h : ∀ (x : T.obj F n) (y : HeightOnePoint A),
        DFinsupp.mk (β := fun y ↦ T.H1 F y n) (T.finite_setOf_notMem_unramified F x).toFinset
          (fun _ ↦ QuotientAddGroup.mk x) y = QuotientAddGroup.mk x := fun x y ↦ by
      rw [DFinsupp.mk_apply]
      split_ifs with hy
      · rfl
      · rw [Set.Finite.mem_toFinset] at hy
        exact ((QuotientAddGroup.eq_zero_iff x).2 (not_not.1 hy)).symm
    refine DFinsupp.ext fun y ↦ ?_
    rw [DFinsupp.add_apply, h, h, h]
    rfl

/-- The component of `∑ ∂` at a point `y` is the class of `x` in `H¹_y`. -/
@[simp]
theorem residueSum_apply {n : ℤ} (x : T.obj F n) (y : HeightOnePoint A) :
    T.residueSum F n x y = QuotientAddGroup.mk x := by
  classical
  simp only [residueSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DFinsupp.mk_apply]
  split_ifs with hy
  · rfl
  · rw [Set.Finite.mem_toFinset] at hy
    exact ((QuotientAddGroup.eq_zero_iff x).2 (not_not.1 hy)).symm

/-- **(1.5), at `M(F)`**: the kernel of the sum of the residues is `M(A)`. -/
theorem ker_residueSum (n : ℤ) :
    (T.residueSum (A := A) F n).ker = (T.unramifiedTheory n).unramifiedOn A F := by
  ext x
  rw [AddMonoidHom.mem_ker]
  refine Iff.trans ?_
    (UnramifiedTheory.mem_unramifiedOn_iff (T.unramifiedTheory n) (A := A) (F := F) x).symm
  constructor
  · intro h y
    have h' := DFunLike.congr_fun h y
    rw [residueSum_apply, DFinsupp.zero_apply] at h'
    exact (QuotientAddGroup.eq_zero_iff x).1 h'
  · intro h
    refine DFinsupp.ext fun y ↦ ?_
    rw [residueSum_apply, DFinsupp.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff x).2 (h y)

variable (A) in
/-- **`H²_z`**: the cokernel of the sum of the residues (Definition 1.18 and (1.5)). It is the
cohomology of the closed point when `A` is local of dimension two. -/
abbrev H2 (n : ℤ) : Type u :=
  (Π₀ y : HeightOnePoint A, T.H1 F y n) ⧸ (T.residueSum (A := A) F n).range

variable (A) in
/-- The boundary `⊕_y H¹_y → H²_z`. -/
def boundarySum (n : ℤ) : (Π₀ y : HeightOnePoint A, T.H1 F y n) →+ T.H2 A F n :=
  QuotientAddGroup.mk' _

open Classical in
/-- The boundary `∂^y_z : H¹_y → H²_z`. -/
def boundary (y : HeightOnePoint A) (n : ℤ) : T.H1 F y n →+ T.H2 A F n :=
  (T.boundarySum A F n).comp (DFinsupp.singleAddHom (fun y ↦ T.H1 F y n) y)

/-- **(1.5), at `⊕_y H¹_y`**. -/
theorem exact_residueSum_boundarySum (n : ℤ) :
    Function.Exact (T.residueSum (A := A) F n) (T.boundarySum A F n) := fun _ ↦
  QuotientAddGroup.eq_zero_iff _

/-- **(1.5), at `H²_z`**. -/
theorem boundarySum_surjective (n : ℤ) : Function.Surjective (T.boundarySum A F n) :=
  QuotientAddGroup.mk'_surjective _

/-- `∂ ∘ ∂ = 0` for a class ramified at no point but `y₀`. -/
theorem boundary_eq_zero_of_mem_unramifiedAway (y₀ : HeightOnePoint A) {n : ℤ} {x : T.obj F n}
    (hx : x ∈ (T.unramifiedTheory n).unramifiedAway F y₀) :
    T.boundary F y₀ n (QuotientAddGroup.mk x) = 0 := by
  classical
  have h : T.residueSum F n x =
      DFinsupp.single (β := fun y ↦ T.H1 F y n) y₀ (QuotientAddGroup.mk x) := by
    refine DFinsupp.ext fun y ↦ ?_
    rw [residueSum_apply]
    rcases eq_or_ne y y₀ with rfl | hy
    · rw [DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne hy]
      exact (QuotientAddGroup.eq_zero_iff x).2
        (((T.unramifiedTheory n).mem_unramifiedAway_iff y₀ x).1 hx y hy)
  change T.boundarySum A F n (DFinsupp.single (β := fun y ↦ T.H1 F y n) y₀ _) = 0
  rw [← h]
  exact (T.exact_residueSum_boundarySum F n).apply_apply_eq_zero x

/-- `∂ ∘ ∂ = 0` for a class ramified at no point but `y₀` and `y₁`. -/
theorem boundary_add_boundary_eq_zero {y₀ y₁ : HeightOnePoint A} (hne : y₀ ≠ y₁) {n : ℤ}
    {x : T.obj F n}
    (hx : ∀ y : HeightOnePoint A, y ≠ y₀ → y ≠ y₁ → x ∈ T.unramified (y.valuation F) n) :
    T.boundary F y₀ n (QuotientAddGroup.mk x) + T.boundary F y₁ n (QuotientAddGroup.mk x) = 0 := by
  classical
  have h : T.residueSum F n x =
      DFinsupp.single (β := fun y ↦ T.H1 F y n) y₀ (QuotientAddGroup.mk x) +
        DFinsupp.single (β := fun y ↦ T.H1 F y n) y₁ (QuotientAddGroup.mk x) := by
    refine DFinsupp.ext fun y ↦ ?_
    rw [residueSum_apply, DFinsupp.add_apply]
    rcases eq_or_ne y y₀ with rfl | h0
    · rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hne, add_zero]
    rcases eq_or_ne y y₁ with rfl | h1
    · rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne h0, zero_add]
    rw [DFinsupp.single_eq_of_ne h0, DFinsupp.single_eq_of_ne h1, add_zero]
    exact (QuotientAddGroup.eq_zero_iff x).2 (hx y h0 h1)
  change T.boundarySum A F n (DFinsupp.single (β := fun y ↦ T.H1 F y n) y₀ _) +
    T.boundarySum A F n (DFinsupp.single (β := fun y ↦ T.H1 F y n) y₁ _) = 0
  rw [← map_add, ← h]
  exact (T.exact_residueSum_boundarySum F n).apply_apply_eq_zero x

open Classical in
/-- **(1.7)**: the sum of the residues at the points other than `y₀`, as a map on `M_n(F)`. -/
def residueSumAway (y₀ : HeightOnePoint A) (n : ℤ) :
    T.obj F n →+ Π₀ y : {y : HeightOnePoint A // y ≠ y₀}, T.H1 F y.val n :=
  (DFinsupp.subtypeDomainAddMonoidHom (β := fun y : HeightOnePoint A ↦ T.H1 F y n)
    (fun y ↦ y ≠ y₀)).comp (T.residueSum F n)

/-- The component of (1.7) at a point `y ≠ y₀` is the class of `x` in `H¹_y`. -/
@[simp]
theorem residueSumAway_apply (y₀ : HeightOnePoint A) {n : ℤ} (x : T.obj F n)
    (y : {y : HeightOnePoint A // y ≠ y₀}) :
    T.residueSumAway F y₀ n x y = QuotientAddGroup.mk x :=
  T.residueSum_apply F x y.val

/-- The kernel of (1.7) consists of the classes unramified away from `y₀`. -/
theorem ker_residueSumAway (y₀ : HeightOnePoint A) (n : ℤ) :
    (T.residueSumAway F y₀ n).ker = (T.unramifiedTheory n).unramifiedAway F y₀ := by
  ext x
  rw [AddMonoidHom.mem_ker]
  refine Iff.trans ?_
    (UnramifiedTheory.mem_unramifiedAway_iff (T.unramifiedTheory n) (F := F) y₀ x).symm
  constructor
  · intro h y hy
    have h' := DFunLike.congr_fun h ⟨y, hy⟩
    rw [residueSumAway_apply, DFinsupp.zero_apply] at h'
    exact (QuotientAddGroup.eq_zero_iff x).1 h'
  · intro h
    refine DFinsupp.ext fun y ↦ ?_
    rw [residueSumAway_apply, DFinsupp.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff x).2 (h y.val y.property)

/-! ### The surjectivity of Lemma 1.43, and the axiom (B5) -/

variable (A) in
/-- **The statement of Lemma 1.43 for one ring** (p. 54): for every point `y₀` whose divisor
`A ⧸ p₀` is a discrete valuation ring, the map (1.7) is onto. -/
def Lemma143At : Prop :=
  ∀ (y₀ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (n : ℤ),
    Function.Surjective (T.residueSumAway F y₀ n)

variable (A) in
/-- **The axiom (B5) for one ring** (p. 55): for a point `y₀` whose divisor is a discrete
valuation ring and a generator `π` of its prime **in `A`**, the residues `∂_{y₀}^π` of the classes
ramified at most at `y₀` are exactly the classes of `κ(y₀)` unramified at the closed point:
the kernel of (1.7) is `M_{n-1}(O_{y₀,z})`. -/
def B5At : Prop :=
  ∀ (y₀ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (π : A)
    (hπ : y₀.asIdeal = Ideal.span {π}) {m n : ℤ} (h : m + 1 = n),
    ((T.unramifiedTheory n).unramifiedAway F y₀).map
        (T.residue (y₀.valuation F) (y₀.unit F π hπ) (y₀.ord_unit F π hπ) h) =
      T.unramified (y₀.closedValuation F) m

/-- **Lemma 1.43 over `k`**: `Lemma143At` for every regular local ring `A` of dimension two that is
essentially smooth over `k` and has a residue field separable over `k`. -/
def Lemma143 (k : Type u) [Field k] : Prop :=
  ∀ (A F : Type u) [CommRing A] [IsRegularLocalRing A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra.FormallySmooth k A] [Field F] [Algebra A F] [IsFractionRing A F],
    ringKrullDim A = 2 → Algebra.FormallySmooth k (IsLocalRing.ResidueField A) → T.Lemma143At A F

/-- **The axiom (B5) over `k`**: `B5At` for the same rings as `Lemma143`. -/
def B5 (k : Type u) [Field k] : Prop :=
  ∀ (A F : Type u) [CommRing A] [IsRegularLocalRing A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra.FormallySmooth k A] [Field F] [Algebra A F] [IsFractionRing A F],
    ringKrullDim A = 2 → Algebra.FormallySmooth k (IsLocalRing.ResidueField A) → T.B5At A F

end ResidueTheory

end AtlasOfSpheres

end
