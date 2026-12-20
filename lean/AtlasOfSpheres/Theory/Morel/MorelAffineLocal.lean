import AtlasOfSpheres.Theory.Morel.MorelAffineLine
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The local ring of the affine line: Morel's Corollary 1.40 and Lemma 1.43

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`v` is a discrete valuation of `F`, `O` its valuation ring with uniformizer `ϖ`, `Q` a monic
irreducible polynomial over `κ(v)`, and `A = O[T]_q` the local ring of `𝔸¹_O` at the closed point
`Q` of the special fibre (`q = ker (pointRed v Q)`; the residue field of `Q` may be inseparable
over `κ(v)`). `A` is any localization of `O[T]` at `q` inside `F(T)`. For a `ResidueTheory` with
(HA) and (B4) (Morel, *`𝔸¹`-algebraic topology over a field*, manuscript, pp. 52 and 54):

* `valuation_of_heightOnePoint`: the points of codimension one of `Spec A` are `v[T]` and the
  points of the generic fibre through `Q`; `exists_heightOnePoint_gauss`,
  `exists_heightOnePoint_of_meets` show that all of these occur.
* `affineLine_H2Equiv`: **Corollary 1.40**, `H²_Q(𝔸¹_O; M_n) ≅ M_{n-2}(κ(Q))`.
* `affineLine_surjective_residueSumAway`: **Lemma 1.43 for `A`**: the map (1.7) is onto for every
  point `y₀` of codimension one whose divisor is a discrete valuation ring **and is unramified over
  `O`** (unless `y₀` is the special fibre itself).

**The condition on `y₀`.** The manuscript states Lemma 1.43 for every smooth `y₀`, and its proof
(p. 54) quotes (B4) (ii), which asks that `ϖ` stay a uniformizer of the divisor. A smooth divisor
may be ramified over `O` (`T² - ϖ`), and then (B4) (ii) says nothing. The condition
`maximalIdeal (A ⧸ p₀) = (ϖ)` is therefore part of the statement here; the choice of the
projection in the presentation lemma can meet it.

## Generality

For any `ResidueTheory` with (HA) and (B4), any discrete valuation `v` of any field `F` with
uniformizer `ϖ`, and any ring `A` that is a localization of `O[T]` at the prime `q` of `Q` with a
map to `F(T)` over `gaussEv`.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: Corollary 1.40 and Lemma 1.43, pp. 52 and
54. The page of each further result is not recorded here, so without a locator.
-/

universe u

open TauCeti Polynomial IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

section Local

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  (hϖ : v.ord (ϖ : F) = 1) {u : Valuation (RatFunc F) ℤᵐ⁰}
  {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
  (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))

/-- The prime ideal of `O[T]` of the closed point `Q` of the special fibre. -/
def affinePointIdeal : Ideal v.valuationSubring[X] := RingHom.ker (pointRed v Q)

/-- The prime ideal of the closed point `Q` of the special fibre is prime. -/
instance : (affinePointIdeal Q).IsPrime := RingHom.ker_isPrime _

/-- A polynomial `a ∈ O[T]` lies in the prime of `Q` if and only if `Q` divides its reduction. -/
theorem mem_affinePointIdeal_iff (a : v.valuationSubring[X]) :
    a ∈ affinePointIdeal Q ↔ Q.val ∣ resPoly v a :=
  Q.residueHom_eq_zero_iff _

include hϖ

/-- The reduction of the constant `ϖ` to `κ(v)[T]` is zero. -/
theorem resPoly_C_uniformizer : resPoly v (C ϖ) = 0 :=
  (C_uniformizer_dvd_iff hϖ _).1 dvd_rfl

/-- The constant `ϖ` lies in the prime ideal of the closed point `Q`. -/
theorem C_uniformizer_mem : C ϖ ∈ affinePointIdeal Q := by
  rw [mem_affinePointIdeal_iff, resPoly_C_uniformizer hϖ]
  exact dvd_zero _

omit Q in
include hu in
/-- `ϖ` is smaller than one for `v[T]`. -/
theorem IsLift.valuation_gaussEv_C_uniformizer_lt_one : u (gaussEv v (C ϖ)) < 1 := by
  refine hu.valuation_ev_lt_one ?_
  change algebraMap _ _ (resPoly v (C ϖ)) = 0
  rw [resPoly_C_uniformizer hϖ, map_zero]

omit Q in
include hu in
/-- The valuation `v[T]` is not the one of a point of the generic fibre. -/
theorem IsLift.ne_valuation (Pm : MonicIrreducible F) : u ≠ Pm.valuation := fun h ↦ by
  have h1 := hu.valuation_gaussEv_C_uniformizer_lt_one hϖ
  rw [gaussEv_C, h, Pm.valuation_C fun h ↦ uniformizer_ne_zero hϖ (Subtype.ext h)] at h1
  exact lt_irrefl _ h1

variable (A : Type u) [CommRing A] [IsDomain A] [Algebra v.valuationSubring[X] A]
  [IsLocalization.AtPrime A (affinePointIdeal Q)] [Algebra A (RatFunc F)]
  [IsFractionRing A (RatFunc F)]
  (hev : ∀ a : v.valuationSubring[X],
    algebraMap A (RatFunc F) (algebraMap v.valuationSubring[X] A a) = gaussEv v a)

include Q

omit hϖ [IsDomain A] [IsFractionRing A (RatFunc F)] in
include hev in
/-- An element of `A` is a fraction `a / s` with `s ∉ q`. -/
theorem exists_fraction_affine (x : A) : ∃ (a s : v.valuationSubring[X]), resPoly v s ≠ 0 ∧
    ¬ Q.val ∣ resPoly v s ∧ x * algebraMap _ A s = algebraMap _ A a ∧
    algebraMap A (RatFunc F) x * gaussEv v s = gaussEv v a := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (affinePointIdeal Q).primeCompl x
  have hs : ¬ Q.val ∣ resPoly v s.val := fun hd ↦ s.property ((mem_affinePointIdeal_iff Q _).2 hd)
  refine ⟨a, s, fun h0 ↦ hs (by rw [h0]; exact dvd_zero _), hs, h, ?_⟩
  have h' := congrArg (algebraMap A (RatFunc F)) h
  rwa [map_mul, hev, hev] at h'

omit hϖ [IsDomain A] [IsLocalization.AtPrime A (affinePointIdeal Q)]
  [IsFractionRing A (RatFunc F)] Q in
include hev in
/-- If `A` carries a map to `F(T)` over `gaussEv`, then `O[T] → A` is injective. -/
theorem algebraMap_injective_of_gaussEv :
    Function.Injective (algebraMap v.valuationSubring[X] A) := fun a b h ↦ by
  have h' := congrArg (algebraMap A (RatFunc F)) h
  rw [hev, hev] at h'
  exact gaussEv_injective v h'

omit [IsFractionRing A (RatFunc F)] [IsDomain A]
  [IsLocalization.AtPrime A (affinePointIdeal Q)] Q in
include hev in
/-- The image of `ϖ` in `A` is nonzero. -/
theorem algebraMap_uniformizer_ne_zero : algebraMap v.valuationSubring[X] A (C ϖ) ≠ 0 :=
  fun h ↦ C_ne_zero.2 (uniformizer_ne_zero hϖ)
    (algebraMap_injective_of_gaussEv A hev (by rw [h, map_zero]))

omit hϖ [IsDomain A] [IsFractionRing A (RatFunc F)] in
include hev in
/-- The hypotheses of this file on `A` follow from `A` being a localization of `O[T]` at `q` with
a map to `F(T)` over `gaussEv`: `F(T)` is its fraction field. -/
theorem isFractionRing_of_gaussEv : IsFractionRing A (RatFunc F) := by
  have hinj : Function.Injective (algebraMap A (RatFunc F)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (affinePointIdeal Q).primeCompl x
    have h' := congrArg (algebraMap A (RatFunc F)) h
    rw [map_mul, hx, zero_mul, hev] at h'
    have ha : a = 0 := gaussEv_injective v (by rw [← h', map_zero])
    rw [ha, map_zero] at h
    exact (IsLocalization.map_units A s).mul_left_eq_zero.1 h
  have : FaithfulSMul A (RatFunc F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field A (RatFunc F) fun z ↦ ?_
  obtain ⟨a, b, -, e⟩ := hfrac_gauss (v := v) z
  exact ⟨algebraMap v.valuationSubring[X] A a, algebraMap v.valuationSubring[X] A b,
    by rw [hev, hev]; exact e⟩

omit [IsDomain A] [Algebra A (RatFunc F)] [IsFractionRing A (RatFunc F)] in
/-- The ideal `ϖA` is prime. -/
theorem isPrime_span_uniformizer :
    (Ideal.span {algebraMap v.valuationSubring[X] A (C ϖ)}).IsPrime := by
  have hp : (Ideal.span {(C ϖ : v.valuationSubring[X])}).IsPrime :=
    (Ideal.span_singleton_prime (C_ne_zero.2 (uniformizer_ne_zero hϖ))).2
      (irreducible_iff_prime.1 (irreducible_C_uniformizer hϖ))
  have h := IsLocalization.isPrime_of_isPrime_disjoint (affinePointIdeal Q).primeCompl A
    (Ideal.span {C ϖ}) hp (Set.disjoint_left.2 fun a ha ha' ↦ ha <| by
      have : Ideal.span {C ϖ} ≤ affinePointIdeal Q := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact C_uniformizer_mem hϖ Q
      exact this ha')
  rwa [Ideal.map_span, Set.image_singleton] at h

omit hϖ [IsDomain A] [Algebra A (RatFunc F)] [IsFractionRing A (RatFunc F)] in
/-- A polynomial outside `q` is a unit of `A`. -/
theorem isUnit_algebraMap_of_not_dvd {s : v.valuationSubring[X]} (hs : ¬ Q.val ∣ resPoly v s) :
    IsUnit (algebraMap v.valuationSubring[X] A s) :=
  IsLocalization.map_units (M := (affinePointIdeal Q).primeCompl) A
    ⟨s, fun h ↦ hs ((mem_affinePointIdeal_iff Q _).1 h)⟩

omit [IsFractionRing A (RatFunc F)] [IsDomain A] in
include hu hev in
/-- `A` is integral for `v[T]`, and the elements smaller than one are the multiples of `ϖ`. -/
theorem gauss_valuation_algebraMap (x : A) : u (algebraMap A (RatFunc F) x) ≤ 1 ∧
    (u (algebraMap A (RatFunc F) x) < 1 ↔
      x ∈ Ideal.span {algebraMap v.valuationSubring[X] A (C ϖ)}) := by
  have key : ∀ x : A, ∃ a s : v.valuationSubring[X], ¬ Q.val ∣ resPoly v s ∧
      x * algebraMap _ A s = algebraMap _ A a ∧
      u (algebraMap A (RatFunc F) x) = u (gaussEv v a) := fun x ↦ by
    obtain ⟨a, s, hs, hs', h1, h2⟩ := exists_fraction_affine Q A hev x
    have hu1 : u (gaussEv v s) = 1 := hu.valuation_ev_eq_one
      (RatFunc.algebraMap_ne_zero hs)
    exact ⟨a, s, hs', h1, by rw [← h2, map_mul, hu1, mul_one]⟩
  have hle : ∀ x : A, u (algebraMap A (RatFunc F) x) ≤ 1 := fun x ↦ by
    obtain ⟨a, -, -, -, h⟩ := key x
    exact h ▸ hu.le_one a
  have hw : u (algebraMap A (RatFunc F) (algebraMap _ A (C ϖ))) < 1 := by
    rw [hev]
    exact hu.valuation_gaussEv_C_uniformizer_lt_one hϖ
  refine ⟨hle x, fun hlt ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨a, s, hs, h1, h⟩ := key x
    have ha : resPoly v a = 0 := by
      by_contra h0
      exact (h ▸ hlt).ne (hu.valuation_ev_eq_one
        (RatFunc.algebraMap_ne_zero h0))
    rw [Ideal.mem_span_singleton]
    refine (isUnit_algebraMap_of_not_dvd Q A hs).dvd_mul_right.1 (h1 ▸ ?_)
    exact _root_.map_dvd _ ((C_uniformizer_dvd_iff hϖ _).2 ha)
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hmem
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle b)) hw

omit [IsLocalization.AtPrime A (affinePointIdeal Q)] Q in
include hev in
/-- Constants are units for the valuation of a point not on the special fibre. -/
theorem valuation_C_of_uniformizer_notMem (y : HeightOnePoint A)
    (hy : algebraMap v.valuationSubring[X] A (C ϖ) ∉ y.asIdeal) {c : F} (hc : c ≠ 0) :
    y.valuation (RatFunc F) (RatFunc.C c) = 1 := by
  have := isDiscreteValuationRing_of_ord_eq_one v hϖ
  have hO : ∀ r : v.valuationSubring, r ≠ 0 → y.valuation (RatFunc F) (RatFunc.C (r : F)) = 1 := by
    intro r hr
    obtain ⟨k, e, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr
      (irreducible_of_ord_eq_one v hϖ)
    have h : RatFunc.C ((e : v.valuationSubring) * ϖ ^ k : F) =
        algebraMap A (RatFunc F) (algebraMap _ A (C (e : v.valuationSubring)) *
          algebraMap _ A (C ϖ) ^ k) := by
      rw [map_mul (algebraMap A (RatFunc F)), map_pow (algebraMap A (RatFunc F)), hev, hev,
        gaussEv_C, gaussEv_C]
      rw [map_mul, map_pow]
    change y.valuation (RatFunc F) (RatFunc.C ((e : v.valuationSubring) * ϖ ^ k : F)) = 1
    rw [h]
    refine y.valuation_algebraMap_eq_one (RatFunc F) fun hm ↦ ?_
    rcases y.isPrime.mem_or_mem hm with h | h
    · exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((isUnit_C.2 e.isUnit).map _))
    · exact hy (y.isPrime.mem_of_pow_mem _ h)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective v.valuationSubring c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h ↦ hc (by rw [h, map_zero, zero_div])
  change y.valuation (RatFunc F) (RatFunc.C ((a : F) / (b : F))) = 1
  rw [map_div₀, map_div₀, hO a ha0, hO b hb0, div_one]

include hev in
/-- A point off the special fibre is a point of the generic fibre through `Q`. -/
theorem exists_meets_of_uniformizer_notMem (y : HeightOnePoint A)
    (hy : algebraMap v.valuationSubring[X] A (C ϖ) ∉ y.asIdeal) :
    ∃ Pm : MonicIrreducible F, Meets Q Pm ∧ y.valuation (RatFunc F) = Pm.valuation := by
  set ν := y.valuation (RatFunc F) with hν
  -- `ν` is integral on `F[T]`
  have htriv : ν.IsTrivialOn F := ⟨fun c hc ↦ valuation_C_of_uniformizer_notMem hϖ A hev y hy hc⟩
  have hX : ν RatFunc.X ≤ 1 := by
    have h := y.valuation_algebraMap_le_one (RatFunc F) (algebraMap v.valuationSubring[X] A X)
    rwa [hev, gaussEv, RingHom.comp_apply, coe_mapRingHom, map_X, RatFunc.algebraMap_X] at h
  have hle : ∀ f : F[X], ν (algebraMap F[X] (RatFunc F) f) ≤ 1 :=
    valuation_le_one_of_valuation_X_le_one F hX
  -- and smaller than one on the numerator of an element of the prime
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot y.asIdeal_ne_bot
  obtain ⟨a, s, -, hs, h1, h2⟩ := exists_fraction_affine Q A hev x
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, map_zero] at h1
    exact hx0 ((isUnit_algebraMap_of_not_dvd Q A hs).mul_left_eq_zero.1 h1)
  have ha : ν (gaussEv v a) < 1 := by
    rw [← hev, ← h1, y.valuation_algebraMap_lt_one_iff]
    exact y.asIdeal.mul_mem_right _ hx
  obtain ⟨Pm, hPm⟩ := MonicIrreducible.exists_eq_valuation hle
    ((map_ne_zero_iff _ (fracPoly_injective v)).2 ha0) ha (y.exists_ord_eq_one (RatFunc F))
  -- the equation of the point is not a unit of `A`
  refine ⟨Pm, ?_, hPm⟩
  obtain ⟨P, c, hP, hprim⟩ := exists_primitive hϖ Pm
  refine (meets_iff hϖ hP hprim).2 (by_contra fun hd ↦ ?_)
  have hlt : ν (gaussEv v P) < 1 := by
    rw [hPm]
    exact (Pm.valuation_algebraMap_lt_one_iff _).2 (hP ▸ dvd_mul_left _ _)
  rw [← hev, y.valuation_algebraMap_lt_one_iff] at hlt
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hlt (isUnit_algebraMap_of_not_dvd Q A hd))

include hu hev in
/-- **The points of codimension one of `Spec O[T]_q`**: the special fibre, with the valuation
`v[T]`, and points of the generic fibre through `Q`. -/
theorem valuation_of_heightOnePoint (y : HeightOnePoint A) :
    (algebraMap v.valuationSubring[X] A (C ϖ) ∈ y.asIdeal ∧ y.valuation (RatFunc F) = u) ∨
      (algebraMap v.valuationSubring[X] A (C ϖ) ∉ y.asIdeal ∧
        ∃ Pm : MonicIrreducible F, Meets Q Pm ∧ y.valuation (RatFunc F) = Pm.valuation) := by
  by_cases hmem : algebraMap v.valuationSubring[X] A (C ϖ) ∈ y.asIdeal
  · have := isPrime_span_uniformizer hϖ Q A
    have heq : Ideal.span {algebraMap v.valuationSubring[X] A (C ϖ)} = y.asIdeal :=
      y.eq_asIdeal_of_le _ (by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact algebraMap_uniformizer_ne_zero hϖ A hev)
        (by rwa [Ideal.span_le, Set.singleton_subset_iff])
    refine Or.inl ⟨hmem, (y.eq_valuation (RatFunc F) u
      (fun x ↦ (gauss_valuation_algebraMap hϖ hu Q A hev x).1) (fun x ↦ ?_)
      hu.uniformizer hu.ord_uniformizer).symm⟩
    rw [← heq]
    exact (gauss_valuation_algebraMap hϖ hu Q A hev x).2
  · exact Or.inr ⟨hmem, exists_meets_of_uniformizer_notMem hϖ Q A hev y hmem⟩

/-! #### All these points occur -/

omit hϖ Q [IsLocalization.AtPrime A (affinePointIdeal Q)] in
/-- A point of codimension one is determined by its valuation. -/
theorem HeightOnePoint.eq_of_valuation_eq {y y' : HeightOnePoint A}
    (h : y.valuation (RatFunc F) = y'.valuation (RatFunc F)) : y = y' := by
  refine HeightOnePoint.ext (Ideal.ext fun a ↦ ?_)
  rw [← y.valuation_algebraMap_lt_one_iff (RatFunc F),
    ← y'.valuation_algebraMap_lt_one_iff (RatFunc F), h]

variable [IsNoetherianRing A]

include hu hev in
/-- The special fibre `ϖ = 0` is a point of codimension one of `Spec O[T]_q`. -/
theorem exists_heightOnePoint_gauss :
    ∃ y : HeightOnePoint A, y.valuation (RatFunc F) = u := by
  have := isPrime_span_uniformizer hϖ Q A
  set y := HeightOnePoint.ofSpan (Ideal.span {algebraMap v.valuationSubring[X] A (C ϖ)})
    (algebraMap v.valuationSubring[X] A (C ϖ)) rfl
    (algebraMap_uniformizer_ne_zero hϖ A hev) with hy
  have hmem : algebraMap v.valuationSubring[X] A (C ϖ) ∈ y.asIdeal :=
    Ideal.mem_span_singleton_self _
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y with ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨y, h⟩
  · exact absurd hmem h

include hu hev in
/-- A point of the generic fibre through `Q` is a point of codimension one of `Spec O[T]_q`. -/
theorem exists_heightOnePoint_of_meets {Pm : MonicIrreducible F} (h : Meets Q Pm) :
    ∃ y : HeightOnePoint A, y.valuation (RatFunc F) = Pm.valuation := by
  obtain ⟨P, c, hP, hprim, hd⟩ := h
  have hker : RingHom.ker (pointEv v Pm) = Ideal.span {P} := by
    refine le_antisymm (fun a ha ↦ ?_) ?_
    · exact Ideal.mem_span_singleton.2 (dvd_of_pointEv_eq_zero hϖ hP hprim ha)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact pointEv_primitive hP
  have hP0 : P ≠ 0 := fun h0 ↦ hprim (by rw [h0, map_zero])
  have hpP : (Ideal.span {P}).IsPrime := hker ▸ RingHom.ker_isPrime _
  have hle : Ideal.span {P} ≤ affinePointIdeal Q := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (mem_affinePointIdeal_iff Q _).2 hd
  have hpA := IsLocalization.isPrime_of_isPrime_disjoint (affinePointIdeal Q).primeCompl A
    (Ideal.span {P}) hpP (Set.disjoint_left.2 fun a ha ha' ↦ ha (hle ha'))
  rw [Ideal.map_span, Set.image_singleton] at hpA
  have hP0' : algebraMap v.valuationSubring[X] A P ≠ 0 := fun h0 ↦
    hP0 (algebraMap_injective_of_gaussEv A hev (by rw [h0, map_zero]))
  set y := HeightOnePoint.ofSpan (Ideal.span {algebraMap v.valuationSubring[X] A P})
    (algebraMap v.valuationSubring[X] A P) rfl hP0' with hy
  have hlt : y.valuation (RatFunc F) (gaussEv v P) < 1 := by
    rw [← hev]
    exact (y.valuation_algebraMap_lt_one_iff _ _).2 (Ideal.mem_span_singleton_self _)
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y with ⟨-, h⟩ | ⟨-, Pm', -, h⟩
  · rw [h, hu.valuation_ev_eq_one
      (RatFunc.algebraMap_ne_zero hprim)] at hlt
    exact absurd hlt (lt_irrefl _)
  · refine ⟨y, h.trans (congrArg _ (MonicIrreducible.eq_of_dvd ?_))⟩
    rw [h] at hlt
    change Pm'.valuation (algebraMap F[X] (RatFunc F) (fracPoly v P)) < 1 at hlt
    rw [Pm'.valuation_algebraMap_lt_one_iff, hP] at hlt
    exact (Pm'.property.2.prime.dvd_or_dvd hlt).resolve_left fun h' ↦
      Pm'.property.2.not_isUnit
        (isUnit_of_dvd_unit h' (isUnit_C.2 (leading_ne_zero hP hprim).isUnit))

/-! #### The condition on the divisor -/

omit [IsNoetherianRing A] in
include hev in
/-- **A divisor through `Q` with uniformizer `ϖ` is unramified at `Q`**: `Q` is a simple zero of
its equation modulo `ϖ`. -/
theorem exists_resPoly_eq_mul_of_unramified (y : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    (hmax : maximalIdeal (A ⧸ y.asIdeal) =
      Ideal.span {Ideal.Quotient.mk y.asIdeal (algebraMap v.valuationSubring[X] A (C ϖ))})
    {Pm : MonicIrreducible F} (hy : y.valuation (RatFunc F) = Pm.valuation)
    {P : v.valuationSubring[X]} {c : F} (hP : fracPoly v P = C c * Pm.val)
    (hprim : resPoly v P ≠ 0) (hd : Q.val ∣ resPoly v P) :
    ∃ R, resPoly v P = Q.val * R ∧ ¬ Q.val ∣ R := by
  obtain ⟨R, hR⟩ := hd
  refine ⟨R, hR, fun hQR ↦ ?_⟩
  obtain ⟨G, -, hG⟩ := exists_monic_lift Q
  have hGq : G ∈ affinePointIdeal Q := (mem_affinePointIdeal_iff Q _).2 (hG ▸ dvd_rfl)
  -- `G` is not a unit modulo the prime of `y`, so it is a multiple of `ϖ` there
  have hGA : ¬ IsUnit (algebraMap v.valuationSubring[X] A G) := fun h ↦
    (IsLocalization.AtPrime.isUnit_to_map_iff A (affinePointIdeal Q) G).1 h hGq
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A (affinePointIdeal Q)
  have : IsLocalHom (Ideal.Quotient.mk y.asIdeal) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hGm : Ideal.Quotient.mk y.asIdeal (algebraMap v.valuationSubring[X] A G) ∈
      maximalIdeal (A ⧸ y.asIdeal) := fun h ↦ hGA (isUnit_of_map_unit _ _ h)
  rw [hmax, Ideal.mem_span_singleton] at hGm
  obtain ⟨b', hb'⟩ := hGm
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  rw [← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hb'
  obtain ⟨a, s, -, hs, h1, -⟩ := exists_fraction_affine Q A hev
    (algebraMap v.valuationSubring[X] A G - algebraMap v.valuationSubring[X] A (C ϖ) * b)
  obtain ⟨e, s', -, hs', h2, -⟩ := exists_fraction_affine Q A hev b
  -- the numerator lies in the prime, so `P` divides it
  have ha : algebraMap v.valuationSubring[X] A a ∈ y.asIdeal := h1 ▸ y.asIdeal.mul_mem_right _ hb'
  have hPa : P ∣ a := by
    refine dvd_of_pointEv_eq_zero hϖ hP hprim ?_
    rw [← y.valuation_algebraMap_lt_one_iff (RatFunc F), hev, hy] at ha
    change Pm.valuation (algebraMap F[X] (RatFunc F) (fracPoly v a)) < 1 at ha
    rw [Pm.valuation_algebraMap_lt_one_iff, ← Pm.residueHom_eq_zero_iff] at ha
    exact ha
  obtain ⟨d, rfl⟩ := hPa
  have heq : G * s * s' - C ϖ * e * s = P * d * s' := by
    refine algebraMap_injective_of_gaussEv A hev ?_
    rw [map_mul _ (P * d), ← h1, map_sub]
    simp only [map_mul, ← h2]
    ring
  have hred := congrArg (resPoly v) heq
  simp only [map_sub, map_mul, resPoly_C_uniformizer hϖ, zero_mul, sub_zero, hG, hR] at hred
  have hs'0 : resPoly v s' ≠ 0 := fun h ↦ hs' (by rw [h]; exact dvd_zero _)
  have h3 : resPoly v s = R * resPoly v d := by
    refine mul_left_cancel₀ Q.property.2.ne_zero (mul_right_cancel₀ hs'0 ?_)
    rw [hred]
    ring
  exact hs (h3 ▸ hQR.mul_right _)

/-! ### Lemma 1.43 and Corollary 1.40 -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

omit hϖ Q [Algebra v.valuationSubring[X] A] [IsLocalization.AtPrime A (affinePointIdeal Q)] hev in
/-- The residues at the points of the generic fibre that a class of `⊕_{y ≠ y₀} H¹_y` asks
for. -/
theorem exists_residues_away (y₀ : HeightOnePoint A) {m n : ℤ} (h₁ : m + 1 = n)
    (α : Π₀ y : {y : HeightOnePoint A // y ≠ y₀}, T.H1 (RatFunc F) y.val n) :
    ∃ r : Π₀ P : MonicIrreducible F,
        T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m,
      ∀ (x : T.obj (RatFunc F) n) (y : {y : HeightOnePoint A // y ≠ y₀})
        (P : MonicIrreducible F), y.val.valuation (RatFunc F) = P.valuation →
        T.residue P.valuation P.unit P.ord_unit h₁ x = r P →
        T.residueSumAway (RatFunc F) y₀ n x y = α y := by
  classical
  -- a representative in `M_n(F(T))` of the class at each point
  set β : {y : HeightOnePoint A // y ≠ y₀} → T.obj (RatFunc F) n := fun y ↦
    (show T.obj (RatFunc F) n ⧸ T.unramified (y.val.valuation (RatFunc F)) n from α y).out with hβ
  have hβ' : ∀ y : {y : HeightOnePoint A // y ≠ y₀},
      (QuotientAddGroup.mk (β y) : T.H1 (RatFunc F) y.val n) = α y := fun y ↦
    Quotient.out_eq _
  have hval : ∀ y y' : {y : HeightOnePoint A // y ≠ y₀},
      y.val.valuation (RatFunc F) = y'.val.valuation (RatFunc F) → y = y' := fun y y' h ↦
    Subtype.ext (HeightOnePoint.eq_of_valuation_eq A h)
  set f : (P : MonicIrreducible F) →
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m := fun P ↦
    if h : ∃ y : {y : HeightOnePoint A // y ≠ y₀}, y.val.valuation (RatFunc F) = P.valuation then
      T.residue P.valuation P.unit P.ord_unit h₁ (β h.choose)
    else 0 with hf
  have hfy : ∀ (y : {y : HeightOnePoint A // y ≠ y₀}) (P : MonicIrreducible F),
      y.val.valuation (RatFunc F) = P.valuation →
      f P = T.residue P.valuation P.unit P.ord_unit h₁ (β y) := fun y P h ↦ by
    have hex : ∃ y : {y : HeightOnePoint A // y ≠ y₀},
        y.val.valuation (RatFunc F) = P.valuation := ⟨y, h⟩
    refine (dite_eq_left hex).trans ?_
    rw [hval hex.choose y (hex.choose_spec.trans h.symm)]
  have hfin : {P : MonicIrreducible F | f P ≠ 0}.Finite := by
    have h1 : ∀ y : {y : HeightOnePoint A // y ≠ y₀},
        {P : MonicIrreducible F | y.val.valuation (RatFunc F) = P.valuation}.Finite := fun y ↦
      Set.Subsingleton.finite fun P hP P' hP' ↦
        MonicIrreducible.valuation_injective (hP.symm.trans hP')
    refine (α.support.finite_toSet.biUnion fun y _ ↦ h1 y).subset fun P hP ↦ ?_
    by_cases hex : ∃ y : {y : HeightOnePoint A // y ≠ y₀},
        y.val.valuation (RatFunc F) = P.valuation
    swap
    · exact absurd (dite_eq_right hex) hP
    obtain ⟨y, hy⟩ := hex
    refine Set.mem_biUnion (x := y) (DFinsupp.mem_support_iff.2 fun h0 ↦ hP ?_) hy
    have hb : β y ∈ T.unramified (y.val.valuation (RatFunc F)) n :=
      (QuotientAddGroup.eq_zero_iff (β y)).1 ((hβ' y).trans h0)
    rw [hy, T.unramified_eq_ker _ P.unit P.ord_unit h₁, AddMonoidHom.mem_ker] at hb
    rw [hfy y P hy, hb]
  obtain ⟨r, hr⟩ := DFinsupp.exists_coe_eq f hfin
  refine ⟨r, fun x y P hy hx ↦ ?_⟩
  rw [hr] at hx
  have hmem : x - β y ∈ T.unramified (y.val.valuation (RatFunc F)) n := by
    rw [hy, T.unramified_eq_ker _ P.unit P.ord_unit h₁, AddMonoidHom.mem_ker, map_sub, hx,
      hfy y P hy, sub_self]
  rw [residueSumAway_apply, ← hβ' y, QuotientAddGroup.eq, neg_add_eq_sub]
  have := neg_mem hmem
  rwa [neg_sub] at this

include hev in
/-- The case of **Lemma 1.43** in which `y₀` is the special fibre: this is (HA). -/
theorem affineLine_surjective_residueSumAway_gauss (hHA : T.HA) (y₀ : HeightOnePoint A)
    (hy₀ : algebraMap v.valuationSubring[X] A (C ϖ) ∈ y₀.asIdeal) (n : ℤ) :
    Function.Surjective (T.residueSumAway (RatFunc F) y₀ n) := by
  classical
  intro α
  obtain ⟨m, h₁⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
  obtain ⟨u, ι, hu⟩ := exists_isLift_gauss hϖ
  obtain ⟨r, hr⟩ := T.exists_residues_away A y₀ h₁ α
  have hfin : {P : MonicIrreducible F | r P ≠ 0}.Finite :=
    r.support.finite_toSet.subset fun P hP ↦ DFinsupp.mem_support_iff.2 hP
  obtain ⟨x, hx⟩ := hHA.surjective F h₁ (fun P ↦ r P) hfin
  refine ⟨x, DFinsupp.ext fun y ↦ ?_⟩
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y.val with ⟨-, hy⟩ | ⟨-, P, -, hy⟩
  swap
  · exact hr x y P hy (hx P)
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y₀ with ⟨-, h0⟩ | ⟨h0, -⟩
  · exact absurd (HeightOnePoint.eq_of_valuation_eq A (hy.trans h0.symm)) y.property
  · exact absurd hy₀ h0

include hev in
/-- **Morel's Lemma 1.43 for `A = O[T]_q`**: the map (1.7) is onto for every point `y₀` of
codimension one whose divisor is a discrete valuation ring with uniformizer `ϖ`, or which is the
special fibre `ϖ = 0` itself. -/
theorem affineLine_surjective_residueSumAway (hHA : T.HA) (hB : T.B4) (y₀ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)]
    (hy₀ : algebraMap v.valuationSubring[X] A (C ϖ) ∉ y₀.asIdeal →
      maximalIdeal (A ⧸ y₀.asIdeal) =
        Ideal.span {Ideal.Quotient.mk y₀.asIdeal (algebraMap v.valuationSubring[X] A (C ϖ))})
    (n : ℤ) : Function.Surjective (T.residueSumAway (RatFunc F) y₀ n) := by
  classical
  by_cases hmem : algebraMap v.valuationSubring[X] A (C ϖ) ∈ y₀.asIdeal
  · exact T.affineLine_surjective_residueSumAway_gauss hϖ Q A hev hHA y₀ hmem n
  intro α
  obtain ⟨m, h₁⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, sub_add_cancel n 1⟩
  obtain ⟨k, h₂⟩ : ∃ k : ℤ, k + 1 = m := ⟨m - 1, sub_add_cancel m 1⟩
  obtain ⟨u, ι, hu⟩ := exists_isLift_gauss hϖ
  obtain ⟨r, hr⟩ := T.exists_residues_away A y₀ h₁ α
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y₀ with ⟨h0, -⟩ | ⟨-, P₀, hP₀, hv₀⟩
  · exact absurd h0 hmem
  obtain ⟨P, c, hP, hprim⟩ := exists_primitive hϖ P₀
  obtain ⟨R, hPR, hQR⟩ := exists_resPoly_eq_mul_of_unramified hϖ Q A hev y₀ (hy₀ hmem) hv₀
    hP hprim ((meets_iff hϖ hP hprim).1 hP₀)
  obtain ⟨yG, hyG⟩ := exists_heightOnePoint_gauss hϖ hu Q A hev
  have hyG0 : yG ≠ y₀ := fun h ↦ by
    refine hmem ((y₀.valuation_algebraMap_lt_one_iff (RatFunc F) _).1 ?_)
    rw [← h, hyG, hev]
    exact hu.valuation_gaussEv_C_uniformizer_lt_one hϖ
  set yg : {y : HeightOnePoint A // y ≠ y₀} := ⟨yG, hyG0⟩ with hyg
  set b : T.obj (RatFunc F) n :=
    (show T.obj (RatFunc F) n ⧸ T.unramified (yG.valuation (RatFunc F)) n from α yg).out with hb
  have hbα : (QuotientAddGroup.mk b : T.H1 (RatFunc F) yG n) = α yg := Quotient.out_eq _
  set z := T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h₁ b) with hz
  obtain ⟨y₁, hy₁⟩ := T.pointBoundary_surjective hϖ hu Q h₁ h₂ hHA hB hP hprim hPR hQR
    (T.residue Q.valuation Q.unit Q.ord_unit h₂ z - T.pointBoundarySum hϖ hu Q h₁ h₂ hHA r)
  obtain ⟨x, hx, hxu⟩ := T.exists_forall_residue_eq_of_meets hϖ hu Q h₁ h₂ hHA hB z
    (r + DFinsupp.single P₀ y₁) (by
      rw [map_add, T.pointBoundarySum_single, hy₁, add_sub_cancel])
  refine ⟨x, DFinsupp.ext fun y ↦ ?_⟩
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y.val with ⟨-, hy⟩ | ⟨-, P', hP', hy⟩
  · obtain rfl : y = yg :=
      Subtype.ext (HeightOnePoint.eq_of_valuation_eq A (hy.trans hyG.symm))
    have hxb : x - b ∈ T.unramified (yg.val.valuation (RatFunc F)) n := by
      rw [show yg.val.valuation (RatFunc F) = u from hy,
        T.unramified_eq_ker _ hu.uniformizer hu.ord_uniformizer h₁, AddMonoidHom.mem_ker,
        map_sub, sub_eq_zero]
      exact T.map_injective_of_bijective ι ⟨ι.injective, hu.gauss_surjective⟩ m (hxu.trans hz)
    refine (T.residueSumAway_apply (RatFunc F) y₀ x yg).trans (hbα ▸ ?_)
    rw [QuotientAddGroup.eq, neg_add_eq_sub]
    have := neg_mem hxb
    rwa [neg_sub] at this
  · refine hr x y P' hy ?_
    have hne : P' ≠ P₀ := fun h ↦ y.property (HeightOnePoint.eq_of_valuation_eq A
      (hy.trans (h ▸ hv₀.symm)))
    rw [hx P' hP', DFinsupp.add_apply, DFinsupp.single_eq_of_ne hne, add_zero]

/-! #### The boundary to the closed point

The map from `H¹` of a point of codimension one to `M_{n-2}(κ(Q))`, the sum of these maps, and its
kernel. -/

variable (hHA : T.HA) (hB : T.B4) {k m n : ℤ} (h₁ : m + 1 = n) (h₂ : k + 1 = m)

omit [IsNoetherianRing A] in
include hev in
/-- **The boundary `H¹_y → M_{n-2}(κ(Q))`**: it is `∂_Q ∘ ∂_{v[T]}` on the special fibre and
`-∂_Q^{ϖ,P} ∘ ∂_P` at a point `P` of the generic fibre. -/
theorem exists_boundary_H1 (y : HeightOnePoint A) :
    ∃ φ : T.H1 (RatFunc F) y n →+
        T.obj (IsLocalRing.ResidueField Q.valuation.valuationSubring) k,
      (y.valuation (RatFunc F) = u → ∀ b,
        φ (QuotientAddGroup.mk b) = T.gaussBoundary v hu Q h₁ h₂ b) ∧
      ∀ P : MonicIrreducible F, y.valuation (RatFunc F) = P.valuation → ∀ b,
        φ (QuotientAddGroup.mk b) = -T.pointBoundary hϖ hu Q h₁ h₂ hHA P
          (T.residue P.valuation P.unit P.ord_unit h₁ b) := by
  rcases valuation_of_heightOnePoint hϖ hu Q A hev y with ⟨-, hy⟩ | ⟨-, P, -, hP⟩
  · refine ⟨QuotientAddGroup.lift _ (T.gaussBoundary v hu Q h₁ h₂) fun b hb ↦ ?_,
      fun _ _ ↦ rfl, fun P hP ↦ absurd (hy.symm.trans hP) (hu.ne_valuation hϖ P)⟩
    rw [hy, T.unramified_eq_ker _ hu.uniformizer hu.ord_uniformizer h₁, AddMonoidHom.mem_ker] at hb
    rw [AddMonoidHom.mem_ker, gaussBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hb,
      map_zero, map_zero]
  · refine ⟨QuotientAddGroup.lift _ (-(T.pointBoundary hϖ hu Q h₁ h₂ hHA P).comp
      (T.residue P.valuation P.unit P.ord_unit h₁)) fun b hb ↦ ?_,
      fun h ↦ absurd (h.symm.trans hP) (hu.ne_valuation hϖ P), fun P' hP' b ↦ ?_⟩
    · rw [hP, T.unramified_eq_ker _ P.unit P.ord_unit h₁, AddMonoidHom.mem_ker] at hb
      rw [AddMonoidHom.mem_ker, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, hb, map_zero,
        neg_zero]
    · obtain rfl : P = P' := MonicIrreducible.valuation_injective (hP.symm.trans hP')
      rfl

include hev hB in
/-- **The sum of the boundaries vanishes on the residues of a class of `F(T)`** (diagram (1.3)). -/
theorem sum_boundary_residueSum [DecidableEq (HeightOnePoint A)]
    {φ : ∀ y : HeightOnePoint A, T.H1 (RatFunc F) y n →+
      T.obj (IsLocalRing.ResidueField Q.valuation.valuationSubring) k}
    (hφu : ∀ y, y.valuation (RatFunc F) = u → ∀ b,
      φ y (QuotientAddGroup.mk b) = T.gaussBoundary v hu Q h₁ h₂ b)
    (hφP : ∀ y, ∀ P : MonicIrreducible F, y.valuation (RatFunc F) = P.valuation → ∀ b,
      φ y (QuotientAddGroup.mk b) = -T.pointBoundary hϖ hu Q h₁ h₂ hHA P
        (T.residue P.valuation P.unit P.ord_unit h₁ b)) (x : T.obj (RatFunc F) n) :
    DFinsupp.sumAddHom φ (T.residueSum (A := A) (RatFunc F) n x) = 0 := by
  classical
  obtain ⟨yG, hyG⟩ := exists_heightOnePoint_gauss hϖ hu Q A hev
  obtain ⟨r, hr⟩ := T.exists_residues h₁ x
  -- the points other than the special fibre are points of the generic fibre
  have hP : ∀ y, y ≠ yG → ∃ P : MonicIrreducible F, y.valuation (RatFunc F) = P.valuation :=
    fun y hy ↦ by
      rcases valuation_of_heightOnePoint hϖ hu Q A hev y with ⟨-, h⟩ | ⟨-, P, -, hP⟩
      · exact absurd (HeightOnePoint.eq_of_valuation_eq A (h.trans hyG.symm)) hy
      · exact ⟨P, hP⟩
  have : Nonempty (MonicIrreducible F) := ⟨⟨X, monic_X, irreducible_X⟩⟩
  choose! P hP using hP
  set S := (T.residueSum (A := A) (RatFunc F) n x).support
  have hS : DFinsupp.sumAddHom φ (T.residueSum (A := A) (RatFunc F) n x) =
      ∑ y ∈ insert yG S, φ y (QuotientAddGroup.mk x) := by
    rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]
    simp only [residueSum_apply]
    refine Finset.sum_subset (Finset.subset_insert _ _) fun y _ hy ↦ ?_
    rw [← T.residueSum_apply (RatFunc F) x y, DFinsupp.notMem_support_iff.1 hy, map_zero]
  rw [hS, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self yG S), hφu yG hyG,
    T.gaussBoundary_eq_sum hϖ hu Q h₁ h₂ hHA r x hr, pointBoundarySum, DFinsupp.sumAddHom_apply,
    DFinsupp.sum, add_eq_zero_iff_neg_eq', ← Finset.sum_neg_distrib]
  have hφ : ∀ y ∈ (insert yG S).erase yG, -φ y (QuotientAddGroup.mk x) =
      T.pointBoundary hϖ hu Q h₁ h₂ hHA (P y) (r (P y)) := fun y hy ↦ by
    rw [hφP y (P y) (hP y (Finset.ne_of_mem_erase hy)), hr, neg_neg]
  refine Finset.sum_bij_ne_zero (fun y _ _ ↦ P y) (fun y hy h0 ↦ ?_) (fun y hy _ y' hy' _ h ↦ ?_)
    (fun P' _ h0 ↦ ?_) fun y hy _ ↦ hφ y hy
  · rw [hφ y hy] at h0
    exact DFinsupp.mem_support_iff.2 fun h ↦ h0 (by rw [h, map_zero])
  · exact HeightOnePoint.eq_of_valuation_eq A ((hP y (Finset.ne_of_mem_erase hy)).trans
      (h ▸ (hP y' (Finset.ne_of_mem_erase hy')).symm))
  · -- a point with a nonzero boundary goes through `Q`
    have hm : Meets Q P' := by_contra fun hm ↦ h0 <| by
      rw [T.pointBoundary_eq_zero hϖ hu Q h₁ h₂ hHA hB hm, AddMonoidHom.zero_apply]
    obtain ⟨y, hy⟩ := exists_heightOnePoint_of_meets hϖ hu Q A hev hm
    have hyG' : y ≠ yG := fun h ↦ hu.ne_valuation hϖ P' (by rw [← hyG, ← h, hy])
    have hyP : P y = P' := MonicIrreducible.valuation_injective ((hP y hyG').symm.trans hy)
    have hyS : y ∈ (insert yG S).erase yG := by
      refine Finset.mem_erase.2 ⟨hyG', Finset.mem_insert_of_mem <| DFinsupp.mem_support_iff.2
        fun h ↦ h0 ?_⟩
      rw [residueSum_apply, QuotientAddGroup.eq_zero_iff, hy,
        T.unramified_eq_ker _ P'.unit P'.ord_unit h₁, AddMonoidHom.mem_ker, hr] at h
      rw [h, map_zero]
    refine ⟨y, hyS, ?_, hyP⟩
    rwa [hφ y hyS, hyP]

include hev hHA hB in
/-- A class at the special fibre with `∂_Q ∘ ∂_{v[T]} = 0` is the sum of the residues of a class of
`F(T)`: it is zero in `H²_Q`. -/
theorem exists_residueSum_eq_single [DecidableEq (HeightOnePoint A)] {yG : HeightOnePoint A}
    (hyG : yG.valuation (RatFunc F) = u) {b : T.obj (RatFunc F) n}
    (hb : T.gaussBoundary v hu Q h₁ h₂ b = 0) :
    ∃ x, T.residueSum (A := A) (RatFunc F) n x =
      DFinsupp.single (β := fun y ↦ T.H1 (RatFunc F) y n) yG (QuotientAddGroup.mk b) := by
  obtain ⟨x, hx, hxu⟩ := T.exists_forall_residue_eq_of_meets hϖ hu Q h₁ h₂ hHA hB
    (T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h₁ b)) 0
    (by rw [map_zero]; exact hb)
  refine ⟨x, DFinsupp.ext fun y ↦ ?_⟩
  rw [residueSum_apply]
  rcases eq_or_ne y yG with rfl | hy
  · rw [DFinsupp.single_eq_same, QuotientAddGroup.eq, neg_add_eq_sub, hyG,
      T.unramified_eq_ker _ hu.uniformizer hu.ord_uniformizer h₁, AddMonoidHom.mem_ker, map_sub,
      sub_eq_zero]
    exact T.map_injective_of_bijective ι ⟨ι.injective, hu.gauss_surjective⟩ m hxu.symm
  · rw [DFinsupp.single_eq_of_ne hy]
    rcases valuation_of_heightOnePoint hϖ hu Q A hev y with ⟨-, h⟩ | ⟨-, P, hm, hP⟩
    · exact absurd (HeightOnePoint.eq_of_valuation_eq A (h.trans hyG.symm)) hy
    refine (QuotientAddGroup.eq_zero_iff x).2 ?_
    rw [hP, T.unramified_eq_ker _ P.unit P.ord_unit h₁, AddMonoidHom.mem_ker, hx P hm,
      DFinsupp.zero_apply]

include hϖ hu hev hHA in
/-- Modulo the residues of classes of `F(T)`, every element of `⊕_y H¹_y` is supported on the
special fibre. -/
theorem exists_sub_residueSum_eq_single [DecidableEq (HeightOnePoint A)] {yG : HeightOnePoint A}
    (hyG : yG.valuation (RatFunc F) = u) (α : Π₀ y : HeightOnePoint A, T.H1 (RatFunc F) y n) :
    ∃ x b, α - T.residueSum (A := A) (RatFunc F) n x =
      DFinsupp.single (β := fun y ↦ T.H1 (RatFunc F) y n) yG (QuotientAddGroup.mk b) := by
  classical
  have hyGϖ : algebraMap v.valuationSubring[X] A (C ϖ) ∈ yG.asIdeal := by
    rw [← yG.valuation_algebraMap_lt_one_iff (RatFunc F), hyG, hev]
    exact hu.valuation_gaussEv_C_uniformizer_lt_one hϖ
  obtain ⟨x, hx⟩ := T.affineLine_surjective_residueSumAway_gauss hϖ Q A hev hHA yG hyGϖ n
    (DFinsupp.subtypeDomain (β := fun y ↦ T.H1 (RatFunc F) y n) (fun y ↦ y ≠ yG) α)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective
    (α yG - T.residueSum (A := A) (RatFunc F) n x yG)
  refine ⟨x, b, DFinsupp.ext fun y ↦ ?_⟩
  rw [DFinsupp.sub_apply]
  rcases eq_or_ne y yG with rfl | hy
  · rw [DFinsupp.single_eq_same, hb]
  · have h := DFunLike.congr_fun hx ⟨y, hy⟩
    rw [residueSumAway_apply, DFinsupp.subtypeDomain_apply] at h
    rw [DFinsupp.single_eq_of_ne hy, residueSum_apply, h, sub_self]

include hev in
/-- **Morel's Corollary 1.40**: `H²_Q(𝔸¹_O; M_n) ≅ M_{n-2}(κ(Q))`. The class of an element of
`H¹` of the special fibre goes to `∂_Q ∘ ∂_{v[T]}`, that of an element of `H¹` of the point `P`
to `-∂_Q^{ϖ,P} ∘ ∂_P`. -/
theorem affineLine_H2Equiv (hHA : T.HA) (hB : T.B4) {u : Valuation (RatFunc F) ℤᵐ⁰}
    {ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
    (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι) {k m n : ℤ} (h₁ : m + 1 = n)
    (h₂ : k + 1 = m) :
    ∃ e : T.H2 A (RatFunc F) n ≃+
        T.obj (IsLocalRing.ResidueField Q.valuation.valuationSubring) k,
      (∀ y : HeightOnePoint A, y.valuation (RatFunc F) = u → ∀ b : T.obj (RatFunc F) n,
        e (T.boundary (RatFunc F) y n (QuotientAddGroup.mk b)) =
          T.gaussBoundary v hu Q h₁ h₂ b) ∧
      (∀ (y : HeightOnePoint A) (P : MonicIrreducible F),
        y.valuation (RatFunc F) = P.valuation → ∀ b : T.obj (RatFunc F) n,
        e (T.boundary (RatFunc F) y n (QuotientAddGroup.mk b)) =
          -T.pointBoundary hϖ hu Q h₁ h₂ hHA P
            (T.residue P.valuation P.unit P.ord_unit h₁ b)) := by
  classical
  obtain ⟨yG, hyG⟩ := exists_heightOnePoint_gauss hϖ hu Q A hev
  choose φ hφu hφP using T.exists_boundary_H1 hϖ hu Q A hev hHA (n := n) h₁ h₂
  let Φ := DFinsupp.sumAddHom φ
  have hΦ : ∀ y b, Φ (DFinsupp.single y b) = φ y b := DFinsupp.sumAddHom_single φ
  have hzero := T.sum_boundary_residueSum hϖ hu Q A hev hHA hB h₁ h₂ hφu hφP
  have hker : (T.residueSum (A := A) (RatFunc F) n).range = Φ.ker := by
    refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact hzero x) fun α hα ↦ ?_
    obtain ⟨x, b, hb⟩ := T.exists_sub_residueSum_eq_single hϖ hu Q A hev hHA hyG α
    have hb0 : T.gaussBoundary v hu Q h₁ h₂ b = 0 := by
      rw [← hφu yG hyG, ← hΦ, ← hb, map_sub, AddMonoidHom.mem_ker.1 hα, sub_eq_zero]
      exact (hzero x).symm
    obtain ⟨x', hx'⟩ := T.exists_residueSum_eq_single hϖ hu Q A hev hHA hB h₁ h₂ hyG hb0
    exact ⟨x + x', by rw [map_add, hx', ← hb, add_sub_cancel]⟩
  have hsurj : Function.Surjective Φ := fun c ↦ by
    obtain ⟨b, hb⟩ := T.gaussBoundary_surjective hu Q h₁ h₂ c
    exact ⟨DFinsupp.single yG (QuotientAddGroup.mk b), by rw [hΦ, hφu yG hyG, hb]⟩
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj)
  have he : ∀ (y : HeightOnePoint A) (b : T.obj (RatFunc F) n),
      e (T.boundary (RatFunc F) y n (QuotientAddGroup.mk b)) = φ y (QuotientAddGroup.mk b) :=
    fun y b ↦ hΦ y b
  exact ⟨e, fun y hy b ↦ (he y b).trans (hφu y hy b),
    fun y P hy b ↦ (he y b).trans (hφP y P hy b)⟩

end ResidueTheory

end Local

end AtlasOfSpheres

end
