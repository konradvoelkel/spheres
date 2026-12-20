import AtlasOfSpheres.ForTauCeti.RingTheory.RegularLocalRing.EtaleCoordinates
import AtlasOfSpheres.Theory.Morel.MorelPullback
import AtlasOfSpheres.Theory.Morel.MorelSpecializationAxiom
import TauCeti.FieldTheory.Separable.GeometricallyReduced

/-!
# Morel's Theorem 1.46: the axiom (A4) from residues, modulo (B5)

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Theorem 1.46 (*`𝔸¹`-algebraic topology over a field*, manuscript, pp. 56–59), as far as
it concerns the axiom (A4): for a theory with residues that satisfies (HA), the axiom (B5)
(`ResidueTheory.B5At`, a hypothesis here) implies (A4) (`SpecializationTheory.A4At`).

* `ResidueTheory.a4At_of_B5At`: for one regular local ring `A` of dimension two over `k₀` whose
  residue field is separably generated, from (B5) for `A` and for an essentially étale extension of
  `A` that contains its residue field.
* `ResidueTheory.a4_of_B5`: **`B5 k₀ → A4 k₀`**, for every field `k₀`.
* `ResidueTheory.closedSpecialization_eq_of_coefficientField`: (A4) (ii) for a ring that contains
  its residue field.

**This asks less than Morel and than the statement this was planned as.** Morel uses Lemma 1.43
(the surjectivity of (1.7), `ResidueTheory.Lemma143`), (B4) and infinite residue fields
(Remark 1.17). None of the three is used here; (B5) alone is, with (HA) (ii) and, to state
(A4), the axiom (A3) (i) (`ResidueTheory.SpecializationCommutes`), of which the proof only uses
ramification index one. (B5) itself is proved by Morel with (B4) and the presentation lemma.

**The argument, and what is ours.** Morel's computation is that of the manuscript: apply
`∂ ∘ ∂ = 0` to `[π₀][π₁]α`. The arrangement around it is ours.

* (A4) (i) is (B5) applied to `[π₀]α`; the manuscript goes through `H²_z` and Lemma 1.43.
* (A4) (ii): `H²_z` and the isomorphisms `Θ` of Lemma 1.45 do not appear. (B5) is used twice,
  in both directions, on the element of `M(F)` itself (`closedSpecialization_eq_zero`), so
  Lemma 1.43, which only serves to make `Θ` surjective, is not needed.
* Lemma 1.47 (the sign `⟨-1⟩`) is used in the form: a class of the residue field, seen as a class
  of the ring, has the same value along every divisor. So the reduction to
  `(𝔸²_κ)_{(0,0)}` is not needed, only a local étale extension with a coefficient field
  (`CoefficientExtension`), along which (A4) descends.
* The third divisor of p. 58 (transversal to both) exists over every residue field, also a finite
  one: two divisors that are not transversal have the same tangent line, and any other line will
  do (`exists_common_transversal`).
* `formallySmooth → separably generated` (`isSeparablyGenerated_of_formallySmooth`) is used to
  build the coefficient field over an imperfect `k₀`.

Lemma 1.45 (2), the invariance of `H²_z` under étale maps, is not formalized.

## Generality

`a4_of_B5` is for every field `k₀` and a `ResidueTheory` with (HA). `a4At_of_B5At` is for a regular
local ring `A` of dimension two over `k₀` with a separably generated residue field, and an
essentially étale extension of `A` that contains its residue field.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: Theorem 1.46, pp. 56–59; Lemmas 1.43,
1.45 and 1.47 and Remark 1.17 are named here, but their pages were not recorded, so without a
locator.
-/

universe u

open TauCeti IsLocalRing

open scoped WithZero TensorProduct

-- `[IsRegularLocalRing A]` next to the `[IsLocalRing A]` that the types already need.
set_option linter.overlappingInstances false

noncomputable section

namespace AtlasOfSpheres

/-! ### A formally smooth finitely generated field extension is separably generated -/

/-- **A formally smooth field extension, essentially of finite type, is separably generated**:
`k̄ ⊗_k K` is formally smooth over `k̄`, so its local rings are regular and it is reduced; then
MacLane's criterion (TauCeti). -/
theorem isSeparablyGenerated_of_formallySmooth (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.FormallySmooth k K] :
    Algebra.IsSeparablyGenerated k K := by
  have : Algebra.IsGeometricallyReduced k K := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    refine isReduced_ofLocalizationMaximal _ fun J _ ↦ ?_
    let L := AlgebraicClosure k
    have : IsNoetherianRing (L ⊗[k] K) := Algebra.EssFiniteType.isNoetherianRing L _
    have : Algebra.EssFiniteType L (Localization.AtPrime J) := .comp L (L ⊗[k] K) _
    have : Algebra.FormallySmooth (L ⊗[k] K) (Localization.AtPrime J) :=
      .of_isLocalization J.primeCompl
    have : Algebra.FormallySmooth L (Localization.AtPrime J) := .comp L (L ⊗[k] K) _
    have : IsRegularLocalRing (Localization.AtPrime J) :=
      TauCeti.IsRegularLocalRing.of_formallySmooth (R := L)
    infer_instance
  exact TauCeti.isSeparablyGenerated_of_isGeometricallyReduced k K

/-! ### Transversal divisors in a regular local ring of dimension two -/

section Transversal

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]

/-- The maximal ideal of a ring of dimension two is not the prime of a point of codimension
one. -/
theorem HeightOnePoint.asIdeal_ne_maximalIdeal (y : HeightOnePoint A)
    (hdim : ringKrullDim A = 2) : y.asIdeal ≠ maximalIdeal A := fun h ↦ by
  have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
  rw [← h, y.height_asIdeal, hdim] at h1
  exact absurd h1 (by decide)

/-- The divisors of two transversal parameters are different. -/
theorem HeightOnePoint.ne_of_span_pair_eq_maximalIdeal {y₀ y₁ : HeightOnePoint A}
    (hdim : ringKrullDim A = 2) {π₀ π₁ : A} (hπ₀ : π₀ ∈ y₀.asIdeal) (hπ₁ : π₁ ∈ y₁.asIdeal)
    (htr : Ideal.span {π₀, π₁} = maximalIdeal A) : y₁ ≠ y₀ := by
  rintro rfl
  refine y₁.asIdeal_ne_maximalIdeal hdim (le_antisymm (le_maximalIdeal y₁.isPrime.ne_top) ?_)
  rw [← htr, Ideal.span_le]
  rintro w (rfl | rfl)
  exacts [hπ₀, hπ₁]

omit [IsLocalRing A] in
/-- A point of codimension one does not contain the generator of another. -/
theorem HeightOnePoint.generator_notMem {y y' : HeightOnePoint A} (hne : y' ≠ y) {π : A}
    (hπ : y.asIdeal = Ideal.span {π}) : π ∉ y'.asIdeal := fun h ↦ by
  have hle : y.asIdeal ≤ y'.asIdeal := by
    rwa [hπ, Ideal.span_le, Set.singleton_subset_iff]
  exact hne (HeightOnePoint.ext (y'.eq_asIdeal_of_le _ y.asIdeal_ne_bot hle).symm)

/-- **A divisor that is a discrete valuation ring has a transversal parameter**: `𝔪_A` is
generated by `π₀` and a lift of a uniformizer of `A ⧸ (π₀)`. -/
theorem exists_transversal (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    {π : A} (hπ : y.asIdeal = Ideal.span {π}) :
    ∃ a : A, Ideal.span {π, a} = maximalIdeal A := by
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_irreducible (A ⧸ y.asIdeal)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hloc : IsLocalHom (Ideal.Quotient.mk y.asIdeal) :=
    Ideal.Quotient.mk_surjective.isLocalHom _
  have hmax : (maximalIdeal A).map (Ideal.Quotient.mk y.asIdeal) =
      maximalIdeal (A ⧸ y.asIdeal) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hb' : maximalIdeal (A ⧸ y.asIdeal) =
      (Ideal.span {π, a}).map (Ideal.Quotient.mk y.asIdeal) := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hb, Ideal.map_span,
      Set.image_pair]
    have h0 : Ideal.Quotient.mk y.asIdeal π = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hπ ▸ Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.span_insert_zero]
  have hle : y.asIdeal ≤ maximalIdeal A := le_maximalIdeal y.isPrime.ne_top
  have hπle : y.asIdeal ≤ Ideal.span {π, a} := by
    rw [hπ]
    exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have h := congrArg (Ideal.comap (Ideal.Quotient.mk y.asIdeal)) (hmax.trans hb')
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    sup_eq_left.2 hle, sup_eq_left.2 hπle] at h
  exact ⟨a, h.symm⟩

/-- **A parameter transversal to two divisors** exists, over every residue field. -/
theorem exists_common_transversal (y₀ y₁ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] [IsDiscreteValuationRing (A ⧸ y₁.asIdeal)]
    {π₀ π₁ : A} (h₀ : y₀.asIdeal = Ideal.span {π₀}) (h₁ : y₁.asIdeal = Ideal.span {π₁}) :
    ∃ c : A, Ideal.span {π₀, c} = maximalIdeal A ∧ Ideal.span {π₁, c} = maximalIdeal A := by
  obtain ⟨a, ha⟩ := exists_transversal y₀ h₀
  obtain ⟨b, hb⟩ := exists_transversal y₁ h₁
  by_cases ha' : Ideal.span {π₁, a} = maximalIdeal A
  · exact ⟨a, ha, ha'⟩
  by_cases hb' : Ideal.span {π₀, b} = maximalIdeal A
  · exact ⟨b, hb', hb⟩
  -- neither: `b ∈ (π₀) + 𝔪²` and `a ∈ (π₁) + 𝔪²`, so `a + b` is transversal to both
  have key : ∀ π x z : A, Ideal.span {π, x} = maximalIdeal A → z ∈ maximalIdeal A →
      Ideal.span {π, z} ≠ maximalIdeal A → π ∈ maximalIdeal A →
      Ideal.span {π, x + z} = maximalIdeal A := by
    intro π x z hx hz hne hπm
    obtain ⟨r, s, e⟩ := Ideal.mem_span_pair.1 (hx.symm ▸ hz)
    have hxm : x ∈ maximalIdeal A := hx ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hs : s ∈ maximalIdeal A := by
      by_contra hs
      have hu : IsUnit s := notMem_maximalIdeal.1 hs
      refine hne (le_antisymm (Ideal.span_le.2 ?_) (hx ▸ Ideal.span_le.2 ?_))
      · rintro w (rfl | rfl)
        exacts [hπm, hz]
      · rintro w (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
          rw [show s * w = z - r * π by rw [← e]; ring]
          exact sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    have hu : IsUnit (1 + s) := by
      refine notMem_maximalIdeal.1 fun h ↦ ?_
      have h1 := sub_mem h hs
      rw [add_sub_cancel_right] at h1
      exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    refine le_antisymm (Ideal.span_le.2 ?_) (hx ▸ Ideal.span_le.2 ?_)
    · rintro w (rfl | rfl)
      exacts [hπm, add_mem hxm hz]
    · rintro w (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
        rw [show (1 + s) * w = (w + z) - r * π by rw [← e]; ring]
        exact sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  have hmem : ∀ (y : HeightOnePoint A) {π : A}, y.asIdeal = Ideal.span {π} →
      π ∈ maximalIdeal A := fun y π h ↦
    le_maximalIdeal y.isPrime.ne_top (h ▸ Ideal.mem_span_singleton_self _)
  have ham : a ∈ maximalIdeal A := ha ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hbm : b ∈ maximalIdeal A := hb ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine ⟨a + b, key π₀ a b ha hbm hb' (hmem y₀ h₀), ?_⟩
  rw [add_comm]
  exact key π₁ b a hb ham ha' (hmem y₁ h₁)

/-- **The divisor of a transversal parameter** `c`: `A ⧸ (c)` is a discrete valuation ring. -/
theorem exists_heightOnePoint_of_transversal {A : Type*} [CommRing A] [IsDomain A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {π c : A}
    (h : Ideal.span {π, c} = maximalIdeal A) :
    ∃ y : HeightOnePoint A, y.asIdeal = Ideal.span {c} ∧
      IsDiscreteValuationRing (A ⧸ y.asIdeal) := by
  have hx : IsRegularParameters ![c, π] := by
    refine ⟨?_, hdim⟩
    rw [← h]
    congr 1
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Set.pair_comm]
  have hc0 : c ≠ 0 := hx.apply_ne_zero 0
  obtain ⟨hl, hq⟩ := hx.quotient
  have : IsLocalRing (A ⧸ Ideal.span {c}) := hl
  have hq' : IsRegularParameters fun i : Fin 1 ↦
      Ideal.Quotient.mk (Ideal.span {c}) (![c, π] i.succ) := hq
  have := hq'.isRegularLocalRing
  have : IsDiscreteValuationRing (A ⧸ Ideal.span {c}) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.2
      (by simpa using hq'.ringKrullDim_eq)
  have : (Ideal.span {c}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  exact ⟨HeightOnePoint.ofSpan (Ideal.span {c}) c rfl hc0, rfl, ‹IsDiscreteValuationRing _›⟩

end Transversal

/-! ### The computation -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- **The product with a unit of the valuation ring keeps the unramified classes** (B2). -/
theorem bracket_mem_unramified {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) {a : Fˣ}
    (ha : v.ord (a : F) = 0) (t : Fˣ) (ht : v.ord (t : F) = 1) {n p : ℤ} (h : n + 1 = p)
    {α : T.obj F n} (hα : α ∈ T.unramified v n) : T.bracket h a α ∈ T.unramified v p := by
  have h₁ : (n - 1) + 1 = n := sub_add_cancel n 1
  rw [T.unramified_eq_ker v t ht h₁, AddMonoidHom.mem_ker] at hα
  rw [T.unramified_eq_ker v t ht h, AddMonoidHom.mem_ker,
    T.residue_bracket v t ht h₁ h a ha, hα, map_zero, map_zero, neg_zero]

/-- For an unramified class `α` and `t` of order one, `[t]α` is unramified if and only if the
specialization of `α` vanishes. -/
theorem bracket_mem_unramified_iff {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    (hv : ∃ t : Fˣ, v.ord (t : F) = 1) {t : Fˣ} (ht : v.ord (t : F) = 1) {n : ℤ} {α : T.obj F n}
    (hα : α ∈ T.unramified v n) :
    T.bracket rfl t α ∈ T.unramified v (n + 1) ↔ T.unramifiedSpecialization v hv n ⟨α, hα⟩ = 0 := by
  rw [T.unramified_eq_ker v t ht rfl, AddMonoidHom.mem_ker,
    T.unramifiedSpecialization_eq v hv n t ht]
  rfl

/-- The sign `-⟨-1⟩` does not change whether a class is unramified. -/
theorem neg_act_neg_one_mem_unramified_iff {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) {t : Fˣ}
    (ht : v.ord (t : F) = 1) {n : ℤ} {α : T.obj F n} :
    -T.act (-1) α ∈ T.unramified v n ↔ α ∈ T.unramified v n := by
  have hm : v.ord ((-1 : Fˣ) : F) = 0 := by
    rw [Units.val_neg, Units.val_one, Valuation.ord_neg, Valuation.ord_one]
  have em : v.unitPartResidue t ht (-1) = -1 := by rw [Valuation.unitPartResidue_neg, map_one]
  rw [T.unramified_eq_ker v t ht (sub_add_cancel n 1), AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
    map_neg, neg_eq_zero, T.residue_act v t ht _ (-1) hm, em]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← T.act_neg_one_act_neg_one (T.residue v t ht _ α), h, map_zero]

variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]

/-- `[π]α` for `α` in `M(A)` and the generator `π` of the prime of `y` is unramified away from
`y`. -/
theorem bracket_mem_unramifiedAway (y : HeightOnePoint A) {π : A}
    (hπ : y.asIdeal = Ideal.span {π}) {n p : ℤ} (h : n + 1 = p) {α : T.obj F n}
    (hα : α ∈ (T.unramifiedTheory n).unramifiedOn A F) :
    T.bracket h (y.unit F π hπ) α ∈ (T.unramifiedTheory p).unramifiedAway F y := by
  refine ((T.unramifiedTheory p).mem_unramifiedAway_iff y _).2 fun z hz ↦ ?_
  obtain ⟨t, ht⟩ := z.exists_ord_eq_one F
  exact T.bracket_mem_unramified _ (z.ord_algebraMap_eq_zero F
    (HeightOnePoint.generator_notMem hz hπ)) t ht h
    (((T.unramifiedTheory n).mem_unramifiedOn_iff α).1 hα z)

/-- **(A4) (i) from (B5)**: `s_{y}` maps `M(A)` into `M(O_{y,z})`. -/
theorem unramifiedSpecialization_mem_of_B5At [UniqueFactorizationMonoid A]
    (hB : T.B5At A F) (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)] (n : ℤ)
    (α : (T.unramifiedTheory n).unramifiedOn A F) :
    T.unramifiedSpecialization (y.valuation F) (y.exists_ord_eq_one F) n
        ⟨α.val, ((T.unramifiedTheory n).mem_unramifiedOn_iff α.val).1 α.property y⟩ ∈
      T.unramified (y.closedValuation F) n := by
  obtain ⟨π, -, hπ⟩ := y.exists_prime_asIdeal_eq_span
  refine (hB y π hπ (rfl : n + 1 = n + 1)).le
    ⟨T.bracket rfl (y.unit F π hπ) α.val, T.bracket_mem_unramifiedAway y hπ rfl α.property, ?_⟩
  exact (T.unramifiedSpecialization_eq (y.valuation F) _ n _ (y.ord_unit F π hπ)
    ⟨α.val, ((T.unramifiedTheory n).mem_unramifiedOn_iff α.val).1 α.property y⟩).symm

/-- The generator of the closed point of the divisor `A ⧸ (π₀)`, for `𝔪_A = (π₀, π₁)`. -/
theorem asIdeal_closed_quotient [IsLocalRing A] (y : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y.asIdeal)] {π₀ π₁ : A} (hπ : y.asIdeal = Ideal.span {π₀})
    (h : Ideal.span {π₀, π₁} = maximalIdeal A) :
    (HeightOnePoint.closed (A ⧸ y.asIdeal)).asIdeal =
      Ideal.span {Ideal.Quotient.mk y.asIdeal π₁} := by
  have hloc : IsLocalHom (Ideal.Quotient.mk y.asIdeal) :=
    Ideal.Quotient.mk_surjective.isLocalHom _
  rw [HeightOnePoint.asIdeal_closed,
    ← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← h,
    Ideal.map_span, Set.image_pair,
    show Ideal.Quotient.mk y.asIdeal π₀ = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (hπ ▸ Ideal.mem_span_singleton_self _),
    Ideal.span_insert_zero]

/-- The residue of `[a][π]α` at the divisor `y` of `π` is `-⟨-1⟩[ā] s_y α`, for `a` not in `y`. -/
theorem residue_bracket_bracket_unit (y : HeightOnePoint A) {π a : A}
    (hπ : y.asIdeal = Ideal.span {π}) (ha : a ∉ y.asIdeal) (u : Fˣ)
    (hu : (u : F) = algebraMap A F a) (ū : (y.ResidueField F)ˣ)
    (hū : (ū : y.ResidueField F) = y.toResidueField F a) {n : ℤ} (α : T.obj F n)
    (hα : α ∈ T.unramified (y.valuation F) n) (h : (n + 1) + 1 = n + 2) :
    T.residue (y.valuation F) (y.unit F π hπ) (y.ord_unit F π hπ) h
        (T.bracket h u (T.bracket rfl (y.unit F π hπ) α)) =
      -T.act (-1) (T.bracket rfl ū (T.unramifiedSpecialization (y.valuation F)
        (y.exists_ord_eq_one F) n ⟨α, hα⟩)) := by
  have h0 : (y.valuation F).ord (u : F) = 0 := by
    rw [hu]
    exact y.ord_algebraMap_eq_zero F ha
  have eū : (y.valuation F).unitPartResidue (y.unit F π hπ) (y.ord_unit F π hπ) u = ū := by
    refine Units.ext ?_
    rw [hū, y.toResidueField_eq_residue F a ⟨_, y.valuation_algebraMap_le_one F a⟩ rfl]
    exact coe_unitPartResidue_of_ord_eq_zero (y.valuation F) _ _ h0 _ hu.symm
  rw [T.residue_bracket _ _ _ (rfl : n + 1 = n + 1) h u h0, eū, ← T.specialization_apply,
    ← T.unramifiedSpecialization_eq (y.valuation F) (y.exists_ord_eq_one F) n _
      (y.ord_unit F π hπ) ⟨α, hα⟩]

/-- **The residue of `[π₀][π₁]α` at `y₀`** is `[π̄₁] s_{y₀} α`, with `π̄₁` the image of `π₁` in
`κ(y₀)`. -/
theorem residue_bracket_bracket (y : HeightOnePoint A) {π₀ π₁ : A}
    (hπ : y.asIdeal = Ideal.span {π₀}) (h₁ : π₁ ∉ y.asIdeal) (u₁ : Fˣ)
    (hu : (u₁ : F) = algebraMap A F π₁) (ū : (y.ResidueField F)ˣ)
    (hū : (ū : y.ResidueField F) = y.toResidueField F π₁) {n : ℤ} (α : T.obj F n)
    (hα : α ∈ T.unramified (y.valuation F) n) (h : (n + 1) + 1 = n + 2) :
    T.residue (y.valuation F) (y.unit F π₀ hπ) (y.ord_unit F π₀ hπ) h
        (T.bracket h (y.unit F π₀ hπ) (T.bracket rfl u₁ α)) =
      T.bracket rfl ū (T.unramifiedSpecialization (y.valuation F) (y.exists_ord_eq_one F) n
        ⟨α, hα⟩) := by
  have hm : (y.valuation F).ord ((-1 : Fˣ) : F) = 0 := by
    rw [Units.val_neg, Units.val_one, Valuation.ord_neg, Valuation.ord_one]
  have em : (y.valuation F).unitPartResidue (y.unit F π₀ hπ) (y.ord_unit F π₀ hπ) (-1) =
      -1 := by rw [Valuation.unitPartResidue_neg, map_one]
  rw [T.bracket_comm (rfl : n + 1 = n + 1) h (y.unit F π₀ hπ) u₁ α, map_neg,
    T.residue_act _ _ _ h (-1) hm, em, T.residue_bracket_bracket_unit y hπ h₁ u₁ hu ū hū α hα h,
    map_neg, neg_neg, T.act_neg_one_act_neg_one]

/-- **(B5) in both directions**: if `x` is unramified away from two divisors and its residue at
the first is unramified at the closed point, so is its residue at the second. -/
theorem residue_mem_unramified_of_B5At [IsLocalRing A] (hB : T.B5At A F) {y₀ y₁ : HeightOnePoint A}
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] [IsDiscreteValuationRing (A ⧸ y₁.asIdeal)]
    (hne : y₁ ≠ y₀) {π₀ π₁ : A} (hπ₀ : y₀.asIdeal = Ideal.span {π₀})
    (hπ₁ : y₁.asIdeal = Ideal.span {π₁}) {m n : ℤ} (h : m + 1 = n) {x : T.obj F n}
    (hx : ∀ y : HeightOnePoint A, y ≠ y₀ → y ≠ y₁ → x ∈ T.unramified (y.valuation F) n)
    (hr₀ : T.residue (y₀.valuation F) (y₀.unit F π₀ hπ₀) (y₀.ord_unit F π₀ hπ₀) h x ∈
      T.unramified (y₀.closedValuation F) m) :
    T.residue (y₁.valuation F) (y₁.unit F π₁ hπ₁) (y₁.ord_unit F π₁ hπ₁) h x ∈
      T.unramified (y₁.closedValuation F) m := by
  obtain ⟨w, hw, hwx⟩ := (hB y₀ π₀ hπ₀ h).ge hr₀
  have hw' := ((T.unramifiedTheory n).mem_unramifiedAway_iff y₀ w).1 hw
  -- `x - w` is unramified away from `y₁`
  have hxw : x - w ∈ (T.unramifiedTheory n).unramifiedAway F y₁ := by
    refine ((T.unramifiedTheory n).mem_unramifiedAway_iff y₁ _).2 fun y hy ↦ ?_
    by_cases hy₀ : y = y₀
    · subst hy₀
      change x - w ∈ T.unramified (y.valuation F) n
      rw [T.unramified_eq_ker _ _ (y.ord_unit F π₀ hπ₀) h, AddMonoidHom.mem_ker, map_sub,
        sub_eq_zero]
      exact hwx.symm
    · exact sub_mem (hx y hy₀ hy) (hw' y hy₀)
  -- and `w` has no residue at `y₁`
  have hw₁ : w ∈ T.unramified (y₁.valuation F) n := hw' y₁ hne
  rw [T.unramified_eq_ker _ _ (y₁.ord_unit F π₁ hπ₁) h, AddMonoidHom.mem_ker] at hw₁
  refine (hB y₁ π₁ hπ₁ h).le ⟨x - w, hxw, ?_⟩
  change T.residue (y₁.valuation F) _ (y₁.ord_unit F π₁ hπ₁) h (x - w) = _
  rw [map_sub, hw₁, sub_zero]

/-- **The computation of pp. 57–58**: for two transversal divisors `y₀`, `y₁` and `α` in `M(A)`,
if `s_z (s_{y₀} α) = 0` then `s_z (s_{y₁} α) = 0`. (B5) is used in both directions. -/
theorem closedSpecialization_eq_zero [IsLocalRing A] (hB : T.B5At A F)
    (hdim : ringKrullDim A = 2) (y₀ y₁ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] [IsDiscreteValuationRing (A ⧸ y₁.asIdeal)]
    {π₀ π₁ : A} (hπ₀ : y₀.asIdeal = Ideal.span {π₀}) (hπ₁ : y₁.asIdeal = Ideal.span {π₁})
    (htr : Ideal.span {π₀, π₁} = maximalIdeal A) {n : ℤ} (α : T.obj F n)
    (hα : α ∈ (T.unramifiedTheory n).unramifiedOn A F)
    (h₀ : α ∈ T.unramified (y₀.valuation F) n) (h₁ : α ∈ T.unramified (y₁.valuation F) n)
    (hm₀ : T.unramifiedSpecialization (y₀.valuation F) (y₀.exists_ord_eq_one F) n ⟨α, h₀⟩ ∈
      T.unramified (y₀.closedValuation F) n)
    (hm₁ : T.unramifiedSpecialization (y₁.valuation F) (y₁.exists_ord_eq_one F) n ⟨α, h₁⟩ ∈
      T.unramified (y₁.closedValuation F) n)
    (hz : T.unramifiedSpecialization (y₀.closedValuation F)
      ((HeightOnePoint.closed (A ⧸ y₀.asIdeal)).exists_ord_eq_one (y₀.ResidueField F)) n
      ⟨_, hm₀⟩ = 0) :
    T.unramifiedSpecialization (y₁.closedValuation F)
      ((HeightOnePoint.closed (A ⧸ y₁.asIdeal)).exists_ord_eq_one (y₁.ResidueField F)) n
      ⟨_, hm₁⟩ = 0 := by
  have htr' : Ideal.span {π₁, π₀} = maximalIdeal A := by rwa [Set.pair_comm]
  -- the two divisors are different, and each parameter is a unit at the other
  have hne : y₁ ≠ y₀ := HeightOnePoint.ne_of_span_pair_eq_maximalIdeal hdim
    (hπ₀ ▸ Ideal.mem_span_singleton_self _) (hπ₁ ▸ Ideal.mem_span_singleton_self _) htr
  have hn₁ : π₁ ∉ y₀.asIdeal := HeightOnePoint.generator_notMem hne.symm hπ₁
  have hn₀ : π₀ ∉ y₁.asIdeal := HeightOnePoint.generator_notMem hne hπ₀
  -- the closed points of the two divisors
  have hgen₀ := asIdeal_closed_quotient y₀ hπ₀ htr
  have hgen₁ := asIdeal_closed_quotient y₁ hπ₁ htr'
  have hord₁ := (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).ord_unit (y₀.ResidueField F) _ hgen₀
  have hord₀ := (HeightOnePoint.closed (A ⧸ y₁.asIdeal)).ord_unit (y₁.ResidueField F) _ hgen₁
  -- the element `x = [π₀][π₁]α`
  have h2 : (n + 1) + 1 = n + 2 := by ring
  set x : T.obj F (n + 2) :=
    T.bracket h2 (y₀.unit F π₀ hπ₀) (T.bracket rfl (y₁.unit F π₁ hπ₁) α) with hx
  have hxaway : ∀ y : HeightOnePoint A, y ≠ y₀ → y ≠ y₁ →
      x ∈ T.unramified (y.valuation F) (n + 2) := fun y hy₀ hy₁ ↦ by
    obtain ⟨t, ht⟩ := y.exists_ord_eq_one F
    refine T.bracket_mem_unramified _ (y.ord_algebraMap_eq_zero F
      (HeightOnePoint.generator_notMem hy₀ hπ₀)) t ht h2 ?_
    exact T.bracket_mem_unramified _ (y.ord_algebraMap_eq_zero F
      (HeightOnePoint.generator_notMem hy₁ hπ₁)) t ht rfl
      (((T.unramifiedTheory n).mem_unramifiedOn_iff α).1 hα y)
  -- `∂_{y₀} x = [π̄₁] s_{y₀} α` is unramified at the closed point, by the hypothesis
  have hr₀ := (T.bracket_mem_unramified_iff (y₀.closedValuation F) _ hord₁ hm₀).2 hz
  rw [← T.residue_bracket_bracket y₀ hπ₀ hn₁ (y₁.unit F π₁ hπ₁) rfl _ rfl α h₀ h2, ← hx] at hr₀
  -- hence so is `∂_{y₁} x = -⟨-1⟩ [π̄₀] s_{y₁} α`
  have hr₁ := T.residue_mem_unramified_of_B5At hB hne hπ₀ hπ₁ h2 hxaway hr₀
  rw [hx, T.residue_bracket_bracket_unit y₁ hπ₁ hn₀ (y₀.unit F π₀ hπ₀) rfl
      ((HeightOnePoint.closed (A ⧸ y₁.asIdeal)).unit (y₁.ResidueField F) _ hgen₁) rfl α h₁ h2]
        at hr₁
  exact (T.bracket_mem_unramified_iff (y₁.closedValuation F) _ hord₀ hm₁).1
    ((T.neg_act_neg_one_mem_unramified_iff (y₁.closedValuation F) hord₀).1 hr₁)

/-! ### A ring that contains its residue field -/

section Value

variable (n : ℤ) (h₁ : T.SpecializationCommutes n) (h₂ : T.SpecializationOfConstants n)
  [IsLocalRing A]

variable (A F) in
/-- **The value of `α ∈ M(A)` at the closed point along the divisor `y`**, in `M(κ(A))`:
`s_z (s_y α)`, transported by `κ(A) ≅ κ(z)`. (A4) (ii) says that it does not depend on `y`. -/
def closedValue (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    (hm : ∀ α : (T.specializationTheory n h₁ h₂).unramifiedOn A F,
      (T.specializationTheory n h₁ h₂).specializeAt A F y α ∈
        (T.specializationTheory n h₁ h₂).unramified (y.closedValuation F)) :
    (T.specializationTheory n h₁ h₂).unramifiedOn A F →+
      (T.specializationTheory n h₁ h₂).obj (ResidueField A) :=
  ((T.specializationTheory n h₁ h₂).map (y.closedResidueEquiv F).symm.toRingHom).comp
    (((T.specializationTheory n h₁ h₂).specializeClosed A F y).comp
      (((T.specializationTheory n h₁ h₂).specializeAt A F y).codRestrict _ hm))

/-- **The value of a constant class** (by (A3) (ii), twice): for `ψ : K →+* A` and `b ∈ M(K)`,
the value of `b` along every divisor is the image of `b` under `K → κ(A)`. -/
theorem closedValue_const (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    (hm : ∀ α : (T.specializationTheory n h₁ h₂).unramifiedOn A F,
      (T.specializationTheory n h₁ h₂).specializeAt A F y α ∈
        (T.specializationTheory n h₁ h₂).unramified (y.closedValuation F))
    {K : Type u} [Field K] (ψ : K →+* A) (b : T.obj K n)
    (hb : T.map ((algebraMap A F).comp ψ) n b ∈ (T.unramifiedTheory n).unramifiedOn A F) :
    T.closedValue A F n h₁ h₂ y hm ⟨_, hb⟩ = T.map ((IsLocalRing.residue A).comp ψ) n b := by
  set S := T.specializationTheory n h₁ h₂ with hS
  let ψ₁ : K →+* (y.valuation F).valuationSubring :=
    ((algebraMap A F).comp ψ).codRestrict (y.valuation F).valuationSubring.toSubring
      fun a ↦ y.valuation_algebraMap_le_one F (ψ a)
  have e₁ : S.specializeAt A F y ⟨_, hb⟩ = S.map ((y.toResidueField F).comp ψ) b :=
    S.specialization_map_of_trivial (y.valuation F) (y.exists_ord_eq_one F) ψ₁ b
  let ψ₂ : K →+* (y.closedValuation F).valuationSubring :=
    ((y.toResidueField F).comp ψ).codRestrict (y.closedValuation F).valuationSubring.toSubring
      fun a ↦ (HeightOnePoint.closed (A ⧸ y.asIdeal)).valuation_algebraMap_le_one
        (y.ResidueField F) (Ideal.Quotient.mk y.asIdeal (ψ a))
  have e₂ : S.specializeClosed A F y ⟨S.specializeAt A F y ⟨_, hb⟩, hm _⟩ =
      S.map ((y.toClosedResidueField F).comp ψ) b := by
    refine Eq.trans (congrArg _ (Subtype.ext e₁ :
      (⟨S.specializeAt A F y ⟨_, hb⟩, hm _⟩ : S.unramified (y.closedValuation F)) =
        ⟨S.map ((y.toResidueField F).comp ψ) b, e₁ ▸ hm _⟩)) ?_
    exact S.specialization_map_of_trivial (y.closedValuation F) _ ψ₂ b
  change S.map (y.closedResidueEquiv F).symm.toRingHom
    (S.specializeClosed A F y ⟨S.specializeAt A F y ⟨_, hb⟩, hm _⟩) = _
  rw [e₂, S.toUnramifiedTheory.map_map]
  refine congrArg (fun φ ↦ T.map φ n b) (RingHom.ext fun a ↦ ?_)
  exact (y.closedResidueEquiv F).symm_apply_eq.2 rfl

end Value

/-- **(A4) (ii) for two transversal divisors of a ring that contains its residue field.**

Proof: subtract the constant class with the same value along `y`; then the value along `y`
vanishes, so the value along `y'` vanishes by `closedSpecialization_eq_zero`. -/
theorem closedValue_eq_of_transversal [IsLocalRing A] [IsRegularLocalRing A]
    (hB : T.B5At A F) (hdim : ringKrullDim A = 2) (n : ℤ) (h₁ : T.SpecializationCommutes n)
    (h₂ : T.SpecializationOfConstants n) {K : Type u} [Field K] (ψ : K →+* A)
    (hψ : Function.Bijective ((IsLocalRing.residue A).comp ψ))
    (hm : ∀ (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
      (α : (T.specializationTheory n h₁ h₂).unramifiedOn A F),
      (T.specializationTheory n h₁ h₂).specializeAt A F y α ∈
        (T.specializationTheory n h₁ h₂).unramified (y.closedValuation F))
    (y y' : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    [IsDiscreteValuationRing (A ⧸ y'.asIdeal)] {π π' : A} (hπ : y.asIdeal = Ideal.span {π})
    (hπ' : y'.asIdeal = Ideal.span {π'}) (htr : Ideal.span {π, π'} = maximalIdeal A)
    (α : (T.specializationTheory n h₁ h₂).unramifiedOn A F) :
    T.closedValue A F n h₁ h₂ y (hm y) α = T.closedValue A F n h₁ h₂ y' (hm y') α := by
  let S := T.specializationTheory n h₁ h₂
  -- subtract the constant class with the same value along `y`
  let e : K ≃+* ResidueField A := RingEquiv.ofBijective _ hψ
  set a := T.closedValue A F n h₁ h₂ y (hm y) α with ha
  set b : T.obj K n := T.map e.symm.toRingHom n a with hbdef
  have hb : T.map ((algebraMap A F).comp ψ) n b ∈ (T.unramifiedTheory n).unramifiedOn A F := by
    refine ((T.unramifiedTheory n).mem_unramifiedOn_iff _).2 fun z ↦ ?_
    refine (T.unramifiedTheory n).map_mem_of_ord_eq_zero _ _ (fun u ↦ ?_) b
    exact z.ord_algebraMap_eq_zero F fun h ↦
      z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (u.isUnit.map ψ))
  have hconst : ∀ (z : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ z.asIdeal)],
      T.closedValue A F n h₁ h₂ z (hm z) ⟨_, hb⟩ = a := fun z _ ↦ by
    rw [T.closedValue_const n h₁ h₂ z (hm z) ψ b hb, hbdef, T.map_map,
      show ((IsLocalRing.residue A).comp ψ).comp e.symm.toRingHom = RingHom.id _ from
        e.toRingHom_comp_symm_toRingHom, T.map_id_apply]
  set β : S.unramifiedOn A F := α - ⟨_, hb⟩ with hβdef
  have hmem : ∀ (z : HeightOnePoint A), β.val ∈ T.unramified (z.valuation F) n := fun z ↦
    ((T.unramifiedTheory n).mem_unramifiedOn_iff _).1 β.property z
  -- the value along `z` vanishes exactly when `s_z (s_z β)` does
  have hiff : ∀ (z : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ z.asIdeal)],
      T.closedValue A F n h₁ h₂ z (hm z) β = 0 ↔
        S.specializeClosed A F z ⟨S.specializeAt A F z β, hm z β⟩ = 0 := fun z _ ↦
    map_eq_zero_iff (T.map (z.closedResidueEquiv F).symm.toRingHom n)
      (T.map_injective_of_bijective _ (z.closedResidueEquiv F).symm.bijective n)
  have h0 : T.closedValue A F n h₁ h₂ y (hm y) β = 0 := by
    rw [hβdef, map_sub, hconst y, ha, sub_self]
  have h1 : T.closedValue A F n h₁ h₂ y' (hm y') β = 0 :=
    (hiff y').2 (T.closedSpecialization_eq_zero hB hdim y y' hπ hπ' htr β.val β.property (hmem y)
      (hmem y') (hm y β) (hm y' β) ((hiff y).1 h0))
  rw [hβdef, map_sub, hconst y', sub_eq_zero] at h1
  exact h1.symm

/-- **(A4) (ii) for a ring that contains its residue field** (with Lemma 1.47): the value at the
closed point does not depend on the divisor.

Proof: two divisors are both transversal to a third one (`exists_common_transversal`), and
`closedValue_eq_of_transversal` applies twice. -/
theorem closedSpecialization_eq_of_coefficientField [IsLocalRing A] [IsRegularLocalRing A]
    (hB : T.B5At A F) (hdim : ringKrullDim A = 2) (n : ℤ) (h₁ : T.SpecializationCommutes n)
    (h₂ : T.SpecializationOfConstants n) {K : Type u} [Field K] (ψ : K →+* A)
    (hψ : Function.Bijective ((IsLocalRing.residue A).comp ψ))
    (hm : ∀ (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
      (α : (T.specializationTheory n h₁ h₂).unramifiedOn A F),
      (T.specializationTheory n h₁ h₂).specializeAt A F y α ∈
        (T.specializationTheory n h₁ h₂).unramified (y.closedValuation F))
    (y₀ y₁ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)]
    [IsDiscreteValuationRing (A ⧸ y₁.asIdeal)]
    (α : (T.specializationTheory n h₁ h₂).unramifiedOn A F) :
    T.closedValue A F n h₁ h₂ y₀ (hm y₀) α = T.closedValue A F n h₁ h₂ y₁ (hm y₁) α := by
  obtain ⟨π₀, -, hπ₀⟩ := y₀.exists_prime_asIdeal_eq_span
  obtain ⟨π₁, -, hπ₁⟩ := y₁.exists_prime_asIdeal_eq_span
  obtain ⟨c, hc₀, hc₁⟩ := exists_common_transversal y₀ y₁ hπ₀ hπ₁
  obtain ⟨y₂, hy₂, _⟩ := exists_heightOnePoint_of_transversal hdim hc₀
  exact (T.closedValue_eq_of_transversal hB hdim n h₁ h₂ ψ hψ hm y₀ y₂ hπ₀ hy₂ hc₀ α).trans
    (T.closedValue_eq_of_transversal hB hdim n h₁ h₂ ψ hψ hm y₁ y₂ hπ₁ hy₂ hc₁ α).symm

/-! ### Descent along an essentially étale extension, and (A4) -/

/-- **(A4) for one local ring from (B5)**: for `A` regular local of dimension two over `k₀`, and
`A'` an essentially étale extension of `A` with the same residue field that contains a copy of it,
(B5) for `A` and for `A'` gives (A4) for `A`. -/
theorem a4At_of_B5At (n : ℤ) (h₁ : T.SpecializationCommutes n)
    (h₂ : T.SpecializationOfConstants n) {k₀ : Type u} [Field k₀] [IsRegularLocalRing A]
    [Algebra k₀ A] (hdim : ringKrullDim A = 2) (hB : T.B5At A F)
    (C : CoefficientExtension k₀ A) [IsDomain C.ring] (F' : Type u) [Field F'] [Algebra C.ring F']
    [IsFractionRing C.ring F'] (hB' : T.B5At C.ring F') :
    (T.specializationTheory n h₁ h₂).A4At A F := by
  set S := T.specializationTheory n h₁ h₂ with hS
  have := C.isRegularLocalRing
  have hdim' : ringKrullDim C.ring = 2 := C.ringKrullDim_eq.trans hdim
  have hmem : ∀ {B E : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
      [UniqueFactorizationMonoid B] [Field E] [Algebra B E] [IsFractionRing B E]
      (_ : T.B5At B E) (y : HeightOnePoint B) [IsDiscreteValuationRing (B ⧸ y.asIdeal)]
      (α : S.unramifiedOn B E),
      S.specializeAt B E y α ∈ S.unramified (y.closedValuation E) :=
    fun hB y _ α ↦ T.unramifiedSpecialization_mem_of_B5At hB y n α
  refine ⟨fun y₀ _ α ↦ hmem hB y₀ α, fun y₀ y₁ _ _ α _ _ ↦ ?_⟩
  change T.closedValue A F n h₁ h₂ y₀ (hmem hB y₀) α =
    T.closedValue A F n h₁ h₂ y₁ (hmem hB y₁) α
  -- the map of fraction fields
  have : Module.FaithfullyFlat A C.ring := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap A C.ring) :=
    FaithfulSMul.algebraMap_injective A C.ring
  let φ : F →+* F' := IsFractionRing.lift (A := A) (K := F) (L := F')
    (g := (algebraMap C.ring F').comp (algebraMap A C.ring))
    ((IsFractionRing.injective C.ring F').comp hinj)
  have hφ : ∀ a, φ (algebraMap A F a) = algebraMap C.ring F' (algebraMap A C.ring a) :=
    fun a ↦ IsFractionRing.lift_algebraMap _ a
  have hα' : S.map φ α.val ∈ S.unramifiedOn C.ring F' :=
    S.toUnramifiedTheory.map_mem_unramifiedOn_of_flat φ hφ α.property
  set α' : S.unramifiedOn C.ring F' := ⟨_, hα'⟩ with hαdef
  -- the residue field
  let e : ResidueField A →+* ResidueField C.ring := ResidueField.map (algebraMap A C.ring)
  have he : Function.Bijective e := C.residueMap_bijective
  -- a divisor of `A` pulls back to a divisor of `A'`, and the values agree
  have key : ∀ (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)],
      ∃ (y' : HeightOnePoint C.ring) (_ : IsDiscreteValuationRing (C.ring ⧸ y'.asIdeal)),
        T.closedValue C.ring F' n h₁ h₂ y' (hmem hB' y') α' =
          T.map e n (T.closedValue A F n h₁ h₂ y (hmem hB y) α) := by
    intro y _
    obtain ⟨π, -, hπ⟩ := y.exists_prime_asIdeal_eq_span
    obtain ⟨a, ha⟩ := exists_transversal y hπ
    have htr' : Ideal.span {algebraMap A C.ring a, algebraMap A C.ring π} =
        maximalIdeal C.ring := by
      rw [← C.map_maximalIdeal, ← ha, Ideal.map_span, Set.image_pair, Set.pair_comm]
    obtain ⟨y', hy', _⟩ := exists_heightOnePoint_of_transversal hdim' htr'
    refine ⟨y', ‹_›, ?_⟩
    have hmap : y'.asIdeal = y.asIdeal.map (algebraMap A C.ring) := by
      rw [hy', hπ, Ideal.map_span, Set.image_singleton]
    have hcomap : ∀ b, algebraMap A C.ring b ∈ y'.asIdeal ↔ b ∈ y.asIdeal := fun b ↦ by
      rw [hmap, ← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]
    exact S.closedValue_natural (algebraMap A C.ring) φ hφ y y' (Ideal.ext hcomap) α α' rfl
      (hmem hB y α) (hmem hB' y' α')
  obtain ⟨y₀', _, e₀⟩ := key y₀
  obtain ⟨y₁', _, e₁⟩ := key y₁
  refine T.map_injective_of_bijective e he n (e₀.symm.trans (Eq.trans ?_ e₁))
  exact T.closedSpecialization_eq_of_coefficientField hB' hdim' n h₁ h₂
    (algebraMap (ResidueField A) C.ring) C.bijective_residue_algebraMap
    (fun y _ α ↦ hmem hB' y α) y₀' y₁' α'

/-- **Morel's Theorem 1.46, the axiom (A4)**: for a theory with residues that satisfies (HA),
(B5) over `k₀` implies (A4) over `k₀`, for every field `k₀`. -/
theorem a4_of_B5 (n : ℤ) (h₁ : T.SpecializationCommutes n) (h₂ : T.SpecializationOfConstants n)
    {k₀ : Type u} [Field k₀] (hB : T.B5 k₀) : (T.specializationTheory n h₁ h₂).A4 k₀ := by
  intro A F _ _ _ _ _ _ _ _ hdim hsm
  have : Algebra.EssFiniteType k₀ (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k₀ A (ResidueField A))
      IsLocalRing.residue_surjective
  have := isSeparablyGenerated_of_formallySmooth k₀ (ResidueField A)
  obtain ⟨C⟩ := nonempty_coefficientExtension k₀ A
  have := C.isRegularLocalRing
  have : Algebra.EssFiniteType k₀ C.ring := .comp k₀ A C.ring
  have := C.formallySmooth
  have hsm' : Algebra.FormallySmooth k₀ (ResidueField C.ring) := by
    let e : ResidueField A ≃ₐ[k₀] ResidueField C.ring :=
      AlgEquiv.ofBijective
        { ResidueField.map (algebraMap A C.ring) with
          commutes' := fun a ↦ congrArg (IsLocalRing.residue C.ring)
            (IsScalarTower.algebraMap_apply k₀ A C.ring a).symm }
        C.residueMap_bijective
    exact .of_equiv e
  exact T.a4At_of_B5At n h₁ h₂ hdim (hB A F hdim hsm) C (FractionRing C.ring)
    (hB C.ring (FractionRing C.ring) (C.ringKrullDim_eq.trans hdim) hsm')

end ResidueTheory

end AtlasOfSpheres

end
