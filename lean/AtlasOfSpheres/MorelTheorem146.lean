import AtlasOfSpheres.MorelEtaleCoordinates
import AtlasOfSpheres.MorelPullback
import AtlasOfSpheres.MorelSpecializationAxiom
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

variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]

/-- `[π]α` for `α` in `M(A)` and the generator `π` of the prime of `y` is unramified away from
`y`. -/
theorem bracket_mem_unramifiedAway [IsNoetherianRing A] (y : HeightOnePoint A) {π : A}
    (hπ : y.asIdeal = Ideal.span {π}) {n p : ℤ} (h : n + 1 = p) {α : T.obj F n}
    (hα : α ∈ (T.unramifiedTheory n).unramifiedOn A F) :
    T.bracket h (y.unit F π hπ) α ∈ (T.unramifiedTheory p).unramifiedAway F y := by
  refine ((T.unramifiedTheory p).mem_unramifiedAway_iff y _).2 fun z hz ↦ ?_
  obtain ⟨t, ht⟩ := z.exists_ord_eq_one F
  exact T.bracket_mem_unramified _ (z.ord_algebraMap_eq_zero F
    (HeightOnePoint.generator_notMem hz hπ)) t ht h
    (((T.unramifiedTheory n).mem_unramifiedOn_iff α).1 hα z)

/-- **(A4) (i) from (B5)**: `s_{y}` maps `M(A)` into `M(O_{y,z})`. -/
theorem unramifiedSpecialization_mem_of_B5At [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    (hB : T.B5At A F) (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)] (n : ℤ)
    (α : (T.unramifiedTheory n).unramifiedOn A F) :
    T.unramifiedSpecialization (y.valuation F) (y.exists_ord_eq_one F) n
        ⟨α.1, ((T.unramifiedTheory n).mem_unramifiedOn_iff α.1).1 α.2 y⟩ ∈
      T.unramified (y.closedValuation F) n := by
  obtain ⟨π, -, hπ⟩ := y.exists_prime_asIdeal_eq_span
  refine (hB y π hπ (rfl : n + 1 = n + 1)).le
    ⟨T.bracket rfl (y.unit F π hπ) α.1, T.bracket_mem_unramifiedAway y hπ rfl α.2, ?_⟩
  exact (T.unramifiedSpecialization_eq (y.valuation F) _ n _ (y.ord_unit F π hπ)
    ⟨α.1, ((T.unramifiedTheory n).mem_unramifiedOn_iff α.1).1 α.2 y⟩).symm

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
  have h0 : (y.valuation F).ord (u₁ : F) = 0 := by
    rw [hu]
    exact y.ord_algebraMap_eq_zero F h₁
  have hm : (y.valuation F).ord ((-1 : Fˣ) : F) = 0 := by
    rw [Units.val_neg, Units.val_one, Valuation.ord_neg, Valuation.ord_one]
  have eū : (y.valuation F).unitPartResidue (y.unit F π₀ hπ) (y.ord_unit F π₀ hπ) u₁ = ū := by
    refine Units.ext ?_
    rw [hū, y.toResidueField_eq_residue F π₁ ⟨algebraMap A F π₁,
      y.valuation_algebraMap_le_one F π₁⟩ rfl]
    refine (y.valuation F).coe_unitPartResidue_eq_residue _ _ ?_
    rw [Valuation.coe_unitPart, h0, neg_zero, zpow_zero, mul_one]
    exact hu.symm
  have em : (y.valuation F).unitPartResidue (y.unit F π₀ hπ) (y.ord_unit F π₀ hπ) (-1) =
      -1 := by rw [Valuation.unitPartResidue_neg, map_one]
  rw [T.bracket_comm (rfl : n + 1 = n + 1) h (y.unit F π₀ hπ) u₁ α, map_neg,
    T.residue_act _ _ _ h (-1) hm, em,
    T.residue_bracket _ _ _ (rfl : n + 1 = n + 1) h u₁ h0, eū, map_neg, neg_neg,
    T.act_neg_one_act_neg_one, ← T.specialization_apply,
    ← T.unramifiedSpecialization_eq (y.valuation F) (y.exists_ord_eq_one F) n _
      (y.ord_unit F π₀ hπ) ⟨α, hα⟩]

set_option backward.isDefEq.respectTransparency.types false in
/-- **The computation of pp. 57–58**: for two transversal divisors `y₀`, `y₁` and `α` in `M(A)`,
if `s_z (s_{y₀} α) = 0` then `s_z (s_{y₁} α) = 0`. (B5) is used in both directions. -/
theorem closedSpecialization_eq_zero [IsNoetherianRing A] [IsLocalRing A] (hB : T.B5At A F)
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
  have hne : y₁ ≠ y₀ := by
    rintro rfl
    refine y₁.asIdeal_ne_maximalIdeal hdim (le_antisymm (le_maximalIdeal y₁.isPrime.ne_top) ?_)
    rw [← htr, Ideal.span_le]
    rintro w (rfl | rfl)
    · exact hπ₀ ▸ Ideal.mem_span_singleton_self _
    · exact hπ₁ ▸ Ideal.mem_span_singleton_self _
  have hn₁ : π₁ ∉ y₀.asIdeal := HeightOnePoint.generator_notMem hne.symm hπ₁
  have hn₀ : π₀ ∉ y₁.asIdeal := HeightOnePoint.generator_notMem hne hπ₀
  -- the element `x = [π₀][π₁]α`
  have h2 : (n + 1) + 1 = n + 2 := by ring
  set t₀ : Fˣ := y₀.unit F π₀ hπ₀ with ht₀
  set t₁ : Fˣ := y₁.unit F π₁ hπ₁ with ht₁
  set x : T.obj F (n + 2) := T.bracket h2 t₀ (T.bracket rfl t₁ α) with hx
  have hxaway : ∀ y : HeightOnePoint A, y ≠ y₀ → y ≠ y₁ →
      x ∈ T.unramified (y.valuation F) (n + 2) := fun y hy₀ hy₁ ↦ by
    obtain ⟨t, ht⟩ := y.exists_ord_eq_one F
    refine T.bracket_mem_unramified _ (a := t₀) (y.ord_algebraMap_eq_zero F
      (HeightOnePoint.generator_notMem hy₀ hπ₀)) t ht h2 ?_
    exact T.bracket_mem_unramified _ (a := t₁) (y.ord_algebraMap_eq_zero F
      (HeightOnePoint.generator_notMem hy₁ hπ₁)) t ht rfl
      (((T.unramifiedTheory n).mem_unramifiedOn_iff α).1 hα y)
  -- the closed points of the two divisors
  have hgen₀ := asIdeal_closed_quotient y₀ hπ₀ htr
  have hgen₁ := asIdeal_closed_quotient y₁ hπ₁ htr'
  set ū₁ := (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).unit (y₀.ResidueField F) _ hgen₀ with hū₁
  set ū₀ := (HeightOnePoint.closed (A ⧸ y₁.asIdeal)).unit (y₁.ResidueField F) _ hgen₁ with hū₀
  have hord₁ : (y₀.closedValuation F).ord (ū₁ : y₀.ResidueField F) = 1 :=
    (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).ord_unit (y₀.ResidueField F) _ hgen₀
  have hord₀ : (y₁.closedValuation F).ord (ū₀ : y₁.ResidueField F) = 1 :=
    (HeightOnePoint.closed (A ⧸ y₁.asIdeal)).ord_unit (y₁.ResidueField F) _ hgen₁
  -- `∂_{y₀} x = [π̄₁] s_{y₀} α` is unramified at the closed point, by the hypothesis
  have hr₀ : T.residue (y₀.valuation F) t₀ (y₀.ord_unit F π₀ hπ₀) h2 x ∈
      T.unramified (y₀.closedValuation F) (n + 1) := by
    rw [hx, T.residue_bracket_bracket y₀ hπ₀ hn₁ t₁ rfl ū₁ rfl α h₀ h2,
      T.unramified_eq_ker _ ū₁ hord₁ (rfl : n + 1 = n + 1), AddMonoidHom.mem_ker]
    refine Eq.trans ?_ hz
    rw [T.unramifiedSpecialization_eq (y₀.closedValuation F) _ n ū₁ hord₁]
    rfl
  obtain ⟨w, hw, hwx⟩ := (hB y₀ π₀ hπ₀ h2).ge hr₀
  -- `x - w` is unramified away from `y₁`
  have hxw : x - w ∈ (T.unramifiedTheory (n + 2)).unramifiedAway F y₁ := by
    refine ((T.unramifiedTheory (n + 2)).mem_unramifiedAway_iff y₁ _).2 fun y hy ↦ ?_
    by_cases hy₀ : y = y₀
    · subst hy₀
      change x - w ∈ T.unramified (y.valuation F) (n + 2)
      rw [T.unramified_eq_ker _ t₀ (y.ord_unit F π₀ hπ₀) h2, AddMonoidHom.mem_ker, map_sub,
        sub_eq_zero]
      exact hwx.symm
    · exact sub_mem (hxaway y hy₀ hy)
        (((T.unramifiedTheory (n + 2)).mem_unramifiedAway_iff y₀ w).1 hw y hy₀)
  -- hence `∂_{y₁} x = ∂_{y₁} (x - w)` is unramified at the closed point
  have hw₁ : T.residue (y₁.valuation F) t₁ (y₁.ord_unit F π₁ hπ₁) h2 w = 0 := by
    have h : w ∈ T.unramified (y₁.valuation F) (n + 2) :=
      ((T.unramifiedTheory (n + 2)).mem_unramifiedAway_iff y₀ w).1 hw y₁ hne
    rwa [T.unramified_eq_ker _ t₁ (y₁.ord_unit F π₁ hπ₁) h2, AddMonoidHom.mem_ker] at h
  have hr₁ : T.residue (y₁.valuation F) t₁ (y₁.ord_unit F π₁ hπ₁) h2 x ∈
      T.unramified (y₁.closedValuation F) (n + 1) := by
    refine (hB y₁ π₁ hπ₁ h2).le ⟨x - w, hxw, ?_⟩
    change T.residue (y₁.valuation F) t₁ (y₁.ord_unit F π₁ hπ₁) h2 (x - w) =
      T.residue (y₁.valuation F) t₁ (y₁.ord_unit F π₁ hπ₁) h2 x
    rw [map_sub, hw₁, sub_zero]
  -- and `∂_{y₁} x = -⟨-1⟩ [π̄₀] s_{y₁} α`
  have ex : T.residue (y₁.valuation F) t₁ (y₁.ord_unit F π₁ hπ₁) h2 x =
      -T.act (-1) (T.bracket rfl ū₀ (T.unramifiedSpecialization (y₁.valuation F)
        (y₁.exists_ord_eq_one F) n ⟨α, h₁⟩)) := by
    have h00 : (y₁.valuation F).ord (t₀ : F) = 0 := y₁.ord_algebraMap_eq_zero F hn₀
    have eū : (y₁.valuation F).unitPartResidue t₁ (y₁.ord_unit F π₁ hπ₁) t₀ = ū₀ := by
      refine Units.ext ?_
      change _ = y₁.toResidueField F π₀
      rw [y₁.toResidueField_eq_residue F π₀ ⟨algebraMap A F π₀,
        y₁.valuation_algebraMap_le_one F π₀⟩ rfl]
      refine (y₁.valuation F).coe_unitPartResidue_eq_residue _ _ ?_
      rw [Valuation.coe_unitPart, h00, neg_zero, zpow_zero, mul_one]
      rfl
    rw [hx, T.residue_bracket _ _ _ (rfl : n + 1 = n + 1) h2 t₀ h00, eū,
      ← T.specialization_apply,
      ← T.unramifiedSpecialization_eq (y₁.valuation F) (y₁.exists_ord_eq_one F) n t₁
        (y₁.ord_unit F π₁ hπ₁) ⟨α, h₁⟩]
  rw [T.unramified_eq_ker _ ū₀ hord₀ (rfl : n + 1 = n + 1), AddMonoidHom.mem_ker] at hr₁
  have hm : (y₁.closedValuation F).ord ((-1 : (y₁.ResidueField F)ˣ) : y₁.ResidueField F) = 0 := by
    rw [Units.val_neg, Units.val_one, Valuation.ord_neg, Valuation.ord_one]
  have em : (y₁.closedValuation F).unitPartResidue ū₀ hord₀ (-1) = -1 := by
    rw [Valuation.unitPartResidue_neg, map_one]
  rw [ex, map_neg, neg_eq_zero, T.residue_act _ _ _ _ (-1) hm, em] at hr₁
  have h4 := congrArg (T.act (-1)) hr₁
  rw [T.act_neg_one_act_neg_one, map_zero] at h4
  rw [T.unramifiedSpecialization_eq (y₁.closedValuation F) _ n ū₀ hord₀]
  exact h4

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

set_option backward.isDefEq.respectTransparency.types false in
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

set_option backward.isDefEq.respectTransparency.types false in
/-- **(A4) (ii) for a ring that contains its residue field** (with Lemma 1.47): the value at the
closed point does not depend on the divisor. -/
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
  let S := T.specializationTheory n h₁ h₂
  -- transversal divisors
  have key : ∀ (y y' : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
      [IsDiscreteValuationRing (A ⧸ y'.asIdeal)] {π π' : A} (_ : y.asIdeal = Ideal.span {π})
      (_ : y'.asIdeal = Ideal.span {π'}) (_ : Ideal.span {π, π'} = maximalIdeal A),
      T.closedValue A F n h₁ h₂ y (hm y) α = T.closedValue A F n h₁ h₂ y' (hm y') α := by
    intro y y' _ _ π π' hπ hπ' htr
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
    have hmem : ∀ (z : HeightOnePoint A), β.1 ∈ T.unramified (z.valuation F) n := fun z ↦
      ((T.unramifiedTheory n).mem_unramifiedOn_iff _).1 β.2 z
    -- the value along `z` vanishes exactly when `s_z (s_z β)` does
    have hiff : ∀ (z : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ z.asIdeal)],
        T.closedValue A F n h₁ h₂ z (hm z) β = 0 ↔
          S.specializeClosed A F z ⟨S.specializeAt A F z β, hm z β⟩ = 0 := fun z _ ↦
      map_eq_zero_iff (T.map (z.closedResidueEquiv F).symm.toRingHom n)
        (T.map_injective_of_bijective _ (z.closedResidueEquiv F).symm.bijective n)
    have h0 : T.closedValue A F n h₁ h₂ y (hm y) β = 0 := by
      rw [hβdef, map_sub, hconst y, ha, sub_self]
    have h1 : T.closedValue A F n h₁ h₂ y' (hm y') β = 0 :=
      (hiff y').2 (T.closedSpecialization_eq_zero hB hdim y y' hπ hπ' htr β.1 β.2 (hmem y)
        (hmem y') (hm y β) (hm y' β) ((hiff y).1 h0))
    rw [hβdef, map_sub, hconst y', sub_eq_zero] at h1
    exact h1.symm
  -- two arbitrary divisors, through a third one
  obtain ⟨π₀, -, hπ₀⟩ := y₀.exists_prime_asIdeal_eq_span
  obtain ⟨π₁, -, hπ₁⟩ := y₁.exists_prime_asIdeal_eq_span
  obtain ⟨c, hc₀, hc₁⟩ := exists_common_transversal y₀ y₁ hπ₀ hπ₁
  obtain ⟨y₂, hy₂, _⟩ := exists_heightOnePoint_of_transversal hdim hc₀
  exact (key y₀ y₂ hπ₀ hy₂ hc₀).trans (key y₁ y₂ hπ₁ hy₂ hc₁).symm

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
  have hα' : S.map φ α.1 ∈ S.unramifiedOn C.ring F' :=
    S.toUnramifiedTheory.map_mem_unramifiedOn_of_flat φ hφ α.2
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
    -- the valuation of `y'` extends that of `y`, with ramification index one
    have hval : (y'.valuation F').comap φ = y.valuation F := by
      refine y.eq_valuation F _ (fun b ↦ ?_) (fun b ↦ ?_) (y.unit F π hπ) ?_
      · rw [Valuation.comap_apply, hφ]
        exact y'.valuation_algebraMap_le_one F' _
      · rw [Valuation.comap_apply, hφ, y'.valuation_algebraMap_lt_one_iff, hcomap]
      · change (y'.valuation F').ord (φ (algebraMap A F π)) = 1
        rw [hφ]
        exact y'.ord_algebraMap_generator F' hy'
    let : Algebra F F' := φ.toAlgebra
    have : (y.valuation F).HasExtension (y'.valuation F') := by
      refine ⟨?_⟩
      rw [show (y'.valuation F').comap (algebraMap F F') = y.valuation F from hval]
      exact Valuation.IsEquiv.refl
    let κ := algebraMap (y.ResidueField F) (y'.ResidueField F')
    have hκ : ∀ b : A, κ (y.toResidueField F b) =
        y'.toResidueField F' (algebraMap A C.ring b) := fun b ↦ by
      let x : (y.valuation F).valuationSubring :=
        ⟨algebraMap A F b, y.valuation_algebraMap_le_one F b⟩
      rw [y.toResidueField_eq_residue F b x rfl]
      refine (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (vK := y.valuation F) (vL := y'.valuation F') x).trans ?_
      exact (y'.toResidueField_eq_residue F' _ _ (hφ b)).symm
    have e₁ : S.specializeAt C.ring F' y' α' = S.map κ (S.specializeAt A F y α) :=
      S.specialization_map (y.valuation F) (y'.valuation F') (y.exists_ord_eq_one F)
        (y'.exists_ord_eq_one F') ⟨α.1, (S.mem_unramifiedOn_iff _).1 α.2 y⟩
    -- the same for the closed points of the two divisors
    have hle : ∀ b : A, Ideal.Quotient.mk y'.asIdeal (algebraMap A C.ring b) ∈
        maximalIdeal (C.ring ⧸ y'.asIdeal) ↔
          Ideal.Quotient.mk y.asIdeal b ∈ maximalIdeal (A ⧸ y.asIdeal) := fun b ↦ by
      have hA : IsLocalHom (Ideal.Quotient.mk y.asIdeal) :=
        Ideal.Quotient.mk_surjective.isLocalHom _
      have hC : IsLocalHom (Ideal.Quotient.mk y'.asIdeal) :=
        Ideal.Quotient.mk_surjective.isLocalHom _
      rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
        isUnit_map_iff, isUnit_map_iff, isUnit_map_iff]
    have hclosed : (y'.closedValuation F').comap κ = y.closedValuation F := by
      let yc := HeightOnePoint.closed (A ⧸ y.asIdeal)
      let yc' := HeightOnePoint.closed (C.ring ⧸ y'.asIdeal)
      have hb : ∀ b : A, κ (algebraMap (A ⧸ y.asIdeal) (y.ResidueField F)
          (Ideal.Quotient.mk y.asIdeal b)) =
            algebraMap (C.ring ⧸ y'.asIdeal) (y'.ResidueField F')
              (Ideal.Quotient.mk y'.asIdeal (algebraMap A C.ring b)) := hκ
      have hgen : yc.asIdeal = Ideal.span {Ideal.Quotient.mk y.asIdeal a} :=
        asIdeal_closed_quotient y hπ ha
      have hgen' : yc'.asIdeal =
          Ideal.span {Ideal.Quotient.mk y'.asIdeal (algebraMap A C.ring a)} :=
        asIdeal_closed_quotient y' hy' (by rwa [Set.pair_comm])
      refine yc.eq_valuation (y.ResidueField F) _ (fun z ↦ ?_) (fun z ↦ ?_)
        (yc.unit (y.ResidueField F) _ hgen) ?_
      · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Valuation.comap_apply, hb]
        exact yc'.valuation_algebraMap_le_one (y'.ResidueField F') _
      · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Valuation.comap_apply, hb]
        refine (yc'.valuation_algebraMap_lt_one_iff (y'.ResidueField F') _).trans ?_
        exact hle b
      · change (y'.closedValuation F').ord (κ (algebraMap (A ⧸ y.asIdeal) (y.ResidueField F)
          (Ideal.Quotient.mk y.asIdeal a))) = 1
        rw [hb]
        exact yc'.ord_algebraMap_generator (y'.ResidueField F') hgen'
    have : (y.closedValuation F).HasExtension (y'.closedValuation F') := by
      refine ⟨?_⟩
      rw [show (y'.closedValuation F').comap (algebraMap (y.ResidueField F)
        (y'.ResidueField F')) = y.closedValuation F from hclosed]
      exact Valuation.IsEquiv.refl
    let κc := algebraMap (ResidueField (y.closedValuation F).valuationSubring)
      (ResidueField (y'.closedValuation F').valuationSubring)
    have hκc : ∀ b : A, y'.closedResidueEquiv F' (e (IsLocalRing.residue A b)) =
        κc (y.closedResidueEquiv F (IsLocalRing.residue A b)) := fun b ↦ by
      let x : (y.closedValuation F).valuationSubring :=
        ⟨_, (HeightOnePoint.closed (A ⧸ y.asIdeal)).valuation_algebraMap_le_one
          (y.ResidueField F) (Ideal.Quotient.mk y.asIdeal b)⟩
      have h1 : y.closedResidueEquiv F (IsLocalRing.residue A b) = IsLocalRing.residue _ x :=
        (HeightOnePoint.closed (A ⧸ y.asIdeal)).toResidueField_eq_residue (y.ResidueField F)
          (Ideal.Quotient.mk y.asIdeal b) x rfl
      rw [h1]
      refine Eq.trans ?_ (Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap
        (vK := y.closedValuation F) (vL := y'.closedValuation F') x).symm
      exact (HeightOnePoint.closed (C.ring ⧸ y'.asIdeal)).toResidueField_eq_residue
        (y'.ResidueField F') (Ideal.Quotient.mk y'.asIdeal (algebraMap A C.ring b)) _ (hκ b)
    have e₂ : S.specializeClosed C.ring F' y' ⟨S.specializeAt C.ring F' y' α', hmem hB' y' α'⟩ =
        S.map κc (S.specializeClosed A F y ⟨S.specializeAt A F y α, hmem hB y α⟩) := by
      have h : S.map κ (S.specializeAt A F y α) ∈ S.unramified (y'.closedValuation F') :=
        e₁ ▸ hmem hB' y' α'
      refine Eq.trans (congrArg _ (Subtype.ext e₁ :
        (⟨S.specializeAt C.ring F' y' α', hmem hB' y' α'⟩ :
          S.unramified (y'.closedValuation F')) = ⟨_, h⟩)) ?_
      exact S.specialization_map (y.closedValuation F) (y'.closedValuation F')
        ((HeightOnePoint.closed (A ⧸ y.asIdeal)).exists_ord_eq_one (y.ResidueField F))
        ((HeightOnePoint.closed (C.ring ⧸ y'.asIdeal)).exists_ord_eq_one (y'.ResidueField F'))
        ⟨S.specializeAt A F y α, hmem hB y α⟩
    change S.map (y'.closedResidueEquiv F').symm.toRingHom
        (S.specializeClosed C.ring F' y' ⟨S.specializeAt C.ring F' y' α', hmem hB' y' α'⟩) =
      S.map e (S.map (y.closedResidueEquiv F).symm.toRingHom
        (S.specializeClosed A F y ⟨S.specializeAt A F y α, hmem hB y α⟩))
    rw [e₂, S.toUnramifiedTheory.map_map, S.toUnramifiedTheory.map_map]
    refine congrArg (fun g ↦ S.map g _) (RingHom.ext fun w ↦ ?_)
    obtain ⟨r, rfl⟩ := (y.closedResidueEquiv F).surjective w
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective r
    change (y'.closedResidueEquiv F').symm (κc (y.closedResidueEquiv F (IsLocalRing.residue A b))) =
      e ((y.closedResidueEquiv F).symm (y.closedResidueEquiv F (IsLocalRing.residue A b)))
    rw [(y.closedResidueEquiv F).symm_apply_apply, ← hκc,
      (y'.closedResidueEquiv F').symm_apply_apply]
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
  have : IsDomain A := TauCeti.IsRegularLocalRing.isDomain
  have : Algebra.EssFiniteType k₀ (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k₀ A (ResidueField A))
      IsLocalRing.residue_surjective
  have := isSeparablyGenerated_of_formallySmooth k₀ (ResidueField A)
  obtain ⟨C⟩ := nonempty_coefficientExtension k₀ A
  have := C.isRegularLocalRing
  have : IsDomain C.ring := TauCeti.IsRegularLocalRing.isDomain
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
