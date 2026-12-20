import AtlasOfSpheres.Theory.Morel.MorelLocalComplex

/-!
# Morel's unramified datum with specializations

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Definition 1.9 (*`𝔸¹`-algebraic topology over a field*, manuscript, pp. 24–25): the datum
(D3), the specialization maps, and the axioms (A3) and (A4).

* `SpecializationTheory`: an `UnramifiedTheory` with (D3) and (A3). It does not know a base
  field. Every map is a homomorphism of abelian groups (Remark 1.14).
* `SpecializationTheory.specializeTo`: the specialization with values in a field `K`, along a local
  homomorphism `𝒪_v → K`; (A3) in this form.
* `SpecializationTheory.evalAt`: the value of a class of `M(A)` along a homomorphism `A → K` to a
  field whose kernel is a point of codimension one. One naturality theorem, `evalAt_map`, gives the
  compatibility of specializations with every change of rings; `closedValue_natural` is that of
  two specializations in a row.
* `SpecializationTheory.A4At A F`: (A4) (i) and (ii) for one local ring `A` with fraction field
  `F`, in the ring form of `MorelLocalComplex.lean`.
* `SpecializationTheory.A4 k`: `A4At` for every regular local ring of dimension two that is
  essentially smooth over `k` and has a residue field separable over `k`.
* `UnramifiedDatum k`: a `SpecializationTheory` with `A4 k`, Morel's unramified `F_k`-datum.
* `ResidueTheory.unramifiedSpecialization` (Lemma 1.37) and `ResidueTheory.specializationTheory`:
  (D3) for a `ResidueTheory`, with (A3) as the hypotheses `SpecializationCommutes` and
  `SpecializationOfConstants` (Morel's Lemma 1.38, not proved here).

**Where this differs from the manuscript.**

* The data are on all fields of a universe, not only on those of finite type over `k`, and the
  valuations are all those with values in `ℤ` that take the value one as an order.
* (A4) is asked for a ring `A`, not for Morel's local schemes of `Sm'_k`, and only when the
  residue field of `A` is separable over `k` (always, for perfect `k`); Morel's condition
  `ȳ₀ ∈ Sm'_k` is that `A ⧸ p₀` is a discrete valuation ring.

## Generality

`SpecializationTheory` and `specializeTo` are for any `UnramifiedTheory` with (D3), over fields of
one universe, with no base field. `A4` and `UnramifiedDatum` fix a field `k`, and `A4At` a regular
local ring of dimension two over it. `ResidueTheory.specializationTheory` gives the datum for
any theory with residues; the atlas uses it for Milnor and Milnor–Witt K-theory.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: Definition 1.9, pp. 24–25; Remark 1.14;
Lemmas 1.37 and 1.38 (the latter not proved here). The formulation with rings is ours.
-/

universe u

open TauCeti IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### The datum (D3) and the axiom (A3) -/

/-- **A theory of unramified classes with specializations**: Morel's data (D1) to (D3) with the
axioms (A1) and (A2) as far as `UnramifiedTheory` has them, and (A3) (Definition 1.9). -/
structure SpecializationTheory : Type (u + 1) extends UnramifiedTheory.{u} where
  /-- (D3): the specialization `s_v : M(𝒪_v) → M(κ(v))` of a discrete valuation. -/
  specialization : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰),
    (∃ t : Fˣ, v.ord (t : F) = 1) →
      (unramified v →+ obj (ResidueField v.valuationSubring))
  /-- (A3) (i): specialization commutes with an extension of discrete valuations, whatever the
  ramification index. -/
  specialization_map : ∀ {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
    (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (hv : ∃ t : Fˣ, v.ord (t : F) = 1)
    (hw : ∃ t : Eˣ, w.ord (t : E) = 1) (α : unramified v),
    specialization w hw ⟨map (algebraMap F E) α.val,
        map_mem v w hv.choose hv.choose_spec α.property⟩ =
      map (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring))
        (specialization v hv α)
  /-- (A3) (ii): on the classes of a field `E` inside the valuation ring the specialization is the
  map of the fields `E → κ(v)`. -/
  specialization_map_of_trivial : ∀ {E F : Type u} [Field E] [Field F] (v : Valuation F ℤᵐ⁰)
    (hv : ∃ t : Fˣ, v.ord (t : F) = 1) (ψ : E →+* v.valuationSubring) (x : obj E),
    specialization v hv ⟨map (v.valuationSubring.subtype.comp ψ) x,
        map_mem_of_ord_eq_zero _ v
          (fun a ↦ Valuation.ord_eq_zero_of_forall_le_one v (v.valuationSubring.subtype.comp ψ)
            (fun r ↦ (ψ r).property) a) x⟩ =
      map ((IsLocalRing.residue v.valuationSubring).comp ψ) x

namespace SpecializationTheory

variable (S : SpecializationTheory.{u})

/-! ### Specialization with values in a field -/

section SpecializeTo

variable {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (hv : ∃ t : Fˣ, v.ord (t : F) = 1)
  {K : Type u} [Field K] (ρ : v.valuationSubring →+* K) [IsLocalHom ρ]

/-- **The specialization with values in `K`**, along a local homomorphism `ρ : 𝒪_v → K`. -/
def specializeTo : S.unramified v →+ S.obj K :=
  (S.map (ResidueField.lift ρ)).comp (S.specialization v hv)

/-- The specialization with values in `K` is the specialization followed by `M` of the induced map
`κ → K`. -/
theorem specializeTo_apply (α : S.unramified v) :
    S.specializeTo v hv ρ α = S.map (ResidueField.lift ρ) (S.specialization v hv α) :=
  rfl

/-- Specialization along the residue map is the specialization. -/
theorem specializeTo_residue (α : S.unramified v) :
    S.specializeTo v hv (IsLocalRing.residue v.valuationSubring) α = S.specialization v hv α := by
  have e : ResidueField.lift (IsLocalRing.residue v.valuationSubring) = RingHom.id _ :=
    RingHom.ext fun r ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      rfl
  rw [specializeTo_apply, e, S.toUnramifiedTheory.map_id_apply]

/-- **(A3) (i)** for specializations with values in fields. -/
theorem specializeTo_map_algebraMap {E : Type u} [Field E] [Algebra F E] (w : Valuation E ℤᵐ⁰)
    [v.HasExtension w] (hw : ∃ t : Eˣ, w.ord (t : E) = 1) {L : Type u} [Field L]
    (ρ' : w.valuationSubring →+* L) [IsLocalHom ρ'] (j : K →+* L)
    (h : ∀ (x : v.valuationSubring) (y : w.valuationSubring),
      (y : E) = algebraMap F E x → ρ' y = j (ρ x))
    (α : S.unramified v) (hα : S.map (algebraMap F E) α.val ∈ S.unramified w) :
    S.specializeTo w hw ρ' ⟨S.map (algebraMap F E) α.val, hα⟩ =
      S.map j (S.specializeTo v hv ρ α) := by
  rw [specializeTo_apply, specializeTo_apply, S.specialization_map v w hv hw α,
    S.toUnramifiedTheory.map_map, S.toUnramifiedTheory.map_map]
  refine congrArg (fun φ ↦ S.map φ (S.specialization v hv α)) (RingHom.ext fun r ↦ ?_)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  rw [RingHom.comp_apply, RingHom.comp_apply,
    Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap]
  exact h x _ rfl

/-- **(A3) (ii)** for specializations with values in fields. -/
theorem specializeTo_map_of_trivial {E : Type u} [Field E] (ψ : E →+* v.valuationSubring)
    (x : S.obj E) (hx : S.map (v.valuationSubring.subtype.comp ψ) x ∈ S.unramified v) :
    S.specializeTo v hv ρ ⟨S.map (v.valuationSubring.subtype.comp ψ) x, hx⟩ =
      S.map (ρ.comp ψ) x := by
  rw [specializeTo_apply, S.specialization_map_of_trivial v hv ψ x,
    S.toUnramifiedTheory.map_map]
  exact congrArg (fun φ ↦ S.map φ x) (RingHom.ext fun _ ↦ rfl)

omit [IsLocalHom ρ] in
/-- The specialization depends only on the valuation and on the reduction map. -/
theorem specializeTo_congr (v' : Valuation F ℤᵐ⁰) (e : v = v')
    (hv' : ∃ t : Fˣ, v'.ord (t : F) = 1) (ρ' : v'.valuationSubring →+* K) [IsLocalHom ρ]
    [IsLocalHom ρ']
    (h : ∀ (x : v.valuationSubring) (y : v'.valuationSubring), (x : F) = y → ρ x = ρ' y)
    (α : S.unramified v) (hα : α.val ∈ S.unramified v') :
    S.specializeTo v hv ρ α = S.specializeTo v' hv' ρ' ⟨α.val, hα⟩ := by
  subst e
  obtain rfl : ρ = ρ' := RingHom.ext fun x ↦ h x x rfl
  rfl

end SpecializeTo

/-! ### The axiom (A4) -/

section A4

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F]

/-- `s_{y₀} : M(A) → M(κ(y₀))`, the specialization at a point of codimension one. -/
def specializeAt (y : HeightOnePoint A) : S.unramifiedOn A F →+ S.obj (y.ResidueField F) :=
  (S.specialization (y.valuation F) (y.exists_ord_eq_one F)).comp
    (AddSubgroup.inclusion fun _ hx ↦ (S.mem_unramifiedOn_iff _).1 hx y)

/-- `s_z : M(O_{y₀,z}) → M(κ)`, the specialization at the closed point of the divisor of `y₀`. -/
def specializeClosed (y₀ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] :
    S.unramified (y₀.closedValuation F) →+
      S.obj (ResidueField (y₀.closedValuation F).valuationSubring) :=
  S.specialization (y₀.closedValuation F)
    ((HeightOnePoint.closed (A ⧸ y₀.asIdeal)).exists_ord_eq_one (y₀.ResidueField F))

/-- **The axiom (A4) for one local ring** (p. 25), meant for `A` regular of dimension two.

* (i): for a point `y₀` whose divisor `A ⧸ p₀` is a discrete valuation ring, `s_{y₀}` maps
  `M(A)` into `M(O_{y₀,z})`.
* (ii): the composite `M(A) → M(O_{y₀,z}) → M(κ)`, to the residue field of `A`, does not depend
  on `y₀`. -/
structure A4At : Prop where
  mem : ∀ (y₀ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)]
    (α : S.unramifiedOn A F), S.specializeAt A F y₀ α ∈ S.unramified (y₀.closedValuation F)
  eq : ∀ (y₀ y₁ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)]
    [IsDiscreteValuationRing (A ⧸ y₁.asIdeal)] (α : S.unramifiedOn A F)
    (h₀ : S.specializeAt A F y₀ α ∈ S.unramified (y₀.closedValuation F))
    (h₁ : S.specializeAt A F y₁ α ∈ S.unramified (y₁.closedValuation F)),
    S.map (y₀.closedResidueEquiv F).symm.toRingHom
        (S.specializeClosed A F y₀ ⟨S.specializeAt A F y₀ α, h₀⟩) =
      S.map (y₁.closedResidueEquiv F).symm.toRingHom
        (S.specializeClosed A F y₁ ⟨S.specializeAt A F y₁ α, h₁⟩)

end A4

/-! ### The value of a class along a homomorphism to a field -/

section EvalAt

variable {A : Type u} [CommRing A] [IsDomain A] (y : HeightOnePoint A) (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K] (χ : A →+* K)
  (hχ : RingHom.ker χ = y.asIdeal)

/-- **The value of a class of `M(A)` along `χ : A → K`**, a homomorphism to a field with kernel the
prime of `y`: the specialization at `y`, read in `K`. -/
def evalAt : S.unramifiedOn A F →+ S.obj K :=
  (S.specializeTo (y.valuation F) (y.exists_ord_eq_one F) (y.reduction F χ hχ)).comp
    (AddSubgroup.inclusion fun _ hx ↦ (S.mem_unramifiedOn_iff _).1 hx y)

/-- **The value is natural** ((A3) (i)), for a homomorphism of rings `e : A → B` with compatible
maps of the fraction fields and of the fields of values. -/
theorem evalAt_map {B E L : Type u} [CommRing B] [IsDomain B] [Field E] [Algebra B E]
    [IsFractionRing B E] [Field L] (z : HeightOnePoint B) (χ' : B →+* L)
    (hχ' : RingHom.ker χ' = z.asIdeal) (e : A →+* B) (ε : F →+* E)
    (hε : ∀ a, ε (algebraMap A F a) = algebraMap B E (e a)) (j : K →+* L)
    (hj : ∀ a, χ' (e a) = j (χ a)) (α : S.unramifiedOn A F) (β : S.unramifiedOn B E)
    (hβ : β.val = S.map ε α.val) :
    S.evalAt z E χ' hχ' β = S.map j (S.evalAt y F χ hχ α) := by
  let := ε.toAlgebra
  have hc : z.asIdeal.comap e = y.asIdeal := by
    ext a
    rw [Ideal.mem_comap, ← hχ', ← hχ, RingHom.mem_ker, RingHom.mem_ker, hj,
      map_eq_zero_iff _ j.injective]
  have := y.hasExtension F z e hε hc
  have hβ' : S.map (algebraMap F E) α.val ∈ S.unramified (z.valuation E) :=
    (show β.val = S.map (algebraMap F E) α.val from hβ) ▸ (S.mem_unramifiedOn_iff _).1 β.property z
  have h : (z.reduction E χ' hχ').comp (algebraMap (y.valuation F).valuationSubring
      (z.valuation E).valuationSubring) = j.comp (y.reduction F χ hχ) := by
    refine IsLocalization.ringHom_ext y.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      y.reduction_algebraMap, ← hj, ← z.reduction_algebraMap E χ' hχ']
    exact congrArg _ (Subtype.ext (hε a))
  refine Eq.trans ?_ (S.specializeTo_map_algebraMap (y.valuation F)
    (y.exists_ord_eq_one F) (y.reduction F χ hχ) (z.valuation E) (z.exists_ord_eq_one E)
    (z.reduction E χ' hχ') j (fun x w hxw ↦ ?_)
    ⟨α.val, (S.mem_unramifiedOn_iff _).1 α.property y⟩ hβ')
  · exact congrArg (S.specializeTo (z.valuation E) _ (z.reduction E χ' hχ')) (Subtype.ext hβ)
  · rw [← RingHom.comp_apply, ← h]
    exact congrArg _ (Subtype.ext hxw)

/-- The value along `A → K → L` is the value along `A → K`, mapped to `L`. -/
theorem map_evalAt {L : Type u} [Field L] (j : K →+* L)
    (h : RingHom.ker (j.comp χ) = y.asIdeal) (α : S.unramifiedOn A F) :
    S.map j (S.evalAt y F χ hχ α) = S.evalAt y F (j.comp χ) h α :=
  (S.evalAt_map y F χ hχ y _ h (RingHom.id A) (RingHom.id F) (fun _ ↦ rfl) j (fun _ ↦ rfl) α α
    (S.toUnramifiedTheory.map_id_apply _).symm).symm

/-- The value of a class that comes from a field inside `A` ((A3) (ii)). -/
theorem evalAt_map_of_trivial {F₀ : Type u} [Field F₀] (ψ : F₀ →+* A) (x : S.obj F₀)
    (α : S.unramifiedOn A F) (hα : α.val = S.map ((algebraMap A F).comp ψ) x) :
    S.evalAt y F χ hχ α = S.map (χ.comp ψ) x := by
  let ψ' : F₀ →+* (y.valuation F).valuationSubring := (algebraMap A _).comp ψ
  have hmem : S.map ((y.valuation F).valuationSubring.subtype.comp ψ') x ∈
      S.unramified (y.valuation F) :=
    hα ▸ (S.mem_unramifiedOn_iff _).1 α.property y
  change S.specializeTo _ _ _ _ = _
  refine (congrArg _ (Subtype.ext hα)).trans ((S.specializeTo_map_of_trivial (y.valuation F)
    (y.exists_ord_eq_one F) (y.reduction F χ hχ) ψ' x hmem).trans ?_)
  exact congrArg (fun φ ↦ S.map φ x) (RingHom.ext fun a ↦ y.reduction_algebraMap F χ hχ (ψ a))

end EvalAt

section

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] (F : Type u) [Field F]
  [Algebra A F] [IsFractionRing A F]

omit [IsLocalRing A] in
/-- The specialization at `y` is the value along `A → κ(y)`. -/
theorem specializeAt_eq_evalAt (y : HeightOnePoint A) (α : S.unramifiedOn A F) :
    S.specializeAt A F y α = S.evalAt y F (y.toResidueField F) (y.ker_toResidueField F) α := by
  simp only [evalAt, y.reduction_toResidueField, AddMonoidHom.comp_apply, S.specializeTo_residue]
  rfl

omit [IsLocalRing A] in
/-- A class of the residue field of a smooth divisor that is unramified at its closed point is
unramified on the divisor. -/
theorem mem_unramifiedOn_quotient (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    {x : S.obj (y.ResidueField F)} (hx : x ∈ S.unramified (y.closedValuation F)) :
    x ∈ S.unramifiedOn (A ⧸ y.asIdeal) (y.ResidueField F) :=
  (S.mem_unramifiedOn_iff _).2 fun z ↦ by
    rw [z.eq_closed]
    exact hx

/-- **The value at the closed point through the divisor `y`**, as a value along
`A ⧸ y → κ(A)`. -/
theorem map_specializeClosed (y : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y.asIdeal)]
    (x : S.unramified (y.closedValuation F)) :
    S.map (y.closedResidueEquiv F).symm.toRingHom (S.specializeClosed A F y x) =
      S.evalAt (HeightOnePoint.closed (A ⧸ y.asIdeal)) (y.ResidueField F) y.quotientResidue
        y.ker_quotientResidue ⟨x.val, S.mem_unramifiedOn_quotient A F y x.property⟩ := by
  have h : ∀ b, (y.closedResidueEquiv F).symm.toRingHom
      ((HeightOnePoint.closed (A ⧸ y.asIdeal)).toResidueField (y.ResidueField F) b) =
        y.quotientResidue b := fun b ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (RingEquiv.symm_apply_eq _).2 rfl
  have := S.evalAt_map (HeightOnePoint.closed (A ⧸ y.asIdeal)) (y.ResidueField F) _
    (HeightOnePoint.ker_toResidueField _ _) _ _ y.ker_quotientResidue (RingHom.id _) (RingHom.id _)
    (fun _ ↦ rfl) (y.closedResidueEquiv F).symm.toRingHom (fun b ↦ (h b).symm)
    ⟨x.val, S.mem_unramifiedOn_quotient A F y x.property⟩ _
    (S.toUnramifiedTheory.map_id_apply _).symm
  rw [this]
  simp only [evalAt, HeightOnePoint.reduction_toResidueField, AddMonoidHom.comp_apply,
    S.specializeTo_residue]
  rfl

/-- **The value at the closed point through a divisor is natural** for local homomorphisms
`φ : A → B`, when the divisor `z` of `B` lies over the divisor `y` of `A`. -/
theorem closedValue_natural {A F B E : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [Field F]
    [Algebra A F] [IsFractionRing A F] [CommRing B] [IsDomain B] [IsLocalRing B] [Field E]
    [Algebra B E] [IsFractionRing B E] (φ : A →+* B) [IsLocalHom φ] (ε : F →+* E)
    (hε : ∀ a, ε (algebraMap A F a) = algebraMap B E (φ a)) (y : HeightOnePoint A)
    (z : HeightOnePoint B) (hyz : z.asIdeal.comap φ = y.asIdeal)
    [IsDiscreteValuationRing (A ⧸ y.asIdeal)] [IsDiscreteValuationRing (B ⧸ z.asIdeal)]
    (α : S.unramifiedOn A F) (β : S.unramifiedOn B E) (hβ : β.val = S.map ε α.val)
    (h : S.specializeAt A F y α ∈ S.unramified (y.closedValuation F))
    (h' : S.specializeAt B E z β ∈ S.unramified (z.closedValuation E)) :
    S.map (z.closedResidueEquiv E).symm.toRingHom
        (S.specializeClosed B E z ⟨S.specializeAt B E z β, h'⟩) =
      S.map (ResidueField.map φ) (S.map (y.closedResidueEquiv F).symm.toRingHom
        (S.specializeClosed A F y ⟨S.specializeAt A F y α, h⟩)) := by
  let q : A ⧸ y.asIdeal →+* B ⧸ z.asIdeal := Ideal.quotientMap _ φ hyz.ge
  have hq : Function.Injective q := Ideal.quotientMap_injective' hyz.le
  let κ : y.ResidueField F →+* z.ResidueField E := IsFractionRing.map hq
  have hκ : ∀ a, κ (algebraMap _ _ a) = algebraMap _ _ (q a) := fun a ↦ IsLocalization.map_eq _ a
  rw [S.map_specializeClosed, S.map_specializeClosed]
  refine S.evalAt_map _ _ _ _ _ _ _ q κ hκ _ (fun a ↦ ?_) _ _ ?_
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  · change S.specializeAt B E z β = S.map κ (S.specializeAt A F y α)
    rw [S.specializeAt_eq_evalAt, S.specializeAt_eq_evalAt]
    exact S.evalAt_map y F _ _ z _ _ φ ε hε κ (fun a ↦ (hκ (Ideal.Quotient.mk _ a)).symm) α β hβ

end

/-- **The axiom (A4) over `k`**: `A4At` for every regular local ring of dimension two that is
essentially smooth over `k` and has a residue field separable over `k`. -/
def A4 (k : Type u) [Field k] : Prop :=
  ∀ (A F : Type u) [CommRing A] [IsRegularLocalRing A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra.FormallySmooth k A] [Field F] [Algebra A F] [IsFractionRing A F],
    ringKrullDim A = 2 → Algebra.FormallySmooth k (IsLocalRing.ResidueField A) → S.A4At A F

end SpecializationTheory

/-- **Morel's unramified `F_k`-datum** (Definition 1.9): the data (D1) to (D3) with the axioms,
(A4) over the base field `k`. -/
structure UnramifiedDatum (k : Type u) [Field k] : Type (u + 1)
    extends SpecializationTheory.{u} where
  a4 : toSpecializationTheory.A4 k

/-! ### The datum of a theory with residues -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

section

variable {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (hv : ∃ t : Fˣ, v.ord (t : F) = 1)
  (n : ℤ)

/-- **(D3) for a theory with residues**: `s_v α = ∂_v^π([π]α)` on the unramified classes
(Lemma 1.37). -/
def unramifiedSpecialization :
    T.unramified v n →+ T.obj (ResidueField v.valuationSubring) n :=
  (T.specialization v hv.choose hv.choose_spec n).comp (T.unramified v n).subtype

/-- The specialization of an unramified class may be computed with any uniformizer `t` of `v`. -/
theorem unramifiedSpecialization_eq (t : Fˣ) (ht : v.ord (t : F) = 1) (α : T.unramified v n) :
    T.unramifiedSpecialization v hv n α = T.specialization v t ht n α :=
  T.specialization_eq_of_mem v t _ ht hv.choose_spec α.property

end

/-- **(A3) (i)** for the degree `n` of a theory with residues (Lemma 1.38); neither proved nor
assumed here. -/
def SpecializationCommutes (n : ℤ) : Prop :=
  ∀ {F E : Type u} [Field F] [Field E] [Algebra F E] (v : Valuation F ℤᵐ⁰)
    (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (hv : ∃ t : Fˣ, v.ord (t : F) = 1)
    (hw : ∃ t : Eˣ, w.ord (t : E) = 1) (α : T.unramified v n)
    (hα : T.map (algebraMap F E) n α.val ∈ T.unramified w n),
    T.unramifiedSpecialization w hw n ⟨T.map (algebraMap F E) n α.val, hα⟩ =
      T.map (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) n
        (T.unramifiedSpecialization v hv n α)

/-- **(A3) (ii)** for the degree `n` of a theory with residues (Lemma 1.38); neither proved nor
assumed here. -/
def SpecializationOfConstants (n : ℤ) : Prop :=
  ∀ {E F : Type u} [Field E] [Field F] (v : Valuation F ℤᵐ⁰)
    (hv : ∃ t : Fˣ, v.ord (t : F) = 1) (ψ : E →+* v.valuationSubring) (x : T.obj E n)
    (hx : T.map (v.valuationSubring.subtype.comp ψ) n x ∈ T.unramified v n),
    T.unramifiedSpecialization v hv n ⟨T.map (v.valuationSubring.subtype.comp ψ) n x, hx⟩ =
      T.map ((IsLocalRing.residue v.valuationSubring).comp ψ) n x

/-- **The degree `n` of a theory with residues as a theory with specializations**, when (A3)
holds. -/
abbrev specializationTheory (n : ℤ) (h₁ : T.SpecializationCommutes n)
    (h₂ : T.SpecializationOfConstants n) : SpecializationTheory.{u} where
  toUnramifiedTheory := T.unramifiedTheory n
  specialization v hv := T.unramifiedSpecialization v hv n
  specialization_map v w _ hv hw α := h₁ v w hv hw α _
  specialization_map_of_trivial v hv ψ x := h₂ v hv ψ x _

end ResidueTheory

end AtlasOfSpheres

end
