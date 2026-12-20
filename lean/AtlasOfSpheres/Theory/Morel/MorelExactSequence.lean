import AtlasOfSpheres.Theory.Morel.MorelDatum

/-!
# Morel's axiom (HA): the exact sequence of `F(T)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's axiom (HA) (*`𝔸¹`-algebraic topology over a field*, manuscript, p. 49) for a
`ResidueTheory` `M`: for every field `F` the sequence
`0 → M_n(F) → M_n(F(T)) → ⊕_P M_{n-1}(F[T]/P) → 0` is exact, `P` over the monic irreducible
polynomials, and `∂_{(T)}([T]α) = α`.

This file only **states** it, as the property `ResidueTheory.HA`; it is neither proved nor assumed
here. The residue field of the `P`-adic valuation stands for `F[T]/P`. That the composite of the
two maps is zero is not part of the statement: it holds in every `ResidueTheory`
(`residue_map_eq_zero_of_trivial`). That the residues of a class vanish for all but finitely many
`P` is (B1). That `M_n(F) → M_n(F(T))` is injective is not part of it either: it follows from the
last formula (`ResidueTheory.HA.injective`).

## Generality

`HA` is a property of any `ResidueTheory`. The lemmas on the `T`-adic valuation of `F(T)`, and on
the valuation of a monic irreducible polynomial, hold over any field `F`.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: axiom (HA), p. 49.
-/

universe u

open TauCeti Polynomial

open scoped WithZero

noncomputable section

namespace AtlasOfSpheres

/-- A monic irreducible polynomial: a closed point of the affine line. -/
abbrev MonicIrreducible (F : Type*) [Field F] : Type _ :=
  {P : F[X] // P.Monic ∧ Irreducible P}

namespace MonicIrreducible

variable {F : Type*} [Field F] (P : MonicIrreducible F)

/-- The maximal ideal of `F[T]` of a monic irreducible polynomial. -/
def heightOneSpectrum : IsDedekindDomain.HeightOneSpectrum F[X] where
  asIdeal := Ideal.span {(P : F[X])}
  isPrime := (Ideal.span_singleton_prime P.property.2.ne_zero).2 P.property.2.prime
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact P.property.2.ne_zero

/-- The `P`-adic valuation of `F(T)`. -/
def valuation : Valuation (RatFunc F) ℤᵐ⁰ := P.heightOneSpectrum.valuation (RatFunc F)

/-- `P` as a unit of `F(T)`. -/
def unit : (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) P)
    (RatFunc.algebraMap_ne_zero P.property.2.ne_zero)

/-- `P` has order one for its valuation. -/
theorem ord_unit : P.valuation.ord (P.unit : RatFunc F) = 1 := by
  change P.valuation.ord (algebraMap F[X] (RatFunc F) P) = 1
  rw [Valuation.ord_def, valuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton P.heightOneSpectrum
      P.property.2.ne_zero rfl, WithZero.log_exp, neg_neg]

end MonicIrreducible

/-- The constants of `F(T)` in the residue field of a valuation on which they are integral. -/
def constantResidue {F : Type*} [Field F] (v : Valuation (RatFunc F) ℤᵐ⁰)
    (h : ∀ c : F, v (RatFunc.C c) ≤ 1) : F →+* IsLocalRing.ResidueField v.valuationSubring :=
  (IsLocalRing.residue v.valuationSubring).comp
    ((RatFunc.C : F →+* RatFunc F).codRestrict v.valuationSubring.toSubring h)

/-- The constants are integral for the `T`-adic valuation. -/
theorem tAdic_C_le_one {F : Type*} [Field F] (c : F) : tAdic F (RatFunc.C c) ≤ 1 :=
  (tAdic F).map_le_one_of_forall_ord_eq_zero RatFunc.C (ord_tAdic_C F) c

/-- The constants `F` map onto the residue field of the `T`-adic valuation of `F(T)`. -/
theorem constantResidue_tAdic_surjective {F : Type*} [Field F] :
    Function.Surjective (constantResidue (tAdic F) tAdic_C_le_one) := fun y ↦ by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, z, hz, e⟩ := exists_residue_eq_residue_C x
  refine ⟨c, ?_⟩
  rw [e]
  exact congrArg _ (Subtype.ext hz.symm)

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- **Morel's axiom (HA)**: Milnor's exact sequence for `F(T)`, for every field `F`. The
injectivity of `M_n(F) → M_n(F(T))` follows from (HA) (ii) and is the theorem `HA.injective`. -/
structure HA : Prop where
  /-- A class with no residue at any monic irreducible polynomial comes from `F`. -/
  exact : ∀ (F : Type u) [Field F] {m n : ℤ} (h : m + 1 = n) (x : T.obj (RatFunc F) n),
    (∀ P : MonicIrreducible F, T.residue P.valuation P.unit P.ord_unit h x = 0) →
    x ∈ Set.range (T.map RatFunc.C n : T.obj F n →+ T.obj (RatFunc F) n)
  /-- Every finite family of residues occurs. -/
  surjective : ∀ (F : Type u) [Field F] {m n : ℤ} (h : m + 1 = n)
    (y : (P : MonicIrreducible F) →
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m),
    {P | y P ≠ 0}.Finite → ∃ x : T.obj (RatFunc F) n,
      ∀ P : MonicIrreducible F, T.residue P.valuation P.unit P.ord_unit h x = y P
  /-- (HA) (ii): `∂_{(T)}([T]α) = α`. -/
  residue_bracket_X : ∀ (F : Type u) [Field F] {m n : ℤ} (h : m + 1 = n) (α : T.obj F m),
    T.residue (tAdic F) (tUnit F) (ord_tAdic_X F) h
      (T.bracket h (tUnit F) (T.map RatFunc.C m α)) =
    T.map (constantResidue (tAdic F) tAdic_C_le_one) m α

open Classical in
/-- A class with a given residue at one point and none elsewhere. -/
theorem exists_residue_single {F : Type u} [Field F] {m n : ℤ} (hHA : T.HA)
    (h₁ : m + 1 = n) (Pm : MonicIrreducible F)
    (y : T.obj (IsLocalRing.ResidueField Pm.valuation.valuationSubring) m) :
    ∃ x : T.obj (RatFunc F) n, T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ x = y ∧
      ∀ P' : MonicIrreducible F, P' ≠ Pm →
        T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0 := by
  obtain ⟨x, hx⟩ := hHA.surjective F h₁ (Pi.single (M := fun P : MonicIrreducible F ↦
      T.obj (IsLocalRing.ResidueField P.valuation.valuationSubring) m) Pm y)
    ((Set.finite_singleton Pm).subset fun P hP ↦ by
      by_contra h
      exact hP (Pi.single_eq_of_ne h _))
  exact ⟨x, (hx Pm).trans (Pi.single_eq_same _ _),
    fun P hP ↦ (hx P).trans (Pi.single_eq_of_ne hP _)⟩

variable {T} in
/-- The sequence of (HA) is exact at the left end: `M_n(F) → M_n(F(T))` is injective. -/
theorem HA.injective (hHA : T.HA) (F : Type u) [Field F] (n : ℤ) :
    Function.Injective (T.map RatFunc.C n : T.obj F n →+ T.obj (RatFunc F) n) := fun x y h ↦ by
  set e := RingEquiv.ofBijective (constantResidue (tAdic F) tAdic_C_le_one)
    ⟨(constantResidue (tAdic F) tAdic_C_le_one).injective, constantResidue_tAdic_surjective⟩
  have key := hHA.residue_bracket_X F rfl x
  rw [h, hHA.residue_bracket_X F rfl y] at key
  have hinv : e.symm.toRingHom.comp (constantResidue (tAdic F) tAdic_C_le_one) = RingHom.id F :=
    RingHom.ext fun c ↦ e.symm_apply_apply c
  have := congrArg (T.map e.symm.toRingHom n) key
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← T.map_comp, hinv, T.map_id] at this
  exact this.symm

end ResidueTheory

end AtlasOfSpheres

end
