import AtlasOfSpheres.Theory.Morel.MorelSymbolTheories
import AtlasOfSpheres.ForTauCeti.RingTheory.RegularLocalRing.EtaleCoordinates
import AtlasOfSpheres.Theory.Morel.MorelTheorem146
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# The power series model of a divisor, and (B5) over every field

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`A` is a regular local ring of dimension two, essentially of finite type over a field `k` with a
separably generated residue field `κ`, and `π, y` is a regular system of parameters. After the
étale extension `A → A'` which adds a copy of `κ`
(`ForTauCeti/RingTheory/RegularLocalRing/EtaleCoordinates.lean`), the coordinates
`κ[T₁, T₂]_(T) → A'` are essentially étale, so `A'` maps to `κ⟦t⟧⟦X⟧` by `T₁ ↦ X`,
`T₂ ↦ t + X ^ N` (`exists_lift_shearMap`). No structure theorem for the completion is needed:

* the map is injective, as `A'` is quasi-finite over `κ[T₁, T₂]_(T)`, where it is injective;
* for a given `a ≠ 0` and `N` large, `a` does not vanish mod `t`, for the same reason.

The result is a `TransversalModel`, so (B5) holds for both K-theories over every field
(`milnorWittResidueTheory_B5`, `milnorResidueTheory_B5`). The arrangement is mine; Morel proves
(B5) with Gabber's presentation lemma.

## Generality

The coordinate maps `shearHom` and the power series model are about any field `κ`. The input is a
regular local ring `A` of dimension two, essentially of finite type over a field `k`, with a
separably generated residue field; the two K-theories enter only through `TransversalModel` and
its consequence (B5).

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: (B5), p. 55, proved there by Gabber's
presentation lemma; not read for this file, so without a locator. The power series route is ours.
-/

universe u

open TauCeti IsLocalRing Polynomial

open scoped WithZero PowerSeries


noncomputable section

namespace AtlasOfSpheres

/-! ### The two coordinate maps to power series -/

section Series

variable (κ : Type u) [Field κ]

/-- The substitution `T₂ ↦ T₂ + T₁ ^ N`. -/
def shearHom (N : ℕ) : MvPolynomial (Fin 2) κ →ₐ[κ] MvPolynomial (Fin 2) κ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 0 ^ N]

/-- The substitution `T₂ ↦ T₂ + T₁ ^ N` is injective, with inverse `T₂ ↦ T₂ - T₁ ^ N`. -/
theorem shearHom_injective (N : ℕ) : Function.Injective (shearHom κ N) := by
  refine Function.LeftInverse.injective (g := MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0 ^ N]) fun p ↦ ?_
  have h : (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0 ^ N]).comp
      (shearHom κ N) = AlgHom.id κ (MvPolynomial (Fin 2) κ) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [shearHom]
  exact AlgHom.congr_fun h p

/-- `T₁ ↦ X`, `T₂ ↦ t` is injective on polynomials. -/
theorem aeval_X_C_injective : Function.Injective
    (MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧⟦X⟧),
      PowerSeries.C (PowerSeries.X : κ⟦X⟧)]) := by
  set j : MvPolynomial (Fin 1) κ →+* κ⟦X⟧ :=
    (MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧)]).toRingHom with hj
  have hjinj : Function.Injective j := by
    have e : j = (Polynomial.coeToPowerSeries.ringHom).comp
        (MvPolynomial.uniqueAlgEquiv κ (Fin 1)).toRingEquiv.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
      · simp [hj, MvPolynomial.uniqueAlgEquiv]
      · fin_cases i
        simp [hj, MvPolynomial.uniqueAlgEquiv]
    rw [e]
    exact (Polynomial.coe_injective κ).comp (MvPolynomial.uniqueAlgEquiv κ (Fin 1)).injective
  have key : (MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧⟦X⟧),
      PowerSeries.C (PowerSeries.X : κ⟦X⟧)]).toRingHom =
      (Polynomial.coeToPowerSeries.ringHom).comp ((Polynomial.mapRingHom j).comp
        (MvPolynomial.finSuccEquiv κ 1).toRingEquiv.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp [MvPolynomial.finSuccEquiv_apply, hj, PowerSeries.algebraMap_apply]
    · fin_cases i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · have : (MvPolynomial.X 1 : MvPolynomial (Fin 2) κ) =
            MvPolynomial.X (Fin.succ 0) := rfl
        simp [this, MvPolynomial.finSuccEquiv_X_succ, hj]
  intro p q h
  have h' : (Polynomial.coeToPowerSeries.ringHom).comp ((Polynomial.mapRingHom j).comp
        (MvPolynomial.finSuccEquiv κ 1).toRingEquiv.toRingHom) p =
      (Polynomial.coeToPowerSeries.ringHom).comp ((Polynomial.mapRingHom j).comp
        (MvPolynomial.finSuccEquiv κ 1).toRingEquiv.toRingHom) q := by
    rw [← key]
    exact h
  exact (MvPolynomial.finSuccEquiv κ 1).injective
    (Polynomial.map_injective j hjinj (Polynomial.coe_injective _ h'))

/-- `T₁ ↦ X`, `T₂ ↦ t + X ^ N` is injective on polynomials. -/
theorem aeval_shear_injective (N : ℕ) : Function.Injective
    (MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧⟦X⟧),
      PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ N]) := by
  have key : MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧⟦X⟧),
      PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ N] =
      (MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧⟦X⟧),
        PowerSeries.C (PowerSeries.X : κ⟦X⟧)]).comp (shearHom κ N) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i <;> simp [shearHom]
  rw [key]
  exact (aeval_X_C_injective κ).comp (shearHom_injective κ N)

/-- `T₁ ↦ X`, `T₂ ↦ X ^ N` does not kill a polynomial whose degree in `T₁` is below `N`. -/
theorem aeval_X_pow_ne_zero {P : MvPolynomial (Fin 2) κ} (hP : P ≠ 0) {N : ℕ}
    (hN : P.degreeOf 0 < N) :
    MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧), PowerSeries.X ^ N] P ≠ 0 := by
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 hP
  have hlt : ∀ e ∈ P.support, e 0 < N := fun e he ↦
    (MvPolynomial.le_degreeOf_of_mem_support 0 he).trans_lt hN
  have hmono : ∀ e : Fin 2 →₀ ℕ,
      MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧), PowerSeries.X ^ N]
        (MvPolynomial.monomial e (P.coeff e)) =
        PowerSeries.C (P.coeff e) * PowerSeries.X ^ (e 0 + N * e 1) := by
    intro e
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, pow_add, pow_mul]
    rfl
  intro h0
  have h := congrArg (PowerSeries.coeff (d 0 + N * d 1)) h0
  conv_lhs at h => rw [P.as_sum]
  rw [map_sum, map_sum, map_zero (PowerSeries.coeff (R := κ) (d 0 + N * d 1)),
    Finset.sum_eq_single d] at h
  · rw [hmono, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one] at h
    exact MvPolynomial.mem_support_iff.1 hd h
  · intro e he hne
    rw [hmono, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right, mul_zero]
    intro heq
    have h0 := congrArg (· % N) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt d hd),
      Nat.mod_eq_of_lt (hlt e he)] at h0
    rw [h0] at heq
    have h1 : d 1 = e 1 := Nat.eq_of_mul_eq_mul_left
      (lt_of_le_of_lt (Nat.zero_le _) (hlt d hd)) (Nat.add_left_cancel heq)
    refine hne (Finsupp.ext fun i ↦ ?_)
    fin_cases i
    exacts [h0.symm, h1.symm]
  · exact fun h ↦ (h hd).elim

/-- **Lifting along the constant coefficient**: for `S` formally smooth over `R`, a homomorphism
`g : S → B` that agrees on `R` with the constant term of `h : R → B⟦X⟧` lifts to `S → B⟦X⟧`
over `h`. -/
theorem exists_lift_powerSeries {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra.FormallySmooth R S] (h : R →+* PowerSeries B) (g : S →+* B)
    (hg : g.comp (algebraMap R S) = PowerSeries.constantCoeff.comp h) :
    ∃ f : S →+* PowerSeries B, f.comp (algebraMap R S) = h ∧
      PowerSeries.constantCoeff.comp f = g := by
  let : Algebra R (PowerSeries B) := h.toAlgebra
  set I : Ideal (PowerSeries B) := Ideal.span {PowerSeries.X} with hI
  have hmC : ∀ s : PowerSeries B, Ideal.Quotient.mk I s =
      Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff s)) := fun s ↦ by
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 ?_))
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  let f0 : S →ₐ[R] PowerSeries B ⧸ I :=
    { (Ideal.Quotient.mk I).comp (PowerSeries.C.comp g) with
      commutes' := fun r ↦ (congrArg (fun z ↦ Ideal.Quotient.mk I (PowerSeries.C z))
        (RingHom.congr_fun hg r)).trans (hmC (h r)).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I) f0
  refine ⟨f.toRingHom, RingHom.ext f.commutes, RingHom.ext fun a ↦ ?_⟩
  have h1 : Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (PowerSeries.C (g a)) :=
    AlgHom.congr_fun hf a
  have h2 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
  rwa [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h2

end Series

/-! ### Maps from the local ring at the origin -/

section Origin

variable {κ : Type u} [Field κ] {n : ℕ}

/-- Homomorphisms from the local ring of affine space at the origin agree if they agree on the
constants and the coordinates. -/
theorem originLocalRing_ringHom_ext {S : Type*} [CommRing S] {f g : OriginLocalRing κ n →+* S}
    (hC : ∀ c : κ, f (algebraMap κ _ c) = g (algebraMap κ _ c))
    (hX : ∀ i, f (algebraMap (MvPolynomial (Fin n) κ) _ (.X i)) =
      g (algebraMap (MvPolynomial (Fin n) κ) _ (.X i))) : f = g :=
  IsLocalization.ringHom_ext (originIdeal κ n).primeCompl <| MvPolynomial.ringHom_ext (fun c ↦ by
    have h := hC c
    rwa [IsScalarTower.algebraMap_apply κ (MvPolynomial (Fin n) κ) (OriginLocalRing κ n)] at h) hX

/-- A power series lies in the maximal ideal if its constant coefficient does. -/
theorem mem_maximalIdeal_powerSeries_iff {R : Type*} [CommRing R] [IsLocalRing R] {f : R⟦X⟧} :
    f ∈ maximalIdeal R⟦X⟧ ↔ PowerSeries.constantCoeff f ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff]

variable (κ) in
/-- `κ[T₁, T₂]_(T) → κ⟦t⟧`, `T₁ ↦ 0`, `T₂ ↦ t`. -/
def axisMap : OriginLocalRing κ 2 →ₐ[κ] κ⟦X⟧ :=
  coordinateMap ![0, PowerSeries.X]
    (by simp [-mem_maximalIdeal, Fin.forall_fin_two, mem_maximalIdeal_powerSeries_iff])

variable (κ) in
/-- `κ[T₁, T₂]_(T) → κ⟦t⟧⟦X⟧`, `T₁ ↦ X`, `T₂ ↦ t + X ^ (N + 1)`. -/
def shearMap (N : ℕ) : OriginLocalRing κ 2 →ₐ[κ] κ⟦X⟧⟦X⟧ :=
  coordinateMap ![PowerSeries.X, PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ (N + 1)]
    (by simp [-mem_maximalIdeal, Fin.forall_fin_two, mem_maximalIdeal_powerSeries_iff])

/-- The constant coefficient of the coordinate map. -/
theorem constantCoeff_comp_shearMap (N : ℕ) :
    (PowerSeries.constantCoeff (R := κ⟦X⟧)).comp (shearMap κ N).toRingHom =
      (axisMap κ).toRingHom := by
  refine originLocalRing_ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
  · change PowerSeries.constantCoeff (shearMap κ N _) = axisMap κ _
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  · change PowerSeries.constantCoeff (shearMap κ N _) = axisMap κ _
    rw [shearMap, axisMap, coordinateMap_X, coordinateMap_X]
    fin_cases i <;> simp

/-- Modulo `t` the coordinate map is `T₁ ↦ X`, `T₂ ↦ X ^ (N + 1)`. -/
theorem map_constantCoeff_shearMap (N : ℕ) (P : MvPolynomial (Fin 2) κ) :
    PowerSeries.map (PowerSeries.constantCoeff (R := κ)) (shearMap κ N (algebraMap _ _ P)) =
      MvPolynomial.aeval ![PowerSeries.X, PowerSeries.X ^ (N + 1)] P := by
  rw [shearMap, coordinateMap_algebraMap]
  refine RingHom.congr_fun (f := (PowerSeries.map (PowerSeries.constantCoeff (R := κ))).comp
    (MvPolynomial.aeval _).toRingHom) (g := (MvPolynomial.aeval _).toRingHom)
    (MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_) P
  · simp [PowerSeries.algebraMap_apply]
  · fin_cases i <;> simp

section QuasiFinite

variable {B : Type u} [CommRing B] [IsDomain B] [Algebra (OriginLocalRing κ n) B]
  [Algebra.QuasiFinite (OriginLocalRing κ n) B]

/-- A nonzero prime of a domain that is quasi-finite over the local ring of affine space at the
origin contains a nonzero polynomial. -/
theorem exists_polynomial_mem_of_ne_bot {q : Ideal B} [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ P : MvPolynomial (Fin n) κ, P ≠ 0 ∧
      algebraMap (OriginLocalRing κ n) B (algebraMap _ _ P) ∈ q := by
  have hunder : q.under (OriginLocalRing κ n) ≠ ⊥ := fun h ↦ hq <| by
    have hbot : (⊥ : Ideal B).under (OriginLocalRing κ n) = ⊥ :=
      le_bot_iff.1 (h ▸ Ideal.comap_mono bot_le)
    exact (Algebra.QuasiFinite.eq_of_le_of_under_eq ⊥ q bot_le (hbot.trans h.symm)).symm
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hunder
  obtain ⟨⟨P, s⟩, hs⟩ := IsLocalization.surj (originIdeal κ n).primeCompl r
  refine ⟨P, fun h ↦ hr0 ?_, ?_⟩
  · rw [h, map_zero] at hs
    exact (mul_eq_zero.1 hs).resolve_right (IsLocalization.map_units _ s).ne_zero
  · rw [← hs, map_mul]
    exact q.mul_mem_right _ hr

/-- Over such a domain a homomorphism is injective if no nonzero polynomial goes to zero. -/
theorem injective_of_forall_polynomial {S : Type*} [CommRing S] [IsDomain S] (f : B →+* S)
    (hf : ∀ P : MvPolynomial (Fin n) κ,
      f (algebraMap (OriginLocalRing κ n) B (algebraMap _ _ P)) = 0 → P = 0) :
    Function.Injective f := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  by_contra h
  obtain ⟨P, hP, hPf⟩ := exists_polynomial_mem_of_ne_bot (κ := κ) (n := n)
    (mt (RingHom.injective_iff_ker_eq_bot f).2 h)
  exact hP (hf P hPf)

end QuasiFinite

/-- An element `b ≠ 0` of a domain quasi-finite over `κ[T₁, T₂]_(T)` does not vanish under any
extension of `T₁ ↦ X`, `T₂ ↦ X ^ (N + 1)`, if `N` is large. -/
theorem exists_forall_map_ne_zero {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Algebra (OriginLocalRing κ 2) B] [Algebra.QuasiFinite (OriginLocalRing κ 2) B] {b : B}
    (hb : b ≠ 0) : ∃ N : ℕ, ∀ r : B →+* κ⟦X⟧,
      (∀ P : MvPolynomial (Fin 2) κ, r (algebraMap (OriginLocalRing κ 2) B (algebraMap _ _ P)) =
        MvPolynomial.aeval ![PowerSeries.X, PowerSeries.X ^ (N + 1)] P) → r b ≠ 0 := by
  -- a nonzero polynomial in each of the finitely many minimal primes over `b`
  have hfin := (Ideal.span {b}).finite_minimalPrimes_of_isNoetherianRing B
  have hP : ∀ p ∈ (Ideal.span {b}).minimalPrimes, ∃ P : MvPolynomial (Fin 2) κ, P ≠ 0 ∧
      algebraMap (OriginLocalRing κ 2) B (algebraMap _ _ P) ∈ p := fun p hp ↦ by
    have := hp.1.1
    exact exists_polynomial_mem_of_ne_bot fun h ↦
      hb ((Submodule.mem_bot B).1 (h ▸ hp.1.2 (Ideal.mem_span_singleton_self b)))
  choose! P hP0 hPp using hP
  refine ⟨hfin.toFinset.sup fun p ↦ (P p).degreeOf 0, fun r hr hrb ↦ ?_⟩
  have : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
  obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {b}) (J := RingHom.ker r)
    ((Ideal.span_singleton_le_iff_mem _).2 hrb)
  exact aeval_X_pow_ne_zero κ (hP0 p hp) (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun p ↦ (P p).degreeOf 0) (hfin.mem_toFinset.2 hp)))
    ((hr _).symm.trans (hpr (hPp p hp)))

end Origin

/-! ### The model -/

/-- **The extension of the coordinate map to `A'`**: a homomorphism `A' → κ⟦t⟧⟦X⟧` that is
`T₁ ↦ X`, `T₂ ↦ t + X ^ (N + 1)` on the coordinates and the residue map modulo `(t, X)`. -/
theorem exists_lift_shearMap {k A : Type u} [Field k] [CommRing A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (C : CoefficientExtension k A) {x : Fin 2 → A}
    (hx : IsRegularParameters x) (N : ℕ) :
    ∃ f : C.ring →+* (ResidueField A)⟦X⟧⟦X⟧,
      (∀ r, f (C.coordinates hx r) = shearMap (ResidueField A) N r) ∧
      ∀ a : A, PowerSeries.constantCoeff (PowerSeries.constantCoeff (f (algebraMap A C.ring a))) =
        residue A a := by
  let : Algebra (OriginLocalRing (ResidueField A) 2) C.ring :=
    (C.coordinates hx).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (OriginLocalRing (ResidueField A) 2) C.ring :=
    (C.formallyEtale_coordinates hx).1
  -- the residue map of `A'`
  let e := RingEquiv.ofBijective _ C.residueMap_bijective
  let ρ : C.ring →+* ResidueField A := e.symm.toRingHom.comp (residue C.ring)
  have hρκ : ∀ c, ρ (algebraMap (ResidueField A) C.ring c) = c := fun c ↦
    e.symm_apply_eq.2 (C.residue_algebraMap c)
  have hρA : ∀ a, ρ (algebraMap A C.ring a) = residue A a := fun a ↦
    e.symm_apply_eq.2 (ResidueField.map_residue _ a).symm
  -- lift to `κ⟦t⟧`, then to `κ⟦t⟧⟦X⟧`
  obtain ⟨g, hg, hgρ⟩ := exists_lift_powerSeries (S := C.ring) (axisMap _).toRingHom ρ <| by
    refine originLocalRing_ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · change ρ (C.coordinates hx _) = PowerSeries.constantCoeff (axisMap _ _)
      rw [AlgHom.commutes, AlgHom.commutes, hρκ]
      rfl
    · change ρ (C.coordinates hx _) = PowerSeries.constantCoeff (axisMap _ _)
      rw [C.coordinates_X, hρA, (residue_eq_zero_iff _).2 (hx.mem_maximalIdeal i), axisMap,
        coordinateMap_X]
      fin_cases i <;> simp
  obtain ⟨f, hf, hfg⟩ := exists_lift_powerSeries (S := C.ring) (shearMap _ N).toRingHom g
    (hg.trans (constantCoeff_comp_shearMap N).symm)
  exact ⟨f, RingHom.congr_fun hf, fun a ↦ by
    rw [← hρA, ← hgρ, ← hfg]
    rfl⟩

/-- `κ⟦t⟧` is the valuation ring of a discrete valuation of its fraction field. -/
theorem exists_powerSeries_equiv_valuationSubring (κ : Type u) [Field κ] :
    ∃ (v : Valuation (FractionRing κ⟦X⟧) ℤᵐ⁰) (e : κ⟦X⟧ ≃+* v.valuationSubring),
      v.ord ((e PowerSeries.X : v.valuationSubring) : FractionRing κ⟦X⟧) = 1 ∧
      IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring := by
  set y := HeightOnePoint.closed κ⟦X⟧ with hy
  let e : κ⟦X⟧ ≃+* (y.valuation (FractionRing κ⟦X⟧)).valuationSubring :=
    (IsLocalization.atUnits κ⟦X⟧ y.asIdeal.primeCompl fun _ hs ↦
      notMem_maximalIdeal.1 hs).toRingEquiv
  refine ⟨_, e, y.ord_unit _ PowerSeries.X (by
    rw [hy, HeightOnePoint.asIdeal_closed, PowerSeries.maximalIdeal_eq_span_X]), ?_⟩
  have h : IsAdicComplete (maximalIdeal κ⟦X⟧) κ⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  rw [← map_ringEquiv_maximalIdeal e]
  exact (IsAdicComplete.congr_ringEquiv (maximalIdeal κ⟦X⟧) e).2 h

/-- **A homomorphism to `κ⟦t⟧⟦X⟧` as a model**: `π ↦ X`, `y ↦ t + X ^ (N + 1)` for generators `π`,
`y` of the maximal ideal, injective and onto on residue fields. -/
theorem exists_transversalModel_of_powerSeries {A κ : Type u} [CommRing A] [IsLocalRing A]
    [Field κ] {π y : A} (hgen : maximalIdeal A = Ideal.span {π, y}) (f : A →+* κ⟦X⟧⟦X⟧)
    (hf : Function.Injective f) (hπ : f π = PowerSeries.X) {N : ℕ}
    (hy : f y = PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ (N + 1))
    (hres : ∀ c : κ, ∃ a, PowerSeries.constantCoeff (PowerSeries.constantCoeff (f a)) = c) :
    ∃ D : TransversalModel A π, ∀ a, PowerSeries.C D.ϖ ∣ D.φ a →
      PowerSeries.map (PowerSeries.constantCoeff (R := κ)) (f a) = 0 := by
  obtain ⟨v, e, hv, hcomplete⟩ := exists_powerSeries_equiv_valuationSubring κ
  let φ : A →+* PowerSeries v.valuationSubring := (PowerSeries.map e.toRingHom).comp f
  have hφπ : φ π = PowerSeries.X := by
    rw [RingHom.comp_apply, hπ, PowerSeries.map_X]
  have hφy : φ y = PowerSeries.C (e PowerSeries.X) + PowerSeries.X * PowerSeries.X ^ N := by
    rw [RingHom.comp_apply, hy, map_add, map_pow, PowerSeries.map_C, PowerSeries.map_X, pow_succ']
    rfl
  refine ⟨{ K := FractionRing κ⟦X⟧, v := v, ϖ := e PowerSeries.X, ord_ϖ := hv, φ := φ,
            injective := (PowerSeries.map_injective e.toRingHom e.injective).comp hf
            map_generator := hφπ, map_maximalIdeal := ?_, residue_surjective := fun c ↦ ?_ },
    fun a hdvd ↦ ?_⟩
  · rw [hgen, Ideal.map_span, Set.image_pair, hφπ, hφy, Ideal.span_pair_add_left_mul,
      Ideal.span_pair_comm]
  · obtain ⟨a, ha⟩ := hres (PowerSeries.constantCoeff (e.symm c))
    have h : PowerSeries.constantCoeff (f a) - e.symm c ∈ maximalIdeal κ⟦X⟧ := by
      rw [mem_maximalIdeal_powerSeries_iff, map_sub, ha, sub_self]
      exact zero_mem _
    have h' := Ideal.mem_map_of_mem e.toRingHom h
    rw [RingEquiv.toRingHom_eq_coe, map_ringEquiv_maximalIdeal, RingHom.coe_coe, map_sub,
      e.apply_symm_apply] at h'
    exact ⟨a, h'⟩
  · have h := _root_.map_dvd
      (PowerSeries.map ((PowerSeries.constantCoeff (R := κ)).comp e.symm.toRingHom)) hdvd
    rw [PowerSeries.map_C, RingHom.comp_apply,
      show e.symm.toRingHom (e PowerSeries.X) = PowerSeries.X from e.symm_apply_apply _,
      PowerSeries.constantCoeff_X, map_zero, zero_dvd_iff] at h
    refine Eq.trans (PowerSeries.ext fun i ↦ ?_) h
    simp [φ]

/-- **A power series model of `(A, π)`** in which a given `N₀ ≠ 0` does not vanish mod `t`. -/
theorem exists_transversalModel (k A : Type u) [Field k] [CommRing A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra.IsSeparablyGenerated k (ResidueField A)] (hdim : ringKrullDim A = 2) (π y : A)
    (hgen : maximalIdeal A = Ideal.span {π, y}) {N₀ : A} (hN₀ : N₀ ≠ 0) :
    ∃ D : TransversalModel A π, ¬ PowerSeries.C D.ϖ ∣ D.φ N₀ := by
  obtain ⟨C⟩ := nonempty_coefficientExtension k A
  have hx : IsRegularParameters ![π, y] :=
    ⟨by rw [hgen, Matrix.range_cons_cons_empty], by exact_mod_cast hdim⟩
  -- the coordinates make `A'` quasi-finite over `κ[T₁, T₂]_(T)`
  let : Algebra (OriginLocalRing (ResidueField A) 2) C.ring :=
    (C.coordinates hx).toRingHom.toAlgebra
  have : Algebra.FormallyEtale (OriginLocalRing (ResidueField A) 2) C.ring :=
    (C.formallyEtale_coordinates hx).1
  have : Algebra.EssFiniteType (OriginLocalRing (ResidueField A) 2) C.ring :=
    (C.formallyEtale_coordinates hx).2
  have := C.isRegularLocalRing
  have : Algebra.QuasiFinite (OriginLocalRing (ResidueField A) 2) C.ring := inferInstance
  have hinj : Function.Injective (algebraMap A C.ring) := by
    have : Module.FaithfullyFlat A C.ring := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective A C.ring
  obtain ⟨N, hN⟩ := exists_forall_map_ne_zero (κ := ResidueField A)
    ((map_ne_zero_iff _ hinj).2 hN₀)
  obtain ⟨f, hf, hres⟩ := exists_lift_shearMap C hx N
  have hfinj : Function.Injective f := injective_of_forall_polynomial (κ := ResidueField A) (n := 2)
    f fun P hP ↦ aeval_shear_injective _ (N + 1) <| by
      rw [map_zero, ← hP]
      exact ((hf _).trans (coordinateMap_algebraMap _ _ P)).symm
  have hfx : ∀ i, f (algebraMap A C.ring (![π, y] i)) = _ := fun i ↦
    (congrArg f (C.coordinates_X hx i)).symm.trans ((hf _).trans (coordinateMap_X _ _ i))
  obtain ⟨D, hD⟩ := exists_transversalModel_of_powerSeries hgen (f.comp (algebraMap A C.ring))
    (hfinj.comp hinj) (hfx 0) (hfx 1) fun c ↦
      (IsLocalRing.residue_surjective c).imp fun a ha ↦ (hres a).trans ha
  refine ⟨D, fun h ↦ hN ((PowerSeries.map PowerSeries.constantCoeff).comp f) (fun P ↦ ?_) (hD _ h)⟩
  exact (congrArg _ (hf _)).trans (map_constantCoeff_shearMap N P)

/-! ### (B5) over every field -/

namespace ResidueTheory

/-- **(B5) over every field**, from (HA), (B4), substitution and lifting. -/
theorem B5_of_substitution (T : ResidueTheory.{u}) (hHA : T.HA) (hB : T.B4)
    (hS : T.Substitution) (hL : T.Lifts) (k : Type u) [Field k] : T.B5 k := by
  intro A F _ _ _ _ _ _ _ _ hdim _
  have : Algebra.EssFiniteType k (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k A (ResidueField A))
      (IsLocalRing.residue_surjective (R := A))
  have : Algebra.IsSeparablyGenerated k (ResidueField A) :=
    isSeparablyGenerated_of_formallySmooth k _
  refine T.b5At_of_transversalModel hHA hB hS hL hdim F fun y₀ _ π hπ N₀ hN₀ ↦ ?_
  -- a second parameter
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (A ⧸ y₀.asIdeal)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective t
  exact exists_transversalModel k A hdim π y
    ((maximalIdeal_eq_span_pair hπ ht.maximalIdeal_eq).trans Ideal.span_pair_comm) hN₀

end ResidueTheory

/-- **The axiom (B5) for Milnor–Witt K-theory** holds over every field. -/
theorem milnorWittResidueTheory_B5 (k : Type u) [Field k] : milnorWittResidueTheory.{u}.B5 k :=
  ResidueTheory.B5_of_substitution _ milnorWittResidueTheory.HA milnorWittResidueTheory.B4
    milnorWittResidueTheory_substitution milnorWittResidueTheory_lifts k

/-- **The axiom (B5) for Milnor K-theory** holds over every field. -/
theorem milnorResidueTheory_B5 (k : Type u) [Field k] : milnorResidueTheory.{u}.B5 k :=
  ResidueTheory.B5_of_substitution _ milnorResidueTheory.HA milnorResidueTheory.B4
    milnorResidueTheory_substitution milnorResidueTheory_lifts k

end AtlasOfSpheres

end
