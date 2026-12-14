import AtlasOfSpheres.MorelSymbolTheories
import AtlasOfSpheres.MorelEtaleCoordinates
import AtlasOfSpheres.MorelTheorem146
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
étale extension `A → A'` which adds a copy of `κ` (`MorelEtaleCoordinates.lean`), the coordinates
`κ[T₁, T₂]_(T) → A'` are essentially étale, so `A'` maps to `κ⟦t⟧⟦X⟧` by `T₁ ↦ X`,
`T₂ ↦ t + X ^ N`. No structure theorem for the completion is needed:

* the map is injective, as `A'` is quasi-finite over `κ[T₁, T₂]_(T)`, where it is injective;
* for a given `a ≠ 0` and `N` large, `a` does not vanish mod `t`, for the same reason.

The result is a `TransversalModel`, so (B5) holds for both K-theories over every field
(`milnorWittResidueTheory_B5`, `milnorResidueTheory_B5`). The arrangement is mine; Morel proves
(B5) with Gabber's presentation lemma.
-/

universe u

open IsLocalRing Polynomial

open scoped WithZero PowerSeries

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### The two coordinate maps to power series -/

section Series

variable (κ : Type u) [Field κ]

/-- The substitution `T₂ ↦ T₂ + T₁ ^ N`. -/
def shearHom (N : ℕ) : MvPolynomial (Fin 2) κ →ₐ[κ] MvPolynomial (Fin 2) κ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.X 0 ^ N]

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
    rw [hmono, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg, mul_zero]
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

end Series

/-! ### The model -/

/-- **A power series model of `(A, π)`** in which a given `N₀ ≠ 0` does not vanish mod `t`. -/
theorem exists_transversalModel (k A : Type u) [Field k] [CommRing A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra.IsSeparablyGenerated k (ResidueField A)] (hdim : ringKrullDim A = 2) (π y : A)
    (hgen : maximalIdeal A = Ideal.span {π, y}) {N₀ : A} (hN₀ : N₀ ≠ 0) :
    ∃ D : TransversalModel A π, ¬ PowerSeries.C D.ϖ ∣ D.φ N₀ := by
  obtain ⟨C⟩ := nonempty_coefficientExtension k A
  set κ := ResidueField A with hκ
  have hx : IsRegularParameters ![π, y] :=
    ⟨by rw [hgen, Matrix.range_cons_cons_empty], by exact_mod_cast hdim⟩
  set e := C.coordinates hx with he
  let : Algebra (OriginLocalRing κ 2) C.ring := e.toRingHom.toAlgebra
  have : Algebra.FormallyEtale (OriginLocalRing κ 2) C.ring := (C.formallyEtale_coordinates hx).1
  have : Algebra.EssFiniteType (OriginLocalRing κ 2) C.ring := (C.formallyEtale_coordinates hx).2
  have := C.isRegularLocalRing
  have : Algebra.QuasiFinite (OriginLocalRing κ 2) C.ring := inferInstance
  -- a nonzero prime of `A'` meets the coordinate ring
  have hcontr : ∀ (q : Ideal C.ring) [q.IsPrime], q.under (OriginLocalRing κ 2) = ⊥ → q = ⊥ := by
    intro q _ h
    have hbot : (⊥ : Ideal C.ring).under (OriginLocalRing κ 2) = ⊥ :=
      le_bot_iff.1 (h ▸ Ideal.comap_mono bot_le)
    exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := OriginLocalRing κ 2) ⊥ q bot_le
      (hbot.trans h.symm)).symm
  set b : C.ring := algebraMap A C.ring N₀ with hb
  have hinjA : Function.Injective (algebraMap A C.ring) := by
    have : Module.FaithfullyFlat A C.ring := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective A C.ring
  have hb0 : b ≠ 0 := fun h ↦ hN₀ (hinjA (by rw [← hb, h, map_zero]))
  -- the numerators of elements of the minimal primes over `b`
  have hfin := (Ideal.span {b}).finite_minimalPrimes_of_isNoetherianRing C.ring
  have hnum : ∀ p ∈ (Ideal.span {b}).minimalPrimes, ∃ P : MvPolynomial (Fin 2) κ, P ≠ 0 ∧
      e (algebraMap _ (OriginLocalRing κ 2) P) ∈ p := by
    intro p hp
    have := hp.1.1
    have hp0 : p ≠ ⊥ := fun h ↦ hb0 (by
      have := hp.1.2 (Ideal.mem_span_singleton_self b)
      rwa [h, Ideal.mem_bot] at this)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h : p.under (OriginLocalRing κ 2) = ⊥ ↦ hp0 (hcontr p h))
    obtain ⟨⟨P, s⟩, hs⟩ := IsLocalization.surj (originIdeal κ 2).primeCompl r
    refine ⟨P, fun h ↦ hr0 ?_, ?_⟩
    · rw [h, map_zero] at hs
      exact (mul_eq_zero.1 hs).resolve_right
        (IsLocalization.map_units (OriginLocalRing κ 2) s).ne_zero
    · change algebraMap _ C.ring (algebraMap _ (OriginLocalRing κ 2) P) ∈ p
      rw [← hs, map_mul]
      exact p.mul_mem_right _ hr
  choose! P hP0 hPp using hnum
  set N : ℕ := (hfin.toFinset.sup fun p ↦ (P p).degreeOf 0) + 1 with hN
  -- the two coordinate maps to power series
  have hmem1 : ∀ i, (![(0 : κ⟦X⟧), PowerSeries.X]) i ∈ maximalIdeal κ⟦X⟧ := by
    intro i
    fin_cases i
    · exact zero_mem _
    · change PowerSeries.X ∈ maximalIdeal κ⟦X⟧
      rw [PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.mem_span_singleton_self _
  have hXmem : (PowerSeries.X : κ⟦X⟧⟦X⟧) ∈ maximalIdeal κ⟦X⟧⟦X⟧ := by
    refine (mem_maximalIdeal _).2 fun h ↦ ?_
    have := h.map (PowerSeries.constantCoeff (R := κ⟦X⟧))
    rw [PowerSeries.constantCoeff_X] at this
    exact not_isUnit_zero this
  have hCmem : PowerSeries.C (PowerSeries.X : κ⟦X⟧) ∈ maximalIdeal κ⟦X⟧⟦X⟧ := by
    refine (mem_maximalIdeal _).2 fun h ↦ ?_
    have := h.map (PowerSeries.constantCoeff (R := κ⟦X⟧))
    rw [PowerSeries.constantCoeff_C] at this
    exact PowerSeries.X_prime.not_unit this
  have hmem2 : ∀ i, (![(PowerSeries.X : κ⟦X⟧⟦X⟧),
      PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ N]) i ∈
        maximalIdeal κ⟦X⟧⟦X⟧ := by
    intro i
    fin_cases i
    · exact hXmem
    · exact add_mem hCmem (Ideal.pow_mem_of_mem _ hXmem _ (Nat.succ_pos _))
  set h0 := coordinateMap (κ := κ) _ hmem1 with hh0
  set h := coordinateMap (κ := κ) _ hmem2 with hh
  have hpoly : ∀ (S : Type u) [CommRing S] [Algebra κ S] (f g : OriginLocalRing κ 2 →+* S),
      (∀ c : κ, f (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2) (MvPolynomial.C c : MvPolynomial (Fin 2) κ)) =
        g (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2) (MvPolynomial.C c : MvPolynomial (Fin 2) κ))) →
      (∀ i : Fin 2, f (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2) (MvPolynomial.X i : MvPolynomial (Fin 2) κ)) =
        g (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2) (MvPolynomial.X i : MvPolynomial (Fin 2) κ))) → f = g := by
    intro S _ _ f g hC hX
    exact IsLocalization.ringHom_ext (originIdeal κ 2).primeCompl
      (MvPolynomial.ringHom_ext hC hX)
  have hconst : ∀ c : κ, algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2)
      (MvPolynomial.C c) = algebraMap κ (OriginLocalRing κ 2) c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply κ (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2),
      MvPolynomial.algebraMap_eq]
  have hhh0 : (PowerSeries.constantCoeff (R := κ⟦X⟧)).comp h.toRingHom = h0.toRingHom := by
    refine hpoly _ _ _ (fun c ↦ ?_) fun i ↦ ?_
    · rw [hconst]
      change PowerSeries.constantCoeff (h (algebraMap κ _ c)) = h0 (algebraMap κ _ c)
      rw [h.commutes, h0.commutes]
      rfl
    · change PowerSeries.constantCoeff (h _) = h0 _
      rw [hh, hh0, coordinateMap_X, coordinateMap_X]
      fin_cases i
      · exact PowerSeries.constantCoeff_X
      · change PowerSeries.constantCoeff (PowerSeries.C PowerSeries.X + PowerSeries.X ^ N) =
          PowerSeries.X
        rw [map_add, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          zero_pow (Nat.succ_ne_zero _), add_zero]
  -- the residue map of `A'`
  set ρ : C.ring →+* κ := (RingEquiv.ofBijective ((residue C.ring).comp
    (algebraMap κ C.ring)) C.bijective_residue_algebraMap).symm.toRingHom.comp (residue C.ring)
    with hρ
  have hρκ : ∀ c : κ, ρ (algebraMap κ C.ring c) = c := fun c ↦
    (RingEquiv.ofBijective ((residue C.ring).comp (algebraMap κ C.ring))
      C.bijective_residue_algebraMap).symm_apply_apply c
  have hρA : ∀ a : A, ρ (algebraMap A C.ring a) = residue A a := fun a ↦ by
    have e1 : residue C.ring (algebraMap A C.ring a) =
        residue C.ring (algebraMap κ C.ring (residue A a)) := by
      rw [C.residue_algebraMap, ResidueField.map_residue]
    change (RingEquiv.ofBijective ((residue C.ring).comp (algebraMap κ C.ring))
      C.bijective_residue_algebraMap).symm (residue C.ring _) = _
    rw [e1]
    exact hρκ _
  have hρx : ∀ i, ρ (algebraMap A C.ring (![π, y] i)) = 0 := fun i ↦ by
    rw [hρA, residue_eq_zero_iff]
    exact hx.mem_maximalIdeal i
  have heX : ∀ i, e (algebraMap _ (OriginLocalRing κ 2) (MvPolynomial.X i)) =
      algebraMap A C.ring (![π, y] i) := fun i ↦ C.coordinates_X hx i
  -- lift to `κ⟦t⟧`
  obtain ⟨g1, hg1⟩ : ∃ g1 : C.ring →+* κ⟦X⟧,
      (∀ r, g1 (e r) = h0 r) ∧ ∀ a, PowerSeries.constantCoeff (g1 a) = ρ a := by
    let : Algebra (OriginLocalRing κ 2) κ⟦X⟧ := h0.toRingHom.toAlgebra
    set I : Ideal κ⟦X⟧ := Ideal.span {PowerSeries.X} with hI
    set m : κ⟦X⟧ →+* κ⟦X⟧ ⧸ I := Ideal.Quotient.mk I with hm
    have hmC : ∀ s : κ⟦X⟧, m s = m (PowerSeries.C (PowerSeries.constantCoeff s)) := fun s ↦ by
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 ?_))
      rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
    set f0 : C.ring →+* κ⟦X⟧ ⧸ I := m.comp (PowerSeries.C.comp ρ) with hf0
    have hcomm : f0.comp e.toRingHom = m.comp h0.toRingHom := by
      refine hpoly _ _ _ (fun c ↦ ?_) fun i ↦ ?_
      · rw [hconst]
        change m (PowerSeries.C (ρ (e (algebraMap κ _ c)))) = m (h0 (algebraMap κ _ c))
        rw [e.commutes, hρκ, h0.commutes]
        rfl
      · change m (PowerSeries.C (ρ (e _))) = m (h0 _)
        rw [heX, hρx, map_zero, hmC (h0 _)]
        congr 2
        rw [hh0, coordinateMap_X]
        fin_cases i <;> simp
    set f0' : C.ring →ₐ[OriginLocalRing κ 2] κ⟦X⟧ ⧸ I :=
      { f0 with commutes' := fun r ↦ RingHom.congr_fun hcomm r } with hf0'
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
      (I := I) f0'
    refine ⟨g.toRingHom, fun r ↦ g.commutes r, fun a ↦ ?_⟩
    have h1 : m (g a) = m (PowerSeries.C (ρ a)) := AlgHom.congr_fun hg a
    have h2 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h2
    exact h2
  -- lift to `κ⟦t⟧⟦X⟧`
  obtain ⟨f, hfe, hf1⟩ : ∃ f : C.ring →+* κ⟦X⟧⟦X⟧,
      (∀ r, f (e r) = h r) ∧ ∀ a, PowerSeries.constantCoeff (f a) = g1 a := by
    let : Algebra (OriginLocalRing κ 2) κ⟦X⟧⟦X⟧ := h.toRingHom.toAlgebra
    set I : Ideal κ⟦X⟧⟦X⟧ := Ideal.span {PowerSeries.X} with hI
    set m : κ⟦X⟧⟦X⟧ →+* κ⟦X⟧⟦X⟧ ⧸ I := Ideal.Quotient.mk I with hm
    have hmC : ∀ s : κ⟦X⟧⟦X⟧, m s = m (PowerSeries.C (PowerSeries.constantCoeff s)) :=
      fun s ↦ by
        refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 ?_))
        rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
    set f0 : C.ring →+* κ⟦X⟧⟦X⟧ ⧸ I := m.comp (PowerSeries.C.comp g1) with hf0
    have hcomm : f0.comp e.toRingHom = m.comp h.toRingHom := by
      refine RingHom.ext fun r ↦ ?_
      change m (PowerSeries.C (g1 (e r))) = m (h r)
      rw [hmC (h r), hg1.1]
      exact congrArg (fun z ↦ m (PowerSeries.C z)) (RingHom.congr_fun hhh0 r).symm
    set f0' : C.ring →ₐ[OriginLocalRing κ 2] κ⟦X⟧⟦X⟧ ⧸ I :=
      { f0 with commutes' := fun r ↦ RingHom.congr_fun hcomm r } with hf0'
    obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
      (I := I) f0'
    refine ⟨g.toRingHom, fun r ↦ g.commutes r, fun a ↦ ?_⟩
    have h1 : m (g a) = m (PowerSeries.C (g1 a)) := AlgHom.congr_fun hg a
    have h2 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h2
    exact h2
  have hfinj : Function.Injective f := by
    have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    have hhinj : Function.Injective h := by
      refine (injective_iff_map_eq_zero h).2 fun r hr ↦ ?_
      obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (originIdeal κ 2).primeCompl r
      have hp : h (algebraMap _ (OriginLocalRing κ 2) p) = 0 := by
        rw [← hs, map_mul, hr, zero_mul]
      rw [hh, coordinateMap_algebraMap] at hp
      have hp0 : p = 0 := aeval_shear_injective κ N (hp.trans (map_zero _).symm)
      rw [hp0, map_zero] at hs
      exact (mul_eq_zero.1 hs).resolve_right
        (IsLocalization.map_units (OriginLocalRing κ 2) s).ne_zero
    have hker := hcontr (RingHom.ker f) (by
      refine le_bot_iff.1 fun r hr ↦ Ideal.mem_bot.2 (hhinj ?_)
      rw [map_zero, ← hfe]
      exact hr)
    exact (RingHom.injective_iff_ker_eq_bot f).2 hker
  -- `b` does not vanish mod `t`
  have hmod : PowerSeries.map (PowerSeries.constantCoeff (R := κ)) (f b) ≠ 0 := by
    intro h0'
    set r : C.ring →+* κ⟦X⟧ :=
      (PowerSeries.map (PowerSeries.constantCoeff (R := κ))).comp f with hr
    have : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
    obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {b})
      (J := RingHom.ker r) (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact h0')
    have h1 : r (e (algebraMap _ (OriginLocalRing κ 2) (P p))) = 0 := hpr (hPp p hp)
    have h2 : r (e (algebraMap _ (OriginLocalRing κ 2) (P p))) =
        MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧), PowerSeries.X ^ N] (P p) := by
      change PowerSeries.map (PowerSeries.constantCoeff (R := κ)) (f (e _)) = _
      rw [hfe]
      refine RingHom.congr_fun (f := ((PowerSeries.map (PowerSeries.constantCoeff (R := κ))).comp
        h.toRingHom).comp (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2)))
        (g := (MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧),
          PowerSeries.X ^ N]).toRingHom) (MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_) (P p)
      · change PowerSeries.map (PowerSeries.constantCoeff (R := κ))
            (h (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2) (MvPolynomial.C c))) =
          MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧), PowerSeries.X ^ N]
            (MvPolynomial.C c)
        rw [hconst, h.commutes, MvPolynomial.aeval_C]
        simp [PowerSeries.algebraMap_apply]
      · change PowerSeries.map (PowerSeries.constantCoeff (R := κ))
            (h (algebraMap (MvPolynomial (Fin 2) κ) (OriginLocalRing κ 2) (MvPolynomial.X i))) =
          MvPolynomial.aeval (R := κ) ![(PowerSeries.X : κ⟦X⟧), PowerSeries.X ^ N]
            (MvPolynomial.X i)
        rw [hh, coordinateMap_X, MvPolynomial.aeval_X]
        fin_cases i
        · exact PowerSeries.map_X _
        · change PowerSeries.map _ (PowerSeries.C PowerSeries.X + PowerSeries.X ^ N) =
            PowerSeries.X ^ N
          rw [map_add, map_pow, PowerSeries.map_C, PowerSeries.constantCoeff_X, map_zero,
            zero_add, PowerSeries.map_X]
    exact aeval_X_pow_ne_zero κ (hP0 p hp) (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun p ↦ (P p).degreeOf 0) (hfin.mem_toFinset.2 hp)))
      (h2.symm.trans h1)
  -- the valuation ring of `κ((t))`
  set K := FractionRing κ⟦X⟧
  set yc := HeightOnePoint.closed κ⟦X⟧ with hyc
  set v : Valuation K ℤᵐ⁰ := yc.valuation K with hv
  set ι : κ⟦X⟧ →+* v.valuationSubring :=
    (algebraMap κ⟦X⟧ K).codRestrict v.valuationSubring.toSubring
      (yc.valuation_algebraMap_le_one K) with hι
  have hιbij : Function.Bijective ι := by
    refine ⟨fun a c h ↦ IsFractionRing.injective κ⟦X⟧ K (congrArg Subtype.val h), fun z ↦ ?_⟩
    obtain ⟨c, s, hs, hz⟩ := (yc.valuation_le_one_iff K _).1 z.2
    have hsu : IsUnit s := by
      by_contra h
      exact hs ((mem_maximalIdeal _).2 h)
    obtain ⟨s', hs'⟩ := hsu.exists_left_inv
    refine ⟨c * s', Subtype.ext ?_⟩
    change algebraMap κ⟦X⟧ K (c * s') = (z : K)
    have h := congrArg (· * algebraMap κ⟦X⟧ K s') hz
    simp only [mul_assoc, ← map_mul] at h
    rw [mul_comm s s', hs', map_one, mul_one] at h
    exact h.symm
  set eO : κ⟦X⟧ ≃+* v.valuationSubring := RingEquiv.ofBijective ι hιbij with heO
  have hmax : (maximalIdeal κ⟦X⟧).map eO.toRingHom = maximalIdeal v.valuationSubring :=
    by
      have : ((maximalIdeal κ⟦X⟧).map eO.toRingHom).IsMaximal :=
        Ideal.map_isMaximal_of_equiv eO
      exact IsLocalRing.eq_maximalIdeal this
  have : IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring := by
    have h : IsAdicComplete (maximalIdeal κ⟦X⟧) κ⟦X⟧ := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    rw [← hmax]
    exact (IsAdicComplete.congr_ringEquiv (maximalIdeal κ⟦X⟧) eO).2 h
  have hXyc : yc.asIdeal = Ideal.span {PowerSeries.X} := by
    rw [hyc, HeightOnePoint.asIdeal_closed, PowerSeries.maximalIdeal_eq_span_X]
  have hordX : v.ord ((eO PowerSeries.X : v.valuationSubring) : K) = 1 :=
    yc.ord_unit K PowerSeries.X hXyc
  -- the model
  set φ : A →+* PowerSeries v.valuationSubring :=
    (PowerSeries.map eO.toRingHom).comp (f.comp (algebraMap A C.ring)) with hφ
  have hfx : ∀ i, f (algebraMap A C.ring (![π, y] i)) =
      (![(PowerSeries.X : κ⟦X⟧⟦X⟧),
        PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ N]) i := fun i ↦ by
    rw [← heX, hfe, hh, coordinateMap_X]
  have hφπ : φ π = PowerSeries.X := by
    have h1 : f (algebraMap A C.ring π) = PowerSeries.X := hfx 0
    change PowerSeries.map eO.toRingHom (f (algebraMap A C.ring π)) = _
    rw [h1, PowerSeries.map_X]
  have hφy : φ y = PowerSeries.C (eO PowerSeries.X) + PowerSeries.X ^ N := by
    have h1 : f (algebraMap A C.ring y) =
        PowerSeries.C (PowerSeries.X : κ⟦X⟧) + PowerSeries.X ^ N := hfx 1
    change PowerSeries.map eO.toRingHom (f (algebraMap A C.ring y)) = _
    rw [h1, map_add, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    rfl
  refine ⟨{ K := K, v := v, ϖ := eO PowerSeries.X, ord_ϖ := hordX, φ := φ, injective := ?_,
            map_generator := hφπ, map_maximalIdeal := ?_, residue_surjective := ?_ }, ?_⟩
  · exact (PowerSeries.map_injective _ eO.injective).comp (hfinj.comp hinjA)
  · rw [hgen, Ideal.map_span, Set.image_pair, hφπ, hφy]
    have hXN : PowerSeries.X ^ N ∈ Ideal.span
        {(PowerSeries.X : PowerSeries v.valuationSubring)} :=
      Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (Nat.succ_pos _)
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro z (rfl | rfl)
      · exact Ideal.subset_span (Or.inr rfl)
      · refine add_mem (Ideal.subset_span (Or.inl rfl)) ?_
        exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ rfl)) hXN
    · rintro z (rfl | rfl)
      · have h1 : PowerSeries.X ^ N ∈ Ideal.span
            {(PowerSeries.X : PowerSeries v.valuationSubring),
              PowerSeries.C (eO PowerSeries.X) + PowerSeries.X ^ N} :=
          Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hXN
        have h2 := sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _
          (Set.mem_singleton (PowerSeries.C (eO PowerSeries.X) + PowerSeries.X ^ N)))) h1
        rwa [add_sub_cancel_right] at h2
      · exact Ideal.subset_span (Or.inl rfl)
  · intro c
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := A)
      (PowerSeries.constantCoeff (eO.symm c))
    refine ⟨a, ?_⟩
    have h1 : PowerSeries.constantCoeff (φ a) = eO (g1 (algebraMap A C.ring a)) := by
      change PowerSeries.constantCoeff (PowerSeries.map eO.toRingHom (f _)) = _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hf1]
      rfl
    have h2 : g1 (algebraMap A C.ring a) - eO.symm c ∈ maximalIdeal κ⟦X⟧ := by
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
        map_sub, hg1.2, hρA, ha, sub_self]
    have h3 := Ideal.mem_map_of_mem eO.toRingHom h2
    rw [hmax, map_sub] at h3
    change PowerSeries.constantCoeff (φ a) - c ∈ _
    rw [h1]
    rwa [show eO.toRingHom (eO.symm c) = c from eO.apply_symm_apply c] at h3
  · intro hdvd
    refine hmod (PowerSeries.ext fun i ↦ ?_)
    obtain ⟨z, hz⟩ := hdvd
    have h1 : eO (PowerSeries.coeff i (f b)) = eO PowerSeries.X * PowerSeries.coeff i z := by
      have h := congrArg (PowerSeries.coeff i) hz
      rw [PowerSeries.coeff_C_mul] at h
      rw [← h]
      exact (PowerSeries.coeff_map eO.toRingHom i (f b)).symm
    have h2 : PowerSeries.coeff i (f b) =
        PowerSeries.X * eO.symm (PowerSeries.coeff i z) := by
      have h := congrArg eO.symm h1
      rwa [eO.symm_apply_apply, map_mul, eO.symm_apply_apply] at h
    rw [PowerSeries.coeff_map, h2, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_zero]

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
  refine exists_transversalModel k A hdim π y ?_ hN₀
  have h1 : maximalIdeal (A ⧸ y₀.asIdeal) = Ideal.span {Ideal.Quotient.mk y₀.asIdeal y} :=
    ht.maximalIdeal_eq
  have : IsLocalHom (Ideal.Quotient.mk y₀.asIdeal) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have h2 : (maximalIdeal (A ⧸ y₀.asIdeal)).comap (Ideal.Quotient.mk y₀.asIdeal) =
      maximalIdeal A := by
    ext a
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, isUnit_map_iff]
  rw [← h2, h1, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, hπ, ← Ideal.span_union, Set.union_comm]
  rfl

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
