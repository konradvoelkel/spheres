import AtlasOfSpheres.MorelAffineLocal
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# The axiom (B5) through a power series ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

**The argument of this file is not Morel's.** Morel proves his axiom (B5) (*`𝔸¹`-algebraic
topology over a field*, manuscript, pp. 55 and 81–83) with Gabber's presentation lemma, because his
theories live on finitely generated fields. A `ResidueTheory` lives on all fields, so a local ring
`A` of dimension two may be mapped into a power series ring `O⟦X⟧` over a complete discrete
valuation ring `O`, and Weierstrass preparation replaces the presentation lemma.

* `ResidueTheory.Substitution`: the one property asked of the theory beyond (HA) and (B4). The
  entries of a class may be replaced by entries from another field that agree with them up to
  principal units: the residues do not change.
* `TransversalModel A π`: `A → O⟦X⟧`, injective, `π ↦ X`, `𝔪_A` generating the maximal ideal and
  surjective on residue fields.
* `ResidueTheory.residue_mem_unramified_of_transversalModel`: if for every `N ≠ 0` there is such a
  model with `N` not divisible by the uniformizer of `O`, then the residue at `(π)` of a class
  unramified elsewhere is unramified at the closed point. This is the inclusion `⊆` of (B5).
-/

universe u

open TauCeti Polynomial IsLocalRing

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Comparing orders along a map of fields -/

/-- A homomorphism from the fraction field of `A`, under which the elements outside the prime of
`y` are units for `w`, multiplies the order at `y` by the order of the image of a generator. -/
theorem ord_map_heightOnePoint {A : Type*} [CommRing A] [IsDomain A] (y : HeightOnePoint A)
    {F L : Type*} [Field F] [Field L] [Algebra A F] [IsFractionRing A F] (π : A)
    (hπ : y.asIdeal = Ideal.span {π}) (f : F →+* L) (w : Valuation L ℤᵐ⁰)
    (h : ∀ s : A, s ∉ y.asIdeal → w (f (algebraMap A F s)) = 1) (r : F) :
    w.ord (f r) = w.ord (f (algebraMap A F π)) * (y.valuation F).ord r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  set t := y.unit F π hπ with ht
  set k := (y.valuation F).ord r with hk
  set x : F := r * (t : F) ^ (-k) with hx
  have hx0 : x ≠ 0 := mul_ne_zero hr (zpow_ne_zero _ t.ne_zero)
  have hxo : (y.valuation F).ord x = 0 := by
    rw [hx, Valuation.ord_mul _ ((y.valuation F).ne_zero_iff.2 hr)
      ((y.valuation F).ne_zero_iff.2 (zpow_ne_zero _ t.ne_zero)), Valuation.ord_zpow,
      y.ord_unit F π hπ, ← hk]
    ring
  have hx1 : y.valuation F x = 1 := by
    rw [Valuation.valuation_eq_exp_neg_ord _ ((y.valuation F).ne_zero_iff.2 hx0), hxo, neg_zero,
      WithZero.exp_zero]
  obtain ⟨a, s, hs, e⟩ := (y.valuation_le_one_iff F x).1 hx1.le
  have ha : a ∉ y.asIdeal := fun ha ↦ by
    have h' := congrArg (y.valuation F) e
    rw [map_mul, hx1, one_mul, y.valuation_algebraMap_eq_one F hs] at h'
    exact ((y.valuation_algebraMap_lt_one_iff F a).2 ha).ne h'.symm
  have hw : w (f x) = 1 := by
    have h' := congrArg (fun z ↦ w (f z)) e
    simp only [map_mul] at h'
    rwa [h s hs, h a ha, mul_one] at h'
  have hxr : r = x * (t : F) ^ k := by
    rw [hx, mul_assoc, ← zpow_add₀ t.ne_zero, neg_add_cancel, zpow_zero, mul_one]
  have hfx : f x ≠ 0 := (_root_.map_ne_zero f).2 hx0
  have hft : f (t : F) ≠ 0 := (_root_.map_ne_zero f).2 t.ne_zero
  have h0 : w.ord (f x) = 0 := by rw [Valuation.ord_def, hw, WithZero.log_one, neg_zero]
  conv_lhs => rw [hxr]
  rw [map_mul, map_zpow₀, Valuation.ord_mul _ (w.ne_zero_iff.2 hfx)
    (w.ne_zero_iff.2 (zpow_ne_zero _ hft)), Valuation.ord_zpow, h0, zero_add, mul_comm]
  rfl

/-! ### The property of the theory -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- **Substitution of the entries.** For a class `α` there are finitely many units `a` of its
field, its entries, such that for two maps `φ : F → L ← K : ψ` and a choice `b a` of units of `K`
there is a class `β` over `K` which is unramified wherever all `b a` are units, and whose residues
in `L` agree with those of `α` wherever all `φ a / ψ (b a)` are principal units. It holds for a
theory whose classes are sums of symbols. -/
def Substitution : Prop :=
  ∀ (F : Type u) [Field F] (n : ℤ) (α : T.obj F n), ∃ E : Finset Fˣ,
    ∀ (K L : Type u) [Field K] [Field L] (φ : F →+* L) (ψ : K →+* L) (b : Fˣ → Kˣ),
      ∃ β : T.obj K n,
        (∀ y : Valuation K ℤᵐ⁰, (∀ a ∈ E, y.ord (b a : K) = 0) → β ∈ T.unramified y n) ∧
        ∀ (q : Valuation L ℤᵐ⁰) (t : Lˣ) (ht : q.ord (t : L) = 1),
          (∀ a ∈ E, q (φ (a : F) / ψ (b a : K) - 1) < 1) → ∀ (m : ℤ) (h : m + 1 = n),
            T.residue q t ht h (T.map φ n α) = T.residue q t ht h (T.map ψ n β)

end ResidueTheory

/-! ### The models -/

/-- **A model of `A` in a power series ring** in which the divisor of `π` is the axis `X = 0`:
`O` is the valuation ring of a discrete valuation `v` of `K`, complete, and `A → O⟦X⟧` is
injective, maps `π` to `X`, maps `𝔪_A` to a generating set of the maximal ideal and is surjective
on residue fields. For `A` regular of dimension two it is its completion with a coordinate
change. -/
structure TransversalModel (A : Type u) [CommRing A] [IsLocalRing A] (π : A) where
  /-- The fraction field of the coefficient ring. -/
  K : Type u
  [field : Field K]
  /-- The valuation of `K`. -/
  v : Valuation K ℤᵐ⁰
  /-- The uniformizer. -/
  ϖ : v.valuationSubring
  ord_ϖ : v.ord (ϖ : K) = 1
  [complete : IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
  /-- The map. -/
  φ : A →+* PowerSeries v.valuationSubring
  injective : Function.Injective φ
  map_generator : φ π = PowerSeries.X
  map_maximalIdeal :
    (maximalIdeal A).map φ =
      Ideal.span {PowerSeries.C ϖ, PowerSeries.X}
  residue_surjective : ∀ c : v.valuationSubring,
    ∃ a : A, PowerSeries.constantCoeff (φ a) - c ∈ maximalIdeal v.valuationSubring

attribute [instance] TransversalModel.field TransversalModel.complete

/-! ### Distinguished irreducible polynomials -/

section Distinguished

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- A monic divisor of a distinguished polynomial is distinguished. -/
theorem isDistinguishedAt_of_dvd {G P : O[X]} (hG : G.Monic) (hP : P.Monic)
    (hPd : P.IsDistinguishedAt (maximalIdeal O)) (h : G ∣ P) :
    G.IsDistinguishedAt (maximalIdeal O) := by
  have hPm : P.map (residue O) = X ^ P.natDegree := by
    refine Polynomial.ext fun i ↦ ?_
    rw [coeff_map, coeff_X_pow]
    split_ifs with hi
    · rw [hi, hP.coeff_natDegree, map_one]
    · rcases lt_or_gt_of_ne hi with hi | hi
      · exact (residue_eq_zero_iff _).2 (hPd.mem hi)
      · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]
  have hdvd := _root_.map_dvd (mapRingHom (residue O)) h
  rw [coe_mapRingHom, hPm] at hdvd
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X _).1 hdvd
  have hGm : G.map (residue O) = X ^ i :=
    eq_of_monic_of_associated (hG.map _) (monic_X_pow i) hi
  have hdeg : G.natDegree = i := by
    rw [← hG.natDegree_map (residue O), hGm, natDegree_X_pow]
  refine ⟨⟨fun {j} hj ↦ ?_⟩, hG⟩
  have h' := congrArg (fun p ↦ p.coeff j) hGm
  simp only [coeff_map, coeff_X_pow] at h'
  split_ifs at h' with hji
  · exact absurd hj (by omega)
  · exact (residue_eq_zero_iff _).1 h'

variable {G : O[X]} (hG : G.IsDistinguishedAt (maximalIdeal O))

include hG

/-- **Divisibility by a distinguished polynomial** in `O⟦X⟧` is divisibility in `O[X]`. -/
theorem coe_dvd_coe_iff (s : O[X]) : (G : PowerSeries O) ∣ (s : PowerSeries O) ↔ G ∣ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ _root_.map_dvd coeToPowerSeries.ringHom h⟩
  have e := (hG.algEquivQuotient).injective
    (a₁ := Ideal.Quotient.mk (Ideal.span {G}) s) (a₂ := 0)
  rw [map_zero] at e
  refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (e ?_))
  change Ideal.Quotient.mk (Ideal.span {(G : PowerSeries O)}) (s : PowerSeries O) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)

/-- Every power series is a polynomial modulo a distinguished polynomial. -/
theorem exists_coe_sub_mem (f : PowerSeries O) :
    ∃ r : O[X], f - (r : PowerSeries O) ∈ Ideal.span {(G : PowerSeries O)} := by
  obtain ⟨z, hz⟩ := (hG.algEquivQuotient).surjective
    (Ideal.Quotient.mk (Ideal.span {(G : PowerSeries O)}) f)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨r, Ideal.Quotient.eq.1 hz.symm⟩

/-- A distinguished irreducible polynomial is a prime element of `O⟦X⟧`. -/
theorem prime_coe (hirr : Irreducible G) : Prime (G : PowerSeries O) := by
  have h0 : (G : PowerSeries O) ≠ 0 := by
    rw [Ne, coe_eq_zero_iff]
    exact hirr.ne_zero
  have hp : (Ideal.span {G}).IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 (irreducible_iff_prime.1 hirr)
  have : IsDomain (O[X] ⧸ Ideal.span {G}) := Ideal.Quotient.isDomain _
  have : IsDomain (PowerSeries O ⧸ Ideal.span {(G : PowerSeries O)}) :=
    MulEquiv.isDomain (O[X] ⧸ Ideal.span {G}) (hG.algEquivQuotient).symm.toRingEquiv.toMulEquiv
  exact (Ideal.span_singleton_prime h0).1 ((Ideal.Quotient.isDomain_iff_prime _).1 this)

end Distinguished

/-! ### The proof -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

section Model

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] {π : A}
  (D : TransversalModel A π)

local instance : IsDiscreteValuationRing D.v.valuationSubring :=
  isDiscreteValuationRing_of_ord_eq_one D.v D.ord_ϖ

/-- The fraction field of `O⟦X⟧`. -/
local notation "L" => FractionRing (PowerSeries D.v.valuationSubring)

/-- `K → Frac O⟦X⟧`. -/
def coeffHom : D.K →+* FractionRing (PowerSeries D.v.valuationSubring) :=
  IsFractionRing.lift (A := D.v.valuationSubring) (K := D.K)
    (g := (algebraMap (PowerSeries D.v.valuationSubring) (FractionRing (PowerSeries
        D.v.valuationSubring))).comp PowerSeries.C)
    ((IsFractionRing.injective (PowerSeries D.v.valuationSubring)
      (FractionRing (PowerSeries D.v.valuationSubring))).comp PowerSeries.C_injective)

theorem coeffHom_coe (c : D.v.valuationSubring) :
    coeffHom D (c : D.K) = algebraMap _ (FractionRing (PowerSeries D.v.valuationSubring))
        (PowerSeries.C c) :=
  IsFractionRing.lift_algebraMap _ c

/-- `K[X] → Frac O⟦X⟧`. -/
def polyHom : D.K[X] →+* FractionRing (PowerSeries D.v.valuationSubring) :=
  eval₂RingHom (coeffHom D) (algebraMap (PowerSeries D.v.valuationSubring) (FractionRing
      (PowerSeries D.v.valuationSubring))
    PowerSeries.X)

theorem polyHom_fracPoly (p : D.v.valuationSubring[X]) :
    polyHom D (fracPoly D.v p) =
      algebraMap _ (FractionRing (PowerSeries D.v.valuationSubring)) (p :
          PowerSeries D.v.valuationSubring) := by
  have h : (polyHom D).comp (fracPoly D.v) =
      (algebraMap (PowerSeries D.v.valuationSubring) (FractionRing (PowerSeries
          D.v.valuationSubring))).comp
        coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · change eval₂ (coeffHom D) (algebraMap (PowerSeries D.v.valuationSubring) (FractionRing
        (PowerSeries D.v.valuationSubring))
          PowerSeries.X) (fracPoly D.v (C c)) = algebraMap (PowerSeries D.v.valuationSubring)
        (FractionRing (PowerSeries D.v.valuationSubring)) ((C c : Polynomial D.v.valuationSubring) :
          PowerSeries D.v.valuationSubring)
      rw [fracPoly_C, eval₂_C, coeffHom_coe, coe_C]
    · change eval₂ (coeffHom D) (algebraMap (PowerSeries D.v.valuationSubring) (FractionRing
        (PowerSeries D.v.valuationSubring))
          PowerSeries.X) (Polynomial.map (algebraMap D.v.valuationSubring D.K) X) =
        algebraMap (PowerSeries D.v.valuationSubring) (FractionRing (PowerSeries
            D.v.valuationSubring))
          ((X : Polynomial D.v.valuationSubring) : PowerSeries D.v.valuationSubring)
      rw [Polynomial.map_X, eval₂_X, coe_X]
  exact RingHom.congr_fun h p

theorem polyHom_injective : Function.Injective (polyHom D) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  obtain ⟨a, d, hd, e⟩ := exists_fracPoly_eq (v := D.v) p
  have h := congrArg (polyHom D) e
  rw [polyHom_fracPoly, map_mul, hp, mul_zero,
    map_eq_zero_iff _ (IsFractionRing.injective (PowerSeries D.v.valuationSubring) L),
        coe_eq_zero_iff] at h
  rw [h, map_zero] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (C_ne_zero.2 hd)

/-- **`K(X) → Frac O⟦X⟧`.** -/
def lineHom : RatFunc D.K →+* FractionRing (PowerSeries D.v.valuationSubring) :=
  IsFractionRing.lift (A := D.K[X]) (K := RatFunc D.K) (polyHom_injective D)

theorem lineHom_algebraMap (p : D.K[X]) :
    lineHom D (algebraMap _ (RatFunc D.K) p) = polyHom D p :=
  IsFractionRing.lift_algebraMap _ p

theorem lineHom_gaussEv (p : D.v.valuationSubring[X]) :
    lineHom D (gaussEv D.v p) = algebraMap _ (FractionRing (PowerSeries D.v.valuationSubring)) (p :
        PowerSeries D.v.valuationSubring) := by
  change lineHom D (algebraMap _ (RatFunc D.K) (fracPoly D.v p)) = _
  rw [lineHom_algebraMap, polyHom_fracPoly]

/-- The point of `O⟦X⟧` of a distinguished irreducible polynomial. -/
def modelPoint {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    HeightOnePoint (PowerSeries D.v.valuationSubring) :=
  HeightOnePoint.ofPrime (G : PowerSeries D.v.valuationSubring) (prime_coe hG hirr)

@[simp]
theorem asIdeal_modelPoint {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    (modelPoint D hG hirr).asIdeal = Ideal.span {(G : PowerSeries D.v.valuationSubring)} :=
  rfl

/-- The valuation of `Frac O⟦X⟧` at the point of a distinguished irreducible polynomial. -/
def modelVal {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    Valuation (FractionRing (PowerSeries D.v.valuationSubring)) ℤᵐ⁰ :=
  (modelPoint D hG hirr).valuation (FractionRing (PowerSeries D.v.valuationSubring))

/-- The polynomial itself, as the uniformizer of its point. -/
def modelUnit {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    (FractionRing (PowerSeries D.v.valuationSubring))ˣ :=
  (modelPoint D hG hirr).unit (FractionRing (PowerSeries D.v.valuationSubring))
    (G : PowerSeries D.v.valuationSubring) (asIdeal_modelPoint D hG hirr)

theorem ord_modelUnit {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    (modelVal D hG hirr).ord (modelUnit D hG hirr : FractionRing _) = 1 :=
  (modelPoint D hG hirr).ord_unit (FractionRing (PowerSeries D.v.valuationSubring)) _
    (asIdeal_modelPoint D hG hirr)

theorem coe_modelUnit {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    (modelUnit D hG hirr : FractionRing (PowerSeries D.v.valuationSubring)) =
      algebraMap _ _ (G : PowerSeries D.v.valuationSubring) :=
  rfl

/-- The point of the line over `K` of a monic irreducible polynomial over `O`. -/
def linePoint {G : D.v.valuationSubring[X]} (hm : G.Monic) (hirr : Irreducible G) :
    MonicIrreducible D.K :=
  ⟨fracPoly D.v G, hm.map _,
    (hm.irreducible_iff_irreducible_map_fraction_map (K := D.K)).1 hirr⟩

section Point

variable {G : D.v.valuationSubring[X]}
  (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G)

/-- Polynomials prime to the point stay units along `K(X) → Frac O⟦X⟧`. -/
theorem valuation_lineHom_eq_one (s : D.K[X]) (hs : ¬ fracPoly D.v G ∣ s) :
    modelVal D hG hirr
      (lineHom D (algebraMap _ (RatFunc D.K) s)) = 1 := by
  obtain ⟨a, d, hd, e⟩ := exists_fracPoly_eq (v := D.v) s
  have ha : ¬ G ∣ a := fun h ↦ by
    have h' := _root_.map_dvd (fracPoly D.v) h
    rw [e] at h'
    have hu : IsUnit (C (d : D.K)) := isUnit_C.2 (isUnit_iff_ne_zero.2 hd)
    exact hs ((hu.dvd_mul_left).1 h')
  have hC : ¬ G ∣ C d := fun h ↦ by
    have h' := natDegree_le_of_dvd h (C_ne_zero.2 fun h0 : d = 0 ↦ hd (by rw [h0]; rfl))
    rw [natDegree_C, Nat.le_zero] at h'
    exact hirr.not_isUnit (by rw [hG.monic.natDegree_eq_zero.1 h']; exact isUnit_one)
  have key : ∀ p : D.v.valuationSubring[X], ¬ G ∣ p → modelVal D hG hirr
      (algebraMap _ L (p : PowerSeries D.v.valuationSubring)) = 1 := fun p hp ↦ by
    refine (modelPoint D hG hirr).valuation_algebraMap_eq_one (FractionRing (PowerSeries
        D.v.valuationSubring)) fun h ↦ hp ?_
    rw [asIdeal_modelPoint, Ideal.mem_span_singleton] at h
    exact (coe_dvd_coe_iff hG p).1 h
  have h := congrArg (fun p ↦ modelVal D hG hirr
    (lineHom D (algebraMap _ (RatFunc D.K) p))) e
  simp only [map_mul] at h
  have h1 : lineHom D (algebraMap _ (RatFunc D.K) (fracPoly D.v a)) =
      algebraMap _ L (a : PowerSeries D.v.valuationSubring) := lineHom_gaussEv D a
  have h2 : lineHom D (algebraMap _ (RatFunc D.K) (C (d : D.K))) =
      algebraMap _ L ((C d : Polynomial D.v.valuationSubring) :
          PowerSeries D.v.valuationSubring) := by
    rw [← lineHom_gaussEv]
    change _ = lineHom D (algebraMap _ _ (fracPoly D.v (C d)))
    rw [fracPoly_C]
  rw [h1, h2, key a ha, key _ hC, one_mul] at h
  exact h.symm

/-- **The order is preserved** along `K(X) → Frac O⟦X⟧` at a distinguished point. -/
theorem ord_lineHom (r : RatFunc D.K) :
    (modelVal D hG hirr).ord (lineHom D r) =
      (linePoint D hG.monic hirr).valuation.ord r := by
  set P := linePoint D hG.monic hirr with hP
  have hprime : Prime P.1 := irreducible_iff_prime.1 P.2.2
  set y : HeightOnePoint D.K[X] := HeightOnePoint.ofPrime P.1 hprime with hy
  have hyv : y.valuation (RatFunc D.K) = P.valuation := by
    refine (y.eq_valuation (RatFunc D.K) P.valuation (fun a ↦ ?_) (fun a ↦ ?_) P.unit
      P.ord_unit).symm
    · exact P.heightOneSpectrum.valuation_le_one a
    · rw [P.valuation_algebraMap_lt_one_iff]
      exact (Ideal.mem_span_singleton).symm
  have h := ord_map_heightOnePoint y (F := RatFunc D.K) P.1
    (HeightOnePoint.asIdeal_ofPrime _ _) (lineHom D)
    (modelVal D hG hirr) (fun s hs ↦ valuation_lineHom_eq_one D hG hirr s
      fun hd ↦ hs (Ideal.mem_span_singleton.2 hd)) r
  have h1 : (modelVal D hG hirr).ord
      (lineHom D (algebraMap _ (RatFunc D.K) P.1)) = 1 := by
    have e : lineHom D (algebraMap _ (RatFunc D.K) P.1) = algebraMap _ L (G :
        PowerSeries D.v.valuationSubring) :=
      lineHom_gaussEv D G
    rw [e]
    exact (modelPoint D hG hirr).ord_algebraMap_generator L rfl
  rw [h, h1, one_mul, hyv]

end Point

/-- The point of `A` under a distinguished point of the model. -/
theorem exists_contraction [UniqueFactorizationMonoid A] (hdim : ringKrullDim A = 2)
    {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G)
    {c : A} (hc : c ≠ 0) (hGc : (G : PowerSeries D.v.valuationSubring) ∣ D.φ c) :
    ∃ p : HeightOnePoint A,
      p.asIdeal = (modelPoint D hG hirr).asIdeal.comap D.φ := by
  set I := (modelPoint D hG hirr).asIdeal.comap D.φ with hI
  have hIp : I.IsPrime := Ideal.comap_isPrime D.φ _
  have hcI : c ∈ I := by
    change D.φ c ∈ Ideal.span {(G : PowerSeries D.v.valuationSubring)}
    exact Ideal.mem_span_singleton.2 hGc
  have hbot : I ≠ ⊥ := fun h ↦ hc (by rw [h] at hcI; exact (Submodule.mem_bot A).1 hcI)
  -- the point is not the closed point
  have hmax : I ≠ maximalIdeal A := fun h ↦ by
    have hle : (maximalIdeal A).map D.φ ≤ (modelPoint D hG hirr).asIdeal :=
      Ideal.map_le_iff_le_comap.2 (h ▸ le_rfl)
    rw [D.map_maximalIdeal, Ideal.span_le] at hle
    have h1 : PowerSeries.C D.ϖ ∈ (modelPoint D hG hirr).asIdeal :=
      hle (Set.mem_insert _ _)
    rw [asIdeal_modelPoint, Ideal.mem_span_singleton, ← coe_C] at h1
    have h2 := (coe_dvd_coe_iff hG _).1 h1
    have h3 := natDegree_le_of_dvd h2 (C_ne_zero.2 (uniformizer_ne_zero D.ord_ϖ))
    rw [natDegree_C, Nat.le_zero] at h3
    exact hirr.not_isUnit (by rw [hG.monic.natDegree_eq_zero.1 h3]; exact isUnit_one)
  have hlt : I < maximalIdeal A := lt_of_le_of_ne (le_maximalIdeal hIp.ne_top) hmax
  have h2 : (maximalIdeal A).height = 2 := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hdim] at h
    exact WithBot.coe_injective h
  have : I.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
  have h3 := Ideal.height_strict_mono_of_isPrime hlt
  rw [h2] at h3
  have h4 : I.height ≠ 0 := fun h ↦ by
    have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have : (⊥ : Ideal A).FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
    have h' := Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.2 hbot)
    rw [h, Ideal.height_bot] at h'
    exact lt_irrefl _ h'
  have h5 : I.height = 1 := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h3)
    rw [← hk] at h3 h4 ⊢
    have h3' : k < 2 := by exact_mod_cast h3
    have h4' : k ≠ 0 := by exact_mod_cast h4
    have : k = 1 := by omega
    rw [this, Nat.cast_one]
  exact ⟨HeightOnePoint.ofHeight I h5, rfl⟩

/-- `Frac A → Frac O⟦X⟧`. -/
def ringHomOfModel (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] :
    F →+* FractionRing (PowerSeries D.v.valuationSubring) :=
  IsFractionRing.lift (A := A) (K := F)
    (g := (algebraMap (PowerSeries D.v.valuationSubring) (FractionRing (PowerSeries
        D.v.valuationSubring))).comp D.φ)
    ((IsFractionRing.injective (PowerSeries D.v.valuationSubring)
      (FractionRing (PowerSeries D.v.valuationSubring))).comp D.injective)

theorem ringHomOfModel_algebraMap (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (a : A) : ringHomOfModel D F (algebraMap A F a) = algebraMap _ (FractionRing (PowerSeries
        D.v.valuationSubring)) (D.φ a) :=
  IsFractionRing.lift_algebraMap _ a

set_option maxHeartbeats 1000000 in
-- The valuation of a point of `O⟦X⟧` is expensive to unify.
/-- The residues along `Frac A → Frac O⟦X⟧` at a distinguished point. -/
theorem exists_residue_ringHomOfModel (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G)
    (p : HeightOnePoint A) (hp : p.asIdeal = (modelPoint D hG hirr).asIdeal.comap D.φ)
    (π' : A) (hπ' : p.asIdeal = Ideal.span {π'}) {m n : ℤ} (h : m + 1 = n)
    (α : T.obj F n) (t : (FractionRing (PowerSeries D.v.valuationSubring))ˣ)
    (ht : (modelVal D hG hirr).ord (t : FractionRing _) = 1)
    (hα : T.residue (p.valuation F) (p.unit F π' hπ') (p.ord_unit F π' hπ') h α = 0) :
    T.residue (modelVal D hG hirr) t ht h
      (T.map (ringHomOfModel D F) n α) = 0 := by
  set z := modelPoint D hG hirr with hz
  set f := ringHomOfModel D F with hf
  have h1 : ∀ s : A, s ∉ p.asIdeal → modelVal D hG hirr (f (algebraMap A F s)) = 1 := by
    intro s hs
    rw [hf, ringHomOfModel_algebraMap]
    refine z.valuation_algebraMap_eq_one _ fun h ↦ hs ?_
    rw [hp]
    exact h
  have hord := ord_map_heightOnePoint p (F := F) π' hπ' f (modelVal D hG hirr) h1
  have hpos : 0 < (modelVal D hG hirr).ord (f (algebraMap A F π')) := by
    have hmem : D.φ π' ∈ z.asIdeal := by
      have : π' ∈ p.asIdeal := hπ' ▸ Ideal.mem_span_singleton_self π'
      rw [hp] at this
      exact this
    have hlt : modelVal D hG hirr (algebraMap _ _ (D.φ π')) < 1 :=
      (z.valuation_algebraMap_lt_one_iff (FractionRing (PowerSeries D.v.valuationSubring)) _).2 hmem
    rw [← ringHomOfModel_algebraMap D F, ← hf] at hlt
    have h0 : f (algebraMap A F π') ≠ 0 := by
      refine (_root_.map_ne_zero f).2 ((map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ?_)
      intro h0
      exact p.asIdeal_ne_bot (by rw [hπ', h0, Ideal.span_singleton_eq_bot])
    rw [Valuation.valuation_eq_exp_neg_ord _ ((modelVal D hG hirr).ne_zero_iff.2 h0),
      ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    omega
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hpos.le
  obtain ⟨κf, -, hB⟩ := T.residue_map f (p.valuation F) (modelVal D hG hirr)
    (p.unit F π' hπ') (p.ord_unit F π' hπ') t ht e (by omega)
    (fun r ↦ by rw [hord r, he]) h
  rw [hB α, hα]
  simp

set_option maxHeartbeats 1000000 in
-- The valuation of a point of `O⟦X⟧` is expensive to unify.
/-- The residues along `K(X) → Frac O⟦X⟧` at a distinguished point: the residue field is the
same. -/
theorem exists_residue_lineHom {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G) :
    ∃ κf : IsLocalRing.ResidueField (linePoint D hG.monic hirr).valuation.valuationSubring →+*
        IsLocalRing.ResidueField
          (modelVal D hG hirr).valuationSubring,
      Function.Bijective κf ∧
      (∀ a : D.v.valuationSubring[X],
        κf ((linePoint D hG.monic hirr).residueHom (fracPoly D.v a)) =
          (modelPoint D hG hirr).toResidueField (FractionRing (PowerSeries D.v.valuationSubring))
            (a : PowerSeries D.v.valuationSubring)) ∧
      ∀ (m n : ℤ) (h : m + 1 = n) (β : T.obj (RatFunc D.K) n),
        T.residue (modelVal D hG hirr)
            (modelUnit D hG hirr)
            (ord_modelUnit D hG hirr) h
            (T.map (lineHom D) n β) =
          T.map κf m (T.residue (linePoint D hG.monic hirr).valuation
            (linePoint D hG.monic hirr).unit (linePoint D hG.monic hirr).ord_unit h β) := by
  set z := modelPoint D hG hirr with hz
  set P := linePoint D hG.monic hirr with hP
  have hord : ∀ r : RatFunc D.K, (modelVal D hG hirr).ord (lineHom D r) =
      (1 : ℕ) * P.valuation.ord r := fun r ↦ by
    rw [Nat.cast_one, one_mul]
    exact ord_lineHom D hG hirr r
  have hres := fun (m n : ℤ) (h : m + 1 = n) ↦ T.residue_map (lineHom D) P.valuation
    (modelVal D hG hirr) P.unit P.ord_unit
    (modelUnit D hG hirr) (ord_modelUnit D hG hirr) 1
    one_pos hord h
  obtain ⟨κf, hκ, -⟩ := hres 0 1 (zero_add 1)
  have hκa : ∀ a : D.v.valuationSubring[X], κf (P.residueHom (fracPoly D.v a)) =
      z.toResidueField (FractionRing (PowerSeries D.v.valuationSubring)) (a :
          PowerSeries D.v.valuationSubring) := fun a ↦ by
    refine hκ ⟨_, P.valuation_algebraMap_le_one (fracPoly D.v a)⟩
      ⟨_, z.valuation_algebraMap_le_one (FractionRing (PowerSeries D.v.valuationSubring)) (a :
          PowerSeries _)⟩ ?_
    exact (lineHom_gaussEv D a).symm
  have hsurj : Function.Surjective κf := by
    have hS : ∀ s : PowerSeries D.v.valuationSubring,
        z.toResidueField (FractionRing (PowerSeries D.v.valuationSubring)) s ∈ κf.fieldRange :=
            fun s ↦ by
      obtain ⟨r, hr⟩ := exists_coe_sub_mem hG s
      refine ⟨P.residueHom (fracPoly D.v r), (hκa r).trans ?_⟩
      have h0 := (z.toResidueField_eq_zero_iff (FractionRing (PowerSeries D.v.valuationSubring))
        _).2 hr
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    suffices ∀ w : z.ResidueField (FractionRing (PowerSeries D.v.valuationSubring)),
        w ∈ κf.fieldRange from this
    intro w
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective
      (PowerSeries D.v.valuationSubring ⧸ z.asIdeal) w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← e, z.algebraMap_quotient_mk, z.algebraMap_quotient_mk]
    exact div_mem (hS a) (hS b)
  refine ⟨κf, ⟨κf.injective, hsurj⟩, hκa, fun m n h β ↦ ?_⟩
  obtain ⟨κg, hκg, hB⟩ := hres m n h
  have e : κg = κf := RingHom.ext fun r ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx : modelVal D hG hirr (lineHom D x) ≤ 1 := by
      have h0 := x.2
      rcases eq_or_ne (x : RatFunc D.K) 0 with h | h
      · rw [h, map_zero, map_zero]
        exact zero_le'
      rw [Valuation.mem_valuationSubring_iff, le_one_iff_zero_le_ord _ h] at h0
      rw [le_one_iff_zero_le_ord _ ((_root_.map_ne_zero _).2 h), ord_lineHom D hG hirr]
      exact h0
    rw [hκg x ⟨_, hx⟩ rfl, hκ x ⟨_, hx⟩ rfl]
  have hu : (modelVal D hG hirr).unitPartResidue
      (modelUnit D hG hirr) (ord_modelUnit D hG hirr)
      (Units.map (lineHom D : RatFunc D.K →* FractionRing _) P.unit) = 1 := by
    have : Units.map (lineHom D : RatFunc D.K →* FractionRing _) P.unit =
        modelUnit D hG hirr :=
      Units.ext (lineHom_gaussEv D G)
    rw [this, Valuation.unitPartResidue_self]
  rw [hB β, Finset.sum_range_one, pow_zero, T.act_one, hu, T.act_one, e]

end Model

set_option maxHeartbeats 2000000 in
-- One proof with many terms in the residue fields of the points of `O⟦X⟧`.
/-- **The inclusion `⊆` of (B5)**, for a ring with enough models: the residue at `(π)` of a class
that is unramified at all other points of codimension one is unramified at the closed point of the
divisor. -/
theorem residue_mem_unramified_of_transversalModel (hHA : T.HA) (hB : T.B4)
    (hS : T.Substitution) {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A] (hdim : ringKrullDim A = 2)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] (y₀ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (π : A) (hπ : y₀.asIdeal = Ideal.span {π})
    {m n : ℤ} (h : m + 1 = n)
    (hmodel : ∀ N : A, N ≠ 0 →
      ∃ D : TransversalModel A π, ¬ PowerSeries.C D.ϖ ∣ D.φ N)
    (α : T.obj F n) (hα : α ∈ (T.unramifiedTheory n).unramifiedAway F y₀) :
    T.residue (y₀.valuation F) (y₀.unit F π hπ) (y₀.ord_unit F π hπ) h α ∈
      T.unramified (y₀.closedValuation F) m := by
  classical
  have hπ0 : π ≠ 0 := fun h0 ↦
    y₀.asIdeal_ne_bot (by rw [hπ, h0, Ideal.span_singleton_eq_bot])
  -- the entries of `α`, as fractions
  obtain ⟨E, hE⟩ := hS F n α
  choose num den hden hfrac using fun a : Fˣ ↦ IsFractionRing.div_surjective A (a : F)
  have hden0 : ∀ a, den a ≠ 0 := fun a ↦ nonZeroDivisors.ne_zero (hden a)
  have hnum0 : ∀ a, num a ≠ 0 := fun a h0 ↦ by
    have := hfrac a
    rw [h0, map_zero, zero_div] at this
    exact a.ne_zero this.symm
  set Cs : Finset A := E.image num ∪ E.image den with hCs
  have hCs0 : ∀ c ∈ Cs, c ≠ 0 := fun c hc ↦ by
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      exact hnum0 a
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      exact hden0 a
  obtain ⟨D, hD⟩ := hmodel (π * ∏ c ∈ Cs, c)
    (mul_ne_zero hπ0 (Finset.prod_ne_zero_iff.2 hCs0))
  have : IsDiscreteValuationRing D.v.valuationSubring :=
    isDiscreteValuationRing_of_ord_eq_one D.v D.ord_ϖ
  have hmaxO : maximalIdeal D.v.valuationSubring = Ideal.span {D.ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
      ((prime_C_iff.1 (irreducible_iff_prime.1
        (irreducible_C_uniformizer D.ord_ϖ))).irreducible)
  -- Weierstrass preparation
  have hW : ∀ c ∈ Cs, ∃ (W : D.v.valuationSubring[X]) (U : PowerSeries D.v.valuationSubring),
      W.IsDistinguishedAt (maximalIdeal D.v.valuationSubring) ∧ IsUnit U ∧
        D.φ c = (W : PowerSeries D.v.valuationSubring) * U := by
    intro c hc
    have hres : (D.φ c).map (IsLocalRing.residue D.v.valuationSubring) ≠ 0 := fun h0 ↦ by
      have hdvd : ∀ k, D.ϖ ∣ PowerSeries.coeff k (D.φ c) := fun k ↦ by
        rw [← Ideal.mem_span_singleton, ← hmaxO, ← residue_eq_zero_iff,
          ← PowerSeries.coeff_map, h0, map_zero]
      have : PowerSeries.C D.ϖ ∣ D.φ c := by
        choose q hq using hdvd
        refine ⟨PowerSeries.mk q, PowerSeries.ext fun k ↦ ?_⟩
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hq]
      refine hD (this.trans ?_)
      rw [map_mul, map_prod]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hc) _
    have hw := PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hres
    exact ⟨_, _, hw.isDistinguishedAt, hw.isUnit,
      PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit hres⟩
  choose! W U hWd hUu hWU using hW
  set P : D.v.valuationSubring[X] := X * ∏ c ∈ Cs, W c with hPdef
  have hXd : (X : D.v.valuationSubring[X]).IsDistinguishedAt
      (maximalIdeal D.v.valuationSubring) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_X⟩
    rw [natDegree_X, Nat.lt_one_iff] at hk
    rw [hk, coeff_X_zero]
    exact zero_mem _
  have hprodd : (∏ c ∈ Cs, W c).IsDistinguishedAt (maximalIdeal D.v.valuationSubring) := by
    refine Finset.prod_induction _ (fun p : D.v.valuationSubring[X] ↦
      p.IsDistinguishedAt (maximalIdeal D.v.valuationSubring))
      (fun _ _ ha hb ↦ ha.mul hb) ⟨⟨fun {k} hk ↦ ?_⟩, monic_one⟩ hWd
    rw [natDegree_one] at hk
    exact absurd hk (Nat.not_lt_zero _)
  have hPd : P.IsDistinguishedAt (maximalIdeal D.v.valuationSubring) := hXd.mul hprodd
  have hWP : ∀ c ∈ Cs, W c ∣ P := fun c hc ↦
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hc) _
  -- the units modulo `P` as polynomials
  have hr : ∀ c ∈ Cs, ∃ r : D.v.valuationSubring[X],
      U c - (r : PowerSeries D.v.valuationSubring) ∈
        Ideal.span {(P : PowerSeries D.v.valuationSubring)} :=
    fun c _ ↦ exists_coe_sub_mem hPd (U c)
  choose! r hr using hr
  have hr0 : ∀ c ∈ Cs, IsUnit ((r c).coeff 0) := fun c hc ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (hr c hc)
    have h0 := congrArg PowerSeries.constantCoeff hq
    have hP0 : PowerSeries.constantCoeff (P : PowerSeries D.v.valuationSubring) = 0 := by
      rw [constantCoeff_coe, hPdef, coeff_X_mul_zero]
    rw [map_sub, map_mul, hP0, zero_mul, sub_eq_zero, constantCoeff_coe] at h0
    exact h0 ▸ (PowerSeries.isUnit_iff_constantCoeff.1 (hUu c hc))
  have hres0 : ∀ c ∈ Cs, IsLocalRing.residue D.v.valuationSubring ((r c).coeff 0) ≠ 0 := fun c hc ↦
    (residue_ne_zero_iff_isUnit _).2 (hr0 c hc)
  have hruS : ∀ c ∈ Cs, IsUnit (r c : PowerSeries D.v.valuationSubring) := fun c hc ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
    exact hr0 c hc
  -- the new entries
  set bp : A → D.v.valuationSubring[X] := fun c ↦ W c * r c with hbp
  have hbpres : ∀ c ∈ Cs, resPoly D.v (bp c) ≠ 0 := fun c hc ↦ by
    rw [hbp, map_mul]
    refine mul_ne_zero ((hWd c hc).monic.map _).ne_zero fun h0 ↦ hres0 c hc ?_
    have := congrArg (fun p ↦ p.coeff 0) h0
    simpa [resPoly, coeff_map] using this
  have hbp0 : ∀ c ∈ Cs, gaussEv D.v (bp c) ≠ 0 := fun c hc h0 ↦ by
    refine hbpres c hc ?_
    have : bp c = 0 := fracPoly_injective D.v
      (RatFunc.algebraMap_injective D.K (by rw [map_zero, map_zero]; exact h0))
    rw [this, map_zero]
  have hmemnum : ∀ a ∈ E, num a ∈ Cs := fun a ha ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hmemden : ∀ a ∈ E, den a ∈ Cs := fun a ha ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  set b : Fˣ → (RatFunc D.K)ˣ := fun a ↦
    if ha : a ∈ E then
      Units.mk0 _ (hbp0 _ (hmemnum a ha)) / Units.mk0 _ (hbp0 _ (hmemden a ha))
    else 1 with hb
  have hbE : ∀ a ∈ E, (b a : RatFunc D.K) =
      gaussEv D.v (bp (num a)) / gaussEv D.v (bp (den a)) := fun a ha ↦ by
    rw [hb]
    simp only [dif_pos ha, Units.val_div_eq_div_val, Units.val_mk0]
  obtain ⟨β, hβunr, hβres⟩ := hE (RatFunc D.K) (FractionRing (PowerSeries D.v.valuationSubring))
    (ringHomOfModel D F) (lineHom D) b
  -- at the distinguished points dividing `P` the new and the old entries agree
  have hprinc : ∀ (G : D.v.valuationSubring[X])
      (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G),
      G ∣ P → ∀ a ∈ E, modelVal D hG hirr
        (ringHomOfModel D F (a : F) / lineHom D (b a : RatFunc D.K) - 1) < 1 := by
    intro G hG hirr hGP a ha
    set z := modelPoint D hG hirr with hz
    have hPz : (P : PowerSeries D.v.valuationSubring) ∈ z.asIdeal :=
      Ideal.mem_span_singleton.2 (_root_.map_dvd coeToPowerSeries.ringHom hGP)
    have key : ∀ c ∈ Cs, ∃ w : FractionRing (PowerSeries D.v.valuationSubring),
        algebraMap _ _ (D.φ c) = w * lineHom D (gaussEv D.v (bp c)) ∧
        modelVal D hG hirr (w - 1) < 1 := by
      intro c hc
      have hrz : (r c : PowerSeries D.v.valuationSubring) ∉ z.asIdeal := fun h ↦
        z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (hruS c hc))
      have hr0' : algebraMap _ (FractionRing (PowerSeries D.v.valuationSubring))
          (r c : PowerSeries D.v.valuationSubring) ≠ 0 :=
        ((hruS c hc).map _).ne_zero
      refine ⟨algebraMap _ _ (U c) / algebraMap _ _ (r c : PowerSeries D.v.valuationSubring),
        ?_, ?_⟩
      · rw [lineHom_gaussEv, hbp]
        simp only [coe_mul, map_mul]
        rw [hWU c hc, map_mul]
        field_simp
      · change z.valuation (FractionRing (PowerSeries D.v.valuationSubring)) (_ - 1) < 1
        rw [div_sub_one hr0', ← map_sub, map_div₀,
          z.valuation_algebraMap_eq_one (FractionRing (PowerSeries D.v.valuationSubring)) hrz,
              div_one,
          z.valuation_algebraMap_lt_one_iff]
        have hle : Ideal.span {(P : PowerSeries D.v.valuationSubring)} ≤ z.asIdeal := by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          exact hPz
        exact hle (hr c hc)
    obtain ⟨w₁, e₁, h₁⟩ := key _ (hmemnum a ha)
    obtain ⟨w₂, e₂, h₂⟩ := key _ (hmemden a ha)
    have hw₂ : modelVal D hG hirr w₂ = 1 := by
      have := (modelVal D hG hirr).map_one_add_of_lt h₂
      rwa [add_sub_cancel] at this
    have hw₂0 : w₂ ≠ 0 := (modelVal D hG hirr).ne_zero_iff.1 (by rw [hw₂]; exact one_ne_zero)
    have hb1 := (_root_.map_ne_zero (lineHom D)).2 (hbp0 _ (hmemnum a ha))
    have hb2 := (_root_.map_ne_zero (lineHom D)).2 (hbp0 _ (hmemden a ha))
    have e : ringHomOfModel D F (a : F) / lineHom D (b a : RatFunc D.K) = w₁ / w₂ := by
      conv_lhs => rw [← hfrac a]
      rw [hbE a ha, map_div₀, map_div₀, ringHomOfModel_algebraMap, ringHomOfModel_algebraMap,
        e₁, e₂]
      field_simp
    rw [e, div_sub_one hw₂0, map_div₀, hw₂, div_one,
      show w₁ - w₂ = (w₁ - 1) - (w₂ - 1) by ring]
    exact (modelVal D hG hirr).map_sub_lt h₁ h₂
  -- the two points `X = 0`
  set P₀ : MonicIrreducible D.K := linePoint D hXd.monic irreducible_X with hP₀
  have hXP : (X : D.v.valuationSubring[X]) ∣ P := Dvd.intro _ rfl
  -- the residues of `β` at the other points of the generic fibre through `X = 0` vanish
  set Q : MonicIrreducible (IsLocalRing.ResidueField D.v.valuationSubring) :=
    ⟨X, monic_X, irreducible_X⟩ with hQ
  obtain ⟨u, ι, hu⟩ := exists_isLift_gauss D.ord_ϖ
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k + 1 = m := ⟨m - 1, by omega⟩
  have hβP : ∀ P' : MonicIrreducible D.K, Meets Q P' → P' ≠ P₀ →
      T.residue P'.valuation P'.unit P'.ord_unit h β = 0 := by
    intro P' hmeet hne
    by_cases hdvd : P'.1 ∣ fracPoly D.v P
    · obtain ⟨G, hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := D.K) hPd.monic hdvd
      rw [P'.2.1.leadingCoeff, C_1, mul_one] at hG
      have hGm : G.Monic := by
        refine (IsFractionRing.injective D.v.valuationSubring D.K).monic_map_iff.2 ?_
        rw [hG]
        exact P'.2.1
      have hGirr : Irreducible G :=
        (hGm.irreducible_iff_irreducible_map_fraction_map (K := D.K)).2 (hG ▸ P'.2.2)
      have hGP : G ∣ P := by
        refine (map_dvd_map _ (IsFractionRing.injective D.v.valuationSubring D.K) hGm).1 ?_
        rw [hG]
        exact hdvd
      have hGd := isDistinguishedAt_of_dvd hGm hPd.monic hPd hGP
      have hPP : P' = linePoint D hGd.monic hGirr := Subtype.ext hG.symm
      have hGX : G ≠ X := fun hGX ↦ hne <| hPP.trans <| Subtype.ext <| by
        change fracPoly D.v G = fracPoly D.v X
        rw [hGX]
      -- the point of `A` below `G`
      have hXG : ¬ G ∣ X := fun h ↦ hGX (eq_of_monic_of_associated hGm monic_X
        (hGirr.associated_of_dvd irreducible_X h))
      have hGW : ∃ c ∈ Cs, G ∣ W c := by
        have hpr := irreducible_iff_prime.1 hGirr
        exact hpr.exists_mem_finset_dvd ((hpr.dvd_or_dvd hGP).resolve_left hXG)
      obtain ⟨c, hc, hGc⟩ := hGW
      have hGφ : (G : PowerSeries D.v.valuationSubring) ∣ D.φ c := by
        rw [hWU c hc]
        exact (_root_.map_dvd coeToPowerSeries.ringHom hGc).mul_right _
      obtain ⟨p, hp⟩ := exists_contraction D hdim hGd hGirr (hCs0 c hc) hGφ
      have hpy : p ≠ y₀ := fun hpy ↦ by
        have : π ∈ p.asIdeal := by
          rw [hpy, hπ]
          exact Ideal.mem_span_singleton_self π
        rw [hp] at this
        have h1 : D.φ π ∈ Ideal.span {(G : PowerSeries D.v.valuationSubring)} := this
        rw [D.map_generator, Ideal.mem_span_singleton, ← coe_X] at h1
        exact hXG ((coe_dvd_coe_iff hGd _).1 h1)
      obtain ⟨π', -, hπ'⟩ := p.exists_prime_asIdeal_eq_span
      have hαp : T.residue (p.valuation F) (p.unit F π' hπ') (p.ord_unit F π' hπ') h α = 0 :=
        (T.mem_unramified_iff _ _ (p.ord_unit F π' hπ') α).1
          (((T.unramifiedTheory n).mem_unramifiedAway_iff y₀ α).1 hα p hpy) |> fun h0 ↦ by
            obtain rfl : m = n - 1 := by omega
            exact h0
      have h0 := exists_residue_ringHomOfModel T D F hGd hGirr p hp π' hπ' h α
        (modelUnit D hGd hGirr)
        (ord_modelUnit D hGd hGirr) hαp
      rw [hβres _ _ _ (hprinc G hGd hGirr hGP) m h] at h0
      obtain ⟨κf, hκ, -, hline⟩ := exists_residue_lineHom T D hGd hGirr
      rw [hline m n h β] at h0
      rw [hPP]
      exact T.map_injective_of_bijective κf hκ m (h0.trans (map_zero _).symm)
    · have hunit : β ∈ T.unramified P'.valuation n := by
        refine hβunr P'.valuation fun a ha ↦ ?_
        have key : ∀ c ∈ Cs, P'.valuation.ord (gaussEv D.v (bp c)) = 0 := by
          intro c hc
          refine P'.ord_algebraMap_eq_zero fun hd ↦ ?_
          rw [hbp, map_mul] at hd
          rcases (irreducible_iff_prime.1 P'.2.2).dvd_or_dvd hd with hd | hd
          · exact hdvd (hd.trans (_root_.map_dvd _ (hWP c hc)))
          · obtain ⟨H, c', hH, hHprim, hQH⟩ := hmeet
            have h0 : pointEv D.v P' (r c) = 0 := (P'.residueHom_eq_zero_iff _).2 hd
            have hHr := dvd_of_pointEv_eq_zero D.ord_ϖ hH hHprim h0
            have h1 : (X : (IsLocalRing.ResidueField D.v.valuationSubring)[X]) ∣
                resPoly D.v (r c) := hQH.trans (_root_.map_dvd _ hHr)
            refine hres0 c hc ?_
            have h2 := X_dvd_iff.1 h1
            simpa [resPoly, coeff_map] using h2
        rw [hbE a ha, ord_div _ (hbp0 _ (hmemnum a ha)) (hbp0 _ (hmemden a ha)),
          key _ (hmemnum a ha), key _ (hmemden a ha), sub_zero]
      exact (T.mem_unramified_iff _ _ P'.ord_unit β).1 hunit |> fun h0 ↦ by
        obtain rfl : m = n - 1 := by omega
        exact h0
  -- no residue at the special fibre
  have hβu : T.residue u hu.uniformizer hu.ord_uniformizer h β = 0 := by
    have hunit : β ∈ T.unramified u n := by
      refine hβunr u fun a ha ↦ ?_
      have key : ∀ c ∈ Cs, u.ord (gaussEv D.v (bp c)) = 0 := fun c hc ↦ by
        rw [Valuation.ord_def, hu.valuation_ev_eq_one
          ((map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 (hbpres c hc)),
          WithZero.log_one, neg_zero]
      rw [hbE a ha, ord_div _ (hbp0 _ (hmemnum a ha)) (hbp0 _ (hmemden a ha)),
        key _ (hmemnum a ha), key _ (hmemden a ha), sub_zero]
    have h0 := (T.mem_unramified_iff _ _ hu.ord_uniformizer β).1 hunit
    obtain rfl : m = n - 1 := by omega
    exact h0
  -- the diagram (1.3) leaves one point
  have hgauss : T.gaussBoundary D.v hu Q h hk β = 0 := by
    change T.residue Q.valuation Q.unit Q.ord_unit hk
      (T.map ι m (T.residue u hu.uniformizer hu.ord_uniformizer h β)) = 0
    rw [hβu, map_zero, map_zero]
  have hpt : T.pointBoundary D.ord_ϖ hu Q h hk hHA P₀
      (T.residue P₀.valuation P₀.unit P₀.ord_unit h β) = 0 := by
    have hfin := T.finite_setOf_residue_ne_zero h β
    set f : Π₀ P' : MonicIrreducible D.K,
        T.obj (IsLocalRing.ResidueField P'.valuation.valuationSubring) m :=
      DFinsupp.mk hfin.toFinset fun P' ↦ T.residue P'.1.valuation P'.1.unit P'.1.ord_unit h β
      with hf
    have hfap : ∀ P' : MonicIrreducible D.K,
        f P' = T.residue P'.valuation P'.unit P'.ord_unit h β := fun P' ↦ by
      rw [hf, DFinsupp.mk_apply]
      split_ifs with hm
      · rfl
      · rw [Set.Finite.mem_toFinset] at hm
        exact (not_not.1 hm).symm
    have hsum := T.gaussBoundary_eq_sum D.ord_ϖ hu Q h hk hHA f β fun P' ↦ (hfap P').symm
    rw [hgauss, ← DFinsupp.single_add_erase P₀ f, map_add, T.pointBoundarySum_single,
      hfap] at hsum
    have herase : T.pointBoundarySum D.ord_ϖ hu Q h hk hHA (f.erase P₀) = 0 := by
      rw [pointBoundarySum, DFinsupp.sumAddHom_apply]
      refine Finset.sum_eq_zero fun P' hP' ↦ ?_
      rw [DFinsupp.support_erase, Finset.mem_erase] at hP'
      change T.pointBoundary D.ord_ϖ hu Q h hk hHA P' (f.erase P₀ P') = 0
      rw [DFinsupp.erase_ne hP'.1, hfap]
      by_cases hm : Meets Q P'
      · rw [hβP P' hm hP'.1, map_zero]
      · rw [T.pointBoundary_eq_zero D.ord_ϖ hu Q h hk hHA hB hm]
        rfl
    rw [herase, add_zero] at hsum
    exact hsum.symm
  -- (B4) (ii) at the point `X = 0`
  have hP₀frac : fracPoly D.v X = C (1 : D.K) * P₀.1 := by
    rw [C_1, one_mul]
    rfl
  have hresX : resPoly D.v (X : D.v.valuationSubring[X]) = X := Polynomial.map_X _
  have hprim : resPoly D.v (X : D.v.valuationSubring[X]) ≠ 0 := by
    rw [hresX]
    exact X_ne_zero
  have hPQ : resPoly D.v (X : D.v.valuationSubring[X]) = Q.1 * 1 := by rw [hresX, mul_one]
  have hQ1 : ¬ Q.1 ∣ (1 : (IsLocalRing.ResidueField D.v.valuationSubring)[X]) := fun h ↦
    not_isUnit_X (isUnit_of_dvd_one h)
  obtain ⟨w, ιw, hw⟩ := exists_isLift_point D.ord_ϖ hP₀frac hprim hPQ hQ1
  have hw0 : T.residue w hw.uniformizer hw.ord_uniformizer hk
      (T.residue P₀.valuation P₀.unit P₀.ord_unit h β) = 0 := by
    obtain ⟨x, hx, hx'⟩ := T.exists_residue_single hHA h P₀
      (T.residue P₀.valuation P₀.unit P₀.ord_unit h β)
    rw [← hx, T.pointBoundary_residue D.ord_ϖ hu Q h hk hHA P₀ hx'] at hpt
    have ha : ((1 : (IsLocalRing.ResidueField Q.valuation.valuationSubring)ˣ) :
        IsLocalRing.ResidueField Q.valuation.valuationSubring) = Q.residueHom 1 := by
      rw [map_one, Units.val_one]
    rw [(hB D.K D.v).boundary_eq_neg D.ϖ X P₀ 1 D.ord_ϖ hP₀frac hprim u ι hu Q 1 hPQ hQ1
      w ιw hw 1 ha P₀.unit P₀.ord_unit rfl k m n h hk x hx', hx, neg_eq_zero] at hpt
    have h1 := congrArg (T.act (-1 : (IsLocalRing.ResidueField Q.valuation.valuationSubring)ˣ))
      hpt
    rw [T.act_neg_one_act_neg_one, map_zero] at h1
    have hsurj : Function.Surjective ιw := by
      intro y
      obtain ⟨g, rfl⟩ := Q.residueHom_surjective y
      obtain ⟨c, rfl⟩ := resPoly_surjective D.v g
      exact ⟨_, hw.map_residue c⟩
    exact T.map_injective_of_bijective ιw ⟨ιw.injective, hsurj⟩ k (h1.trans (map_zero _).symm)
  -- compare with the residue of `α` at `(π)`
  set β₀ := T.residue (y₀.valuation F) (y₀.unit F π hπ) (y₀.ord_unit F π hπ) h α with hβ₀
  obtain ⟨κ₂, hκ₂, hκ₂a, hline⟩ := exists_residue_lineHom T D hXd irreducible_X
  set z₀ := modelPoint D hXd irreducible_X with hz₀
  set f := ringHomOfModel D F with hf
  have hπz : π ∈ z₀.asIdeal.comap D.φ := by
    change D.φ π ∈ Ideal.span {((X : D.v.valuationSubring[X]) : PowerSeries _)}
    rw [D.map_generator, coe_X]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨p, hp⟩ := exists_contraction D hdim hXd irreducible_X hπ0
    (by rw [D.map_generator, coe_X])
  have hpy : p.asIdeal = y₀.asIdeal := by
    refine (p.eq_asIdeal_of_le y₀.asIdeal y₀.asIdeal_ne_bot ?_).symm ▸ rfl
    rw [hπ, Ideal.span_le, Set.singleton_subset_iff, hp]
    exact hπz
  have hz₀π : (modelVal D hXd irreducible_X).ord (f (algebraMap A F π)) = 1 := by
    rw [hf, ringHomOfModel_algebraMap, D.map_generator, ← coe_X]
    exact z₀.ord_algebraMap_generator (FractionRing (PowerSeries D.v.valuationSubring)) rfl
  have hordf : ∀ s : F, (modelVal D hXd irreducible_X).ord (f s) =
      (1 : ℕ) * (y₀.valuation F).ord s := fun s ↦ by
    have h1 : ∀ a : A, a ∉ y₀.asIdeal →
        modelVal D hXd irreducible_X (f (algebraMap A F a)) = 1 := fun a ha ↦ by
      rw [hf, ringHomOfModel_algebraMap]
      refine z₀.valuation_algebraMap_eq_one _ fun h ↦ ha ?_
      rw [← hpy, hp]
      exact h
    rw [ord_map_heightOnePoint y₀ (F := F) π hπ f _ h1 s, hz₀π, Nat.cast_one]
  obtain ⟨κ₁, hκ₁, hB₁⟩ := T.residue_map f (y₀.valuation F) (modelVal D hXd irreducible_X)
    (y₀.unit F π hπ) (y₀.ord_unit F π hπ)
    (modelUnit D hXd irreducible_X)
    (ord_modelUnit D hXd irreducible_X) 1 one_pos hordf h
  have hunit : (modelVal D hXd irreducible_X).unitPartResidue
      (modelUnit D hXd irreducible_X)
      (ord_modelUnit D hXd irreducible_X)
      (Units.map (f : F →* FractionRing _) (y₀.unit F π hπ)) = 1 := by
    have : Units.map (f : F →* FractionRing _) (y₀.unit F π hπ) =
        modelUnit D hXd irreducible_X := by
      refine Units.ext ?_
      change f (algebraMap A F π) = algebraMap (PowerSeries D.v.valuationSubring) (FractionRing _)
        ((X : Polynomial D.v.valuationSubring) : PowerSeries D.v.valuationSubring)
      rw [hf, ringHomOfModel_algebraMap, D.map_generator, coe_X]
    rw [this, Valuation.unitPartResidue_self]
  have hcomp : T.map κ₂ m (T.residue P₀.valuation P₀.unit P₀.ord_unit h β) =
      T.map κ₁ m β₀ := by
    have h0 := hB₁ α
    rw [Finset.sum_range_one, pow_zero, T.act_one, hunit, T.act_one,
      hβres _ _ _ (hprinc X hXd irreducible_X hXP) m h, hline m n h β] at h0
    exact h0
  -- `κ(y₀) → κ(P₀)`, preserving the orders
  set e₂ := RingEquiv.ofBijective κ₂ hκ₂ with he₂
  set τ : y₀.ResidueField F →+* IsLocalRing.ResidueField P₀.valuation.valuationSubring :=
    e₂.symm.toRingHom.comp κ₁ with hτ
  have hτβ : T.map τ m β₀ = T.residue P₀.valuation P₀.unit P₀.ord_unit h β := by
    rw [hτ, T.map_comp, AddMonoidHom.comp_apply, ← hcomp, T.map_map,
      show e₂.symm.toRingHom.comp κ₂ = RingHom.id _ from
        RingHom.ext fun x ↦ e₂.symm_apply_apply x, T.map_id_apply]
  have hτa : ∀ a : A, τ (y₀.toResidueField F a) =
      pointEv D.v P₀ (C (PowerSeries.constantCoeff (D.φ a))) := fun a ↦ by
    have h1 : κ₁ (y₀.toResidueField F a) = z₀.toResidueField (FractionRing (PowerSeries
        D.v.valuationSubring)) (D.φ a) := by
      refine hκ₁ ⟨_, y₀.valuation_algebraMap_le_one F a⟩
        ⟨_, z₀.valuation_algebraMap_le_one (FractionRing (PowerSeries D.v.valuationSubring)) (D.φ
            a)⟩ ?_
      exact (ringHomOfModel_algebraMap D F a).symm
    have h2 : κ₂ (pointEv D.v P₀ (C (PowerSeries.constantCoeff (D.φ a)))) =
        z₀.toResidueField (FractionRing (PowerSeries D.v.valuationSubring)) (D.φ a) := by
      refine (hκ₂a (C _)).trans ?_
      refine Eq.symm (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
        ((z₀.toResidueField_eq_zero_iff (FractionRing (PowerSeries D.v.valuationSubring)) _).2 ?_)))
      change _ ∈ Ideal.span {((X : Polynomial D.v.valuationSubring) :
        PowerSeries D.v.valuationSubring)}
      rw [Ideal.mem_span_singleton, coe_X, PowerSeries.X_dvd_iff, map_sub, coe_C,
        PowerSeries.constantCoeff_C, sub_self]
    change e₂.symm (κ₁ (y₀.toResidueField F a)) = _
    rw [h1, ← h2]
    exact e₂.symm_apply_apply _
  have hwC : ∀ c : D.v.valuationSubring, IsLocalRing.residue D.v.valuationSubring c ≠ 0 →
      w (pointEv D.v P₀ (C c)) = 1 := fun c hc ↦ by
    refine hw.valuation_ev_eq_one ?_
    change Q.residueHom (resPoly D.v (C c)) ≠ 0
    rw [Ne, Q.residueHom_eq_zero_iff, show resPoly D.v (C c) =
        C (IsLocalRing.residue _ c) from map_C _]
    exact fun h ↦ not_isUnit_X (isUnit_of_dvd_unit h (isUnit_C.2 (isUnit_iff_ne_zero.2 hc)))
  set yc := HeightOnePoint.closed (A ⧸ y₀.asIdeal) with hyc
  obtain ⟨g, hg⟩ := IsDiscreteValuationRing.exists_irreducible (A ⧸ y₀.asIdeal)
  have hgmax : yc.asIdeal = Ideal.span {g} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer g).1 hg
  have hτunit : ∀ s : A ⧸ y₀.asIdeal, s ∉ yc.asIdeal →
      w (τ (algebraMap (A ⧸ y₀.asIdeal) (y₀.ResidueField F) s)) = 1 := fun s hs ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [y₀.algebraMap_quotient_mk, hτa]
    refine hwC _ ((residue_ne_zero_iff_isUnit _).2 ?_)
    have ha : IsUnit a := by
      by_contra ha
      refine hs (mem_maximalIdeal _ |>.2 fun h ↦ ?_)
      exact ha ((IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective).map_nonunit a h)
    exact PowerSeries.isUnit_iff_constantCoeff.1 (ha.map D.φ)
  have hgord : w.ord (τ (algebraMap (A ⧸ y₀.asIdeal) (y₀.ResidueField F) g)) = 1 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [y₀.algebraMap_quotient_mk, hτa]
    set c := PowerSeries.constantCoeff (D.φ a) with hc
    have hmA : maximalIdeal A = Ideal.span {a, π} := by
      refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.2 ?_)
      · have : IsLocalHom (Ideal.Quotient.mk y₀.asIdeal) :=
          IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
        have hx' : Ideal.Quotient.mk y₀.asIdeal x ∈ yc.asIdeal :=
          mem_maximalIdeal _ |>.2 fun h ↦ hx ((isUnit_map_iff _ x).1 h)
        rw [hgmax, Ideal.mem_span_singleton] at hx'
        obtain ⟨d, hd⟩ := hx'
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
        rw [← map_mul, Ideal.Quotient.eq, hπ, Ideal.mem_span_singleton] at hd
        obtain ⟨d', hd'⟩ := hd
        rw [Ideal.mem_span_pair]
        exact ⟨d, d', by linear_combination -hd'⟩
      · rintro x (rfl | rfl)
        · refine (mem_maximalIdeal _).2 fun h ↦ hg.not_isUnit (h.map _)
        · have := y₀.isPrime.ne_top
          exact le_maximalIdeal this (hπ ▸ Ideal.mem_span_singleton_self _)
    have hmS := D.map_maximalIdeal
    rw [hmA, Ideal.map_span, Set.image_pair, D.map_generator] at hmS
    have hϖc : c ∣ D.ϖ := by
      have h1 : PowerSeries.C D.ϖ ∈ Ideal.span {D.φ a, PowerSeries.X} := by
        rw [hmS]
        exact Ideal.subset_span (Set.mem_insert _ _)
      obtain ⟨d, d', h2⟩ := Ideal.mem_span_pair.1 h1
      have h3 := congrArg PowerSeries.constantCoeff h2
      rw [map_add, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero,
        PowerSeries.constantCoeff_C, ← hc] at h3
      exact ⟨PowerSeries.constantCoeff d, by rw [← h3, mul_comm]⟩
    have hcm : c ∈ maximalIdeal D.v.valuationSubring := by
      have h1 : D.φ a ∈ Ideal.span {PowerSeries.C D.ϖ, PowerSeries.X} := by
        rw [← hmS]
        exact Ideal.subset_span (Set.mem_insert _ _)
      obtain ⟨d, d', h2⟩ := Ideal.mem_span_pair.1 h1
      have h3 := congrArg PowerSeries.constantCoeff h2
      rw [map_add, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero,
        PowerSeries.constantCoeff_C, ← hc] at h3
      rw [hmaxO, Ideal.mem_span_singleton, ← h3]
      exact dvd_mul_left _ _
    rw [hmaxO, Ideal.mem_span_singleton] at hcm
    obtain ⟨d, hd⟩ := associated_of_dvd_dvd hcm hϖc
    have hdres : IsLocalRing.residue D.v.valuationSubring (d : D.v.valuationSubring) ≠ 0 :=
      (residue_ne_zero_iff_isUnit _).2 d.isUnit
    have h1 : pointEv D.v P₀ (C c) =
        pointEv D.v P₀ (C D.ϖ) * pointEv D.v P₀ (C (d : D.v.valuationSubring)) := by
      rw [← map_mul, ← map_mul, hd]
    have hd1 : w.ord (pointEv D.v P₀ (C (d : D.v.valuationSubring))) = 0 := by
      rw [Valuation.ord_def, hwC _ hdres, WithZero.log_one, neg_zero]
    have hϖ0 : pointEv D.v P₀ (C D.ϖ) ≠ 0 := hw.ev_uniformizer_ne_zero
    have hd0 : pointEv D.v P₀ (C (d : D.v.valuationSubring)) ≠ 0 :=
      w.ne_zero_iff.1 (by rw [hwC _ hdres]; exact one_ne_zero)
    rw [h1, Valuation.ord_mul _ (w.ne_zero_iff.2 hϖ0) (w.ne_zero_iff.2 hd0), hw.ord_eq_one,
      hd1, add_zero]
  have hτord : ∀ x : y₀.ResidueField F,
      w.ord (τ x) = (1 : ℕ) * (y₀.closedValuation F).ord x := fun x ↦ by
    rw [ord_map_heightOnePoint yc (F := y₀.ResidueField F) g hgmax τ w hτunit x, hgord,
      one_mul, Nat.cast_one, one_mul]
    rfl
  set tc := yc.unit (y₀.ResidueField F) g hgmax with htc
  have htc1 : (y₀.closedValuation F).ord (tc : y₀.ResidueField F) = 1 :=
    yc.ord_unit (y₀.ResidueField F) g hgmax
  set su : (IsLocalRing.ResidueField P₀.valuation.valuationSubring)ˣ :=
    Units.map (τ : y₀.ResidueField F →*
      IsLocalRing.ResidueField P₀.valuation.valuationSubring) tc with hsu_def
  have hsu : w.ord (su : IsLocalRing.ResidueField P₀.valuation.valuationSubring) = 1 := hgord
  obtain ⟨κτ, hκτ, hBτ⟩ := T.residue_map τ (y₀.closedValuation F) w tc htc1
    su hsu
    1 one_pos hτord hk
  have hκτsurj : Function.Surjective κτ := by
    intro x
    obtain ⟨g', hg'⟩ := Q.residueHom_surjective (ιw x)
    have hconst : Q.residueHom g' = Q.residueHom (C (g'.coeff 0)) := by
      rw [← sub_eq_zero, ← map_sub, Q.residueHom_eq_zero_iff]
      refine X_dvd_iff.2 ?_
      rw [coeff_sub, coeff_C_zero, sub_self]
    obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (g'.coeff 0)
    obtain ⟨a, ha⟩ := D.residue_surjective c
    have hac : IsLocalRing.residue D.v.valuationSubring (PowerSeries.constantCoeff (D.φ a)) =
        g'.coeff 0 := by
      rw [← hc, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact ha
    have hmem : (y₀.closedValuation F) (y₀.toResidueField F a) ≤ 1 := by
      rw [← y₀.algebraMap_quotient_mk]
      exact yc.valuation_algebraMap_le_one (y₀.ResidueField F) _
    have hx : w (τ (y₀.toResidueField F a)) ≤ 1 := by
      rw [hτa]
      exact hw.le_one _
    refine ⟨IsLocalRing.residue _ ⟨_, hmem⟩, ?_⟩
    rw [hκτ ⟨_, hmem⟩ ⟨_, hx⟩ rfl]
    refine ιw.injective ?_
    have h1 : (⟨τ (y₀.toResidueField F a), hx⟩ : w.valuationSubring) =
        ⟨pointEv D.v P₀ (C (PowerSeries.constantCoeff (D.φ a))), hw.le_one _⟩ :=
      Subtype.ext (hτa a)
    rw [h1, hw.map_residue, ← hg', hconst, ← hac]
    change Q.residueHom (resPoly D.v (C _)) = _
    rw [show ∀ c : D.v.valuationSubring, resPoly D.v (C c) = C (IsLocalRing.residue _ c) from
      fun c ↦ map_C _]
  have hfinal : T.residue (y₀.closedValuation F) tc htc1 hk β₀ = 0 := by
    have h0 := hBτ β₀
    rw [Finset.sum_range_one, pow_zero, T.act_one, hτβ] at h0
    have h1 : T.residue w su hsu hk
        (T.residue P₀.valuation P₀.unit P₀.ord_unit h β) = 0 := by
      rw [T.residue_eq_act_residue w hw.uniformizer _ hw.ord_uniformizer hgord, hw0, map_zero]
    rw [h1] at h0
    have hu1 : w.unitPartResidue su hsu
        su = 1 := Valuation.unitPartResidue_self ..
    rw [hu1, T.act_one] at h0
    exact T.map_injective_of_bijective κτ ⟨κτ.injective, hκτsurj⟩ k
      (h0.symm.trans (map_zero _).symm)
  rw [T.mem_unramified_iff _ tc htc1]
  obtain rfl : k = m - 1 := by omega
  exact hfinal

end ResidueTheory

end AtlasOfSpheres

end
