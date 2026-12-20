import AtlasOfSpheres.Theory.Morel.MorelAffineLocal
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Valuation.Basic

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

## Generality

`TransversalModel` is for any local ring `A` with an element `π`. The theorem
`residue_mem_unramified_of_transversalModel` is for a `ResidueTheory` with (HA), (B4) and
`Substitution`, and a noetherian local factorial domain `A` of Krull dimension two with a fraction
field `F`.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: the axiom (B5), pp. 55 and 81–83. The
argument through power series is not Morel's; the results on Weierstrass preparation are mathlib's.
-/

universe u

open TauCeti Polynomial IsLocalRing

open scoped PowerSeries WithZero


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
  have hx1 : y.valuation F x = 1 := Valuation.eq_one_of_ord_eq_zero hx0 hxo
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
  have h0 : w.ord (f x) = 0 := Valuation.ord_eq_zero_of_eq_one hw
  conv_lhs => rw [hxr]
  rw [map_mul, map_zpow₀, Valuation.ord_mul _ (w.ne_zero_iff.2 hfx)
    (w.ne_zero_iff.2 (zpow_ne_zero _ hft)), Valuation.ord_zpow, h0, zero_add, mul_comm]
  rfl

/-- Generators of the maximal ideal of a local ring, from one modulo a principal ideal. -/
theorem maximalIdeal_eq_span_pair {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A}
    [IsLocalRing (A ⧸ I)] {π y : A} (hI : I = Ideal.span {π})
    (hy : maximalIdeal (A ⧸ I) = Ideal.span {Ideal.Quotient.mk I y}) :
    maximalIdeal A = Ideal.span {y, π} := by
  have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  rw [← maximalIdeal_comap (Ideal.Quotient.mk I), hy, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, hI, ← Ideal.span_union, Set.singleton_union]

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

variable {T} in
/-- **No residue below, no residue above**: for `φ : A → B` and a point `q` of `B` over the point
`p` of `A`, a class of `Frac A` without residue at `p` has none at `q` after `Frac A → Frac B`. -/
theorem residue_map_eq_zero_of_comap {A B F L : Type u} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] [Algebra B L] [IsFractionRing B L] (φ : A →+* B) (f : F →+* L)
    (hf : ∀ a, f (algebraMap A F a) = algebraMap B L (φ a)) (q : HeightOnePoint B)
    (p : HeightOnePoint A) (hp : p.asIdeal = q.asIdeal.comap φ)
    (π' : A) (hπ' : p.asIdeal = Ideal.span {π'}) {m n : ℤ} (h : m + 1 = n)
    (α : T.obj F n) (t : Lˣ) (ht : (q.valuation L).ord (t : L) = 1)
    (hα : T.residue (p.valuation F) (p.unit F π' hπ') (p.ord_unit F π' hπ') h α = 0) :
    T.residue (q.valuation L) t ht h (T.map f n α) = 0 := by
  have h1 : ∀ s : A, s ∉ p.asIdeal → q.valuation L (f (algebraMap A F s)) = 1 := fun s hs ↦ by
    rw [hf]
    exact q.valuation_algebraMap_eq_one _ fun h ↦ hs (by rw [hp]; exact h)
  have hord := ord_map_heightOnePoint p (F := F) π' hπ' f (q.valuation L) h1
  have hmem : φ π' ∈ q.asIdeal := by
    have : π' ∈ p.asIdeal := hπ' ▸ Ideal.mem_span_singleton_self π'
    rwa [hp] at this
  have hpos : 0 < (q.valuation L).ord (f (algebraMap A F π')) := by
    have hlt := (q.valuation_algebraMap_lt_one_iff L _).2 hmem
    rw [← hf] at hlt
    have h0 : f (algebraMap A F π') ≠ 0 := (_root_.map_ne_zero f).2
      ((map_ne_zero_iff _ (IsFractionRing.injective A F)).2 fun h0 ↦
        p.asIdeal_ne_bot (by rw [hπ', h0, Ideal.span_singleton_eq_bot]))
    exact (Valuation.lt_one_iff_zero_lt_ord _ h0).1 hlt
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hpos.le
  obtain ⟨κf, -, hB⟩ := T.residue_map f (p.valuation F) (q.valuation L)
    (p.unit F π' hπ') (p.ord_unit F π' hπ') t ht e (by omega) (fun r ↦ by rw [hord r, he]) h
  rw [hB α, hα]
  simp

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

/-- A monic irreducible polynomial divides no constant but zero. -/
theorem _root_.Polynomial.Monic.not_dvd_C {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic)
    (hirr : Irreducible G) {d : R} (hd : d ≠ 0) : ¬ G ∣ C d :=
  hG.not_dvd_of_natDegree_lt (C_ne_zero.2 hd) <| by
    rw [natDegree_C]
    exact hG.natDegree_pos_of_not_isUnit hirr.not_isUnit

section Products

variable {R : Type*} [CommRing R] {I : Ideal R}

variable (I) in
/-- The polynomial `X` is distinguished at every ideal `I`. -/
theorem isDistinguishedAt_X : (X : R[X]).IsDistinguishedAt I where
  mem {k} hk := by
    have hk : k = 0 := by simpa using hk.trans_le natDegree_X_le
    simp [hk]
  monic := monic_X

/-- A finite product of polynomials that are distinguished at `I` is distinguished at `I`. -/
theorem isDistinguishedAt_prod {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, (f i).IsDistinguishedAt I) : (∏ i ∈ s, f i).IsDistinguishedAt I :=
  Finset.prod_induction _ (fun p : R[X] ↦ p.IsDistinguishedAt I) (fun _ _ ↦ .mul)
    ⟨⟨fun hk ↦ by simp at hk⟩, monic_one⟩ hf

end Products

section Distinguished

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

omit [IsAdicComplete (maximalIdeal O) O] in
/-- A monic divisor of a distinguished polynomial is distinguished. -/
theorem isDistinguishedAt_of_dvd {G P : O[X]} (hG : G.Monic) (hP : P.Monic)
    (hPd : P.IsDistinguishedAt (maximalIdeal O)) (h : G ∣ P) :
    G.IsDistinguishedAt (maximalIdeal O) := by
  have hPm : P.map (residue O) = X ^ P.natDegree := by
    ext i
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

variable {A : Type u} [CommRing A] [IsLocalRing A] {π : A}
  (D : TransversalModel A π)

/-- The coefficient ring of the model. -/
local notation "𝒪" => D.v.valuationSubring

/-- The fraction field of `O⟦X⟧`. -/
local notation "𝓛" => FractionRing (PowerSeries D.v.valuationSubring)

local instance : IsDiscreteValuationRing 𝒪 :=
  isDiscreteValuationRing_of_ord_eq_one D.v D.ord_ϖ

/-- `K → Frac O⟦X⟧`. -/
def coeffHom : D.K →+* 𝓛 :=
  IsFractionRing.lift (A := 𝒪) (K := D.K) (g := (algebraMap 𝒪⟦X⟧ 𝓛).comp PowerSeries.C)
    ((IsFractionRing.injective 𝒪⟦X⟧ 𝓛).comp PowerSeries.C_injective)

/-- `K → Frac O⟦X⟧` sends an element `c` of `O` to the constant series `C c`. -/
theorem coeffHom_coe (c : 𝒪) : coeffHom D (c : D.K) = algebraMap _ 𝓛 (PowerSeries.C c) :=
  IsFractionRing.lift_algebraMap _ c

/-- `K[X] → Frac O⟦X⟧`. -/
def polyHom : D.K[X] →+* 𝓛 :=
  eval₂RingHom (coeffHom D) (algebraMap 𝒪⟦X⟧ 𝓛 PowerSeries.X)

/-- `K[X] → Frac O⟦X⟧` sends the image in `K[X]` of a polynomial `p ∈ O[X]` to `p`, seen as a power
series. -/
theorem polyHom_fracPoly (p : 𝒪[X]) :
    polyHom D (fracPoly D.v p) = algebraMap _ 𝓛 (p : 𝒪⟦X⟧) := by
  have h : (polyHom D).comp (fracPoly D.v) =
      (algebraMap 𝒪⟦X⟧ 𝓛).comp coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · change (fracPoly D.v (C c)).eval₂ (coeffHom D) _ = algebraMap 𝒪⟦X⟧ 𝓛 ((C c : 𝒪[X]) : 𝒪⟦X⟧)
      rw [fracPoly_C, eval₂_C, coeffHom_coe, coe_C]
    · change (X.map (algebraMap 𝒪 D.K)).eval₂ (coeffHom D) _ =
        algebraMap 𝒪⟦X⟧ 𝓛 ((X : 𝒪[X]) : 𝒪⟦X⟧)
      rw [Polynomial.map_X, eval₂_X, coe_X]
  exact RingHom.congr_fun h p

/-- The map `K[X] → Frac O⟦X⟧` is injective. -/
theorem polyHom_injective : Function.Injective (polyHom D) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  obtain ⟨a, d, hd, e⟩ := exists_fracPoly_eq (v := D.v) p
  have h := congrArg (polyHom D) e
  rw [polyHom_fracPoly, map_mul, hp, mul_zero,
    map_eq_zero_iff _ (IsFractionRing.injective 𝒪⟦X⟧ 𝓛), coe_eq_zero_iff] at h
  rw [h, map_zero] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (C_ne_zero.2 hd)

/-- **`K(X) → Frac O⟦X⟧`.** -/
def lineHom : RatFunc D.K →+* 𝓛 :=
  IsFractionRing.lift (A := D.K[X]) (K := RatFunc D.K) (polyHom_injective D)

/-- `K(X) → Frac O⟦X⟧` extends `K[X] → Frac O⟦X⟧` along `K[X] → K(X)`. -/
theorem lineHom_algebraMap (p : D.K[X]) :
    lineHom D (algebraMap _ (RatFunc D.K) p) = polyHom D p :=
  IsFractionRing.lift_algebraMap _ p

/-- `K(X) → Frac O⟦X⟧` sends `gaussEv p` for `p ∈ O[X]` to `p`, seen as a power series. -/
theorem lineHom_gaussEv (p : 𝒪[X]) :
    lineHom D (gaussEv D.v p) = algebraMap _ 𝓛 (p : 𝒪⟦X⟧) := by
  change lineHom D (algebraMap _ (RatFunc D.K) (fracPoly D.v p)) = _
  rw [lineHom_algebraMap, polyHom_fracPoly]

/-- The point of the line over `K` of a monic irreducible polynomial over `O`. -/
def linePoint {G : 𝒪[X]} (hm : G.Monic) (hirr : Irreducible G) : MonicIrreducible D.K :=
  ⟨fracPoly D.v G, hm.map _, (hm.irreducible_iff_irreducible_map_fraction_map (K := D.K)).1 hirr⟩

/-- The point `X = 0` of the line over a field. -/
abbrev _root_.AtlasOfSpheres.MonicIrreducible.origin (κ : Type*) [Field κ] : MonicIrreducible κ :=
  ⟨X, monic_X, irreducible_X⟩

/-- Every point of the line over `K` on a monic polynomial over `O` has an equation over `O`. -/
theorem exists_eq_linePoint_of_dvd {P : 𝒪[X]} (hP : P.Monic) {P' : MonicIrreducible D.K}
    (h : P'.val ∣ fracPoly D.v P) :
    ∃ (G : 𝒪[X]) (hm : G.Monic) (hirr : Irreducible G), G ∣ P ∧ P' = linePoint D hm hirr := by
  obtain ⟨G, hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := D.K) hP h
  rw [P'.property.1.leadingCoeff, C_1, mul_one] at hG
  have hinj := IsFractionRing.injective 𝒪 D.K
  have hm : G.Monic := hinj.monic_map_iff.2 (hG ▸ P'.property.1)
  exact ⟨G, hm, (hm.irreducible_iff_irreducible_map_fraction_map (K := D.K)).2 (hG ▸ P'.property.2),
    (map_dvd_map _ hinj hm).1 (hG ▸ h), Subtype.ext hG.symm⟩

section Point

variable {G : D.v.valuationSubring[X]}
  (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G)

/-- The point of `O⟦X⟧` of a distinguished irreducible polynomial. -/
def modelPoint : HeightOnePoint 𝒪⟦X⟧ :=
  HeightOnePoint.ofPrime (G : 𝒪⟦X⟧) (prime_coe hG hirr)

/-- The prime ideal of the point of a distinguished irreducible polynomial `G` is `(G)`. -/
@[simp]
theorem asIdeal_modelPoint : (modelPoint D hG hirr).asIdeal = Ideal.span {(G : 𝒪⟦X⟧)} :=
  rfl

/-- The valuation of `Frac O⟦X⟧` at the point of a distinguished irreducible polynomial. -/
def modelVal : Valuation 𝓛 ℤᵐ⁰ :=
  (modelPoint D hG hirr).valuation 𝓛

/-- The polynomial itself, as the uniformizer of its point. -/
def modelUnit : 𝓛ˣ :=
  (modelPoint D hG hirr).unit 𝓛 (G : 𝒪⟦X⟧) (asIdeal_modelPoint D hG hirr)

/-- The polynomial `G` has order one for the valuation of its point. -/
theorem ord_modelUnit :
    (modelVal D hG hirr).ord (modelUnit D hG hirr : FractionRing _) = 1 :=
  (modelPoint D hG hirr).ord_unit 𝓛 _ (asIdeal_modelPoint D hG hirr)

/-- The uniformizer `modelUnit` of the point of `G` is `G` in `Frac O⟦X⟧`. -/
theorem coe_modelUnit : (modelUnit D hG hirr : 𝓛) = algebraMap _ _ (G : 𝒪⟦X⟧) :=
  rfl

/-- Polynomials prime to the point stay units along `K(X) → Frac O⟦X⟧`. -/
theorem valuation_lineHom_eq_one (s : D.K[X]) (hs : ¬ fracPoly D.v G ∣ s) :
    modelVal D hG hirr (lineHom D (algebraMap _ (RatFunc D.K) s)) = 1 := by
  obtain ⟨a, d, hd, e⟩ := exists_fracPoly_eq (v := D.v) s
  have hu : IsUnit (C (d : D.K)) := isUnit_C.2 (isUnit_iff_ne_zero.2 hd)
  have ha : ¬ G ∣ a := fun h ↦ hs <| hu.dvd_mul_left.1 (e ▸ _root_.map_dvd (fracPoly D.v) h)
  have hd' : ¬ G ∣ C d := hG.monic.not_dvd_C hirr fun h0 ↦ hd (by rw [h0]; rfl)
  have key : ∀ p : 𝒪[X], ¬ G ∣ p → modelVal D hG hirr (lineHom D (gaussEv D.v p)) = 1 :=
    fun p hp ↦ by
      rw [lineHom_gaussEv]
      exact (modelPoint D hG hirr).valuation_algebraMap_eq_one 𝓛 fun h ↦
        hp ((coe_dvd_coe_iff hG p).1 (Ideal.mem_span_singleton.1 h))
  have h : gaussEv D.v a = gaussEv D.v (C d) * algebraMap _ (RatFunc D.K) s := by
    rw [gaussEv_C, ← RatFunc.algebraMap_C, ← map_mul, ← e]
    rfl
  have h' := congrArg (fun r ↦ modelVal D hG hirr (lineHom D r)) h
  simp only [map_mul] at h'
  rw [key a ha, key _ hd', one_mul] at h'
  exact h'.symm

/-- **The order is preserved** along `K(X) → Frac O⟦X⟧` at a distinguished point. -/
theorem ord_lineHom (r : RatFunc D.K) :
    (modelVal D hG hirr).ord (lineHom D r) = (linePoint D hG.monic hirr).valuation.ord r := by
  set P := linePoint D hG.monic hirr with hP
  set y : HeightOnePoint D.K[X] :=
    HeightOnePoint.ofPrime P.val (irreducible_iff_prime.1 P.property.2) with hy
  have hyv : y.valuation (RatFunc D.K) = P.valuation :=
    (y.eq_valuation (RatFunc D.K) P.valuation P.heightOneSpectrum.valuation_le_one
      (fun a ↦ (P.valuation_algebraMap_lt_one_iff a).trans Ideal.mem_span_singleton.symm)
      P.unit P.ord_unit).symm
  have h := ord_map_heightOnePoint y (F := RatFunc D.K) P.val (HeightOnePoint.asIdeal_ofPrime _ _)
    (lineHom D) (modelVal D hG hirr) (fun s hs ↦ valuation_lineHom_eq_one D hG hirr s
      fun hd ↦ hs (Ideal.mem_span_singleton.2 hd)) r
  have h1 : (modelVal D hG hirr).ord (lineHom D (algebraMap _ (RatFunc D.K) P.val)) = 1 :=
    (congrArg _ (lineHom_gaussEv D G)).trans (ord_modelUnit D hG hirr)
  rw [h, h1, one_mul, hyv]

/-- Modulo a distinguished irreducible polynomial every power series is a polynomial: the residue
field of the line maps onto that of the model. -/
theorem exists_toResidueField_eq (z : (modelPoint D hG hirr).ResidueField 𝓛) :
    ∃ a b : 𝒪[X], z = (modelPoint D hG hirr).toResidueField 𝓛 (a : 𝒪⟦X⟧) /
      (modelPoint D hG hirr).toResidueField 𝓛 (b : 𝒪⟦X⟧) := by
  have key : ∀ s : 𝒪⟦X⟧, ∃ r : 𝒪[X], (modelPoint D hG hirr).toResidueField 𝓛 s =
      (modelPoint D hG hirr).toResidueField 𝓛 (r : 𝒪⟦X⟧) := fun s ↦ by
    obtain ⟨r, hr⟩ := exists_coe_sub_mem hG s
    exact ⟨r, ((modelPoint D hG hirr).toResidueField_eq_iff 𝓛 _ _).2 hr⟩
  obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective (𝒪⟦X⟧ ⧸ (modelPoint D hG hirr).asIdeal) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a', ha⟩ := key a
  obtain ⟨b', hb⟩ := key b
  exact ⟨a', b', by
    rw [← e, HeightOnePoint.algebraMap_quotient_mk, HeightOnePoint.algebraMap_quotient_mk, ha, hb]⟩

/-- The residues along `K(X) → Frac O⟦X⟧` at a distinguished point: the residue field is the
same. -/
theorem exists_residue_lineHom :
    ∃ κf : IsLocalRing.ResidueField (linePoint D hG.monic hirr).valuation.valuationSubring →+*
        IsLocalRing.ResidueField (modelVal D hG hirr).valuationSubring,
      Function.Bijective κf ∧
      (∀ a : 𝒪[X], κf ((linePoint D hG.monic hirr).residueHom (fracPoly D.v a)) =
        (modelPoint D hG hirr).toResidueField 𝓛 (a : 𝒪⟦X⟧)) ∧
      ∀ (m n : ℤ) (h : m + 1 = n) (β : T.obj (RatFunc D.K) n),
        T.residue (modelVal D hG hirr) (modelUnit D hG hirr) (ord_modelUnit D hG hirr) h
            (T.map (lineHom D) n β) =
          T.map κf m (T.residue (linePoint D hG.monic hirr).valuation
            (linePoint D hG.monic hirr).unit (linePoint D hG.monic hirr).ord_unit h β) := by
  set P := linePoint D hG.monic hirr with hP
  have hres := fun (m n : ℤ) (h : m + 1 = n) ↦ T.residue_map_of_ord_eq (lineHom D) P.valuation
    (modelVal D hG hirr) P.unit P.ord_unit (modelUnit D hG hirr) (ord_modelUnit D hG hirr)
    (lineHom_gaussEv D G).symm (ord_lineHom D hG hirr) h
  obtain ⟨κf, hκ, -⟩ := hres 0 1 (zero_add 1)
  have hκa : ∀ a : 𝒪[X], κf (P.residueHom (fracPoly D.v a)) =
      (modelPoint D hG hirr).toResidueField 𝓛 (a : 𝒪⟦X⟧) := fun a ↦ by
    refine hκ ⟨_, P.valuation_algebraMap_le_one (fracPoly D.v a)⟩
      ⟨_, (modelPoint D hG hirr).valuation_algebraMap_le_one 𝓛 (a : 𝒪⟦X⟧)⟩ ?_
    exact (lineHom_gaussEv D a).symm
  have hsurj : Function.Surjective κf := fun z ↦ by
    obtain ⟨a, b, e⟩ := exists_toResidueField_eq D hG hirr z
    exact ⟨P.residueHom (fracPoly D.v a) / P.residueHom (fracPoly D.v b),
      (map_div₀ κf _ _).trans ((congrArg₂ _ (hκa a) (hκa b)).trans e.symm)⟩
  refine ⟨κf, ⟨κf.injective, hsurj⟩, hκa, fun m n h β ↦ ?_⟩
  -- the map of the residue fields does not depend on the degree
  obtain ⟨κg, hκg, hB⟩ := hres m n h
  have e : κg = κf := RingHom.ext fun r ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx : modelVal D hG hirr (lineHom D x) ≤ 1 := by
      rcases eq_or_ne (x : RatFunc D.K) 0 with h | h
      · rw [h, map_zero, map_zero]
        exact zero_le
      · rw [Valuation.le_one_iff_zero_le_ord _ ((_root_.map_ne_zero _).2 h),
          ord_lineHom D hG hirr]
        exact (Valuation.le_one_iff_zero_le_ord _ h).1 x.property
    rw [hκg x ⟨_, hx⟩ rfl, hκ x ⟨_, hx⟩ rfl]
  rw [hB β, e]

/-- A class over `K(X)` has no residue at a distinguished point if it has none in the model. -/
theorem residue_linePoint_eq_zero {m n : ℤ} (h : m + 1 = n) {β : T.obj (RatFunc D.K) n}
    (hβ : T.residue (modelVal D hG hirr) (modelUnit D hG hirr) (ord_modelUnit D hG hirr) h
      (T.map (lineHom D) n β) = 0) :
    T.residue (linePoint D hG.monic hirr).valuation (linePoint D hG.monic hirr).unit
      (linePoint D hG.monic hirr).ord_unit h β = 0 := by
  obtain ⟨κf, hκ, -, hB⟩ := T.exists_residue_lineHom D hG hirr
  rw [hB] at hβ
  exact T.map_injective_of_bijective κf hκ m (hβ.trans (map_zero _).symm)

end Point

/-- The point of `A` under a distinguished point of the model. -/
theorem exists_contraction [IsDomain A] [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    (hdim : ringKrullDim A = 2) {G : 𝒪[X]} (hG : G.IsDistinguishedAt (maximalIdeal 𝒪))
    (hirr : Irreducible G) {c : A} (hc : c ≠ 0) (hGc : (G : 𝒪⟦X⟧) ∣ D.φ c) :
    ∃ p : HeightOnePoint A, p.asIdeal = (modelPoint D hG hirr).asIdeal.comap D.φ := by
  set I := (modelPoint D hG hirr).asIdeal.comap D.φ with hI
  have hIp : I.IsPrime := hI ▸ Ideal.comap_isPrime _ _
  have hbot : I ≠ ⊥ := fun h ↦ hc <| (Submodule.mem_bot A).1 <| h ▸ Ideal.mem_span_singleton.2 hGc
  -- the point is not the closed point
  have hmax : I ≠ maximalIdeal A := fun h ↦ by
    have hle : (maximalIdeal A).map D.φ ≤ (modelPoint D hG hirr).asIdeal :=
      Ideal.map_le_iff_le_comap.2 h.ge
    rw [D.map_maximalIdeal] at hle
    have h1 := Ideal.mem_span_singleton.1 (hle (Ideal.subset_span (Set.mem_insert _ _)))
    rw [← coe_C] at h1
    exact hG.monic.not_dvd_C hirr (uniformizer_ne_zero D.ord_ϖ) ((coe_dvd_coe_iff hG _).1 h1)
  have hlt : I.height < 2 := by
    have h2 : (maximalIdeal A).height = 2 :=
      WithBot.coe_injective (IsLocalRing.maximalIdeal_height_eq_ringKrullDim.trans hdim)
    have : I.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
    exact h2 ▸ Ideal.height_strict_mono_of_isPrime
      (lt_of_le_of_ne (le_maximalIdeal hIp.ne_top) hmax)
  have hpos : 0 < I.height := by
    have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have : (⊥ : Ideal A).FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing _
    exact Ideal.height_bot (R := A) ▸ Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.2 hbot)
  exact ⟨HeightOnePoint.ofHeight I
    (le_antisymm (Order.le_of_lt_add_one hlt) (Order.one_le_iff_pos.2 hpos)), rfl⟩

/-- `Frac A → Frac O⟦X⟧`. -/
def ringHomOfModel (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] : F →+* 𝓛 :=
  IsFractionRing.lift (A := A) (K := F) (g := (algebraMap 𝒪⟦X⟧ 𝓛).comp D.φ)
    ((IsFractionRing.injective 𝒪⟦X⟧ 𝓛).comp D.injective)

/-- `Frac A → Frac O⟦X⟧` extends the map `A → O⟦X⟧` of the model along `A → Frac A`. -/
theorem ringHomOfModel_algebraMap (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (a : A) : ringHomOfModel D F (algebraMap A F a) = algebraMap _ 𝓛 (D.φ a) :=
  IsFractionRing.lift_algebraMap _ a

/-! ### Approximation by classes on the line -/

/-- **Weierstrass preparation** in a model: an element of `A` that `ϖ` does not divide in `O⟦X⟧`
is there a distinguished polynomial times a unit. -/
theorem exists_isDistinguishedAt_mul_isUnit {c : A} (hc : ¬ PowerSeries.C D.ϖ ∣ D.φ c) :
    ∃ (W : 𝒪[X]) (U : 𝒪⟦X⟧),
      W.IsDistinguishedAt (maximalIdeal 𝒪) ∧ IsUnit U ∧ D.φ c = (W : 𝒪⟦X⟧) * U := by
  have hres : (D.φ c).map (IsLocalRing.residue 𝒪) ≠ 0 := fun h0 ↦ hc <| by
    have hdvd : ∀ k, D.ϖ ∣ PowerSeries.coeff k (D.φ c) := fun k ↦ by
      rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_of_ord_eq_one D.v D.ord_ϖ,
        ← residue_eq_zero_iff, ← PowerSeries.coeff_map, h0, map_zero]
    choose q hq using hdvd
    exact ⟨PowerSeries.mk q, PowerSeries.ext fun k ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hq]⟩
  have hw := PowerSeries.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hres
  exact ⟨_, _, hw.isDistinguishedAt, hw.isUnit,
    PowerSeries.eq_weierstrassDistinguished_mul_weierstrassUnit hres⟩

/-- **Weierstrass data** of a finite set `S` of elements of `A`: `φ c = W c * U c` with `W c`
distinguished and `U c` a unit, and a polynomial `r c` with `U c ≡ r c` modulo `X * ∏ W c`. -/
structure WeierstrassData (S : Finset A) where
  /-- The distinguished polynomial of `c`. -/
  W : A → 𝒪[X]
  /-- The unit of `c`. -/
  U : A → 𝒪⟦X⟧
  /-- The polynomial that approximates the unit of `c`. -/
  r : A → 𝒪[X]
  isDistinguishedAt : ∀ c ∈ S, (W c).IsDistinguishedAt (maximalIdeal 𝒪)
  isUnit : ∀ c ∈ S, IsUnit (U c)
  map_eq : ∀ c ∈ S, D.φ c = (W c : 𝒪⟦X⟧) * U c
  sub_mem : ∀ c ∈ S, U c - (r c : 𝒪⟦X⟧) ∈ Ideal.span {((X * ∏ c ∈ S, W c : 𝒪[X]) : 𝒪⟦X⟧)}

/-- A finite set of elements of `A` that `ϖ` does not divide in `O⟦X⟧` has Weierstrass data. -/
theorem exists_weierstrassData (S : Finset A) (hS : ∀ c ∈ S, ¬ PowerSeries.C D.ϖ ∣ D.φ c) :
    Nonempty (WeierstrassData D S) := by
  choose! W U hW hU hWU using fun c hc ↦ exists_isDistinguishedAt_mul_isUnit D (hS c hc)
  choose r hr using fun c ↦
    exists_coe_sub_mem ((isDistinguishedAt_X _).mul (isDistinguishedAt_prod hW)) (U c)
  exact ⟨⟨W, U, r, hW, hU, hWU, fun c _ ↦ hr c⟩⟩

namespace WeierstrassData

variable {D} {S : Finset A} (w : WeierstrassData D S)

/-- The modulus of the approximation. -/
def poly : D.v.valuationSubring[X] := X * ∏ c ∈ S, w.W c

/-- The polynomial that approximates `φ c`. -/
def entry (c : A) : D.v.valuationSubring[X] := w.W c * w.r c

/-- The modulus `X ∏ W c` of the approximation is distinguished. -/
theorem isDistinguishedAt_poly :
    w.poly.IsDistinguishedAt (maximalIdeal D.v.valuationSubring) :=
  (isDistinguishedAt_X _).mul (isDistinguishedAt_prod w.isDistinguishedAt)

/-- `X` divides the modulus of the approximation. -/
theorem X_dvd_poly : X ∣ w.poly := dvd_mul_right _ _

variable {c : A} (hc : c ∈ S)

include hc

/-- For `c ∈ S`, the distinguished polynomial `W c` divides the modulus of the approximation. -/
theorem W_dvd_poly : w.W c ∣ w.poly := (Finset.dvd_prod_of_mem _ hc).mul_left _

/-- The constant coefficient of the polynomial `r c` is a unit. -/
theorem isUnit_coeff_zero : IsUnit ((w.r c).coeff 0) := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (w.sub_mem c hc)
  have h := congrArg PowerSeries.constantCoeff hq
  rw [map_sub, map_mul, constantCoeff_coe, constantCoeff_coe, coeff_X_mul_zero, zero_mul,
    sub_eq_zero] at h
  exact h ▸ PowerSeries.isUnit_iff_constantCoeff.1 (w.isUnit c hc)

/-- The polynomial `r c`, seen as a power series, is a unit. -/
theorem isUnit_coe : IsUnit (w.r c : PowerSeries D.v.valuationSubring) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
  exact w.isUnit_coeff_zero hc

/-- `X` does not divide the reduction of `r c` to the residue field. -/
theorem not_X_dvd_resPoly : ¬ X ∣ resPoly D.v (w.r c) := fun h ↦ by
  have h0 := X_dvd_iff.1 h
  rw [coe_mapRingHom, coeff_map] at h0
  exact (residue_ne_zero_iff_isUnit _).2 (w.isUnit_coeff_zero hc) h0

/-- The reduction of the entry `W c * r c` to the residue field is nonzero. -/
theorem resPoly_entry_ne_zero : resPoly D.v (w.entry c) ≠ 0 := by
  rw [entry, map_mul]
  exact mul_ne_zero ((w.isDistinguishedAt c hc).monic.map _).ne_zero
    fun h ↦ w.not_X_dvd_resPoly hc (h ▸ dvd_zero _)

/-- The image `gaussEv` of the entry `W c * r c` is nonzero. -/
theorem gaussEv_entry_ne_zero : gaussEv D.v (w.entry c) ≠ 0 := fun h ↦
  w.resPoly_entry_ne_zero hc <| by
    rw [(map_eq_zero_iff _ (gaussEv_injective D.v)).1 h, map_zero]

/-- The entries are units on the special fibre. -/
theorem ord_gaussEv_entry_of_isLift {u : Valuation (RatFunc D.K) ℤᵐ⁰}
    {ι : IsLocalRing.ResidueField u.valuationSubring →+*
      RatFunc (IsLocalRing.ResidueField D.v.valuationSubring)}
    (hu : IsLift (gaussEv D.v) (gaussRed D.v) (C D.ϖ) u ι) :
    u.ord (gaussEv D.v (w.entry c)) = 0 :=
  hu.ord_ev_eq_zero <| RatFunc.algebraMap_ne_zero
    (w.resPoly_entry_ne_zero hc)

/-- The entries are units at the points through `X = 0` that are not on the modulus. -/
theorem ord_gaussEv_entry_of_meets {P : MonicIrreducible D.K}
    (hP : Meets (v := D.v) (.origin _) P) (hPw : ¬ P.val ∣ fracPoly D.v w.poly) :
    P.valuation.ord (gaussEv D.v (w.entry c)) = 0 := by
  refine P.ord_algebraMap_eq_zero fun hd ↦ ?_
  rw [entry, map_mul] at hd
  rcases (irreducible_iff_prime.1 P.property.2).dvd_or_dvd hd with hd | hd
  · exact hPw (hd.trans (_root_.map_dvd _ (w.W_dvd_poly hc)))
  · obtain ⟨H, _, hH, hprim, hXH⟩ := hP
    have hHr := dvd_of_pointEv_eq_zero D.ord_ϖ hH hprim ((P.residueHom_eq_zero_iff _).2 hd)
    exact w.not_X_dvd_resPoly hc (hXH.trans (_root_.map_dvd _ hHr))

/-- At the points on the modulus `φ c` and its entry agree up to a principal unit. -/
theorem exists_map_eq_mul_entry {G : D.v.valuationSubring[X]}
    (hG : G.IsDistinguishedAt (maximalIdeal D.v.valuationSubring)) (hirr : Irreducible G)
    (hGw : G ∣ w.poly) :
    ∃ t : FractionRing (PowerSeries D.v.valuationSubring),
      algebraMap _ _ (D.φ c) = t * lineHom D (gaussEv D.v (w.entry c)) ∧
        modelVal D hG hirr (t - 1) < 1 := by
  set z := modelPoint D hG hirr
  have hr : (w.r c : PowerSeries D.v.valuationSubring) ∉ z.asIdeal := fun h ↦
    z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (w.isUnit_coe hc))
  have hr0 : algebraMap _ (FractionRing (PowerSeries D.v.valuationSubring))
      (w.r c : PowerSeries D.v.valuationSubring) ≠ 0 := ((w.isUnit_coe hc).map _).ne_zero
  refine ⟨algebraMap _ _ (w.U c) / algebraMap _ _ (w.r c : PowerSeries D.v.valuationSubring),
    ?_, ?_⟩
  · rw [lineHom_gaussEv, entry, coe_mul, w.map_eq c hc, map_mul, map_mul]
    field_simp
  · change z.valuation (FractionRing (PowerSeries D.v.valuationSubring)) (_ - 1) < 1
    rw [div_sub_one hr0, ← map_sub, map_div₀, z.valuation_algebraMap_eq_one _ hr, div_one,
      z.valuation_algebraMap_lt_one_iff]
    exact Ideal.span_singleton_le_span_singleton.2
      (_root_.map_dvd coeToPowerSeries.ringHom hGw) (w.sub_mem c hc)

omit hc in
/-- The points on the modulus other than `X = 0` lie on the divisor of an element of `S`. -/
theorem exists_dvd_map {G : D.v.valuationSubring[X]} (hirr : Irreducible G) (hGw : G ∣ w.poly)
    (hGX : ¬ G ∣ X) : ∃ c ∈ S, (G : PowerSeries D.v.valuationSubring) ∣ D.φ c := by
  have hp := irreducible_iff_prime.1 hirr
  obtain ⟨c, hc, h⟩ := hp.exists_mem_finset_dvd ((hp.dvd_or_dvd hGw).resolve_left hGX)
  exact ⟨c, hc, w.map_eq c hc ▸ (_root_.map_dvd coeToPowerSeries.ringHom h).mul_right _⟩

end WeierstrassData

variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- **An approximation of `α` by a class `β` on the line** `K(X)`, along a distinguished polynomial
`P` that vanishes at `X = 0`: at the points on `P` the two have the same residue in the model, and
`β` is unramified at the special fibre and at the points through `X = 0` that are not on `P`. -/
structure LineApproximation [IsDomain A] {n : ℤ} (α : T.obj F n) where
  /-- The polynomial along which the class approximates `α`. -/
  P : 𝒪[X]
  /-- The class on the line. -/
  β : T.obj (RatFunc D.K) n
  isDistinguishedAt : P.IsDistinguishedAt (maximalIdeal 𝒪)
  X_dvd : X ∣ P
  exists_dvd_map : ∀ G : 𝒪[X], Irreducible G → G ∣ P → ¬ G ∣ X →
    ∃ c ≠ 0, (G : 𝒪⟦X⟧) ∣ D.φ c
  mem_unramified_of_isLift : ∀ (u : Valuation (RatFunc D.K) ℤᵐ⁰)
    (ι : IsLocalRing.ResidueField u.valuationSubring →+* RatFunc (IsLocalRing.ResidueField 𝒪)),
    IsLift (gaussEv D.v) (gaussRed D.v) (C D.ϖ) u ι → β ∈ T.unramified u n
  mem_unramified_of_meets : ∀ P' : MonicIrreducible D.K, Meets (v := D.v) (.origin _) P' →
    ¬ P'.val ∣ fracPoly D.v P → β ∈ T.unramified P'.valuation n
  residue_eq : ∀ (G : 𝒪[X]) (hG : G.IsDistinguishedAt (maximalIdeal 𝒪)) (hirr : Irreducible G),
    G ∣ P → ∀ (m : ℤ) (h : m + 1 = n),
      T.residue (modelVal D hG hirr) (modelUnit D hG hirr) (ord_modelUnit D hG hirr) h
          (T.map (ringHomOfModel D F) n α) =
        T.residue (modelVal D hG hirr) (modelUnit D hG hirr) (ord_modelUnit D hG hirr) h
          (T.map (lineHom D) n β)

variable {T D F} in
/-- The class on the line has no residue at the points through `X = 0` other than `X = 0`, if `α`
is unramified away from the divisor of `π`. -/
theorem LineApproximation.residue_eq_zero [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] (hdim : ringKrullDim A = 2) {m n : ℤ} (h : m + 1 = n)
    {α : T.obj F n} (B : T.LineApproximation D F α) {y₀ : HeightOnePoint A}
    (hπ : y₀.asIdeal = Ideal.span {π}) (hα : α ∈ (T.unramifiedTheory n).unramifiedAway F y₀)
    {P' : MonicIrreducible D.K} (hP' : Meets (v := D.v) (.origin _) P')
    (hne : P' ≠ linePoint D monic_X irreducible_X) :
    T.residue P'.valuation P'.unit P'.ord_unit h B.β = 0 := by
  by_cases hdvd : P'.val ∣ fracPoly D.v B.P
  swap
  · exact (T.mem_unramified_iff_residue_eq_zero _ _ P'.ord_unit h _).1
      (B.mem_unramified_of_meets P' hP' hdvd)
  obtain ⟨G, hGm, hirr, hGP, rfl⟩ := exists_eq_linePoint_of_dvd D B.isDistinguishedAt.monic hdvd
  have hG := isDistinguishedAt_of_dvd hGm B.isDistinguishedAt.monic B.isDistinguishedAt hGP
  have hGX : ¬ G ∣ X := fun hGX ↦ hne <| Subtype.ext <| congrArg (fracPoly D.v) <|
    eq_of_monic_of_associated hGm monic_X (hirr.associated_of_dvd irreducible_X hGX)
  -- the point of `A` below `G`
  obtain ⟨c, hc, hGc⟩ := B.exists_dvd_map G hirr hGP hGX
  obtain ⟨p, hp⟩ := exists_contraction D hdim hG hirr hc hGc
  have hpy : p ≠ y₀ := fun hpy ↦ hGX <| by
    have h1 : π ∈ p.asIdeal := hpy ▸ hπ ▸ Ideal.mem_span_singleton_self π
    rw [hp, Ideal.mem_comap, D.map_generator, asIdeal_modelPoint, Ideal.mem_span_singleton,
      ← coe_X] at h1
    exact (coe_dvd_coe_iff hG _).1 h1
  obtain ⟨π', -, hπ'⟩ := p.exists_prime_asIdeal_eq_span
  have hαp := (T.mem_unramified_iff_residue_eq_zero _ _ (p.ord_unit F π' hπ') h α).1
    (((T.unramifiedTheory n).mem_unramifiedAway_iff y₀ α).1 hα p hpy)
  refine T.residue_linePoint_eq_zero D hG hirr h ?_
  rw [← B.residue_eq G hG hirr hGP m h]
  exact residue_map_eq_zero_of_comap D.φ _ (ringHomOfModel_algebraMap D F) _ p hp π' hπ' h α _ _ hαp

/-! ### The residue fields at `X = 0` -/

/-- The order at the divisor of `π` is the order at `X = 0` in the model. -/
theorem ord_ringHomOfModel [IsDomain A] (y₀ : HeightOnePoint A)
    (hπ : y₀.asIdeal = Ideal.span {π}) (hX : (X : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪))
    (hy₀ : y₀.asIdeal = (modelPoint D hX irreducible_X).asIdeal.comap D.φ) (s : F) :
    (modelVal D hX irreducible_X).ord (ringHomOfModel D F s) = (y₀.valuation F).ord s := by
  have h1 : (modelVal D hX irreducible_X).ord (ringHomOfModel D F (algebraMap A F π)) = 1 := by
    rw [ringHomOfModel_algebraMap, D.map_generator, ← coe_X]
    exact ord_modelUnit D hX irreducible_X
  rw [ord_map_heightOnePoint y₀ π hπ _ _ (fun a ha ↦ ?_) s, h1, one_mul]
  rw [ringHomOfModel_algebraMap]
  exact (modelPoint D hX irreducible_X).valuation_algebraMap_eq_one _ fun h ↦ ha (hy₀ ▸ h)

/-- **The residue field of the divisor of `π` in that of `X = 0` on the line**: the map sends `a` to
the constant coefficient of `φ a`, and it carries the residue of `α` to the residue of `β`, if the
two have the same residue in the model. -/
theorem exists_residueField_map [IsDomain A] (y₀ : HeightOnePoint A)
    (hπ : y₀.asIdeal = Ideal.span {π}) (hX : (X : 𝒪[X]).IsDistinguishedAt (maximalIdeal 𝒪))
    (hy₀ : y₀.asIdeal = (modelPoint D hX irreducible_X).asIdeal.comap D.φ) {m n : ℤ}
    (h : m + 1 = n) :
    ∃ τ : y₀.ResidueField F →+* IsLocalRing.ResidueField
        (linePoint D monic_X irreducible_X).valuation.valuationSubring,
      (∀ a : A, τ (y₀.toResidueField F a) =
        pointEv D.v (linePoint D monic_X irreducible_X) (C (PowerSeries.constantCoeff (D.φ a)))) ∧
      ∀ (α : T.obj F n) (β : T.obj (RatFunc D.K) n),
        T.residue (modelVal D hX irreducible_X) (modelUnit D hX irreducible_X)
            (ord_modelUnit D hX irreducible_X) h (T.map (ringHomOfModel D F) n α) =
          T.residue (modelVal D hX irreducible_X) (modelUnit D hX irreducible_X)
            (ord_modelUnit D hX irreducible_X) h (T.map (lineHom D) n β) →
        T.map τ m (T.residue (y₀.valuation F) (y₀.unit F π hπ) (y₀.ord_unit F π hπ) h α) =
          T.residue (linePoint D monic_X irreducible_X).valuation
            (linePoint D monic_X irreducible_X).unit
            (linePoint D monic_X irreducible_X).ord_unit h β := by
  obtain ⟨κ₂, hκ₂, hκ₂a, hline⟩ := T.exists_residue_lineHom D hX irreducible_X
  obtain ⟨κ₁, hκ₁, hB₁⟩ := T.residue_map_of_ord_eq (ringHomOfModel D F) (y₀.valuation F)
    (modelVal D hX irreducible_X) (y₀.unit F π hπ) (y₀.ord_unit F π hπ)
    (modelUnit D hX irreducible_X) (ord_modelUnit D hX irreducible_X)
    (by rw [coe_modelUnit, HeightOnePoint.val_unit, ringHomOfModel_algebraMap, D.map_generator,
      coe_X]) (ord_ringHomOfModel D F y₀ hπ hX hy₀) h
  let e := RingEquiv.ofBijective κ₂ hκ₂
  refine ⟨e.symm.toRingHom.comp κ₁, fun a ↦ ?_, fun α β hαβ ↦ ?_⟩
  · refine e.symm_apply_eq.2 ?_
    have h1 : κ₁ (y₀.toResidueField F a) =
        (modelPoint D hX irreducible_X).toResidueField 𝓛 (D.φ a) :=
      hκ₁ ⟨_, y₀.valuation_algebraMap_le_one F a⟩
        ⟨_, (modelPoint D hX irreducible_X).valuation_algebraMap_le_one 𝓛 (D.φ a)⟩
        (ringHomOfModel_algebraMap D F a).symm
    refine h1.trans (Eq.trans ?_ (hκ₂a (C _)).symm)
    refine ((modelPoint D hX irreducible_X).toResidueField_eq_iff 𝓛 _ _).2 ?_
    rw [asIdeal_modelPoint, Ideal.mem_span_singleton, coe_X, PowerSeries.X_dvd_iff, map_sub, coe_C,
      PowerSeries.constantCoeff_C, sub_self]
  · rw [hB₁, hline] at hαβ
    rw [T.map_comp, AddMonoidHom.comp_apply, hαβ, T.map_map,
      show e.symm.toRingHom.comp κ₂ = RingHom.id _ from e.symm_toRingHom_comp_toRingHom,
      T.map_id_apply]

/-- If `a` and `π` generate the maximal ideal, the constant coefficient of `φ a` is a uniformizer
of the coefficient ring. -/
theorem associated_constantCoeff {a : A} (ha : maximalIdeal A = Ideal.span {a, π}) :
    Associated (PowerSeries.constantCoeff (D.φ a)) D.ϖ := by
  have h := congrArg (Ideal.map (PowerSeries.constantCoeff (R := 𝒪))) D.map_maximalIdeal
  simpa only [ha, Ideal.map_span, Set.image_pair, D.map_generator, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, Set.pair_comm _ (0 : 𝒪), Ideal.span_insert_zero,
    Ideal.span_singleton_eq_span_singleton] using h

section Closed

variable {D F} {Q : MonicIrreducible (IsLocalRing.ResidueField D.v.valuationSubring)}
  {w : Valuation (IsLocalRing.ResidueField
    (linePoint D monic_X irreducible_X).valuation.valuationSubring) ℤᵐ⁰}
  {ι : IsLocalRing.ResidueField w.valuationSubring →+*
    IsLocalRing.ResidueField Q.valuation.valuationSubring}
  (hw : IsLift (pointEv D.v (linePoint D monic_X irreducible_X)) (pointRed D.v Q) (C D.ϖ) w ι)

include hw

/-- Units of the coefficient ring are units at the closed point of `X = 0`. -/
theorem valuation_pointEv_C {c : 𝒪} (hc : IsUnit c) :
    w (pointEv D.v (linePoint D monic_X irreducible_X) (C c)) = 1 :=
  hw.valuation_ev_eq_one ((hc.map C).map (pointRed D.v Q)).ne_zero

variable [IsDomain A] {y₀ : HeightOnePoint A} [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)]
  {τ : y₀.ResidueField F →+* IsLocalRing.ResidueField
    (linePoint D monic_X irreducible_X).valuation.valuationSubring}
  (hτ : ∀ a : A, τ (y₀.toResidueField F a) =
    pointEv D.v (linePoint D monic_X irreducible_X) (C (PowerSeries.constantCoeff (D.φ a))))

include hτ

/-- The order at the closed point of the divisor of `π` is the order at the closed point of
`X = 0`. -/
theorem ord_residueField_map (hπ : y₀.asIdeal = Ideal.span {π}) (x : y₀.ResidueField F) :
    w.ord (τ x) = (y₀.closedValuation F).ord x := by
  obtain ⟨g, hg⟩ := IsDiscreteValuationRing.exists_irreducible (A ⧸ y₀.asIdeal)
  have hmax : (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).asIdeal = Ideal.span {g} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer g).1 hg
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hloc : IsLocalHom (Ideal.Quotient.mk y₀.asIdeal) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨c, hc⟩ := (associated_constantCoeff D (maximalIdeal_eq_span_pair hπ hmax)).symm
  have hord : w.ord (τ (y₀.toResidueField F a)) = 1 := by
    have h1 := valuation_pointEv_C hw c.isUnit
    have h0 := w.ne_zero_iff.1 (h1.trans_ne one_ne_zero)
    rw [hτ, ← hc, C_mul, map_mul, Valuation.ord_mul _ (w.ne_zero_iff.2 hw.ev_uniformizer_ne_zero)
      (w.ne_zero_iff.2 h0), hw.ord_eq_one, Valuation.ord_eq_zero_of_eq_one h1,
      add_zero]
  refine (ord_map_heightOnePoint (.closed (A ⧸ y₀.asIdeal)) _ hmax τ w (fun s hs ↦ ?_) x).trans ?_
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [y₀.algebraMap_quotient_mk, hτ]
    have hs' : IsUnit s := (isUnit_map_iff (Ideal.Quotient.mk y₀.asIdeal) s).1 (not_not.1 hs)
    exact valuation_pointEv_C hw (PowerSeries.isUnit_iff_constantCoeff.1 (hs'.map D.φ))
  · rw [y₀.algebraMap_quotient_mk, hord, one_mul]
    rfl

/-- **Unramified at the closed point of `X = 0` implies unramified at the closed point of the
divisor of `π`**: the residue fields of the two closed points are the same. -/
theorem mem_unramified_closedValuation (hQ : Q.val = X) (hπ : y₀.asIdeal = Ideal.span {π}) {m : ℤ}
    {x : T.obj (y₀.ResidueField F) m} (hx : T.map τ m x ∈ T.unramified w m) :
    x ∈ T.unramified (y₀.closedValuation F) m := by
  obtain ⟨t, ht⟩ := (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).exists_ord_eq_one (y₀.ResidueField F)
  refine T.mem_unramified_of_map τ (y₀.closedValuation F) w t ht
    (ord_residueField_map hw hτ hπ) (fun y ↦ ?_) hx
  -- a residue at the closed point of `X = 0` is the residue of a constant, so it comes from `A`
  obtain ⟨g, hg⟩ := Q.residueHom_surjective (ι (IsLocalRing.residue _ y))
  obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (g.coeff 0)
  obtain ⟨a, ha⟩ := D.residue_surjective c
  have hac : IsLocalRing.residue 𝒪 (PowerSeries.constantCoeff (D.φ a)) = g.coeff 0 := by
    rw [← hc, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact ha
  refine ⟨⟨y₀.toResidueField F a, ?_⟩, ⟨_, hw.le_one (C (PowerSeries.constantCoeff (D.φ a)))⟩,
    (hτ a).symm, ι.injective ?_⟩
  · exact (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).valuation_algebraMap_le_one
      (y₀.ResidueField F) (Ideal.Quotient.mk _ a)
  · rw [hw.map_residue, ← hg]
    change Q.residueHom (resPoly D.v (C _)) = _
    rw [coe_mapRingHom, map_C, hac, ← sub_eq_zero, ← map_sub, Q.residueHom_eq_zero_iff, hQ,
      X_dvd_iff, coeff_sub, coeff_C_zero, sub_self]

end Closed

end Model

/-- **Approximations exist**, for a theory with substitution and a ring with enough models. -/
theorem exists_lineApproximation (hS : T.Substitution) {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {π : A}
    (hmodel : ∀ N : A, N ≠ 0 → ∃ D : TransversalModel A π, ¬ PowerSeries.C D.ϖ ∣ D.φ N)
    {n : ℤ} (α : T.obj F n) :
    ∃ D : TransversalModel A π, Nonempty (T.LineApproximation D F α) := by
  classical
  -- the entries of `α`, as fractions
  obtain ⟨E, hE⟩ := hS F n α
  choose num den hden hfrac using fun a : Fˣ ↦ IsFractionRing.div_surjective A (a : F)
  set S : Finset A := E.image num ∪ E.image den with hSdef
  have hnumS : ∀ a ∈ E, num a ∈ S := fun a ha ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hdenS : ∀ a ∈ E, den a ∈ S := fun a ha ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have hS0 : ∀ c ∈ S, c ≠ 0 := fun c hc ↦ by
    rcases Finset.mem_union.1 hc with hc | hc <;> obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
    · exact fun h0 ↦ a.ne_zero (by rw [← hfrac a, h0, map_zero, zero_div])
    · exact nonZeroDivisors.ne_zero (hden a)
  -- a model in which the uniformizer divides none of them
  obtain ⟨D, hD⟩ := hmodel (∏ c ∈ S, c) (Finset.prod_ne_zero_iff.2 hS0)
  obtain ⟨w⟩ := exists_weierstrassData D S fun c hc h ↦
    hD (h.trans (_root_.map_dvd D.φ (Finset.dvd_prod_of_mem _ hc)))
  -- the new entries
  have hg0 := fun c (hc : c ∈ S) ↦ w.gaussEv_entry_ne_zero hc
  let b : Fˣ → (RatFunc D.K)ˣ := fun a ↦
    if ha : a ∈ E then .mk0 _ (hg0 _ (hnumS a ha)) / .mk0 _ (hg0 _ (hdenS a ha)) else 1
  have hb : ∀ a ∈ E, (b a : RatFunc D.K) =
      gaussEv D.v (w.entry (num a)) / gaussEv D.v (w.entry (den a)) := fun a ha ↦ by
    simp only [b, dite_eq_left ha, Units.val_div_eq_div_val, Units.val_mk0]
  obtain ⟨β, hβ, hres⟩ := hE (RatFunc D.K) (FractionRing (PowerSeries D.v.valuationSubring))
    (ringHomOfModel D F) (lineHom D) b
  have hunr : ∀ y : Valuation (RatFunc D.K) ℤᵐ⁰,
      (∀ c ∈ S, y.ord (gaussEv D.v (w.entry c)) = 0) → β ∈ T.unramified y n := fun y hy ↦
    hβ y fun a ha ↦ by
      rw [hb a ha, Valuation.ord_div _ (hg0 _ (hnumS a ha)) (hg0 _ (hdenS a ha)),
        hy _ (hnumS a ha), hy _ (hdenS a ha), sub_zero]
  refine ⟨D, ⟨⟨w.poly, β, w.isDistinguishedAt_poly, w.X_dvd_poly, fun G hirr hG hGX ↦ ?_,
    fun u ι hu ↦ hunr u fun c hc ↦ w.ord_gaussEv_entry_of_isLift hc hu,
    fun P' hP' hdvd ↦ hunr _ fun c hc ↦ w.ord_gaussEv_entry_of_meets hc hP' hdvd,
    fun G hG hirr hGP ↦ hres _ _ _ fun a ha ↦ ?_⟩⟩⟩
  · obtain ⟨c, hc, h⟩ := w.exists_dvd_map hirr hG hGX
    exact ⟨c, hS0 c hc, h⟩
  · obtain ⟨t₁, e₁, h₁⟩ := w.exists_map_eq_mul_entry (hnumS a ha) hG hirr hGP
    obtain ⟨t₂, e₂, h₂⟩ := w.exists_map_eq_mul_entry (hdenS a ha) hG hirr hGP
    have e : ringHomOfModel D F (a : F) / lineHom D (b a : RatFunc D.K) = t₁ / t₂ := by
      have h1 := (_root_.map_ne_zero (lineHom D)).2 (hg0 _ (hnumS a ha))
      have h2 := (_root_.map_ne_zero (lineHom D)).2 (hg0 _ (hdenS a ha))
      rw [← hfrac a, hb a ha, map_div₀, map_div₀, ringHomOfModel_algebraMap,
        ringHomOfModel_algebraMap, e₁, e₂]
      field_simp
    rw [e]
    exact Valuation.map_div_sub_one_lt_one _ h₁ h₂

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
  obtain ⟨D, ⟨B⟩⟩ := T.exists_lineApproximation hS F hmodel α
  set Q : MonicIrreducible (IsLocalRing.ResidueField D.v.valuationSubring) := .origin _
  set P₀ : MonicIrreducible D.K := linePoint D monic_X irreducible_X
  have hk : m - 1 + 1 = m := sub_add_cancel m 1
  -- the diagram (1.3) for `β` has one term, and it is zero
  obtain ⟨u, ι, hu⟩ := exists_isLift_gauss D.ord_ϖ
  have hgauss : T.gaussBoundary D.v hu Q h hk B.β = 0 := by
    have h0 := (T.mem_unramified_iff_residue_eq_zero u _ hu.ord_uniformizer h B.β).1
      (B.mem_unramified_of_isLift u ι hu)
    simp only [gaussBoundary, AddMonoidHom.comp_apply, h0, map_zero]
  have hpoint : T.pointBoundary D.ord_ϖ hu Q h hk hHA P₀
      (T.residue P₀.valuation P₀.unit P₀.ord_unit h B.β) = 0 :=
    (T.pointBoundary_residue_of_meets D.ord_ϖ hu Q h hk hHA hB P₀ fun P' hP' hne ↦
      B.residue_eq_zero hdim h hπ hα hP' hne).trans hgauss
  -- by (B4) (ii) the residue of `β` at `X = 0` is unramified at the closed point
  have hresX : resPoly D.v (X : D.v.valuationSubring[X]) = X := Polynomial.map_X _
  have hprim : resPoly D.v (X : D.v.valuationSubring[X]) ≠ 0 := hresX.trans_ne X_ne_zero
  have hPQ : resPoly D.v (X : D.v.valuationSubring[X]) = Q.val * 1 := by rw [hresX, mul_one]
  have hQ1 : ¬ Q.val ∣ 1 := fun h ↦ not_isUnit_X (isUnit_of_dvd_one h)
  obtain ⟨w, ιw, hw⟩ := exists_isLift_point (Pm := P₀) (c := 1) D.ord_ϖ
    (by rw [C_1, one_mul]; rfl) hprim hPQ hQ1
  have hβ : T.residue P₀.valuation P₀.unit P₀.ord_unit h B.β ∈ T.unramified w m :=
    (T.mem_unramified_iff_residue_eq_zero w _ hw.ord_uniformizer hk _).2
      (T.residue_eq_zero_of_pointBoundary_eq_zero D.ord_ϖ hu Q h hk hHA hB rfl hprim hPQ hQ1 hw
        hpoint)
  -- the residue of `α` at `(π)` is the residue of `β` at `X = 0`
  have hX := isDistinguishedAt_X (maximalIdeal D.v.valuationSubring)
  have hy₀ : y₀.asIdeal = (modelPoint D hX irreducible_X).asIdeal.comap D.φ := by
    have hφπ : PowerSeries.X ∣ D.φ π := by rw [D.map_generator]
    obtain ⟨p, hp⟩ := exists_contraction D hdim hX irreducible_X (c := π)
      (fun h0 ↦ y₀.asIdeal_ne_bot (by rw [hπ, h0, Ideal.span_singleton_eq_bot])) (by rwa [coe_X])
    rw [← hp, p.eq_asIdeal_of_le y₀.asIdeal y₀.asIdeal_ne_bot]
    rw [hπ, Ideal.span_singleton_le_iff_mem, hp, Ideal.mem_comap, asIdeal_modelPoint, coe_X]
    exact Ideal.mem_span_singleton.2 hφπ
  obtain ⟨τ, hτ, hτres⟩ := T.exists_residueField_map D F y₀ hπ hX hy₀ h
  refine T.mem_unramified_closedValuation hw hτ rfl hπ ?_
  rwa [hτres α B.β (B.residue_eq X hX irreducible_X B.X_dvd m h)]

end ResidueTheory

end AtlasOfSpheres

end
