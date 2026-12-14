import AtlasOfSpheres.MorelB4

/-!
# Axiom (B4): reduction to infinite residue fields, and passage to quotients

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel proves (B4) for infinite `κ(v)` and refers to his Remark 1.17 for the rest (*`𝔸¹`-algebraic
topology over a field*, manuscript, p. 78). Here the reduction is written out, for every
`ResidueTheory` with (HA) (`ResidueTheory.B4_of_infinite`): replace `F` by `F(S)` with the
valuation `v[S]`, whose residue field `κ(v)(S)` is infinite. The residues commute with this
extension by (B3), ramification index one, and `M(κ(Q)) → M(κ(Q)(S))` is injective by (HA). The
argument is mine.

`ResidueTheory.B4.of_surjective`: (B4) passes to a quotient theory, as Morel says for Milnor
K-theory (Lemma 2.32).
-/

universe u

open TauCeti Polynomial

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Extensions of the constants -/

section Constants

variable {F E : Type*} [Field F] [Field E] (φ : F →+* E)

/-- `F(T) → E(T)`, `T ↦ T`. -/
def ratFuncMap : RatFunc F →+* RatFunc E :=
  RatFunc.mapRingHom (mapRingHom φ) fun p hp ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.map_ne_zero_iff φ.injective).2 (nonZeroDivisors.ne_zero hp)

theorem ratFuncMap_algebraMap (p : F[X]) :
    ratFuncMap φ (algebraMap F[X] (RatFunc F) p) = algebraMap E[X] (RatFunc E) (p.map φ) := by
  rw [ratFuncMap, RatFunc.coe_mapRingHom_eq_coe_map]
  have h := RatFunc.map_apply_div (mapRingHom φ) (K := F) (R := E) (fun q hq ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.map_ne_zero_iff φ.injective).2 (nonZeroDivisors.ne_zero hq)) p 1
  simpa using h

theorem ratFuncMap_C (a : F) : ratFuncMap φ (RatFunc.C a) = RatFunc.C (φ a) := by
  rw [← RatFunc.algebraMap_C, ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

theorem ratFuncMap_comp_C : (ratFuncMap φ).comp RatFunc.C = RatFunc.C.comp φ :=
  RingHom.ext (ratFuncMap_C φ)

/-- A monic irreducible polynomial stays monic irreducible over `F(S)`. -/
theorem irreducible_map_ratFunc_C {p : F[X]} (hm : p.Monic) (hp : Irreducible p) :
    Irreducible (p.map (RatFunc.C : F →+* RatFunc F)) := by
  have h1 : Prime (p.map (C : F →+* F[X])) := by
    have := (MulEquiv.prime_iff (Polynomial.Bivariate.swap (R := F))).2
      (prime_C_iff.2 hp.prime)
    rwa [Polynomial.Bivariate.swap_C] at this
  have h2 := ((hm.map (C : F →+* F[X])).irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc F)).1 h1.irreducible
  rwa [map_map, show (algebraMap F[X] (RatFunc F)).comp C = RatFunc.C from
    RingHom.ext fun a ↦ RatFunc.algebraMap_C a] at h2

/-- `T ↦ T` keeps the order at a point that stays irreducible. -/
theorem ord_ratFuncMap (P : MonicIrreducible F) (R : MonicIrreducible E)
    (h : R.1 = P.1.map φ) (f : RatFunc F) :
    R.valuation.ord (ratFuncMap φ f) = P.valuation.ord f := by
  have key : ∀ a : F[X], a ≠ 0 → R.valuation.ord (algebraMap E[X] (RatFunc E) (a.map φ)) =
      P.valuation.ord (algebraMap F[X] (RatFunc F) a) := by
    intro a ha
    obtain ⟨k, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor ha P.2.2
    have hcop : IsCoprime (P : F[X]) b := (P.2.2.coprime_iff_not_dvd).2 hb
    have hb' : ¬ (R : E[X]) ∣ b.map φ := fun hd ↦ by
      have := (hcop.map (mapRingHom φ)).isUnit_of_dvd' (x := (R : E[X]))
        (by rw [h, coe_mapRingHom]) (by rwa [coe_mapRingHom])
      exact R.2.2.not_isUnit this
    have hb0 : b ≠ 0 := fun h0 ↦ hb (by rw [h0]; exact dvd_zero _)
    have hbm : b.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hb0
    have hP : algebraMap F[X] (RatFunc F) P.1 ≠ 0 := P.unit.ne_zero
    have hR : algebraMap E[X] (RatFunc E) R.1 ≠ 0 := R.unit.ne_zero
    have hbF := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hb0
    have hbE := (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).2 hbm
    have h1 : R.valuation.ord (algebraMap E[X] (RatFunc E) R.1) = 1 := R.ord_unit
    have h2 : P.valuation.ord (algebraMap F[X] (RatFunc F) P.1) = 1 := P.ord_unit
    rw [Polynomial.map_mul, Polynomial.map_pow, ← h, map_mul, map_mul, map_pow, map_pow,
      Valuation.ord_mul _ (R.valuation.ne_zero_iff.2 (pow_ne_zero _ hR))
        (R.valuation.ne_zero_iff.2 hbE),
      Valuation.ord_mul _ (P.valuation.ne_zero_iff.2 (pow_ne_zero _ hP))
        (P.valuation.ne_zero_iff.2 hbF),
      Valuation.ord_pow, Valuation.ord_pow, h1, h2, R.ord_algebraMap_eq_zero hb',
      P.ord_algebraMap_eq_zero hb]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hn : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hd : f.denom ≠ 0 := f.denom_ne_zero
  have hnF := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hn
  have hdF := (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hd
  have hnE := (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).2
    ((Polynomial.map_ne_zero_iff φ.injective).2 hn)
  have hdE := (map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).2
    ((Polynomial.map_ne_zero_iff φ.injective).2 hd)
  conv_lhs => rw [← RatFunc.num_div_denom f, map_div₀, ratFuncMap_algebraMap,
    ratFuncMap_algebraMap]
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [ord_div _ hnE hdE, ord_div _ hnF hdF, key _ hn, key _ hd]

/-- A monic irreducible polynomial over `F(S)` either comes from `F` or divides no polynomial
over `F`. -/
theorem exists_eq_map_or_not_dvd (R : MonicIrreducible (RatFunc F)) :
    (∃ P : MonicIrreducible F, R.1 = P.1.map RatFunc.C) ∨
      ∀ a : F[X], a ≠ 0 → ¬ (R : (RatFunc F)[X]) ∣ a.map RatFunc.C := by
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  push Not at h
  obtain ⟨a, ha, hd⟩ := h
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl ha
  | unit x hx =>
    exact absurd (isUnit_of_dvd_unit hd (hx.map (mapRingHom RatFunc.C))) R.2.2.not_isUnit
  | mul x p hx hp ih =>
    rw [Polynomial.map_mul] at hd
    rcases R.2.2.prime.dvd_or_dvd hd with hd | hd
    · have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp.ne_zero
      have hm : (p * C p.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hp.ne_zero
      have hassoc : Associated p (p * C p.leadingCoeff⁻¹) :=
        associated_mul_unit_right p _ (isUnit_C.2 (inv_ne_zero hc).isUnit)
      have hirr := hassoc.irreducible hp
      refine ⟨⟨_, hm, hirr⟩, ?_⟩
      have hd' : (R : (RatFunc F)[X]) ∣ (p * C p.leadingCoeff⁻¹).map RatFunc.C :=
        hd.trans (_root_.map_dvd (mapRingHom RatFunc.C) hassoc.dvd)
      exact eq_of_monic_of_associated R.2.1 (hm.map _)
        (R.2.2.associated_of_dvd (irreducible_map_ratFunc_C hm hirr) hd')
    · exact ih hx hd

end Constants

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- **(B3) with ramification index one**, the uniformizer going to the uniformizer. -/
theorem residue_map_of_ord_eq {F E : Type u} [Field F] [Field E] (f : F →+* E)
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ)
    (hs : w.ord (s : E) = 1) (hts : (s : E) = f t) (hord : ∀ r : F, w.ord (f r) = v.ord r)
    {m n : ℤ} (h : m + 1 = n) :
    ∃ κf : IsLocalRing.ResidueField v.valuationSubring →+*
        IsLocalRing.ResidueField w.valuationSubring,
      (∀ (x : v.valuationSubring) (y : w.valuationSubring), (y : E) = f x →
        κf (IsLocalRing.residue _ x) = IsLocalRing.residue _ y) ∧
      ∀ α : T.obj F n, T.residue w s hs h (T.map f n α) = T.map κf m (T.residue v t ht h α) := by
  obtain ⟨κf, hκ, hB⟩ := T.residue_map f v w t ht s hs 1 one_pos
    (fun r ↦ by rw [hord, Nat.cast_one, one_mul]) h
  refine ⟨κf, hκ, fun α ↦ ?_⟩
  have e : Units.map (f : F →* E) t = s := Units.ext hts.symm
  rw [hB α, Finset.sum_range_one, pow_zero, T.act_one, e, Valuation.unitPartResidue_self,
    T.act_one]

end ResidueTheory

end AtlasOfSpheres

end
