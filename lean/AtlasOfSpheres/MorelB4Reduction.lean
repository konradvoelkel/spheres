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

`ResidueTheory.B4.of_surjective`: (B4) passes to a quotient theory; Morel obtains Milnor
K-theory as such a quotient (Lemma 2.32 and Example 2.33, p. 84).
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

/-- (B3) for `T ↦ T` between `F(T)` and `E(T)`, at a point that stays irreducible. -/
theorem residue_ratFuncMap {F E : Type u} [Field F] [Field E] (φ : F →+* E)
    (P : MonicIrreducible F) (R : MonicIrreducible E) (hPR : R.1 = P.1.map φ) (p : (RatFunc F)ˣ)
    (hp : P.valuation.ord (p : RatFunc F) = 1) (p' : (RatFunc E)ˣ)
    (hp' : R.valuation.ord (p' : RatFunc E) = 1) (hpp : (p' : RatFunc E) = ratFuncMap φ p)
    {m n : ℤ} (h : m + 1 = n) :
    ∃ κf : IsLocalRing.ResidueField P.valuation.valuationSubring →+*
        IsLocalRing.ResidueField R.valuation.valuationSubring,
      (∀ f : F[X], κf (P.residueHom f) = R.residueHom (f.map φ)) ∧
      ∀ α : T.obj (RatFunc F) n, T.residue R.valuation p' hp' h (T.map (ratFuncMap φ) n α) =
        T.map κf m (T.residue P.valuation p hp h α) := by
  obtain ⟨κf, hκ, hB⟩ := T.residue_map_of_ord_eq (ratFuncMap φ) P.valuation R.valuation p hp p'
    hp' hpp (ord_ratFuncMap φ P R hPR) h
  refine ⟨κf, fun f ↦ hκ _ ⟨_, R.valuation_algebraMap_le_one (f.map φ)⟩ ?_, hB⟩
  exact (ratFuncMap_algebraMap φ f).symm

/-- **Residues of lifts commute with extensions**: two lifts `(u, ι)`, `(u', ι')` and maps
`ρ : R → R'`, `f : L → L'`, `g : K → K'` compatible with them. -/
theorem residue_isLift_map {R R' : Type*} [CommRing R] [CommRing R'] {L L' K K' : Type u}
    [Field L] [Field L'] [Field K] [Field K'] {ev : R →+* L} {red : R →+* K} {ϖ : R}
    {u : Valuation L ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+* K}
    {ev' : R' →+* L'} {red' : R' →+* K'} {ϖ' : R'} {u' : Valuation L' ℤᵐ⁰}
    {ι' : IsLocalRing.ResidueField u'.valuationSubring →+* K'}
    (h : IsLift ev red ϖ u ι) (h' : IsLift ev' red' ϖ' u' ι')
    (hmax : ∀ a, red a = 0 → ∃ s b, red s ≠ 0 ∧ ev s * ev a = ev ϖ * ev b)
    (hfrac : ∀ r : L, ∃ a b, ev b ≠ 0 ∧ r = ev a / ev b)
    (f : L →+* L') (ρ : R →+* R') (g : K →+* K') (hev : ∀ a, f (ev a) = ev' (ρ a))
    (hred : ∀ a, red' (ρ a) = g (red a)) (hϖ : ρ ϖ = ϖ') {m n : ℤ} (hmn : m + 1 = n) :
    ∃ κf : IsLocalRing.ResidueField u.valuationSubring →+*
        IsLocalRing.ResidueField u'.valuationSubring,
      ι'.comp κf = g.comp ι ∧
      ∀ α : T.obj L n, T.residue u' h'.uniformizer h'.ord_uniformizer hmn (T.map f n α) =
        T.map κf m (T.residue u h.uniformizer h.ord_uniformizer hmn α) := by
  have hπ : f (ev ϖ) = ev' ϖ' := by rw [hev, hϖ]
  have hunit : ∀ a, red a ≠ 0 → f (ev a) ≠ 0 ∧ u'.ord (f (ev a)) = 0 := fun a ha ↦ by
    have ha' : red' (ρ a) ≠ 0 := by rwa [hred, _root_.map_ne_zero]
    rw [hev]
    exact ⟨h'.ev_ne_zero ha', h'.ord_ev_eq_zero ha'⟩
  have hord : ∀ r : L, u'.ord (f r) = u.ord r := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · rw [map_zero, Valuation.ord_zero, Valuation.ord_zero]
    obtain ⟨a, b, ha, hb, e⟩ := h.exists_eq hmax hfrac hr
    have hab := div_ne_zero (hunit a ha).1 (hunit b hb).1
    have hπ0 : ev' ϖ' ≠ 0 := h'.ev_uniformizer_ne_zero
    conv_lhs => rw [e, map_mul, map_zpow₀, map_div₀, hπ]
    rw [Valuation.ord_mul u' (u'.ne_zero_iff.2 (zpow_ne_zero _ hπ0)) (u'.ne_zero_iff.2 hab),
      Valuation.ord_zpow, h'.ord_eq_one, ord_div u' (hunit a ha).1 (hunit b hb).1,
      (hunit a ha).2, (hunit b hb).2, mul_one, sub_zero, add_zero]
  obtain ⟨κf, hκ, hB⟩ := T.residue_map_of_ord_eq f u u' h.uniformizer h.ord_uniformizer
    h'.uniformizer h'.ord_uniformizer hπ.symm hord hmn
  refine ⟨κf, h.ringHom_ext hmax hfrac fun a ↦ ?_, hB⟩
  rw [RingHom.comp_apply, RingHom.comp_apply,
    hκ ⟨ev a, h.le_one a⟩ ⟨ev' (ρ a), h'.le_one _⟩ (hev a).symm, h'.map_residue, h.map_residue,
    hred]

/-! ### The reduction to infinite residue fields -/

section Reduction

variable {F : Type u} [Field F] {v : Valuation F ℤᵐ⁰} {ϖ : v.valuationSubring}
  {u : Valuation (RatFunc F) ℤᵐ⁰} {ι : IsLocalRing.ResidueField u.valuationSubring →+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring)}
  (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)

include hu

/-- The constants of `O` in the valuation ring of `v[S]`. -/
private def constantsLift : v.valuationSubring →+* u.valuationSubring :=
  ((gaussEv v).comp C).codRestrict u.valuationSubring.toSubring fun a ↦ hu.le_one (C a)

private theorem coe_constantsLift (a : v.valuationSubring) :
    (constantsLift hu a : RatFunc F) = RatFunc.C (a : F) := by
  change gaussEv v (C a) = _
  change algebraMap F[X] (RatFunc F) (fracPoly v (C a)) = _
  rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
  rfl

private theorem fracPoly_constantsLift (a : v.valuationSubring[X]) :
    fracPoly u (a.map (constantsLift hu)) = (fracPoly v a).map RatFunc.C := by
  rw [coe_mapRingHom, coe_mapRingHom, Polynomial.map_map, Polynomial.map_map]
  exact congrArg (fun f ↦ a.map f) (RingHom.ext (coe_constantsLift hu))

private theorem gaussEv_constantsLift (a : v.valuationSubring[X]) :
    gaussEv u (a.map (constantsLift hu)) = ratFuncMap RatFunc.C (gaussEv v a) := by
  change algebraMap _ _ (fracPoly u (a.map (constantsLift hu))) =
    ratFuncMap RatFunc.C (algebraMap _ _ (fracPoly v a))
  rw [ratFuncMap_algebraMap, fracPoly_constantsLift]

private theorem gauss_surjective : Function.Surjective ι := fun y ↦ by
  have key : ∀ q : (IsLocalRing.ResidueField v.valuationSubring)[X],
      ∃ z, ι z = algebraMap _ (RatFunc (IsLocalRing.ResidueField v.valuationSubring)) q := by
    intro q
    obtain ⟨a, rfl⟩ := resPoly_surjective v q
    exact ⟨_, hu.map_residue a⟩
  obtain ⟨a, ha⟩ := key y.num
  obtain ⟨b, hb⟩ := key y.denom
  exact ⟨a / b, by rw [map_div₀, ha, hb, RatFunc.num_div_denom]⟩

/-- The residue field of `v[S]` is `κ(S)`. -/
private def gaussEquiv : IsLocalRing.ResidueField u.valuationSubring ≃+*
    RatFunc (IsLocalRing.ResidueField v.valuationSubring) :=
  RingEquiv.ofBijective ι ⟨ι.injective, gauss_surjective hu⟩

private def constantsResidue :
    IsLocalRing.ResidueField v.valuationSubring →+*
      IsLocalRing.ResidueField u.valuationSubring :=
  (gaussEquiv hu).symm.toRingHom.comp RatFunc.C

private theorem residue_constantsLift (a : v.valuationSubring) :
    IsLocalRing.residue u.valuationSubring (constantsLift hu a) =
      constantsResidue hu (IsLocalRing.residue v.valuationSubring a) := by
  refine (gaussEquiv hu).injective ?_
  change _ = gaussEquiv hu ((gaussEquiv hu).symm _)
  rw [(gaussEquiv hu).apply_symm_apply]
  refine (hu.map_residue (C a)).trans ?_
  change algebraMap _ _ (resPoly v (C a)) = _
  rw [coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]

private theorem resPoly_constantsLift (a : v.valuationSubring[X]) :
    resPoly u (a.map (constantsLift hu)) = (resPoly v a).map (constantsResidue hu) := by
  rw [coe_mapRingHom, coe_mapRingHom, Polynomial.map_map, Polynomial.map_map]
  exact congrArg (fun f ↦ a.map f) (RingHom.ext (residue_constantsLift hu))

private theorem infinite_residueField :
    Infinite (IsLocalRing.ResidueField u.valuationSubring) := by
  refine Infinite.of_injective (fun n : ℕ ↦ (gaussEquiv hu).symm
    (RatFunc.X ^ n : RatFunc (IsLocalRing.ResidueField v.valuationSubring)))
    fun m n h ↦ ?_
  have h' := (gaussEquiv hu).symm.injective h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_pow] at h'
  have := congrArg natDegree (RatFunc.algebraMap_injective _ h')
  rwa [natDegree_X_pow, natDegree_X_pow] at this

private theorem irreducible_constantsResidue
    (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) :
    Irreducible (Q.1.map (constantsResidue hu)) := by
  have h := irreducible_map_ratFunc_C Q.2.1 Q.2.2
  have e := (MulEquiv.irreducible_iff (mapEquiv (gaussEquiv hu).symm)).2 h
  rwa [mapEquiv_apply, Polynomial.map_map] at e

end Reduction

/-- **(B4) reduces to infinite residue fields** (Morel's Remark 1.17 at the level of fields),
for every theory with (HA). -/
theorem B4At_of_gauss (hHA : T.HA) {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    (h : ∀ u : Valuation (RatFunc F) ℤᵐ⁰,
      Infinite (IsLocalRing.ResidueField u.valuationSubring) → T.B4At u) : T.B4At v := by
  -- everything commutes with `F → F(S)`, and `M(κ(Q))` embeds into the group over `F(S)`
  have key : ∀ (ϖ : v.valuationSubring) (u : Valuation (RatFunc F) ℤᵐ⁰)
      (ι : IsLocalRing.ResidueField u.valuationSubring →+*
        RatFunc (IsLocalRing.ResidueField v.valuationSubring))
      (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι), v.ord (ϖ : F) = 1 →
      ∀ (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring))
        (Q' : MonicIrreducible (IsLocalRing.ResidueField u.valuationSubring)),
        Q'.1 = Q.1.map (constantsResidue hu) →
      ∀ (ϖ' : u.valuationSubring), ϖ' = constantsLift hu ϖ →
      ∀ (u₂ : Valuation (RatFunc (RatFunc F)) ℤᵐ⁰)
        (ι₂ : IsLocalRing.ResidueField u₂.valuationSubring →+*
          RatFunc (IsLocalRing.ResidueField u.valuationSubring))
        (hu₂ : IsLift (gaussEv u) (gaussRed u) (C ϖ') u₂ ι₂)
        (k m n : ℤ) (h₁ : m + 1 = n) (h₂ : k + 1 = m),
      ∃ κQ : IsLocalRing.ResidueField Q.valuation.valuationSubring →+*
          IsLocalRing.ResidueField Q'.valuation.valuationSubring,
        Function.Injective (T.map κQ k) ∧
        (∀ f : (IsLocalRing.ResidueField v.valuationSubring)[X],
          κQ (Q.residueHom f) = Q'.residueHom (f.map (constantsResidue hu))) ∧
        ∀ x : T.obj (RatFunc F) n,
          T.gaussBoundary u hu₂ Q' h₁ h₂ (T.map (ratFuncMap RatFunc.C) n x) =
            T.map κQ k (T.gaussBoundary v hu Q h₁ h₂ x) := by
    intro ϖ u ι hu hv Q Q' hQ ϖ' hϖ' u₂ ι₂ hu₂ k m n h₁ h₂
    obtain ⟨κQ, hκQ, hBQ⟩ := T.residue_ratFuncMap (constantsResidue hu) Q Q' hQ Q.unit Q.ord_unit
      Q'.unit Q'.ord_unit (by
        change algebraMap _ _ Q'.1 = ratFuncMap _ (algebraMap _ _ Q.1)
        rw [ratFuncMap_algebraMap, hQ]) h₂
    obtain ⟨κu, hκu, hBu⟩ := T.residue_isLift_map hu hu₂ (hmax_gauss (v := v) hv) hfrac_gauss
      (ratFuncMap RatFunc.C) (mapRingHom (constantsLift hu))
      (ratFuncMap (constantsResidue hu)) (fun a ↦ (gaussEv_constantsLift hu a).symm)
      (fun a ↦ by
        change algebraMap _ _ (resPoly u (a.map (constantsLift hu))) =
          ratFuncMap _ (algebraMap _ _ (resPoly v a))
        rw [ratFuncMap_algebraMap, resPoly_constantsLift])
      (by rw [coe_mapRingHom, Polynomial.map_C, hϖ']) h₁
    refine ⟨κQ, ?_, hκQ, fun x ↦ ?_⟩
    · -- `κ(Q')` embeds into `κ(Q)(S)`
      set i : IsLocalRing.ResidueField v.valuationSubring →+*
        IsLocalRing.ResidueField Q.valuation.valuationSubring := Q.residueHom.comp C with hi
      set θ := Q.residueHom X with hθ
      set j₀ : (IsLocalRing.ResidueField u.valuationSubring)[X] →+*
          RatFunc (IsLocalRing.ResidueField Q.valuation.valuationSubring) :=
        eval₂RingHom ((ratFuncMap i).comp (gaussEquiv hu).toRingHom) (RatFunc.C θ) with hj₀
      have hj : ∀ f : (IsLocalRing.ResidueField v.valuationSubring)[X],
          j₀ (f.map (constantsResidue hu)) = RatFunc.C (Q.residueHom f) := fun f ↦ by
        have e : ((ratFuncMap i).comp (gaussEquiv hu).toRingHom).comp (constantsResidue hu) =
            RatFunc.C.comp i := by
          refine RingHom.ext fun a ↦ ?_
          change ratFuncMap i (gaussEquiv hu ((gaussEquiv hu).symm (RatFunc.C a))) = _
          rw [(gaussEquiv hu).apply_symm_apply, ratFuncMap_C]
          rfl
        have e' : eval₂RingHom i θ = Q.residueHom :=
          Polynomial.ringHom_ext (fun a ↦ by rw [coe_eval₂RingHom, eval₂_C]; rfl)
            (by rw [coe_eval₂RingHom, eval₂_X])
        rw [hj₀, coe_eval₂RingHom, eval₂_map, e, ← hom_eval₂, ← coe_eval₂RingHom, e']
      have hker : RingHom.ker Q'.residueHom ≤ RingHom.ker j₀ := fun f hf ↦ by
        rw [RingHom.mem_ker, Q'.residueHom_eq_zero_iff] at hf
        obtain ⟨g, rfl⟩ := hf
        rw [RingHom.mem_ker, map_mul, hQ, hj, (Q.residueHom_eq_zero_iff _).2 dvd_rfl, map_zero,
          zero_mul]
      set j := Q'.residueHom.liftOfSurjective Q'.residueHom_surjective ⟨j₀, hker⟩ with hjdef
      have hjκ : j.comp κQ = RatFunc.C := by
        refine RingHom.ext fun c ↦ ?_
        obtain ⟨f, rfl⟩ := Q.residueHom_surjective c
        rw [RingHom.comp_apply, hκQ, hjdef]
        exact (Q'.residueHom.liftOfRightInverse_comp_apply _ _ ⟨j₀, hker⟩ _).trans (hj f)
      refine Function.Injective.of_comp (f := T.map j k) ?_
      rw [← AddMonoidHom.coe_comp, ← T.map_comp, hjκ]
      exact hHA.injective _ _
    · change T.residue Q'.valuation Q'.unit Q'.ord_unit h₂ (T.map ι₂ m
          (T.residue u₂ hu₂.uniformizer hu₂.ord_uniformizer h₁
            (T.map (ratFuncMap RatFunc.C) n x))) =
        T.map κQ k (T.residue Q.valuation Q.unit Q.ord_unit h₂ (T.map ι m
          (T.residue u hu.uniformizer hu.ord_uniformizer h₁ x)))
      rw [hBu, T.map_map, hκu, ← T.map_map, hBQ]
  -- the residues away from `P` still vanish over `F(S)`
  have supp : ∀ (Pm : MonicIrreducible F) (Pm' : MonicIrreducible (RatFunc F)),
      Pm'.1 = Pm.1.map RatFunc.C → ∀ (m n : ℤ) (h₁ : m + 1 = n) (x : T.obj (RatFunc F) n),
      (∀ P' : MonicIrreducible F, P' ≠ Pm → T.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) →
      ∀ R : MonicIrreducible (RatFunc F), R ≠ Pm' →
        T.residue R.valuation R.unit R.ord_unit h₁ (T.map (ratFuncMap RatFunc.C) n x) = 0 := by
    intro Pm Pm' hPm m n h₁ x hx R hR
    rcases exists_eq_map_or_not_dvd R with ⟨P₁, hP₁⟩ | hR'
    · obtain ⟨κf, -, hB⟩ := T.residue_ratFuncMap RatFunc.C P₁ R hP₁ P₁.unit P₁.ord_unit R.unit
        R.ord_unit (by
          change algebraMap _ _ R.1 = ratFuncMap _ (algebraMap _ _ P₁.1)
          rw [ratFuncMap_algebraMap, hP₁]) h₁
      rw [hB, hx P₁ fun e ↦ hR (Subtype.ext (by rw [hP₁, hPm, e])), map_zero]
    · refine T.residue_map_eq_zero_of_trivial (ratFuncMap RatFunc.C) R.valuation (fun a ↦ ?_)
        R.unit R.ord_unit h₁ x
      have ha : (a : RatFunc F) ≠ 0 := a.ne_zero
      have hn := RatFunc.num_ne_zero ha
      have hd := (a : RatFunc F).denom_ne_zero
      have hmap : ∀ q : F[X], q ≠ 0 →
          algebraMap _ (RatFunc (RatFunc F)) (q.map RatFunc.C) ≠ 0 := fun q hq ↦
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2
          ((Polynomial.map_ne_zero_iff (RatFunc.C (K := F)).injective).2 hq)
      conv_lhs => rw [← RatFunc.num_div_denom (a : RatFunc F), map_div₀, ratFuncMap_algebraMap,
        ratFuncMap_algebraMap]
      rw [ord_div _ (hmap _ hn) (hmap _ hd), R.ord_algebraMap_eq_zero (hR' _ hn),
        R.ord_algebraMap_eq_zero (hR' _ hd), sub_zero]
  -- the data over `F(S)`
  refine ⟨fun ϖ P Pm c hv hP hprim u ι hu Q hQP k m n h₁ h₂ x hx ↦ ?_,
    fun ϖ P Pm c hv hP hprim u ι hu Q R hPQ hQR w ιw hw a ha p hp hpP k m n h₁ h₂ x hx ↦ ?_⟩
  all_goals
    set ρ := constantsLift hu with hρ
    set ϖ' := ρ ϖ with hϖ'
    set P' := P.map ρ with hP'def
    set Pm' : MonicIrreducible (RatFunc F) :=
      ⟨Pm.1.map RatFunc.C, Pm.2.1.map _, irreducible_map_ratFunc_C Pm.2.1 Pm.2.2⟩ with hPm'
    set Q' : MonicIrreducible (IsLocalRing.ResidueField u.valuationSubring) :=
      ⟨Q.1.map (constantsResidue hu), Q.2.1.map _, irreducible_constantsResidue hu Q⟩ with hQ'
    have hv' : u.ord (ϖ' : RatFunc F) = 1 := hu.ord_eq_one
    have hfr : fracPoly u P' = C (RatFunc.C c) * Pm'.1 := by
      rw [hP'def, fracPoly_constantsLift, hP, Polynomial.map_mul, Polynomial.map_C]
    have hprim' : resPoly u P' ≠ 0 := by
      rw [hP'def, resPoly_constantsLift]
      exact (Polynomial.map_ne_zero_iff (constantsResidue hu).injective).2 hprim
    obtain ⟨u₂, ι₂, hu₂⟩ := exists_isLift_gauss (v := u) hv'
    obtain ⟨κQ, hinj, hκQ, hbd⟩ := key ϖ u ι hu hv Q Q' rfl ϖ' rfl u₂ ι₂ hu₂ k m n h₁ h₂
    have hx' := supp Pm Pm' rfl m n h₁ x hx
    have hB4 := h u (infinite_residueField hu)
    refine hinj ?_
  · rw [map_zero, ← hbd]
    refine hB4.boundary_eq_zero ϖ' P' Pm' _ hv' hfr hprim' u₂ ι₂ hu₂ Q' ?_ k m n h₁ h₂ _ hx'
    rw [hP'def, resPoly_constantsLift]
    exact fun hd ↦ hQP ((map_dvd_map' _).1 hd)
  · have hPQ' : resPoly u P' = Q'.1 * R.map (constantsResidue hu) := by
      rw [hP'def, resPoly_constantsLift, hPQ, Polynomial.map_mul]
    have hQR' : ¬ Q'.1 ∣ R.map (constantsResidue hu) := fun hd ↦ hQR ((map_dvd_map' _).1 hd)
    obtain ⟨w', ιw', hw'⟩ := exists_isLift_point (v := u) hv' hfr hprim' hPQ' hQR'
    have hψP : (gaussEv u P' : RatFunc (RatFunc F)) = ratFuncMap RatFunc.C p := by
      rw [hP'def, gaussEv_constantsLift, hpP]
    set p' : (RatFunc (RatFunc F))ˣ :=
      Units.map (ratFuncMap (RatFunc.C (K := F)) : RatFunc F →* RatFunc (RatFunc F)) p with hp'def
    have hp' : Pm'.valuation.ord (p' : RatFunc (RatFunc F)) = 1 :=
      (ord_ratFuncMap _ Pm Pm' rfl _).trans hp
    obtain ⟨φ, hφ, hBφ⟩ := T.residue_ratFuncMap RatFunc.C Pm Pm' rfl p hp p' hp' rfl h₁
    obtain ⟨κw, hκw, hBw⟩ := T.residue_isLift_map hw hw' (hmax_point hv hP hPQ hQR)
      hfrac_point φ (mapRingHom ρ) κQ (fun a ↦ by
        change φ (Pm.residueHom (fracPoly v a)) = Pm'.residueHom (fracPoly u (a.map ρ))
        rw [hφ, hρ, fracPoly_constantsLift])
      (fun a ↦ by
        change Q'.residueHom (resPoly u (a.map ρ)) = κQ (Q.residueHom (resPoly v a))
        rw [hκQ, hρ, resPoly_constantsLift])
      (by rw [coe_mapRingHom, Polynomial.map_C]) h₂
    have ha' : (Units.map (κQ : _ →* _) a).val = Q'.residueHom (R.map (constantsResidue hu)) := by
      change κQ a = _
      rw [ha, hκQ]
    rw [← hbd, hB4.boundary_eq_neg ϖ' P' Pm' _ hv' hfr hprim' u₂ ι₂ hu₂ Q' _ hPQ' hQR' w' ιw' hw'
      _ ha' p' hp' hψP.symm k m n h₁ h₂ _ hx', map_neg, T.map_act, hBφ, hBw, T.map_map, hκw,
      ← T.map_map]
    congr 3
    exact Units.ext (by
      change -(κQ a) = κQ (-a)
      rw [map_neg])

/-- **(B4) follows from the case of infinite residue fields**, for every theory with (HA). -/
theorem B4_of_infinite (hHA : T.HA) (h : ∀ (F : Type u) [Field F] (v : Valuation F ℤᵐ⁰),
    Infinite (IsLocalRing.ResidueField v.valuationSubring) → T.B4At v) : T.B4 := fun F _ v ↦
  T.B4At_of_gauss hHA v fun u hu ↦ h (RatFunc F) u hu

/-! ### Quotients -/

/-- **(B4) passes to a quotient theory**: a surjective map of theories with (HA) that commutes
with the maps, the action and the residues. -/
theorem B4.of_surjective {T T' : ResidueTheory.{u}} (hB : T.B4) (hHA : T.HA) (hHA' : T'.HA)
    (f : ∀ (F : Type u) [Field F] (n : ℤ), T.obj F n →+ T'.obj F n)
    (hsurj : ∀ (F : Type u) [Field F] (n : ℤ), Function.Surjective (f F n))
    (hmap : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (n : ℤ) (x : T.obj F n),
      f E n (T.map φ n x) = T'.map φ n (f F n x))
    (hact : ∀ {F : Type u} [Field F] {n : ℤ} (a : Fˣ) (x : T.obj F n),
      f F n (T.act a x) = T'.act a (f F n x))
    (hres : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
      {m n : ℤ} (h : m + 1 = n) (x : T.obj F n),
      f _ m (T.residue v t ht h x) = T'.residue v t ht h (f F n x)) :
    T'.B4 := by
  intro F _ v
  have lift : ∀ (Pm : MonicIrreducible F) (p : (RatFunc F)ˣ)
      (hp : Pm.valuation.ord (p : RatFunc F) = 1) (m n : ℤ) (h₁ : m + 1 = n)
      (x : T'.obj (RatFunc F) n),
      (∀ P' : MonicIrreducible F, P' ≠ Pm → T'.residue P'.valuation P'.unit P'.ord_unit h₁ x = 0) →
      ∃ z : T.obj (RatFunc F) n,
        (∀ P' : MonicIrreducible F, P' ≠ Pm → T.residue P'.valuation P'.unit P'.ord_unit h₁ z = 0) ∧
        f _ n z = x := by
    intro Pm p hp m n h₁ x hx
    classical
    obtain ⟨y, hy⟩ := hsurj _ m (T'.residue Pm.valuation p hp h₁ x)
    obtain ⟨w₀, hw₀⟩ := T.residue_surjective Pm.valuation p hp h₁ y
    -- a class supported at `Pm` with residue `y`
    obtain ⟨z, hz⟩ := hHA.surjective F h₁
      (fun P' ↦ if h : P' = Pm then h ▸ T.residue Pm.valuation Pm.unit Pm.ord_unit h₁ w₀ else 0)
      ((Set.finite_singleton Pm).subset fun P' hP' ↦ by
        by_contra hc
        exact hP' (dite_eq_right hc))
    have hz0 : ∀ P' : MonicIrreducible F, P' ≠ Pm →
        T.residue P'.valuation P'.unit P'.ord_unit h₁ z = 0 := fun P' hP' ↦ by
      rw [hz, dite_eq_right hP']
    have hzP : T.residue Pm.valuation p hp h₁ z = y := by
      have e := hz Pm
      rw [dite_eq_left rfl] at e
      dsimp only at e
      rw [T.residue_eq_act_residue Pm.valuation Pm.unit p Pm.ord_unit hp, e,
        ← T.residue_eq_act_residue, hw₀]
    obtain ⟨c, hc⟩ := hHA'.exact F h₁ (x - f _ n z) fun P' ↦ by
      rw [map_sub, sub_eq_zero]
      by_cases hP' : P' = Pm
      · subst P'
        have e : T'.residue Pm.valuation p hp h₁ x = T'.residue Pm.valuation p hp h₁ (f _ n z) := by
          rw [← hres, hzP, hy]
        rw [T'.residue_eq_act_residue Pm.valuation p Pm.unit hp Pm.ord_unit, e,
          ← T'.residue_eq_act_residue]
      · rw [hx P' hP', ← hres, hz0 P' hP', map_zero]
    obtain ⟨c₀, rfl⟩ := hsurj F n c
    refine ⟨z + T.map RatFunc.C n c₀, fun P' hP' ↦ ?_, ?_⟩
    · rw [map_add, hz0 P' hP', zero_add]
      refine T.residue_map_eq_zero_of_trivial RatFunc.C P'.valuation (fun a ↦ ?_) P'.unit
        P'.ord_unit h₁ c₀
      rw [← RatFunc.algebraMap_C]
      exact P'.ord_algebraMap_eq_zero (P'.not_dvd_of_natDegree_lt
        (Polynomial.C_ne_zero.2 a.ne_zero) (by rw [natDegree_C]; exact P'.natDegree_pos))
    · rw [map_add, hmap, hc, add_sub_cancel]
  have hbd : ∀ (ϖ : v.valuationSubring) (u : Valuation (RatFunc F) ℤᵐ⁰)
      (ι : IsLocalRing.ResidueField u.valuationSubring →+*
        RatFunc (IsLocalRing.ResidueField v.valuationSubring))
      (hu : IsLift (gaussEv v) (gaussRed v) (C ϖ) u ι)
      (Q : MonicIrreducible (IsLocalRing.ResidueField v.valuationSubring)) (k m n : ℤ)
      (h₁ : m + 1 = n) (h₂ : k + 1 = m) (z : T.obj (RatFunc F) n),
      T'.gaussBoundary v hu Q h₁ h₂ (f _ n z) = f _ k (T.gaussBoundary v hu Q h₁ h₂ z) := by
    intro ϖ u ι hu Q k m n h₁ h₂ z
    change T'.residue Q.valuation Q.unit Q.ord_unit h₂ (T'.map ι m
        (T'.residue u hu.uniformizer hu.ord_uniformizer h₁ (f _ n z))) =
      f _ k (T.residue Q.valuation Q.unit Q.ord_unit h₂ (T.map ι m
        (T.residue u hu.uniformizer hu.ord_uniformizer h₁ z)))
    rw [← hres, ← hmap, ← hres]
  refine ⟨fun ϖ P Pm c hv hP hprim u ι hu Q hQP k m n h₁ h₂ x hx ↦ ?_,
    fun ϖ P Pm c hv hP hprim u ι hu Q R hPQ hQR w ιw hw a ha p hp hpP k m n h₁ h₂ x hx ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := lift Pm Pm.unit Pm.ord_unit m n h₁ x hx
    rw [hbd, (hB F v).boundary_eq_zero ϖ P Pm c hv hP hprim u ι hu Q hQP k m n h₁ h₂ z hz,
      map_zero]
  · obtain ⟨z, hz, rfl⟩ := lift Pm p hp m n h₁ x hx
    rw [hbd, (hB F v).boundary_eq_neg ϖ P Pm c hv hP hprim u ι hu Q R hPQ hQR w ιw hw a ha p hp
      hpP k m n h₁ h₂ z hz, map_neg, hact, hmap, hres, hres]

end ResidueTheory

end AtlasOfSpheres

end
