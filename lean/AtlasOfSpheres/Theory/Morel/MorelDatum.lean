import AtlasOfSpheres.ForTauCeti.RingTheory.Valuation.OrdExtension
import AtlasOfSpheres.Theory.MilnorWitt.UnramifiedSheaf
import AtlasOfSpheres.Theory.MilnorWitt.MilnorUnramified
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Morel's graded data with residues

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The data of Morel's §1.3 (*`𝔸¹`-algebraic topology over a field*, manuscript, pp. 46–48): a
functor `M_*` from fields to `ℤ`-graded abelian groups with an action `⟨u⟩` of the units, trivial
on squares, a product `[u] : M_n → M_{n+1}`, and for a discrete valuation `v` and an element `π` of
order one an epimorphism `∂_v^π : M_{n+1}(F) → M_n(κ(v))`; and the axioms (B0) to (B3).

* `ResidueTheory`: the data and the axioms.
* `ResidueTheory.unramifiedTheory n`: **Lemma 1.36**, `M_n` with the classes of residue zero is an
  `UnramifiedTheory`.
* `ResidueTheory.specialization_eq_of_mem`: **Lemma 1.37**, on the unramified classes
  `s_v^π α = ∂_v^π([π]α)` does not depend on `π`.

The instances, Milnor–Witt and Milnor K-theory, are in `MorelDatumInstances.lean`.

**The sign in (B2).** The manuscript prints `∂_v^π([u]α) = [ū] ∂_v^π(α)` for a unit `u`. Its own
residue (Theorem 2.15, `∂([π][u₂]⋯[uₙ]) = [ū₂]⋯[ūₙ]`) satisfies instead
`∂_v^π([u]α) = -⟨-1⟩ [ū] ∂_v^π(α)` (Proposition 2.17 (2), p. 70), and the printed form together
with the later axiom (HA) (ii), `∂_{(T)}([T]α) = α` for constant `α`, would give `[u] = -⟨-1⟩ [u]`.
The structure takes the formula of Proposition 2.17 (`residue_bracket`). With it `s_v^π` is the
usual specialization.

**(B1)** is stated for a family of valuations in which every unit has order zero almost always
(the form of TauCeti's `finite_setOf_milnorResidue_ne_zero`). This asks more than Morel, who
takes the height one primes of a smooth domain; it is not used here.

**Constant classes.** An `UnramifiedTheory` also asks that a class from a field on which `v` is
trivial is unramified at `v` (part of Morel's (A3) (ii), which he obtains in Lemma 1.38 with the
axiom (HA)). Here it is deduced from (B3) alone (`residue_map_eq_zero_of_trivial`), by an argument
of mine: for the `T`-adic valuation on `K(T)` and the endomorphism `T ↦ T²`, of ramification
index two, (B3) reads `y = (1 + ⟨-1⟩) y` for the residue `y` of a constant class, so `y = 0`;
a field with a valuation trivial on `K` receives `K(T)`, `T ↦ π`, with index one.

## Generality

`ResidueTheory` is a functor on the fields of one universe `u`. The section on `K(T)` and the maps
`T ↦ t` holds for any fields `K` and `F`, with no theory; the rest is for any `ResidueTheory`.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: §1.3, pp. 46–48; Lemma 1.36 and Lemma
1.37; Theorem 2.15 and Proposition 2.17 (2), p. 70. The page of Lemmas 1.36 and 1.37 is not recorded
here, so without a locator.
-/

universe u

open TauCeti Polynomial

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### The data and the axioms -/

/-- **Morel's graded data with residues** (§1.3: the data (D4) and the axioms (B0) to (B3)):
a functor from fields to `ℤ`-graded abelian groups with `⟨u⟩`, `[u]` and residues. The degrees
of `bracket` and `residue` are given by two indices with a proof of `m + 1 = n`, so that no
transport between degrees is needed. -/
structure ResidueTheory : Type (u + 1) where
  /-- The group `M_n(F)`. -/
  obj : (F : Type u) → [Field F] → ℤ → AddCommGrpCat.{u}
  /-- The map of a homomorphism of fields. -/
  map : ∀ {F E : Type u} [Field F] [Field E], (F →+* E) → (n : ℤ) → (obj F n →+ obj E n)
  map_id : ∀ (F : Type u) [Field F] (n : ℤ), map (RingHom.id F) n = AddMonoidHom.id (obj F n)
  map_comp : ∀ {F E L : Type u} [Field F] [Field E] [Field L] (g : E →+* L) (f : F →+* E)
    (n : ℤ), map (g.comp f) n = (map g n).comp (map f n)
  /-- (D4) (i): the action `⟨u⟩`. -/
  act : ∀ {F : Type u} [Field F] {n : ℤ}, Fˣ → (obj F n →+ obj F n)
  act_one : ∀ {F : Type u} [Field F] {n : ℤ} (x : obj F n), act 1 x = x
  act_mul : ∀ {F : Type u} [Field F] {n : ℤ} (a b : Fˣ) (x : obj F n),
    act (a * b) x = act a (act b x)
  /-- The action factors through the square classes. -/
  act_mul_self : ∀ {F : Type u} [Field F] {n : ℤ} (a : Fˣ) (x : obj F n), act (a * a) x = x
  map_act : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) {n : ℤ} (a : Fˣ) (x : obj F n),
    map φ n (act a x) = act (Units.map (φ : F →* E) a) (map φ n x)
  /-- (D4) (ii): the product `[u]`. -/
  bracket : ∀ {F : Type u} [Field F] {m n : ℤ}, m + 1 = n → Fˣ → (obj F m →+ obj F n)
  map_bracket : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) {m n : ℤ} (h : m + 1 = n)
    (a : Fˣ) (x : obj F m),
    map φ n (bracket h a x) = bracket h (Units.map (φ : F →* E) a) (map φ m x)
  /-- (D4) (iii): the residue `∂_v^π`, for an element `π` of order one. -/
  residue : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ), v.ord (t : F) = 1 →
    ∀ {m n : ℤ}, m + 1 = n → (obj F n →+ obj (IsLocalRing.ResidueField v.valuationSubring) m)
  residue_surjective : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n : ℤ} (h : m + 1 = n), Function.Surjective (residue v t ht h)
  /-- (B0), first half: `[ab]α = [a]α + ⟨a⟩[b]α`. -/
  bracket_mul : ∀ {F : Type u} [Field F] {m n : ℤ} (h : m + 1 = n) (a b : Fˣ) (x : obj F m),
    bracket h (a * b) x = bracket h a x + act a (bracket h b x)
  /-- (B0), second half: `[a][b]α = -⟨-1⟩[b][a]α`. -/
  bracket_comm : ∀ {F : Type u} [Field F] {m n p : ℤ} (h₁ : m + 1 = n) (h₂ : n + 1 = p)
    (a b : Fˣ) (x : obj F m),
    bracket h₂ a (bracket h₁ b x) = -act (-1) (bracket h₂ b (bracket h₁ a x))
  /-- (B1), in the form of a family of valuations. -/
  finite_residue_ne_zero : ∀ {F : Type u} [Field F] {ι : Type u} (v : ι → Valuation F ℤᵐ⁰)
    (t : ι → Fˣ) (ht : ∀ i, (v i).ord (t i : F) = 1),
    (∀ f : Fˣ, {i | (v i).ord (f : F) ≠ 0}.Finite) → ∀ {m n : ℤ} (h : m + 1 = n) (x : obj F n),
    {i | residue (v i) (t i) (ht i) h x ≠ 0}.Finite
  /-- (B2), with the sign of Proposition 2.17 (2): `∂([u]α) = -⟨-1⟩[ū]∂α` for a unit `u`. -/
  residue_bracket : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n p : ℤ} (h₁ : m + 1 = n) (h₂ : n + 1 = p) (a : Fˣ),
    v.ord (a : F) = 0 → ∀ x : obj F n,
    residue v t ht h₂ (bracket h₂ a x) =
      -act (-1) (bracket h₁ (v.unitPartResidue t ht a) (residue v t ht h₁ x))
  /-- (B2): `∂(⟨u⟩α) = ⟨ū⟩∂α` for a unit `u`. -/
  residue_act : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n : ℤ} (h : m + 1 = n) (a : Fˣ), v.ord (a : F) = 0 →
    ∀ x : obj F n,
    residue v t ht h (act a x) = act (v.unitPartResidue t ht a) (residue v t ht h x)
  /-- (B3): `∂_w^s(α|_E) = e_ε ⟨ū⟩ (∂_v^t α)|_{κ(w)}` for `t = u sᵉ`. -/
  residue_map_algebraMap : ∀ {F E : Type u} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ)
    (ht : v.ord (t : F) = 1) (s : Eˣ) (hs : w.ord (s : E) = 1) {m n : ℤ} (h : m + 1 = n)
    (x : obj F n),
    residue w s hs h (map (algebraMap F E) n x) =
      ∑ i ∈ Finset.range (w.ord (algebraMap F E (t : F))).toNat, act ((-1) ^ i)
        (act (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t))
          (map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
            (IsLocalRing.ResidueField w.valuationSubring)) m (residue v t ht h x)))

/-! ### Orders, and the values of a polynomial -/

section Order

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

/-- **The order of `p(t)`**, for a polynomial `p` over a field on which `v` is trivial and `t` of
positive order `e`: it is `e` times the order of vanishing of `p` at `0`. -/
theorem ord_eval₂_of_trivial {K : Type*} [Field K] (φ : K →+* F)
    (hφ : ∀ a : Kˣ, v.ord (φ a) = 0) {t : F} {e : ℤ} (ht : v.ord t = e) (he : 0 < e)
    (p : K[X]) (hp : p ≠ 0) :
    p.eval₂ φ t ≠ 0 ∧ v.ord (p.eval₂ φ t) = e * p.natTrailingDegree := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [Valuation.ord_zero] at ht
    omega
  have hC := v.map_le_one_of_forall_ord_eq_zero φ hφ
  have htlt : v t < 1 := (Valuation.lt_one_iff_zero_lt_ord v ht0).2 (ht.symm ▸ he)
  have hint : ∀ q : K[X], v (q.eval₂ φ t) ≤ 1 := fun q ↦ by
    rw [eval₂_eq_sum, Polynomial.sum]
    refine v.map_sum_le fun i _ ↦ ?_
    rw [map_mul, map_pow]
    exact mul_le_one (hC _) (pow_le_one htlt.le _)
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    have hpX := X_mul_divX_add p
    by_cases h0 : p.coeff 0 = 0
    · rw [h0, map_zero, add_zero] at hpX
      have hq : p.divX ≠ 0 := fun h ↦ hp (by rw [← hpX, h, mul_zero])
      have hlt : p.divX.natDegree < d := by
        have := congrArg natDegree hpX
        rw [natDegree_X_mul hq] at this
        omega
      obtain ⟨hq0, hqo⟩ := ih _ hlt p.divX hq rfl
      have hev : p.eval₂ φ t = t * p.divX.eval₂ φ t := by
        conv_lhs => rw [← hpX]
        rw [eval₂_mul, eval₂_X]
      have htr : p.natTrailingDegree = p.divX.natTrailingDegree + 1 := by
        conv_lhs => rw [← hpX, mul_comm]
        rw [← pow_one (X : K[X]), natTrailingDegree_mul_X_pow hq]
      rw [hev]
      refine ⟨mul_ne_zero ht0 hq0, ?_⟩
      rw [Valuation.ord_mul v (v.ne_zero_iff.2 ht0) (v.ne_zero_iff.2 hq0), ht, hqo, htr]
      push_cast
      ring
    · have hc : v (φ (p.coeff 0)) = 1 :=
        Valuation.eq_one_of_ord_eq_zero ((_root_.map_ne_zero φ).2 h0) (hφ (Units.mk0 _ h0))
      have hev : p.eval₂ φ t = φ (p.coeff 0) + t * p.divX.eval₂ φ t := by
        conv_lhs => rw [← hpX]
        rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, add_comm]
      have hsmall : v (t * p.divX.eval₂ φ t) < v (φ (p.coeff 0)) := by
        rw [hc, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) htlt
      have h1 : v (p.eval₂ φ t) = 1 := by
        rw [hev, v.map_add_eq_of_lt_left hsmall, hc]
      refine ⟨fun h ↦ by rw [h, map_zero] at h1; exact zero_ne_one h1, ?_⟩
      rw [Valuation.ord_eq_zero_of_eq_one h1,
        natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by rwa [constantCoeff_apply]),
        Nat.cast_zero, mul_zero]

end Order

/-! ### The `T`-adic valuation of `K(T)`, and the maps `T ↦ t` -/

section RatFunc

variable (K : Type*) [Field K]

/-- The `T`-adic valuation of `K(T)`. -/
def tAdic : Valuation (RatFunc K) ℤᵐ⁰ := (idealX K).valuation (RatFunc K)

/-- `T` as a unit of `K(T)`. -/
def tUnit : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- `T` has order one for the `T`-adic valuation of `K(T)`. -/
theorem ord_tAdic_X : (tAdic K).ord (tUnit K : RatFunc K) = 1 := by
  change (tAdic K).ord RatFunc.X = 1
  rw [Valuation.ord_def, tAdic, ← RatFunc.algebraMap_X,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    show (idealX K).intValuation X = WithZero.exp (-1 : ℤ) from
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ X_ne_zero (idealX_span K),
    WithZero.log_exp, neg_neg]

/-- A nonzero constant of `K` has order zero for the `T`-adic valuation of `K(T)`. -/
theorem ord_tAdic_C (a : Kˣ) : (tAdic K).ord (RatFunc.C (a : K)) = 0 := by
  refine Valuation.ord_eq_zero_of_eq_one ?_
  rw [tAdic, ← RatFunc.algebraMap_C, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  refine IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2 fun h ↦ ?_
  rw [idealX_span, Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero] at h
  exact a.ne_zero h

variable {K}

/-- The order of a polynomial at `T = 0`. -/
theorem ord_tAdic_algebraMap (p : K[X]) (hp : p ≠ 0) :
    (tAdic K).ord (algebraMap K[X] (RatFunc K) p) = p.natTrailingDegree := by
  have h := (ord_eval₂_of_trivial (tAdic K) RatFunc.C (ord_tAdic_C K) (ord_tAdic_X K) one_pos p
    hp).2
  rw [one_mul] at h
  refine Eq.trans (congrArg _ ?_) h
  change _ = p.eval₂ RatFunc.C RatFunc.X
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_comp_C, ← hom_eval₂, eval₂_C_X]

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (φ : K →+* F)
  (hφ : ∀ a : Kˣ, v.ord (φ a) = 0) {t : F} {e : ℤ} (ht : v.ord t = e) (he : 0 < e)

include hφ ht he in
/-- If `v` is trivial on `φ(K)ˣ` and `t` has positive order, then `K[T] → F`, `T ↦ t`, is
injective. -/
theorem eval₂RingHom_injective_of_trivial : Function.Injective (eval₂RingHom φ t) :=
  (injective_iff_map_eq_zero _).2 fun p hp ↦ by
    by_contra h
    exact (ord_eval₂_of_trivial v φ hφ ht he p h).1 hp

/-- The homomorphism `K(T) → F`, `T ↦ t`. -/
def ratFuncEval : RatFunc K →+* F :=
  IsFractionRing.lift (A := K[X]) (K := RatFunc K)
    (eval₂RingHom_injective_of_trivial v φ hφ ht he)

/-- `K(T) → F`, `T ↦ t`, sends a polynomial `p` to `p.eval₂ φ t`. -/
theorem ratFuncEval_algebraMap (p : K[X]) :
    ratFuncEval v φ hφ ht he (algebraMap K[X] (RatFunc K) p) = p.eval₂ φ t :=
  IsFractionRing.lift_algebraMap _ _

/-- `K(T) → F`, `T ↦ t`, sends a constant `a` to `φ a`. -/
theorem ratFuncEval_C (a : K) : ratFuncEval v φ hφ ht he (RatFunc.C a) = φ a := by
  rw [← RatFunc.algebraMap_C, ratFuncEval_algebraMap, eval₂_C]

/-- On the constants `K`, the homomorphism `K(T) → F`, `T ↦ t`, is `φ`. -/
theorem ratFuncEval_comp_C : (ratFuncEval v φ hφ ht he).comp RatFunc.C = φ :=
  RingHom.ext (ratFuncEval_C v φ hφ ht he)

/-- The homomorphism `K(T) → F`, `T ↦ t`, sends `T` to `t`. -/
theorem ratFuncEval_X : ratFuncEval v φ hφ ht he RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, ratFuncEval_algebraMap, eval₂_X]

/-- The order of a rational function at `T = 0`. -/
theorem ord_tAdic_eq_sub {f : RatFunc K} (hf : f ≠ 0) :
    (tAdic K).ord f = (f.num.natTrailingDegree : ℤ) - f.denom.natTrailingDegree := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [Valuation.ord_div _ (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf))
    (RatFunc.algebraMap_ne_zero f.denom_ne_zero), ord_tAdic_algebraMap _ (RatFunc.num_ne_zero hf),
    ord_tAdic_algebraMap _ f.denom_ne_zero]

/-- `T ↦ t` multiplies the orders by the order of `t`. -/
theorem ord_ratFuncEval (f : RatFunc K) :
    v.ord (ratFuncEval v φ hφ ht he f) = e * (tAdic K).ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hn : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hd : f.denom ≠ 0 := f.denom_ne_zero
  obtain ⟨hnv, hno⟩ := ord_eval₂_of_trivial v φ hφ ht he _ hn
  obtain ⟨hdv, hdo⟩ := ord_eval₂_of_trivial v φ hφ ht he _ hd
  conv_lhs => rw [← RatFunc.num_div_denom f, map_div₀, ratFuncEval_algebraMap,
    ratFuncEval_algebraMap]
  rw [Valuation.ord_div v hnv hdv, hno, hdo, ord_tAdic_eq_sub hf, mul_sub]

/-- The denominator of a rational function without pole at `T = 0` does not vanish there. -/
theorem coeff_zero_denom_ne_zero {f : RatFunc K} (hf : tAdic K f ≤ 1) :
    f.denom.coeff 0 ≠ 0 := fun h0 ↦ by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [RatFunc.denom_zero, coeff_one, ite_eq_left rfl] at h0
    exact one_ne_zero h0
  have hn0 : f.num.coeff 0 ≠ 0 := fun h ↦ not_isUnit_X
    ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' (X_dvd_iff.2 h) (X_dvd_iff.2 h0))
  have h1 := (Valuation.le_one_iff_zero_le_ord _ hf0).1 hf
  have h2 : f.num.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by rwa [constantCoeff_apply])
  have h3 : f.denom.natTrailingDegree ≠ 0 := fun h ↦
    (natTrailingDegree_eq_zero.1 h).elim f.denom_ne_zero fun h ↦ h h0
  rw [ord_tAdic_eq_sub hf0] at h1
  omega

/-- Every residue of the `T`-adic valuation is the residue of a constant. -/
theorem exists_residue_eq_residue_C (x : (tAdic K).valuationSubring) :
    ∃ (c : K) (y : (tAdic K).valuationSubring), (y : RatFunc K) = RatFunc.C c ∧
      IsLocalRing.residue _ x = IsLocalRing.residue _ y := by
  set f : RatFunc K := (x : RatFunc K) with hf
  have hd0 : f.denom.coeff 0 ≠ 0 := coeff_zero_denom_ne_zero x.property
  set c : K := f.num.coeff 0 / f.denom.coeff 0 with hc
  refine ⟨c, ⟨RatFunc.C c, (tAdic K).map_le_one_of_forall_ord_eq_zero _ (ord_tAdic_C K) c⟩, rfl, ?_⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  change tAdic K (f - RatFunc.C c) < 1
  rcases eq_or_ne (f - RatFunc.C c) 0 with h | h
  · rw [h, map_zero]
    exact zero_lt_one
  have hd' := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have e1 : (f - RatFunc.C c) * algebraMap K[X] (RatFunc K) f.denom =
      algebraMap K[X] (RatFunc K) (f.num - C c * f.denom) := by
    rw [sub_mul, map_sub, map_mul, RatFunc.algebraMap_C,
      (eq_div_iff hd').1 (RatFunc.num_div_denom f).symm]
  have hr : f.num - C c * f.denom ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at e1
    exact mul_ne_zero h hd' e1
  have hr0 : (f.num - C c * f.denom).natTrailingDegree ≠ 0 := fun h0 ↦
    (natTrailingDegree_eq_zero.1 h0).elim hr fun h0 ↦ h0 (by
      rw [coeff_sub, coeff_C_mul, hc, div_mul_cancel₀ _ hd0, sub_self])
  have hdt : f.denom.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by rwa [constantCoeff_apply])
  have h2 := Valuation.ord_mul (tAdic K) ((tAdic K).ne_zero_iff.2 h) ((tAdic K).ne_zero_iff.2 hd')
  rw [e1, ord_tAdic_algebraMap _ hr, ord_tAdic_algebraMap _ f.denom_ne_zero, hdt] at h2
  rw [Valuation.lt_one_iff_zero_lt_ord _ h]
  omega

end RatFunc

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- The maps `T.map` compose: `M(g) ∘ M(f) = M(g ∘ f)`. -/
theorem map_map {F E L : Type u} [Field F] [Field E] [Field L] (g : E →+* L) (f : F →+* E)
    (n : ℤ) (x : T.obj F n) : T.map g n (T.map f n x) = T.map (g.comp f) n x := by
  rw [T.map_comp]
  rfl

/-- `M(id)` is the identity. -/
theorem map_id_apply {F : Type u} [Field F] (n : ℤ) (x : T.obj F n) :
    T.map (RingHom.id F) n x = x := by
  rw [T.map_id]
  rfl

/-- `M(φ)` is injective if `φ` is a bijective homomorphism of fields. -/
theorem map_injective_of_bijective {F E : Type u} [Field F] [Field E] (φ : F →+* E)
    (hφ : Function.Bijective φ) (n : ℤ) : Function.Injective (T.map φ n) := by
  let e := RingEquiv.ofBijective φ hφ
  refine Function.LeftInverse.injective (g := T.map e.symm.toRingHom n) fun x ↦ ?_
  rw [T.map_map, show e.symm.toRingHom.comp φ = RingHom.id F from
    e.symm_toRingHom_comp_toRingHom, T.map_id_apply]

/-- The action of `⟨-1⟩` is an involution. -/
theorem act_neg_one_act_neg_one {F : Type u} [Field F] {n : ℤ} (x : T.obj F n) :
    T.act (-1 : Fˣ) (T.act (-1) x) = x := by
  rw [← T.act_mul, T.act_mul_self]

/-- **(B3) for a homomorphism of fields that multiplies the orders by `e > 0`**, with the map of
the residue fields it induces. -/
theorem residue_map {F E : Type u} [Field F] [Field E] (f : F →+* E) (v : Valuation F ℤᵐ⁰)
    (w : Valuation E ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1) (s : Eˣ) (hs : w.ord (s : E) = 1)
    (e : ℕ) (he : 0 < e) (hord : ∀ r : F, w.ord (f r) = e * v.ord r) {m n : ℤ} (h : m + 1 = n) :
    ∃ κf : IsLocalRing.ResidueField v.valuationSubring →+*
        IsLocalRing.ResidueField w.valuationSubring,
      (∀ (x : v.valuationSubring) (y : w.valuationSubring), (y : E) = f x →
        κf (IsLocalRing.residue _ x) = IsLocalRing.residue _ y) ∧
      ∀ α : T.obj F n, T.residue w s hs h (T.map f n α) =
        ∑ i ∈ Finset.range e, T.act ((-1) ^ i)
          (T.act (w.unitPartResidue s hs (Units.map (f : F →* E) t))
            (T.map κf m (T.residue v t ht h α))) := by
  let := f.toAlgebra
  have : v.HasExtension w := Valuation.hasExtension_of_ord_eq_mul v w (by exact_mod_cast he) hord
  refine ⟨algebraMap (IsLocalRing.ResidueField v.valuationSubring)
    (IsLocalRing.ResidueField w.valuationSubring), fun x y hxy ↦ ?_, fun α ↦ ?_⟩
  · rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply v.valuationSubring
      w.valuationSubring]
    exact congrArg _ (Subtype.ext (by rw [hxy]; rfl))
  · have hB := T.residue_map_algebraMap v w t ht s hs h α
    have he' : (w.ord (algebraMap F E (t : F))).toNat = e := by
      rw [show algebraMap F E (t : F) = f t from rfl, hord, ht, mul_one, Int.toNat_natCast]
    rw [he'] at hB
    exact hB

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

/-- The residue for two elements of order one differ by a form. -/
theorem residue_eq_act_residue {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t s : Fˣ)
    (ht : v.ord (t : F) = 1) (hs : v.ord (s : F) = 1) {m n : ℤ} (h : m + 1 = n)
    (α : T.obj F n) :
    T.residue v s hs h α = T.act (v.unitPartResidue s hs t) (T.residue v t ht h α) := by
  obtain ⟨κf, hκ, hB⟩ := T.residue_map (RingHom.id F) v v t ht s hs 1 one_pos
    (fun r ↦ by rw [RingHom.id_apply, Nat.cast_one, one_mul]) h
  have e : κf = RingHom.id _ := RingHom.ext fun r ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    exact hκ x x rfl
  have h1 := hB α
  rw [T.map_id_apply, Finset.sum_range_one, pow_zero, T.act_one, e, T.map_id_apply] at h1
  exact h1

/-- **The classes of `M_n(F)` unramified at `v`**: those with residue zero. -/
def unramified {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (n : ℤ) : AddSubgroup (T.obj F n) where
  carrier := {α | ∀ (t : Fˣ) (ht : v.ord (t : F) = 1),
    T.residue v t ht (sub_add_cancel n 1) α = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := fun ha hb t ht ↦ by rw [map_add, ha t ht, hb t ht, add_zero]
  neg_mem' := fun ha t ht ↦ by rw [map_neg, ha t ht, neg_zero]

/-- Unramified classes are detected by one element of order one. -/
theorem mem_unramified_iff {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {n : ℤ} (α : T.obj F n) :
    α ∈ T.unramified v n ↔ T.residue v t ht (sub_add_cancel n 1) α = 0 :=
  ⟨fun h ↦ h t ht, fun h s hs ↦ by
    rw [T.residue_eq_act_residue v t s ht hs, h, map_zero]⟩

/-- `mem_unramified_iff` with the two degrees as separate indices. -/
theorem mem_unramified_iff_residue_eq_zero {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n : ℤ} (h : m + 1 = n) (α : T.obj F n) :
    α ∈ T.unramified v n ↔ T.residue v t ht h α = 0 := by
  obtain rfl : m = n - 1 := by omega
  exact T.mem_unramified_iff v t ht α

/-- **Unramified classes descend** along a map that preserves the orders and is onto on residue
fields. -/
theorem mem_unramified_of_map {F E : Type u} [Field F] [Field E] (f : F →+* E)
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
    (hord : ∀ r : F, w.ord (f r) = v.ord r)
    (hsurj : ∀ y : w.valuationSubring, ∃ (x : v.valuationSubring) (y' : w.valuationSubring),
      (y' : E) = f x ∧ IsLocalRing.residue _ y' = IsLocalRing.residue _ y)
    {n : ℤ} {α : T.obj F n} (hα : T.map f n α ∈ T.unramified w n) : α ∈ T.unramified v n := by
  have hs : w.ord (Units.map (f : F →* E) t : E) = 1 := (hord t).trans ht
  obtain ⟨κf, hκ, hB⟩ := T.residue_map_of_ord_eq f v w t ht _ hs rfl hord (sub_add_cancel n 1)
  have hκf : Function.Surjective κf := fun y ↦ by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨x, y', hy', e⟩ := hsurj y
    exact ⟨_, (hκ x y' hy').trans e⟩
  rw [T.mem_unramified_iff w _ hs, hB] at hα
  exact (T.mem_unramified_iff v t ht α).2
    (T.map_injective_of_bijective κf ⟨κf.injective, hκf⟩ _ (hα.trans (map_zero _).symm))

/-- **The residue of a class from a field on which the valuation is trivial is zero.** -/
theorem residue_map_eq_zero_of_trivial {K F : Type u} [Field K] [Field F] (φ : K →+* F)
    (v : Valuation F ℤᵐ⁰) (hφ : ∀ a : Kˣ, v.ord (φ a) = 0) (t : Fˣ) (ht : v.ord (t : F) = 1)
    {m n : ℤ} (h : m + 1 = n) (x : T.obj K n) : T.residue v t ht h (T.map φ n x) = 0 := by
  -- the residue of the constant class `x` for the `T`-adic valuation vanishes
  have hy : T.residue (tAdic K) (tUnit K) (ord_tAdic_X K) h (T.map RatFunc.C n x) = 0 := by
    have ht2 : (tAdic K).ord (RatFunc.X ^ 2 : RatFunc K) = 2 := by
      rw [Valuation.ord_pow, show (tAdic K).ord (RatFunc.X : RatFunc K) = 1 from ord_tAdic_X K]
      rfl
    set σ : RatFunc K →+* RatFunc K :=
      ratFuncEval (tAdic K) RatFunc.C (ord_tAdic_C K) ht2 two_pos with hσ
    obtain ⟨κσ, hκ, hB⟩ := T.residue_map σ (tAdic K) (tAdic K) (tUnit K) (ord_tAdic_X K)
      (tUnit K) (ord_tAdic_X K) 2 two_pos (fun r ↦ ord_ratFuncEval _ _ _ _ _ r) h
    have hκid : κσ = RingHom.id _ := RingHom.ext fun r ↦ by
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
      obtain ⟨c, y, hy, e⟩ := exists_residue_eq_residue_C z
      rw [e, RingHom.id_apply]
      exact hκ y y (by rw [hy, hσ, ratFuncEval_C])
    have hu : (tAdic K).unitPartResidue (tUnit K) (ord_tAdic_X K)
        (Units.map (σ : RatFunc K →* RatFunc K) (tUnit K)) = 1 := by
      have : Units.map (σ : RatFunc K →* RatFunc K) (tUnit K) = tUnit K ^ 2 := by
        refine Units.ext ?_
        change σ RatFunc.X = RatFunc.X ^ 2
        rw [hσ, ratFuncEval_X]
      rw [this, map_pow, Valuation.unitPartResidue_self, one_pow]
    have hσC : σ.comp RatFunc.C = RatFunc.C := ratFuncEval_comp_C _ _ _ _ _
    have h1 := hB (T.map RatFunc.C n x)
    rw [T.map_map, hσC, hu, hκid] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      T.act_one, T.map_id_apply] at h1
    have h2 := congrArg (T.act (-1)) (left_eq_add.1 h1)
    rwa [T.act_neg_one_act_neg_one, map_zero] at h2
  -- a field with a valuation trivial on `K` receives `K(T)`, `T ↦ t`, with index one
  obtain ⟨κf, -, hB⟩ := T.residue_map (ratFuncEval v φ hφ ht one_pos) (tAdic K) v (tUnit K)
    (ord_tAdic_X K) t ht 1 one_pos (fun r ↦ ord_ratFuncEval _ _ _ _ _ r) h
  have h1 := hB (T.map RatFunc.C n x)
  rw [T.map_map, ratFuncEval_comp_C, hy, map_zero, map_zero] at h1
  simpa using h1

/-- **Lemma 1.36**: each degree of the data is a theory of unramified classes. -/
abbrev unramifiedTheory (n : ℤ) : UnramifiedTheory.{u} where
  obj F := T.obj F n
  map φ := T.map φ n
  map_id F _ := T.map_id F n
  map_comp g f := T.map_comp g f n
  unramified v := T.unramified v n
  map_mem_of_ord_eq_zero φ v h x := fun t ht ↦ T.residue_map_eq_zero_of_trivial φ v h t ht _ x
  map_mem := by
    intro F E _ _ _ v w _ t ht α hα s hs
    rw [T.residue_map_algebraMap v w t ht s hs, hα t ht]
    simp
  descent := by
    intro F E _ _ _ v w _ t ht hw hbij α hα
    rw [T.mem_unramified_iff v t ht]
    have hs : w.ord ((Units.map (algebraMap F E : F →* E) t : Eˣ) : E) = 1 := by
      simpa using hw
    have h := hα (Units.map (algebraMap F E : F →* E) t) hs
    rw [T.residue_map_algebraMap v w t ht _ hs, hw, Int.toNat_one, Finset.sum_range_one, pow_zero,
      T.act_one, Valuation.unitPartResidue_self, T.act_one] at h
    exact T.map_injective_of_bijective _ hbij _ (h.trans (map_zero _).symm)

/-- **The specialization** `s_v^π α = ∂_v^π([π]α)`. -/
def specialization {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
    (n : ℤ) : T.obj F n →+ T.obj (IsLocalRing.ResidueField v.valuationSubring) n :=
  (T.residue v t ht rfl).comp (T.bracket rfl t)

/-- The specialization is `∂_v^π([π]α)`. -/
theorem specialization_apply {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {n : ℤ} (α : T.obj F n) :
    T.specialization v t ht n α = T.residue v t ht rfl (T.bracket rfl t α) :=
  rfl

/-- **Lemma 1.37**: on the unramified classes the specialization does not depend on the element
of order one. -/
theorem specialization_eq_of_mem {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t s : Fˣ)
    (ht : v.ord (t : F) = 1) (hs : v.ord (s : F) = 1) {n : ℤ} {α : T.obj F n}
    (hα : α ∈ T.unramified v n) :
    T.specialization v s hs n α = T.specialization v t ht n α := by
  set a : Fˣ := s * t⁻¹ with ha
  have hsa : s = a * t := by rw [ha, inv_mul_cancel_right]
  have ha0 : v.ord (a : F) = 0 := by
    have h := Valuation.ord_mul v (v.ne_zero_iff.2 a.ne_zero) (v.ne_zero_iff.2 t.ne_zero)
    rw [← Units.val_mul, ← hsa, hs, ht] at h
    omega
  have hu : v.unitPartResidue s hs a * v.unitPartResidue s hs t = 1 := by
    rw [← map_mul, ← hsa, Valuation.unitPartResidue_self]
  rw [specialization_apply, specialization_apply]
  conv_lhs => arg 2; rw [show T.bracket (rfl : n + 1 = n + 1) s α =
    T.bracket rfl a α + T.act a (T.bracket rfl t α) by rw [← T.bracket_mul, ← hsa]]
  rw [map_add, T.residue_bracket v s hs (sub_add_cancel n 1) rfl a ha0,
    hα s hs, map_zero, map_zero, neg_zero, zero_add, T.residue_act v s hs rfl a ha0,
    T.residue_eq_act_residue v t s ht hs, ← T.act_mul, hu, T.act_one]

end ResidueTheory

end AtlasOfSpheres

end
