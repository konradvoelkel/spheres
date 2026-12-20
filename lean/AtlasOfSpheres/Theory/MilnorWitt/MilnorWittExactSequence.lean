import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittFiltration
import AtlasOfSpheres.Theory.Morel.MorelDatumInstances

/-!
# The exact sequence of `K^{MW}_*(F(T))` (Morel, Theorem 2.24)

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

**Morel's Theorem 2.24** (*`𝔸¹`-algebraic topology over a field*, manuscript, p. 73): for every
field `F` and every integer `n` the sequence
`0 → K^{MW}_n(F) → K^{MW}_n(F(T)) → ⊕_P K^{MW}_{n-1}(F[T]/P) → 0` is exact, `P` over the monic
irreducible polynomials; and `∂_{(T)}([T]α) = α`, so that it splits on the left. This is Morel's
axiom (HA) for Milnor–Witt K-theory, `milnorWittResidueTheory.HA`. The residue field of the
`P`-adic valuation stands for `F[T]/P`; the characteristic of `F` is arbitrary.

* `MonicIrreducible.residueHom`: `F[T] → κ(P)`, onto with kernel `(P)`.
* `MilnorWittK.lift_residueField`: for `P` of degree `d + 1`, every class of `K^{MW}_*(κ(P))` is
  the residue at `P` of a class `[P] b` with `b ∈ L_d` (`L_d` the filtration of
  `MilnorWittFiltration.lean`), and `[P] b ∈ L_d` if that residue vanishes. This is the
  isomorphism `⊕_P K^{MW}_*(F[T]/P) → L_{d+1}/L_d` of Morel's (2.4).
* `MilnorWittK.mem_range_map_C_of_forall_morelResidue_eq_zero`,
  `MilnorWittK.exists_forall_morelResidue_eq`: exactness in the middle and surjectivity, for the
  whole ring; the degrees are separated afterwards with the grading.

Morel verifies the relations of Milnor–Witt K-theory in the ring of endomorphisms of a subgroup of
`L_d/L_{d-1}`, and refers to Milnor's paper for the assembly. Here (a variant of mine) the
relations are verified in a quotient ring of `L_{d-1}`, by the two-sided ideal of the `a` with
`[P] a ∈ L_{d-1}`; the assembly is an induction on the degree, written out.
-/

universe u

open TauCeti Polynomial

open TauCeti.MilnorK (degreeLEUnits mem_degreeLEUnits)

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-- The reduced unit part of a unit of order zero is its residue. -/
theorem coe_unitPartResidue_of_ord_eq_zero {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {a : Fˣ} (ha : v.ord (a : F) = 0) (x : v.valuationSubring)
    (hx : (x : F) = a) : (v.unitPartResidue t ht a : IsLocalRing.ResidueField v.valuationSubring) =
      IsLocalRing.residue v.valuationSubring x := by
  refine v.coe_unitPartResidue_eq_residue t ht (x := x) ?_
  rw [Valuation.coe_unitPart, ha, neg_zero, zpow_zero, mul_one, hx]

/-! ### The residue field of a monic irreducible polynomial -/

namespace MonicIrreducible

variable {F : Type*} [Field F] (P : MonicIrreducible F)

/-- A monic irreducible polynomial has positive degree. -/
theorem natDegree_pos : 0 < (P : F[X]).natDegree := P.2.2.natDegree_pos

/-- The `P`-adic valuation of a polynomial is its `P`-adic integral valuation. -/
theorem valuation_algebraMap (p : F[X]) :
    P.valuation (algebraMap F[X] (RatFunc F) p) = P.heightOneSpectrum.intValuation p :=
  IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap _ _

/-- Polynomials are integral at `P`. -/
theorem valuation_algebraMap_le_one (p : F[X]) :
    P.valuation (algebraMap F[X] (RatFunc F) p) ≤ 1 := by
  rw [valuation_algebraMap]
  exact P.heightOneSpectrum.intValuation_le_one p

/-- A polynomial has positive order at `P` exactly when `P` divides it. -/
theorem valuation_algebraMap_lt_one_iff (p : F[X]) :
    P.valuation (algebraMap F[X] (RatFunc F) p) < 1 ↔ (P : F[X]) ∣ p := by
  rw [valuation_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton

/-- A polynomial that `P` does not divide is a unit at `P`. -/
theorem valuation_algebraMap_eq_one {p : F[X]} (h : ¬ (P : F[X]) ∣ p) :
    P.valuation (algebraMap F[X] (RatFunc F) p) = 1 :=
  le_antisymm (P.valuation_algebraMap_le_one p)
    (not_lt.1 fun h' ↦ h ((P.valuation_algebraMap_lt_one_iff p).1 h'))

/-- A polynomial that `P` does not divide has order zero at `P`. -/
theorem ord_algebraMap_eq_zero {p : F[X]} (h : ¬ (P : F[X]) ∣ p) :
    P.valuation.ord (algebraMap F[X] (RatFunc F) p) = 0 :=
  Valuation.ord_eq_zero_of_eq_one (P.valuation_algebraMap_eq_one h)

/-- `P` does not divide a nonzero polynomial of smaller degree. -/
theorem not_dvd_of_natDegree_lt {p : F[X]} (hp : p ≠ 0)
    (h : p.natDegree < (P : F[X]).natDegree) : ¬ (P : F[X]) ∣ p := fun hd ↦
  hp (eq_zero_of_dvd_of_natDegree_lt hd h)

/-- A nonzero constant is a unit at `P`. -/
theorem valuation_C {a : F} (ha : a ≠ 0) : P.valuation (RatFunc.C a) = 1 := by
  rw [← RatFunc.algebraMap_C]
  exact P.valuation_algebraMap_eq_one (P.not_dvd_of_natDegree_lt (C_ne_zero.2 ha)
    (by rw [natDegree_C]; exact P.natDegree_pos))

/-- A nonzero constant has order zero at `P`. -/
theorem ord_C (a : Fˣ) : P.valuation.ord (RatFunc.C (a : F)) = 0 :=
  Valuation.ord_eq_zero_of_eq_one (P.valuation_C a.ne_zero)

/-- Two monic irreducible polynomials one of which divides the other are equal. -/
theorem eq_of_dvd {P Q : MonicIrreducible F} (h : (P : F[X]) ∣ Q.1) : P = Q :=
  Subtype.ext (eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 h))

/-- Products of powers of polynomials of degree less than that of `P` have order zero at `P`. -/
theorem ord_eq_zero_of_mem_closure {d : ℕ} (hd : d < (P : F[X]).natDegree) {a : (RatFunc F)ˣ}
    (ha : a ∈ Subgroup.closure (degreeLEUnits F d)) : P.valuation.ord (a : RatFunc F) = 0 := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨p, hp, hpa⟩ := ha
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by rw [← hpa, map_zero])
    rw [← hpa]
    exact P.ord_algebraMap_eq_zero (P.not_dvd_of_natDegree_lt hp0 (hp.trans_lt hd))
  | one => rw [Units.val_one, Valuation.ord_one]
  | mul a b _ _ ha hb => rw [Units.val_mul, Valuation.ord_units_mul, ha, hb, add_zero]
  | inv a _ ha => rw [Units.val_inv_eq_inv_val, Valuation.ord_inv, ha, neg_zero]

/-- Another monic irreducible polynomial has order zero at `P`. -/
theorem ord_unit_of_ne {Q : MonicIrreducible F} (h : Q ≠ P) :
    P.valuation.ord (Q.unit : RatFunc F) = 0 :=
  P.ord_algebraMap_eq_zero fun hd ↦ h (eq_of_dvd hd).symm

/-- The class of a polynomial in the residue field at `P`. -/
def residueHom : F[X] →+* IsLocalRing.ResidueField P.valuation.valuationSubring :=
  (IsLocalRing.residue P.valuation.valuationSubring).comp
    ((algebraMap F[X] (RatFunc F)).codRestrict P.valuation.valuationSubring.toSubring
      P.valuation_algebraMap_le_one)

/-- The class of a polynomial in `κ(P)` vanishes exactly when `P` divides it. -/
theorem residueHom_eq_zero_iff (p : F[X]) : P.residueHom p = 0 ↔ (P : F[X]) ∣ p := by
  rw [residueHom, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  exact P.valuation_algebraMap_lt_one_iff p

/-- Two polynomials of degree less than that of `P` with the same class are equal. -/
theorem eq_of_residueHom_eq {p q : F[X]} (hp : p.natDegree < (P : F[X]).natDegree)
    (hq : q.natDegree < (P : F[X]).natDegree) (h : P.residueHom p = P.residueHom q) : p = q := by
  have hd : (P : F[X]) ∣ p - q := by
    rw [← residueHom_eq_zero_iff, map_sub, h, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt hd
    ((natDegree_sub_le p q).trans_lt (max_lt hp hq)))

/-- `F[T] → κ(P)` is onto. -/
theorem residueHom_surjective : Function.Surjective P.residueHom := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  set f : RatFunc F := (x : RatFunc F) with hf
  have hx : P.valuation f ≤ 1 := x.2
  have hfd : f * algebraMap F[X] (RatFunc F) f.denom = algebraMap F[X] (RatFunc F) f.num :=
    (eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).1 (RatFunc.num_div_denom f).symm
  have hd : ¬ (P : F[X]) ∣ f.denom := fun hd ↦ by
    have hn : ¬ (P : F[X]) ∣ f.num := fun hn ↦
      P.2.2.not_isUnit ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hn hd)
    have h := congrArg P.valuation hfd
    rw [map_mul, P.valuation_algebraMap_eq_one hn] at h
    exact absurd h (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hx)
      ((P.valuation_algebraMap_lt_one_iff _).2 hd)))
  obtain ⟨a, b, hab⟩ := (P.2.2.coprime_iff_not_dvd).2 hd
  refine ⟨f.num * b, ?_⟩
  rw [eq_comm, ← sub_eq_zero]
  change IsLocalRing.residue P.valuation.valuationSubring x -
    IsLocalRing.residue P.valuation.valuationSubring
      ⟨_, P.valuation_algebraMap_le_one (f.num * b)⟩ = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change P.valuation (f - algebraMap F[X] (RatFunc F) (f.num * b)) < 1
  have e : (f - algebraMap F[X] (RatFunc F) (f.num * b)) * algebraMap F[X] (RatFunc F) f.denom =
      algebraMap F[X] (RatFunc F) (f.num * a * P) := by
    have h : f.num * a * P = f.num - f.num * b * f.denom := by
      linear_combination f.num * hab
    rw [h, sub_mul, hfd, map_sub, map_mul _ (f.num * b)]
  have h := congrArg P.valuation e
  rw [map_mul, P.valuation_algebraMap_eq_one hd, mul_one] at h
  rw [h, valuation_algebraMap_lt_one_iff]
  exact dvd_mul_left _ _

/-- The monic irreducible polynomials at which a given element does not have order zero are
finite in number. -/
theorem finite_setOf_ord_ne_zero (f : (RatFunc F)ˣ) :
    {P : MonicIrreducible F | P.valuation.ord (f : RatFunc F) ≠ 0}.Finite := by
  classical
  have key : ∀ q : F[X], q ≠ 0 → {P : MonicIrreducible F | (P : F[X]) ∣ q}.Finite := by
    intro q hq
    refine Set.Finite.of_finite_image (f := Subtype.val)
      ((UniqueFactorizationMonoid.normalizedFactors q).toFinset.finite_toSet.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨r, hr, has⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hq P.2.2 hP
    have hrm : r.Monic := by
      rw [← UniqueFactorizationMonoid.normalize_normalized_factor r hr]
      exact monic_normalize
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor r hr).ne_zero
    rw [eq_of_monic_of_associated P.2.1 hrm has]
    exact Multiset.mem_toFinset.2 hr
  have hf0 : (f : RatFunc F) ≠ 0 := f.ne_zero
  have hn : (f : RatFunc F).num ≠ 0 := RatFunc.num_ne_zero hf0
  have hd : (f : RatFunc F).denom ≠ 0 := (f : RatFunc F).denom_ne_zero
  refine ((key _ hn).union (key _ hd)).subset fun P hP ↦ ?_
  by_contra h
  rw [Set.mem_union, not_or] at h
  refine hP ?_
  have h₁ := P.ord_algebraMap_eq_zero (p := (f : RatFunc F).num) h.1
  have h₂ := P.ord_algebraMap_eq_zero (p := (f : RatFunc F).denom) h.2
  conv_lhs => rw [← RatFunc.num_div_denom (f : RatFunc F)]
  rw [Valuation.ord_div _ (RatFunc.algebraMap_ne_zero hn)
    (RatFunc.algebraMap_ne_zero hd), h₁, h₂, sub_zero]

end MonicIrreducible

namespace MilnorWittK

/-! ### Residues of symbols of units -/

section Units

variable {L : Type*} [Field L]

variable (w : Valuation L ℤᵐ⁰) (t : Lˣ) (ht : w.ord (t : L) = 1)

/-- The specialization sends `η` to `η`. -/
theorem milnorWittSpecialization_eta : milnorWittSpecialization w t ht (eta L) = eta _ := by
  rw [milnorWittSpecialization_apply, milnorWittTheta_eta, SerreExt.fst_C]

/-- The specialization sends `ε` to `ε`. -/
theorem milnorWittSpecialization_eps : milnorWittSpecialization w t ht (eps L) = eps _ := by
  rw [milnorWittSpecialization_apply, milnorWittTheta_eps, SerreExt.fst_C]

/-- On symbols of units, Serre's map takes constant values. -/
theorem milnorWittTheta_eq_C_of_mem_symSubring {A : Set Lˣ} (hA : ∀ a ∈ A, w.ord (a : L) = 0)
    {x : MilnorWittK L} (hx : x ∈ symSubring A) :
    milnorWittTheta w t ht x = SerreExt.C (milnorWittSpecialization w t ht x) := by
  have key : symSubring A ≤ (milnorWittTheta w t ht).eqLocus
      (SerreExt.C.comp (milnorWittSpecialization w t ht)) := by
    refine Subring.closure_le.2 (Set.insert_subset ?_ ?_)
    · change milnorWittTheta w t ht (eta L) =
        SerreExt.C (milnorWittSpecialization w t ht (eta L))
      rw [milnorWittSpecialization_eta, milnorWittTheta_eta]
    · rintro _ ⟨a, ha, rfl⟩
      change milnorWittTheta w t ht (sym a) =
        SerreExt.C (milnorWittSpecialization w t ht (sym a))
      rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero w t ht (hA a ha),
        SerreExt.fst_C]
  exact key hx

/-- Classes generated by `η` and symbols of units of order zero have residue zero. -/
theorem morelResidue_eq_zero_of_mem_symSubring {A : Set Lˣ} (hA : ∀ a ∈ A, w.ord (a : L) = 0)
    {x : MilnorWittK L} (hx : x ∈ symSubring A) : morelResidue w t ht x = 0 := by
  rw [morelResidue_eq_zero_iff, milnorWittResidue_apply,
    milnorWittTheta_eq_C_of_mem_symSubring w t ht hA hx, SerreExt.snd_C]

/-- `∂([t] x) = s(x)` for a class `x` of symbols of units. -/
theorem morelResidue_sym_mul_of_mem_symSubring {A : Set Lˣ} (hA : ∀ a ∈ A, w.ord (a : L) = 0)
    {x : MilnorWittK L} (hx : x ∈ symSubring A) :
    morelResidue w t ht (sym t * x) = milnorWittSpecialization w t ht x := by
  have h : milnorWittResidue w t ht (sym t * x) = twist (milnorWittSpecialization w t ht x) := by
    rw [milnorWittResidue_apply, map_mul, milnorWittTheta_sym_self,
      milnorWittTheta_eq_C_of_mem_symSubring w t ht hA hx, SerreExt.X_mul_C, serreDatum_σ,
      SerreExt.snd_mul]
    simp
  rw [morelResidue_apply, h, twist_twist]

/-- The specialization of the symbol of a unit is the symbol of its residue. -/
theorem milnorWittSpecialization_sym_of_coe {a : Lˣ} (x : w.valuationSubring) (hx : (x : L) = a)
    (ha : w.ord (a : L) = 0) (b : (IsLocalRing.ResidueField w.valuationSubring)ˣ)
    (hb : (b : IsLocalRing.ResidueField w.valuationSubring) =
      IsLocalRing.residue w.valuationSubring x) :
    milnorWittSpecialization w t ht (sym a) = sym b := by
  rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero w t ht ha,
    SerreExt.fst_C]
  refine congrArg sym (Units.ext ?_)
  rw [coe_unitPartResidue_of_ord_eq_zero w t ht ha x hx, hb]

/-- An element of order one and the elements of order zero generate all units. -/
theorem closure_insert_setOf_ord_eq_zero {π : Lˣ} (hπ : w.ord (π : L) = 1) :
    Subgroup.closure (insert π {a : Lˣ | w.ord (a : L) = 0}) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun a ↦ ?_
  have h : a * (π ^ w.ord (a : L))⁻¹ ∈ {a : Lˣ | w.ord (a : L) = 0} := by
    rw [Set.mem_ofPred_eq, Units.val_mul, Valuation.ord_units_mul, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val, Valuation.ord_inv, Valuation.ord_zpow, hπ, mul_one,
      add_neg_cancel]
  have := mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem π h))
    (zpow_mem (Subgroup.subset_closure (Set.mem_insert π _)) (w.ord (a : L)))
  rwa [inv_mul_cancel_right] at this

/-- Every class is `a + [π] b` with classes `a`, `b` of symbols of units, for `π` of order one. -/
theorem exists_eq_add_sym_mul_of_ord_eq_one {π : Lˣ} (hπ : w.ord (π : L) = 1) (x : MilnorWittK L) :
    ∃ a ∈ symSubring {u : Lˣ | w.ord (u : L) = 0},
      ∃ b ∈ symSubring {u : Lˣ | w.ord (u : L) = 0}, x = a + sym π * b := by
  refine exists_eq_add_sym_mul ?_ (closure_insert_setOf_ord_eq_zero w hπ) x
  rw [Set.mem_ofPred_eq, Units.val_neg, w.ord_neg, Units.val_one, w.ord_one]

end Units

variable {F : Type*} [Field F]

/-! ### The residues on the filtration (piece A) -/

/-- The polynomials of degree at most `d` are units at a `P` of degree greater than `d`. -/
theorem _root_.AtlasOfSpheres.MonicIrreducible.ord_eq_zero_of_mem_degreeLEUnits {d : ℕ}
    (P : MonicIrreducible F) (hd : d < (P : F[X]).natDegree) :
    ∀ a ∈ degreeLEUnits F d, P.valuation.ord (a : RatFunc F) = 0 :=
  fun _ ha ↦ P.ord_eq_zero_of_mem_closure hd (Subgroup.subset_closure ha)

/-- **The residue at `P` vanishes on `L_d`** for `d < deg P`. -/
theorem morelResidue_eq_zero_of_mem_polyFiltration {d : ℕ} (P : MonicIrreducible F)
    (hd : d < (P : F[X]).natDegree) {x : MilnorWittK (RatFunc F)} (hx : x ∈ polyFiltration F d) :
    morelResidue P.valuation P.unit P.ord_unit x = 0 :=
  morelResidue_eq_zero_of_mem_symSubring _ _ _ (P.ord_eq_zero_of_mem_degreeLEUnits hd) hx

/-- `∂_P([P] b) = s_P(b)` for `b ∈ L_d`, `d < deg P`. -/
theorem morelResidue_sym_unit_mul {d : ℕ} (P : MonicIrreducible F) (hd : d < (P : F[X]).natDegree)
    {b : MilnorWittK (RatFunc F)} (hb : b ∈ polyFiltration F d) :
    morelResidue P.valuation P.unit P.ord_unit (sym P.unit * b) =
      milnorWittSpecialization P.valuation P.unit P.ord_unit b :=
  morelResidue_sym_mul_of_mem_symSubring _ _ _ (P.ord_eq_zero_of_mem_degreeLEUnits hd) hb

/-- `∂_Q([P] b) = 0` for `Q ≠ P` and `b ∈ L_d`, `d < deg Q`. -/
theorem morelResidue_sym_unit_mul_of_ne {d : ℕ} {P Q : MonicIrreducible F} (h : P ≠ Q)
    (hd : d < (Q : F[X]).natDegree) {b : MilnorWittK (RatFunc F)} (hb : b ∈ polyFiltration F d) :
    morelResidue Q.valuation Q.unit Q.ord_unit (sym P.unit * b) = 0 := by
  rw [morelResidue_eq_zero_iff, milnorWittResidue_apply, map_mul,
    milnorWittTheta_sym_of_ord_eq_zero _ _ _ (Q.ord_unit_of_ne h),
    milnorWittTheta_eq_C_of_mem_symSubring _ _ _ (Q.ord_eq_zero_of_mem_degreeLEUnits hd) hb,
    ← map_mul, SerreExt.snd_C]

/-! ### The quotient of `L_d` by the classes `a` with `[P] a ∈ L_d` (piece E) -/

section Section

variable (P : MonicIrreducible F) (d : ℕ)

/-- The classes `a` of `L_d` with `[P] a` in `L_d`: a two-sided ideal of `L_d`. -/
def leadingIdeal : Ideal (polyFiltration F d) where
  carrier := {a | sym P.unit * (a : MilnorWittK (RatFunc F)) ∈ polyFiltration F d}
  zero_mem' := by
    change sym P.unit * (0 : MilnorWittK (RatFunc F)) ∈ polyFiltration F d
    rw [mul_zero]
    exact zero_mem _
  add_mem' {a b} ha hb := by
    change sym P.unit * ((a : MilnorWittK (RatFunc F)) + b) ∈ polyFiltration F d
    rw [mul_add]
    exact add_mem ha hb
  smul_mem' c a ha := by
    change sym P.unit * ((c : MilnorWittK (RatFunc F)) * a) ∈ polyFiltration F d
    rw [← mul_assoc, sym_mul_eq_twist_mul_sym, mul_assoc]
    exact mul_mem (twist_mem_polyFiltration c.2) ha

/-- `a ∈ L_d` lies in the leading ideal exactly when `[P] a ∈ L_d`. -/
theorem mem_leadingIdeal (a : polyFiltration F d) :
    a ∈ leadingIdeal P d ↔
      sym P.unit * (a : MilnorWittK (RatFunc F)) ∈ polyFiltration F d :=
  Iff.rfl

/-- The leading ideal is two-sided. -/
instance : (leadingIdeal P d).IsTwoSided :=
  ⟨fun {a} b ha ↦ by
    change sym P.unit * ((a : MilnorWittK (RatFunc F)) * b) ∈ polyFiltration F d
    rw [← mul_assoc]
    exact mul_mem ha b.2⟩

variable (hP : (P : F[X]).natDegree = d + 1)

/-- The representative of degree at most `d` of a class in the residue field. -/
def representative (c : IsLocalRing.ResidueField P.valuation.valuationSubring) : F[X] :=
  Function.surjInv P.residueHom_surjective c % (P : F[X])

/-- The representative maps back to the class it represents. -/
theorem residueHom_representative (c : IsLocalRing.ResidueField P.valuation.valuationSubring) :
    P.residueHom (representative P c) = c := by
  have h : P.residueHom (P : F[X]) = 0 := (P.residueHom_eq_zero_iff _).2 dvd_rfl
  have := congrArg P.residueHom
    (EuclideanDomain.mod_add_div (Function.surjInv P.residueHom_surjective c) (P : F[X]))
  rw [map_add, map_mul, h, zero_mul, add_zero,
    Function.surjInv_eq P.residueHom_surjective] at this
  exact this

include hP in
/-- The representative has degree at most `d`, for `P` of degree `d + 1`. -/
theorem natDegree_representative_le (c : IsLocalRing.ResidueField P.valuation.valuationSubring) :
    (representative P c).natDegree ≤ d := by
  rcases eq_or_ne (representative P c) 0 with h | h
  · rw [h, natDegree_zero]
    exact Nat.zero_le d
  have := natDegree_lt_natDegree h
    (degree_mod_lt (Function.surjInv P.residueHom_surjective c) P.2.2.ne_zero)
  change (representative P c).natDegree < (P : F[X]).natDegree at this
  omega

include hP in
/-- A polynomial of degree at most `d` with class `c` is the representative of `c`. -/
theorem representative_eq {c : IsLocalRing.ResidueField P.valuation.valuationSubring} {p : F[X]}
    (hp : p.natDegree ≤ d) (h : P.residueHom p = c) : representative P c = p := by
  have := natDegree_representative_le P d hP c
  exact P.eq_of_residueHom_eq (by omega) (by omega) (by rw [residueHom_representative, h])

/-- The representative of a unit of the residue field is nonzero. -/
theorem representative_ne_zero (c : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ) :
    representative P c ≠ 0 := fun h ↦ by
  have := residueHom_representative P (c : IsLocalRing.ResidueField P.valuation.valuationSubring)
  rw [h, map_zero] at this
  exact c.ne_zero this.symm

/-- The class of `[G]`, `G` the representative of a unit of the residue field. -/
def sectionSym (c : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ) :
    polyFiltration F d ⧸ leadingIdeal P d :=
  Ideal.Quotient.mk _
    ⟨sym (RatFunc.polyUnit _ (representative_ne_zero P c)),
      sym_mem_polyFiltration (polyUnit_mem_closure _ (natDegree_representative_le P d hP c))⟩

/-- `sectionSym c` is the class of `[p]` for every nonzero `p` of degree at most `d` with class
`c`. -/
theorem sectionSym_eq {c : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ} {p : F[X]}
    (hp : p ≠ 0) (hd : p.natDegree ≤ d) (h : P.residueHom p = c) :
    sectionSym P d hP c = Ideal.Quotient.mk _
      ⟨sym (RatFunc.polyUnit p hp), sym_mem_polyFiltration (polyUnit_mem_closure hp hd)⟩ := by
  have e : RatFunc.polyUnit _ (representative_ne_zero P c) = RatFunc.polyUnit p hp := by
    refine Units.ext ?_
    rw [RatFunc.coe_polyUnit, RatFunc.coe_polyUnit, representative_eq P d hP hd h]
  unfold sectionSym
  exact congrArg _ (Subtype.ext (congrArg sym e))

/-- The Steinberg relation for the symbols `[ḡ] ↦ [g]`. -/
private theorem sectionSym_mul_sectionSym_of_add_eq_one
    (a b : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ)
    (h : (a : IsLocalRing.ResidueField P.valuation.valuationSubring) + b = 1) :
    sectionSym P d hP a * sectionSym P d hP b = 0 := by
  have ha := natDegree_representative_le P d hP a
  have hb := natDegree_representative_le P d hP b
  have hsum : representative P a + representative P b = (1 : F[X]) := by
    refine P.eq_of_residueHom_eq ((natDegree_add_le _ _).trans_lt ?_) ?_ ?_
    · exact max_lt (by omega) (by omega)
    · rw [natDegree_one]; exact P.natDegree_pos
    · rw [map_add, residueHom_representative, residueHom_representative, map_one, h]
  have hu : (RatFunc.polyUnit _ (representative_ne_zero P a) : RatFunc F) +
      RatFunc.polyUnit _ (representative_ne_zero P b) = 1 := by
    rw [RatFunc.coe_polyUnit, RatFunc.coe_polyUnit, ← map_add, hsum, map_one]
  unfold sectionSym
  rw [← map_mul, ← map_zero (Ideal.Quotient.mk (leadingIdeal P d))]
  exact congrArg _ (Subtype.ext (sym_mul_sym_of_add_eq_one hu))

/-- The relation `[ab] = [a] + [b] + η[a][b]` for the symbols `[ḡ] ↦ [g]`, from Lemma 2.25 (2). -/
private theorem sectionSym_mul (a b : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ) :
    sectionSym P d hP (a * b) = sectionSym P d hP a + sectionSym P d hP b +
      Ideal.Quotient.mk (leadingIdeal P d) ⟨eta _, eta_mem_polyFiltration d⟩ *
        sectionSym P d hP a * sectionSym P d hP b := by
  set g := representative P (a : IsLocalRing.ResidueField P.valuation.valuationSubring)
    with hg
  set g' := representative P (b : IsLocalRing.ResidueField P.valuation.valuationSubring)
    with hg'
  have hg0 : g ≠ 0 := representative_ne_zero P a
  have hg0' : g' ≠ 0 := representative_ne_zero P b
  have hgd : g.natDegree ≤ d := natDegree_representative_le P d hP _
  have hgd' : g'.natDegree ≤ d := natDegree_representative_le P d hP _
  have hmod : P.residueHom (g * g' % (P : F[X])) = ((a * b : (_)ˣ) :
      IsLocalRing.ResidueField P.valuation.valuationSubring) := by
    have h : P.residueHom (P : F[X]) = 0 := (P.residueHom_eq_zero_iff _).2 dvd_rfl
    have := congrArg P.residueHom (EuclideanDomain.mod_add_div (g * g') (P : F[X]))
    rw [map_add, map_mul _ (P : F[X]), h, zero_mul, add_zero, map_mul] at this
    rw [this, hg, hg', residueHom_representative, residueHom_representative, Units.val_mul]
  have hr : g * g' % (P : F[X]) ≠ 0 := fun h ↦ (a * b).ne_zero (by
    rw [← hmod, h, map_zero])
  have hrd : (g * g' % (P : F[X])).natDegree ≤ d := by
    have := natDegree_lt_natDegree hr (degree_mod_lt (g * g') P.2.2.ne_zero)
    omega
  have hmem := sym_mul_sym_mod_sub_mem P.2.2.ne_zero hP hg0 hg0' hgd hgd' hr
  have hPu : RatFunc.polyUnit (P : F[X]) P.2.2.ne_zero = P.unit :=
    Units.ext (by rw [RatFunc.coe_polyUnit]; rfl)
  rw [hPu, ← mul_sub] at hmem
  have hgg : RatFunc.polyUnit _ (mul_ne_zero hg0 hg0') =
      RatFunc.polyUnit g hg0 * RatFunc.polyUnit g' hg0' := by
    refine Units.ext ?_
    rw [Units.val_mul, RatFunc.coe_polyUnit, RatFunc.coe_polyUnit, RatFunc.coe_polyUnit,
      map_mul]
  have key : sectionSym P d hP (a * b) = Ideal.Quotient.mk _
      (⟨sym (RatFunc.polyUnit g hg0),
          sym_mem_polyFiltration (polyUnit_mem_closure hg0 hgd)⟩ +
        ⟨sym (RatFunc.polyUnit g' hg0'),
          sym_mem_polyFiltration (polyUnit_mem_closure hg0' hgd')⟩ +
        ⟨eta _, eta_mem_polyFiltration d⟩ * ⟨sym (RatFunc.polyUnit g hg0),
          sym_mem_polyFiltration (polyUnit_mem_closure hg0 hgd)⟩ *
          ⟨sym (RatFunc.polyUnit g' hg0'),
            sym_mem_polyFiltration (polyUnit_mem_closure hg0' hgd')⟩) := by
    rw [sectionSym_eq P d hP hr hrd hmod, Ideal.Quotient.eq, mem_leadingIdeal]
    change sym P.unit * (sym (RatFunc.polyUnit _ hr) -
      (sym (RatFunc.polyUnit g hg0) + sym (RatFunc.polyUnit g' hg0') +
        eta _ * sym (RatFunc.polyUnit g hg0) * sym (RatFunc.polyUnit g' hg0'))) ∈
      polyFiltration F d
    rw [← sym_mul, ← hgg]
    exact hmem
  rw [key, map_add, map_add, map_mul, map_mul]
  rfl

/-- The relation `[a]η = η[a]` for the symbols `[ḡ] ↦ [g]`. -/
private theorem sectionSym_mul_eta (a : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ) :
    sectionSym P d hP a * Ideal.Quotient.mk (leadingIdeal P d) ⟨eta _, eta_mem_polyFiltration d⟩ =
      Ideal.Quotient.mk (leadingIdeal P d) ⟨eta _, eta_mem_polyFiltration d⟩ *
        sectionSym P d hP a := by
  unfold sectionSym
  rw [← map_mul, ← map_mul]
  exact congrArg _ (Subtype.ext (sym_mul_eta _))

/-- The relation `η(η[-1] + 2) = 0` for the symbols `[ḡ] ↦ [g]`. -/
private theorem eta_mul_sectionSym_neg_one :
    Ideal.Quotient.mk (leadingIdeal P d) ⟨eta _, eta_mem_polyFiltration d⟩ *
      (Ideal.Quotient.mk (leadingIdeal P d) ⟨eta _, eta_mem_polyFiltration d⟩ *
        sectionSym P d hP (-1) + 2) = 0 := by
  have h1 : sectionSym P d hP (-1) = Ideal.Quotient.mk _
      ⟨sym (-1), sym_mem_polyFiltration (neg_one_mem_closure d)⟩ := by
    have h : P.residueHom (-1) = ((-1 : (IsLocalRing.ResidueField
        P.valuation.valuationSubring)ˣ) :
        IsLocalRing.ResidueField P.valuation.valuationSubring) := by
      rw [map_neg, map_one, Units.val_neg, Units.val_one]
    rw [sectionSym_eq P d hP (neg_ne_zero.2 one_ne_zero)
      (by rw [natDegree_neg, natDegree_one]; exact Nat.zero_le d) h]
    have e : RatFunc.polyUnit (-1 : F[X]) (neg_ne_zero.2 one_ne_zero) = -1 := by
      refine Units.ext ?_
      rw [RatFunc.coe_polyUnit, map_neg, map_one, Units.val_neg, Units.val_one]
    exact congrArg _ (Subtype.ext (congrArg sym e))
  rw [h1, ← map_ofNat (Ideal.Quotient.mk (leadingIdeal P d)) 2, ← map_mul, ← map_add,
    ← map_mul, ← map_zero (Ideal.Quotient.mk (leadingIdeal P d))]
  exact congrArg _ (Subtype.ext (eta_mul_hyperbolic (R := RatFunc F)))

/-- **The map `K^{MW}_*(κ(P)) → L_d / (classes with [P] a ∈ L_d)`**, `[ḡ] ↦ [g]` for `g` of
degree at most `d` (Morel, p. 76, the check of the four relations). -/
def sectionHom : MilnorWittK (IsLocalRing.ResidueField P.valuation.valuationSubring) →+*
    polyFiltration F d ⧸ leadingIdeal P d :=
  lift (sectionSym P d hP) (Ideal.Quotient.mk _ ⟨eta _, eta_mem_polyFiltration d⟩)
    (sectionSym_mul_sectionSym_of_add_eq_one P d hP) (sectionSym_mul P d hP)
    (sectionSym_mul_eta P d hP) (eta_mul_sectionSym_neg_one P d hP)

/-- The section sends `[c]` to the class of `[G]`, `G` the representative of `c`. -/
@[simp]
theorem sectionHom_sym (c : (IsLocalRing.ResidueField P.valuation.valuationSubring)ˣ) :
    sectionHom P d hP (sym c) = sectionSym P d hP c :=
  lift_sym ..

/-- The section sends `η` to the class of `η`. -/
@[simp]
theorem sectionHom_eta : sectionHom P d hP (eta _) =
    Ideal.Quotient.mk _ ⟨eta _, eta_mem_polyFiltration d⟩ :=
  lift_eta ..

/-- The specialization at `P` on the quotient of `L_d`. -/
def specializationQuotient : polyFiltration F d ⧸ leadingIdeal P d →+*
    MilnorWittK (IsLocalRing.ResidueField P.valuation.valuationSubring) :=
  Ideal.Quotient.lift (leadingIdeal P d)
    ((milnorWittSpecialization P.valuation P.unit P.ord_unit).comp (polyFiltration F d).subtype)
    fun a ha ↦ by
      have hlt : d < (P : F[X]).natDegree := by omega
      change milnorWittSpecialization P.valuation P.unit P.ord_unit a.1 = 0
      rw [← morelResidue_sym_unit_mul P hlt a.2]
      exact morelResidue_eq_zero_of_mem_polyFiltration P hlt ha

/-- The specialization on the quotient, on the class of `a`, is the specialization of `a`. -/
theorem specializationQuotient_mk (a : polyFiltration F d) :
    specializationQuotient P d hP (Ideal.Quotient.mk _ a) =
      milnorWittSpecialization P.valuation P.unit P.ord_unit a.1 :=
  rfl

/-- **The specialization is a left inverse of the section**: `s_P ∘ σ = id`. -/
theorem specializationQuotient_comp_sectionHom :
    (specializationQuotient P d hP).comp (sectionHom P d hP) = RingHom.id _ := by
  have hlt : d < (P : F[X]).natDegree := by omega
  refine ringHom_ext (fun c ↦ ?_) ?_
  · rw [RingHom.comp_apply, sectionHom_sym, sectionSym, specializationQuotient_mk,
      RingHom.id_apply]
    have hmem := polyUnit_mem_closure (representative_ne_zero P c)
      (natDegree_representative_le P d hP c)
    have h0 := P.ord_eq_zero_of_mem_closure hlt hmem
    rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero _ _ _ h0,
      SerreExt.fst_C]
    refine congrArg sym (Units.ext ?_)
    rw [coe_unitPartResidue_of_ord_eq_zero _ _ _ h0 ⟨_, P.valuation_algebraMap_le_one
      (representative P c)⟩ (by rw [RatFunc.coe_polyUnit])]
    exact residueHom_representative P _
  · rw [RingHom.comp_apply, sectionHom_eta, specializationQuotient_mk, RingHom.id_apply,
      milnorWittSpecialization_apply, milnorWittTheta_eta, SerreExt.fst_C]

/-- The section is onto the quotient. -/
theorem sectionHom_surjective : Function.Surjective (sectionHom P d hP) := by
  have hlt : d < (P : F[X]).natDegree := by omega
  let S : Subring (MilnorWittK (RatFunc F)) :=
    ((sectionHom P d hP).range.comap (Ideal.Quotient.mk (leadingIdeal P d))).map
      (polyFiltration F d).subtype
  have h : polyFiltration F d ≤ S := by
    refine Subring.closure_le.2 (Set.insert_subset ?_ ?_)
    · exact ⟨⟨eta _, eta_mem_polyFiltration d⟩, ⟨eta _, sectionHom_eta P d hP⟩, rfl⟩
    · rintro _ ⟨a, ⟨p, hp, hpa⟩, rfl⟩
      have hp0 : p ≠ 0 := by
        rintro rfl
        exact a.ne_zero (by rw [← hpa, map_zero])
      have hc : P.residueHom p ≠ 0 := fun h ↦
        P.not_dvd_of_natDegree_lt hp0 (hp.trans_lt hlt) ((P.residueHom_eq_zero_iff _).1 h)
      have ha : RatFunc.polyUnit p hp0 = a := Units.ext (by rw [RatFunc.coe_polyUnit, hpa])
      refine ⟨⟨sym a, sym_mem_polyFiltration (Subgroup.subset_closure ⟨p, hp, hpa⟩)⟩,
        ⟨sym (Units.mk0 _ hc), ?_⟩, rfl⟩
      rw [sectionHom_sym, sectionSym_eq P d hP hp0 hp (Units.val_mk0 hc).symm]
      exact congrArg _ (Subtype.ext (congrArg sym ha))
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b', hb', e⟩ := h b.2
  obtain rfl : b' = b := Subtype.ext e
  exact hb'

include hP in
/-- **`K^{MW}_*(κ(P)) ≅ L_{d+1} / L_d` at `P`, for `P` of degree `d + 1`** (Morel's (2.4)): every
class of the residue field is the specialization of a `b ∈ L_d`, hence the residue of `[P] b`. -/
theorem lift_residueField
    (y : MilnorWittK (IsLocalRing.ResidueField P.valuation.valuationSubring)) :
    ∃ b ∈ polyFiltration F d,
      milnorWittSpecialization P.valuation P.unit P.ord_unit b = y := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (sectionHom P d hP y)
  refine ⟨b, b.2, ?_⟩
  rw [← specializationQuotient_mk P d hP, hb, ← RingHom.comp_apply,
    specializationQuotient_comp_sectionHom, RingHom.id_apply]

include hP in
/-- If the residue of `[P] b` vanishes, `b ∈ L_d`, then `[P] b ∈ L_d`. -/
theorem sym_unit_mul_mem_of_specialization_eq_zero {b : MilnorWittK (RatFunc F)}
    (hb : b ∈ polyFiltration F d)
    (h : milnorWittSpecialization P.valuation P.unit P.ord_unit b = 0) :
    sym P.unit * b ∈ polyFiltration F d := by
  obtain ⟨y, hy⟩ := sectionHom_surjective P d hP (Ideal.Quotient.mk _ ⟨b, hb⟩)
  have h0 : y = 0 := by
    have := congrArg (specializationQuotient P d hP) hy
    rwa [← RingHom.comp_apply, specializationQuotient_comp_sectionHom, RingHom.id_apply,
      specializationQuotient_mk, h] at this
  rw [h0, map_zero] at hy
  exact (mem_leadingIdeal P d ⟨b, hb⟩).1 (Ideal.Quotient.eq_zero_iff_mem.1 hy.symm)

end Section

/-! ### Exactness and surjectivity (piece F) -/

/-- **Exactness in the middle** of Theorem 2.24, for the whole ring: a class of `F(T)` without
residues comes from `F`. -/
theorem mem_range_map_C_of_forall_morelResidue_eq_zero {x : MilnorWittK (RatFunc F)}
    (h : ∀ P : MonicIrreducible F, morelResidue P.valuation P.unit P.ord_unit x = 0) :
    x ∈ Set.range (map (RatFunc.C : F →+* RatFunc F)) := by
  obtain ⟨d, hd⟩ := exists_mem_polyFiltration x
  induction d with
  | zero => exact mem_range_map_C_of_mem_polyFiltration_zero hd
  | succ d ih =>
    refine ih ?_
    obtain ⟨a, ha, f, hf, hfs, rfl⟩ := exists_eq_of_mem_polyFiltration hd
    refine add_mem ha (sum_mem fun Q hQ ↦ ?_)
    have hQd : (Q : F[X]).natDegree = d + 1 := hfs Q hQ
    have hlt : d < (Q : F[X]).natDegree := by omega
    refine sym_unit_mul_mem_of_specialization_eq_zero Q d hQd (hf Q) ?_
    have h₀ := h Q
    rw [map_add, morelResidue_eq_zero_of_mem_polyFiltration Q hlt ha, zero_add, map_finsuppSum,
      Finsupp.sum, Finset.sum_eq_single_of_mem Q hQ fun P _ hP ↦
        morelResidue_sym_unit_mul_of_ne hP hlt (hf P), morelResidue_sym_unit_mul Q hlt (hf Q)]
      at h₀
    exact h₀

/-- A class of `F(T)` has a non-zero residue at finitely many `P` only. -/
theorem finite_setOf_morelResidue_ne_zero (x : MilnorWittK (RatFunc F)) :
    {P : MonicIrreducible F | morelResidue P.valuation P.unit P.ord_unit x ≠ 0}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_milnorWittResidue_eq_zero x
  refine (S.finite_toSet.biUnion fun a _ ↦
    MonicIrreducible.finite_setOf_ord_ne_zero a).subset fun P hP ↦ ?_
  by_contra hc
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at hc
  exact hP ((morelResidue_eq_zero_iff _ _ _ _).2 (hS _ _ P.ord_unit fun a ha ↦ hc a ha))

/-- The residues at the points of degree `d + 1` may be prescribed, by a class `∑ [P] b_P` with
`b_P ∈ L_d`. -/
private theorem exists_mem_forall_natDegree_eq_morelResidue_eq (d : ℕ)
    (y : (P : MonicIrreducible F) →
      MilnorWittK (IsLocalRing.ResidueField P.valuation.valuationSubring))
    (hfin : {P | y P ≠ 0}.Finite) :
    ∃ x ∈ polyFiltration F (d + 1), ∀ P : MonicIrreducible F, (P : F[X]).natDegree = d + 1 →
      morelResidue P.valuation P.unit P.ord_unit x = y P := by
  classical
  set S : Finset (MonicIrreducible F) :=
    hfin.toFinset.filter fun P ↦ (P : F[X]).natDegree = d + 1 with hS
  have hb : ∀ P : MonicIrreducible F, ∃ b ∈ polyFiltration F d, (P : F[X]).natDegree = d + 1 →
      milnorWittSpecialization P.valuation P.unit P.ord_unit b = y P := fun P ↦ by
    by_cases h : (P : F[X]).natDegree = d + 1
    · obtain ⟨b, hb, e⟩ := lift_residueField P d h (y P)
      exact ⟨b, hb, fun _ ↦ e⟩
    · exact ⟨0, zero_mem _, fun h' ↦ absurd h' h⟩
  choose b hbm hbs using hb
  refine ⟨∑ P ∈ S, sym P.unit * b P, sum_mem fun P hP ↦ ?_, fun Q hQ ↦ ?_⟩
  · refine mul_mem (sym_mem_polyFiltration ?_) (polyFiltration_mono (Nat.le_succ d) (hbm P))
    exact Subgroup.subset_closure ⟨P, (Finset.mem_filter.1 hP).2.le, rfl⟩
  have hlt : d < (Q : F[X]).natDegree := by omega
  rw [map_sum]
  by_cases hQS : Q ∈ S
  · rw [Finset.sum_eq_single_of_mem Q hQS fun P _ hP ↦
      morelResidue_sym_unit_mul_of_ne hP hlt (hbm P), morelResidue_sym_unit_mul Q hlt (hbm Q),
      hbs Q hQ]
  · have hy : y Q = 0 := by
      by_contra h
      exact hQS (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 h, hQ⟩)
    rw [hy]
    exact Finset.sum_eq_zero fun P hP ↦
      morelResidue_sym_unit_mul_of_ne (fun e : P = Q ↦ hQS (e ▸ hP)) hlt (hbm P)

/-- The residues at all points of degree at most `d` may be prescribed, by a class of `L_d`
(induction on `d`). -/
private theorem exists_mem_forall_morelResidue_eq (d : ℕ)
    (y : (P : MonicIrreducible F) →
      MilnorWittK (IsLocalRing.ResidueField P.valuation.valuationSubring))
    (hd : ∀ P, y P ≠ 0 → (P : F[X]).natDegree ≤ d) (hfin : {P | y P ≠ 0}.Finite) :
    ∃ x ∈ polyFiltration F d,
      ∀ P : MonicIrreducible F, morelResidue P.valuation P.unit P.ord_unit x = y P := by
  induction d generalizing y with
  | zero =>
    refine ⟨0, zero_mem _, fun P ↦ ?_⟩
    rw [map_zero]
    by_contra h
    have := hd P (Ne.symm h)
    have := P.natDegree_pos
    omega
  | succ d ih =>
    obtain ⟨x₁, hx₁m, htop⟩ := exists_mem_forall_natDegree_eq_morelResidue_eq d y hfin
    obtain ⟨x₂, hx₂m, hx₂⟩ := ih
      (fun Q ↦ y Q - morelResidue Q.valuation Q.unit Q.ord_unit x₁)
      (fun Q hQ ↦ by
        by_contra hc
        refine hQ ?_
        rcases Nat.lt_or_eq_of_le (show d + 1 ≤ (Q : F[X]).natDegree by omega) with h | h
        · have hy : y Q = 0 := by
            by_contra h'
            have := hd Q h'
            omega
          rw [hy, morelResidue_eq_zero_of_mem_polyFiltration Q h hx₁m, sub_zero]
        · rw [htop Q h.symm, sub_self])
      ((hfin.union (finite_setOf_morelResidue_ne_zero x₁)).subset fun Q hQ ↦ by
        by_contra hc
        rw [Set.mem_union, not_or] at hc
        simp only [Set.mem_ofPred_eq, not_not] at hc
        exact hQ (by rw [hc.1, hc.2, sub_zero]))
    refine ⟨x₁ + x₂, add_mem hx₁m (polyFiltration_mono (Nat.le_succ d) hx₂m), fun Q ↦ ?_⟩
    rw [map_add, hx₂ Q, add_sub_cancel]

/-- **Surjectivity** in Theorem 2.24, for the whole ring: every finite family of residues
occurs. -/
theorem exists_forall_morelResidue_eq
    (y : (P : MonicIrreducible F) →
      MilnorWittK (IsLocalRing.ResidueField P.valuation.valuationSubring))
    (hfin : {P | y P ≠ 0}.Finite) : ∃ x : MilnorWittK (RatFunc F),
      ∀ P : MonicIrreducible F, morelResidue P.valuation P.unit P.ord_unit x = y P := by
  obtain ⟨x, _, hx⟩ := exists_mem_forall_morelResidue_eq
    (hfin.toFinset.sup fun P ↦ (P : F[X]).natDegree) y
    (fun P hP ↦ Finset.le_sup (f := fun P : MonicIrreducible F ↦ (P : F[X]).natDegree)
      (hfin.mem_toFinset.2 hP)) hfin
  exact ⟨x, hx⟩

/-! ### The retraction at `T` -/

/-- On the constants, Serre's map of a valuation trivial on `F` is the map to the residue
field. -/
theorem milnorWittTheta_map_C (v : Valuation (RatFunc F) ℤᵐ⁰) (t : (RatFunc F)ˣ)
    (ht : v.ord (t : RatFunc F) = 1) (h1 : ∀ c : F, v (RatFunc.C c) ≤ 1)
    (h0 : ∀ a : Fˣ, v.ord (RatFunc.C (a : F)) = 0) (x : MilnorWittK F) :
    milnorWittTheta v t ht (map RatFunc.C x) = SerreExt.C (map (constantResidue v h1) x) := by
  refine RingHom.congr_fun
    (f := (milnorWittTheta v t ht).comp (map RatFunc.C))
    (g := SerreExt.C.comp (map (constantResidue v h1)))
    (ringHom_ext (fun a ↦ ?_) ?_) x
  · have h : v.ord ((Units.map ((RatFunc.C : F →+* RatFunc F) : F →* RatFunc F) a : (RatFunc F)ˣ) :
        RatFunc F) = 0 := h0 a
    rw [RingHom.comp_apply, RingHom.comp_apply, map_sym, map_sym,
      milnorWittTheta_sym_of_ord_eq_zero v t ht h]
    refine congrArg _ (congrArg sym (Units.ext ?_))
    exact coe_unitPartResidue_of_ord_eq_zero v t ht h ⟨RatFunc.C (a : F), h1 _⟩ rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, map_eta, map_eta, milnorWittTheta_eta]

/-- **`∂_{(T)}([T] α) = α`** for a constant class `α`. -/
theorem morelResidue_tAdic_sym_mul_map_C (x : MilnorWittK F) :
    morelResidue (tAdic F) (tUnit F) (ord_tAdic_X F) (sym (tUnit F) * map RatFunc.C x) =
      map (constantResidue (tAdic F) tAdic_C_le_one) x := by
  have h : milnorWittResidue (tAdic F) (tUnit F) (ord_tAdic_X F)
      (sym (tUnit F) * map RatFunc.C x) =
      twist (map (constantResidue (tAdic F) tAdic_C_le_one) x) := by
    rw [milnorWittResidue_apply, map_mul, milnorWittTheta_sym_self,
      milnorWittTheta_map_C (tAdic F) (tUnit F) (ord_tAdic_X F) tAdic_C_le_one (ord_tAdic_C F),
      SerreExt.X_mul_C, serreDatum_σ, SerreExt.snd_mul]
    simp
  rw [morelResidue_apply, h, twist_twist]

/-! ### The degrees -/

/-- The components commute with the maps of rings. -/
theorem component_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ)
    (x : MilnorWittK R) : component n (map f x) = map f (component n x) := by
  induction x using DirectSum.Decomposition.inductionOn (degree R) with
  | zero => simp only [map_zero]
  | homogeneous y =>
    rename_i k
    have hy := y.2
    have hfy := map_mem_degree f hy
    by_cases hk : k = n
    · subst hk
      rw [component_of_mem_degree hy, component_of_mem_degree hfy]
    · rw [component_of_mem_degree_of_ne hk hy, component_of_mem_degree_of_ne hk hfy, map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- The residue lowers the degree by one: its component of degree `n` is the residue of the
component of degree `n + 1`. -/
theorem component_morelResidue (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1) (n : ℤ)
    (x : MilnorWittK F) :
    component n (morelResidue v t ht x) = morelResidue v t ht (component (n + 1) x) := by
  induction x using DirectSum.Decomposition.inductionOn (degree F) with
  | zero => simp only [map_zero]
  | homogeneous y =>
    rename_i k
    have hy := y.2
    have hry : morelResidue v t ht (y : MilnorWittK F) ∈
        degree (IsLocalRing.ResidueField v.valuationSubring) (k - 1) := by
      rw [morelResidue_apply]
      exact twist_mem_degree (milnorWittResidue_mem_degree v t ht hy)
    by_cases hk : k = n + 1
    · have h₁ : (y : MilnorWittK F) ∈ degree F (n + 1) := by rwa [← hk]
      have h₂ : morelResidue v t ht (y : MilnorWittK F) ∈
          degree (IsLocalRing.ResidueField v.valuationSubring) n := by
        rwa [show k - 1 = n by omega] at hry
      rw [component_of_mem_degree h₁, component_of_mem_degree h₂]
    · rw [component_of_mem_degree_of_ne hk hy, map_zero,
        component_of_mem_degree_of_ne (by omega : k - 1 ≠ n) hry]
  | add y z hy hz => simp only [map_add, hy, hz]

end MilnorWittK

/-! ### Morel's axiom (HA) -/

open MilnorWittK in
/-- **Morel's axiom (HA) for Milnor–Witt K-theory** (Theorem 2.24, p. 73, and (HA) (ii)): for
every field `F` and every integer `n` the sequence
`0 → K^{MW}_n(F) → K^{MW}_n(F(T)) → ⊕_P K^{MW}_{n-1}(F[T]/P) → 0` is exact, and
`∂_{(T)}([T]α) = α`. The residues are Morel's (`morelResidue`). -/
theorem milnorWittResidueTheory.HA : (milnorWittResidueTheory.{u}).HA where
  exact F _ m n h x hx := by
    obtain ⟨z, hz⟩ := mem_range_map_C_of_forall_morelResidue_eq_zero
      (x := (x : degree (RatFunc F) n).1) fun P ↦ congrArg Subtype.val (hx P)
    refine ⟨(⟨component n z, component_mem_degree _ _⟩ : degree F n), Subtype.ext ?_⟩
    change MilnorWittK.map RatFunc.C (component n z) = (x : degree (RatFunc F) n).1
    rw [← component_map, hz]
    exact component_of_mem_degree (x : degree (RatFunc F) n).2
  surjective F _ m n h y hy := by
    subst h
    obtain ⟨x, hx⟩ := exists_forall_morelResidue_eq (F := F)
      (fun P ↦ (y P : degree (IsLocalRing.ResidueField P.valuation.valuationSubring) m).1)
      (hy.subset fun P hP h0 ↦ hP (by
        change (y P : degree (IsLocalRing.ResidueField P.valuation.valuationSubring) m).1 = 0
        rw [h0]
        rfl))
    refine ⟨(⟨component (m + 1) x, component_mem_degree _ _⟩ : degree (RatFunc F) (m + 1)),
      fun P ↦ Subtype.ext ?_⟩
    change morelResidue P.valuation P.unit P.ord_unit (component (m + 1) x) =
      (y P : degree (IsLocalRing.ResidueField P.valuation.valuationSubring) m).1
    rw [← component_morelResidue, hx P]
    exact component_of_mem_degree
      (y P : degree (IsLocalRing.ResidueField P.valuation.valuationSubring) m).2
  residue_bracket_X F _ m n h α :=
    Subtype.ext (morelResidue_tAdic_sym_mul_map_C (α : degree F m).1)

end AtlasOfSpheres

end
