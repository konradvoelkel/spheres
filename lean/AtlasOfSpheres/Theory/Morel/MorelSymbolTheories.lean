import AtlasOfSpheres.Theory.Morel.MorelSymbols
import AtlasOfSpheres.Theory.Morel.MorelB4Reduction
import AtlasOfSpheres.Theory.MilnorWitt.MilnorExactSequenceHA
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittExactSequence
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittB4

/-!
# The axiom (B5) for Milnor–Witt and Milnor K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Substitution and purity for the two K-theories (`MorelSymbols.lean`), and with them the axiom (B5)
for every ring of dimension two with enough models in power series rings
(`ResidueTheory.b5At_of_transversalModel`).

## Generality

The results on points and units are for any local domain `A` with a fraction field `F`. The
statements on Milnor–Witt and Milnor K-theory are for any field `K` with a discrete valuation `v`;
`Substitution.of_surjective` and `Lifts.of_surjective` are for any two `ResidueTheory`s and a
surjection between them.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: the axiom (B5), pp. 55 and 81–83. The
page of each further result is not recorded here, so without a locator.
-/

universe u

open TauCeti Polynomial IsLocalRing

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### The converse inclusion of (B5), and the conclusion for one ring -/

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- **Lifting of unramified classes**: the inclusion `⊇` of (B5). -/
def Lifts : Prop :=
  ∀ (A F : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Field F]
    [Algebra A F] [IsFractionRing A F] (y₀ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (π : A) (hπ : y₀.asIdeal = Ideal.span {π})
    (m n : ℤ) (h : m + 1 = n),
    T.unramified (y₀.closedValuation F) m ≤
      ((T.unramifiedTheory n).unramifiedAway F y₀).map
        (T.residue (y₀.valuation F) (y₀.unit F π hπ) (y₀.ord_unit F π hπ) h)

/-- **(B5) for one ring with enough models.** -/
theorem b5At_of_transversalModel (hHA : T.HA) (hB : T.B4) (hS : T.Substitution)
    (hL : T.Lifts) {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] (hdim : ringKrullDim A = 2) (F : Type u) [Field F]
    [Algebra A F] [IsFractionRing A F]
    (hmodel : ∀ (y₀ : HeightOnePoint A) [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (π : A),
      y₀.asIdeal = Ideal.span {π} → ∀ N : A, N ≠ 0 →
        ∃ D : TransversalModel A π, ¬ PowerSeries.C D.ϖ ∣ D.φ N) :
    T.B5At A F := by
  intro y₀ _ π hπ m n h
  refine le_antisymm ?_ (hL A F y₀ π hπ m n h)
  rintro _ ⟨α, hα, rfl⟩
  exact T.residue_mem_unramified_of_transversalModel hHA hB hS hdim F y₀ π hπ h
    (hmodel y₀ π hπ) α hα

end ResidueTheory

/-! ### Points and units -/

section Points

variable {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] {F : Type u} [Field F]
  [Algebra A F] [IsFractionRing A F]

omit [IsLocalRing A] in
/-- A unit of `A` has order zero at every point. -/
theorem ord_algebraMap_of_isUnit (y : HeightOnePoint A) {a : A} (ha : IsUnit a) :
    (y.valuation F).ord (algebraMap A F a) = 0 :=
  y.ord_algebraMap_eq_zero F fun h ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha)

omit [IsLocalRing A] in
/-- A generator of the prime of `y₀` has order zero at every point `y ≠ y₀`. -/
theorem ord_generator_of_ne {y y₀ : HeightOnePoint A} (hy : y ≠ y₀) {π : A}
    (hπ : y₀.asIdeal = Ideal.span {π}) : (y.valuation F).ord (algebraMap A F π) = 0 := by
  refine y.ord_algebraMap_eq_zero F fun h ↦ hy (HeightOnePoint.ext ?_)
  refine (y.eq_asIdeal_of_le y₀.asIdeal y₀.asIdeal_ne_bot ?_).symm
  rwa [hπ, Ideal.span_le, Set.singleton_subset_iff]

/-- A unit of the local ring of the closed point of the divisor comes from a unit of `A`. -/
theorem exists_isUnit_toResidueField (y₀ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (u : (y₀.ResidueField F)ˣ)
    (hu : (y₀.closedValuation F).ord (u : y₀.ResidueField F) = 0) :
    ∃ a : A, IsUnit a ∧ y₀.toResidueField F a = u := by
  set yc := HeightOnePoint.closed (A ⧸ y₀.asIdeal) with hyc
  have h1 : yc.valuation (y₀.ResidueField F) (u : y₀.ResidueField F) = 1 :=
    Valuation.eq_one_of_ord_eq_zero u.ne_zero hu
  obtain ⟨b, s, hs, e⟩ := (yc.valuation_le_one_iff (y₀.ResidueField F) _).1 h1.le
  have hsu : IsUnit s := by
    by_contra h
    exact hs ((mem_maximalIdeal _).2 h)
  obtain ⟨s', hs'⟩ := hsu.exists_left_inv
  have hu' : (u : y₀.ResidueField F) = algebraMap _ _ (b * s') := by
    have h := congrArg (· * algebraMap (A ⧸ y₀.asIdeal) (y₀.ResidueField F) s') e
    simp only [mul_assoc, ← map_mul] at h
    rwa [mul_comm s s', hs', map_one, mul_one] at h
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b * s')
  have hau : y₀.toResidueField F a = u := by
    rw [← y₀.algebraMap_quotient_mk, ha, hu']
  refine ⟨a, ?_, hau⟩
  by_contra h
  have hmk : Ideal.Quotient.mk y₀.asIdeal a ∈ yc.asIdeal := by
    refine (mem_maximalIdeal _).2 fun hm ↦ h ?_
    have : IsLocalHom (Ideal.Quotient.mk y₀.asIdeal) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    exact (isUnit_map_iff _ a).1 hm
  have h2 := (yc.valuation_algebraMap_lt_one_iff (y₀.ResidueField F) _).2 hmk
  rw [y₀.algebraMap_quotient_mk, hau, h1] at h2
  exact lt_irrefl _ h2

end Points

/-! ### Milnor–Witt K-theory -/

section MilnorWitt

open MilnorWittK

variable (K : Type u) [Field K]

/-- The symbols of Milnor–Witt K-theory. -/
def milnorWittSymbolRing : SymbolRing K (MilnorWittK K) where
  s := sym
  f := form
  e := eps K
  c := {eta K}
  c_central x hx y := by
    obtain rfl : x = eta K := hx
    exact eta_mul_comm y
  e_central y := by
    rw [eps, neg_mul, mul_neg, form_mul_comm]
  f_central := form_mul_comm
  s_mul := sym_mul_eq_add_form_mul
  s_comm := sym_mul_sym_comm
  s_self := sym_mul_self
  s_steinberg _ _ h := sym_mul_sym_of_add_eq_one h
  f_mul := form_mul
  f_sq := form_mul_self
  f_mem a := add_mem (one_mem _) (mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ rfl))
    (Subring.subset_closure (Set.mem_insert _ _)))
  e_mem := neg_mem (add_mem (one_mem _)
    (mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ rfl))
      (Subring.subset_closure (Set.mem_insert _ _))))

variable {K} (v : Valuation K ℤᵐ⁰) (t : Kˣ) (ht : v.ord (t : K) = 1)

local notation "R₀" => SymbolRing.unitRing (milnorWittSymbolRing K) v

/-- The classes of units are the symbols of the units in the sense of `symSubring`. -/
theorem unitRing_milnorWittSymbolRing : R₀ = symSubring {u : Kˣ | v.ord (u : K) = 0} :=
  rfl

include ht in
/-- On classes of units Serre's map is the specialization. -/
theorem milnorWittTheta_of_mem_unitRing {x : MilnorWittK K} (hx : x ∈ R₀) :
    milnorWittTheta v t ht x = SerreExt.C (milnorWittSpecialization v t ht x) :=
  milnorWittTheta_eq_C_of_mem_symSubring v t ht (fun _ h ↦ h) hx

include ht in
/-- Every class of Milnor–Witt K-theory is of the form `x + [t] y` with `x`, `y` classes of
units. -/
theorem mem_splitRing_milnorWitt (x : MilnorWittK K) :
    x ∈ (milnorWittSymbolRing K).splitRing v t :=
  exists_eq_add_sym_mul_of_ord_eq_one v ht x

/-- The symbol of a unit of the valuation ring, in the ring of the classes of units. -/
def unitSym (u : v.valuationSubringˣ) : R₀ :=
  ⟨sym (Units.map (v.valuationSubring.subtype : v.valuationSubring →* K) u),
    (milnorWittSymbolRing K).s_mem v (ord_coe_units_valuationSubring v u)⟩

/-- `η` in the ring of the classes of units. -/
def unitEta : R₀ := ⟨eta K, (milnorWittSymbolRing K).c_mem v rfl⟩

/-- In the ring of the classes of units, `[ab] = [a] + [b] + η [a] [b]`. -/
theorem unitSym_mul (a b : v.valuationSubringˣ) :
    unitSym v (a * b) = unitSym v a + unitSym v b + unitEta v * unitSym v a * unitSym v b :=
  Subtype.ext ((congrArg sym (map_mul _ a b)).trans (sym_mul _ _))

/-- If `a + b = 1` for units `a`, `b` of the valuation ring, then `[a] [b] = 0`. -/
theorem unitSym_mul_unitSym_of_add_eq_one {a b : v.valuationSubringˣ}
    (h : (a : v.valuationSubring) + b = 1) : unitSym v a * unitSym v b = 0 :=
  Subtype.ext (sym_mul_sym_of_add_eq_one (congrArg Subtype.val h))

/-- `[a]` commutes with `η` in the ring of the classes of units. -/
theorem unitSym_mul_unitEta (a : v.valuationSubringˣ) :
    unitSym v a * unitEta v = unitEta v * unitSym v a :=
  Subtype.ext (sym_mul_eta _)

/-- In the ring of the classes of units, `η (η [-1] + 2) = 0`. -/
theorem unitEta_mul_hyperbolic : unitEta v * (unitEta v * unitSym v (-1) + 2) = 0 := by
  have h : Units.map (v.valuationSubring.subtype : v.valuationSubring →* K) (-1) = -1 :=
    Units.ext (by simp)
  refine Subtype.ext ?_
  change eta K *
    (eta K * sym (Units.map (v.valuationSubring.subtype : v.valuationSubring →* K) (-1)) + 2) = 0
  rw [h, eta_mul_hyperbolic]

include ht in
/-- The symbols of two units with the same residue differ by an element of `idealOfT`. -/
theorem unitSym_sub_mem_idealOfT {u u' : v.valuationSubringˣ}
    (h : residue v.valuationSubring u = residue v.valuationSubring u') :
    unitSym v u' - unitSym v u ∈ (milnorWittSymbolRing K).idealOfT v t := by
  set w := u⁻¹ * u' with hw
  have hw1 : v (((w : v.valuationSubring) : K) - 1) < 1 := by
    refine (Valuation.mem_maximalIdeal_iff (v := v) (a := (w : v.valuationSubring) - 1)).1 ?_
    rw [← residue_eq_zero_iff, map_sub, map_one, hw, Units.val_mul, map_mul, ← h, ← map_mul,
      Units.inv_mul, map_one, sub_self]
  have e : unitSym v u' - unitSym v u = (1 + unitEta v * unitSym v u) * unitSym v w := by
    rw [show u' = u * w by rw [hw, mul_inv_cancel_left], unitSym_mul]
    noncomm_ring
  rw [e]
  exact TwoSidedIdeal.mul_mem_left _ _ _ ((milnorWittSymbolRing K).s_mem_idealOfT v t ht _ hw1
    (ord_coe_units_valuationSubring v w))

/-- A ring homomorphism on the classes of units that depends on the units only through their
residues factors through the specialization. -/
theorem exists_comp_milnorWittSpecialization_eq {B : Type*} [Ring B] (q : R₀ →+* B)
    (hq : ∀ u u' : v.valuationSubringˣ,
      residue v.valuationSubring u = residue v.valuationSubring u' →
        q (unitSym v u) = q (unitSym v u')) :
    ∃ g : MilnorWittK (ResidueField v.valuationSubring) →+* B,
      ∀ x : R₀, g (milnorWittSpecialization v t ht x) = q x := by
  choose ℓ hℓ using surjective_units_map_of_local_ringHom
    (residue v.valuationSubring) residue_surjective inferInstance
  have hres (a) : residue v.valuationSubring (ℓ a : v.valuationSubring) = a :=
    congrArg Units.val (hℓ a)
  have hG {a : (ResidueField v.valuationSubring)ˣ} {u : v.valuationSubringˣ}
      (h : residue v.valuationSubring u = a) :
      q (unitSym v (ℓ a)) = q (unitSym v u) := hq _ _ ((hres a).trans h.symm)
  have h1 (a b : (ResidueField v.valuationSubring)ˣ)
      (hab : (a : ResidueField v.valuationSubring) + b = 1) :
      q (unitSym v (ℓ a)) * q (unitSym v (ℓ b)) = 0 := by
    have hb : residue v.valuationSubring (1 - ℓ a) = b := by
      rw [map_sub, map_one, hres, ← hab, add_sub_cancel_left]
    have hbu : IsUnit (1 - (ℓ a : v.valuationSubring)) :=
      (residue_ne_zero_iff_isUnit _).1 (hb ▸ b.ne_zero)
    rw [hG (u := hbu.unit) hb, ← map_mul,
      unitSym_mul_unitSym_of_add_eq_one v (add_sub_cancel _ _), map_zero]
  have h2 (a b : (ResidueField v.valuationSubring)ˣ) : q (unitSym v (ℓ (a * b))) =
      q (unitSym v (ℓ a)) + q (unitSym v (ℓ b)) +
        q (unitEta v) * q (unitSym v (ℓ a)) * q (unitSym v (ℓ b)) := by
    rw [hG (u := ℓ a * ℓ b) (by rw [Units.val_mul, map_mul, hres, hres, Units.val_mul]),
      unitSym_mul, map_add, map_add, map_mul, map_mul]
  have h3 (a) : q (unitSym v (ℓ a)) * q (unitEta v) = q (unitEta v) * q (unitSym v (ℓ a)) := by
    rw [← map_mul, unitSym_mul_unitEta, map_mul]
  have h4 : q (unitEta v) * (q (unitEta v) * q (unitSym v (ℓ (-1))) + 2) = 0 := by
    rw [hG (u := -1) (by simp), ← map_ofNat q 2, ← map_mul, ← map_add, ← map_mul,
      unitEta_mul_hyperbolic, map_zero]
  refine ⟨MilnorWittK.lift (fun a ↦ q (unitSym v (ℓ a))) (q (unitEta v)) h1 h2 h3 h4, ?_⟩
  rintro ⟨x, hx⟩
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨u, hu, rfl⟩
    · obtain rfl : x = eta K := hx
      rw [milnorWittSpecialization_eta, lift_eta]
      rfl
    · set u₀ := v.valuationSubring.unitGroupMulEquiv ⟨u, (v.mem_unitGroup_iff_ord_eq_zero u).2 hu⟩
      have hs : milnorWittSpecialization v t ht (sym u) =
          sym (Units.map (residue v.valuationSubring : v.valuationSubring →* _) u₀) :=
        milnorWittSpecialization_sym_of_coe v t ht (u₀ : v.valuationSubring) rfl hu _ rfl
      refine (congrArg _ hs).trans ((lift_sym ..).trans ((hG (u := u₀) rfl).trans ?_))
      exact congrArg q (Subtype.ext (congrArg sym (Units.ext rfl)))
  | zero => rw [map_zero, map_zero]; exact (map_zero q).symm
  | one => rw [map_one, map_one]; exact (map_one q).symm
  | add a b ha hb iha ihb => rw [map_add, map_add, iha, ihb, ← map_add]; rfl
  | neg a ha ih => rw [map_neg, map_neg, ih, ← map_neg]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, map_mul, iha, ihb, ← map_mul]; rfl

/-- The classes of units with specialization zero lie in `idealOfT`. -/
theorem mem_idealOfT_of_milnorWittSpecialization_eq_zero {x : R₀}
    (hx : milnorWittSpecialization v t ht x = 0) : x ∈ (milnorWittSymbolRing K).idealOfT v t := by
  set I := (milnorWittSymbolRing K).idealOfT v t
  obtain ⟨g, hg⟩ := exists_comp_milnorWittSpecialization_eq v t ht I.ringCon.mk' fun u u' h ↦
    (RingCon.eq _).2 ((I.rel_iff _ _).2 (unitSym_sub_mem_idealOfT v t ht h.symm))
  rw [← I.ker_ringCon_mk', TwoSidedIdeal.mem_ker, ← hg, hx, map_zero]

include ht in
/-- **Purity for Milnor–Witt K-theory**: a class with residue zero is a class of units. -/
theorem mem_unitRing_of_milnorWittResidue_eq_zero {x : MilnorWittK K}
    (hx : milnorWittResidue v t ht x = 0) : x ∈ R₀ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_splitRing_milnorWitt v t ht x
  have hs : milnorWittSpecialization v t ht b = 0 := by
    rw [← morelResidue_eq_zero_iff, map_add,
      morelResidue_eq_zero_of_mem_symSubring v t ht (fun _ h ↦ h) ha, zero_add] at hx
    exact (morelResidue_sym_mul_of_mem_symSubring v t ht (fun _ h ↦ h) hb).symm.trans hx
  have h := ((milnorWittSymbolRing K).mem_idealOfT v t _).1
    (mem_idealOfT_of_milnorWittSpecialization_eq_zero v t ht (x := ⟨b, hb⟩) hs) 1 1
  simp only [OneMemClass.coe_one, one_mul, mul_one] at h
  exact add_mem ha h

/-- The monomials `η^k [u₁] ⋯ [u_r]` of degree `m` whose entries are units for `v`. -/
def unitMonomials (m : ℤ) : Set (MilnorWittK K) :=
  {x | ∃ (k : ℕ) (l : List Kˣ), (∀ a ∈ l, v.ord (a : K) = 0) ∧ (l.length : ℤ) - k = m ∧
    x = eta K ^ k * (l.map sym).prod}

/-- The monomials `η^k [u₁] ⋯ [u_r]` of degree `m` with unit entries have degree `m`. -/
theorem unitMonomials_subset_degree (m : ℤ) : unitMonomials v m ⊆ degree K m := by
  rintro _ ⟨k, l, -, h, rfl⟩
  exact eta_pow_mul_prod_mem_degree k l h

/-- A class of units is a sum of monomials `η^k [u₁] ⋯ [u_r]` with unit entries, up to sign. -/
theorem mem_closure_iUnion_unitMonomials {x : MilnorWittK K} (hx : x ∈ R₀) :
    x ∈ AddSubgroup.closure (⋃ m, unitMonomials v m) := by
  have hmon : ∀ (k : ℕ) (l : List Kˣ), (∀ a ∈ l, v.ord (a : K) = 0) →
      eta K ^ k * (l.map sym).prod ∈ AddSubgroup.closure (⋃ m, unitMonomials v m) :=
    fun k l hl ↦ AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨_, k, l, hl, rfl, rfl⟩)
  have hmul : ∀ a ∈ AddSubgroup.closure (⋃ m, unitMonomials v m),
      ∀ b ∈ AddSubgroup.closure (⋃ m, unitMonomials v m),
      a * b ∈ AddSubgroup.closure (⋃ m, unitMonomials v m) := by
    intro a ha b hb
    induction ha, hb using AddSubgroup.closure_induction₂ with
    | mem a b ha hb =>
      obtain ⟨_, k, l, hl, -, rfl⟩ := Set.mem_iUnion.1 ha
      obtain ⟨_, k', l', hl', -, rfl⟩ := Set.mem_iUnion.1 hb
      have e : eta K ^ k * (l.map sym).prod * (eta K ^ k' * (l'.map sym).prod) =
          eta K ^ (k + k') * ((l ++ l').map sym).prod := by
        rw [List.map_append, List.prod_append, pow_add, mul_assoc,
          ← mul_assoc ((l.map sym).prod), ← eta_pow_mul_comm, mul_assoc, mul_assoc]
      rw [e]
      exact hmon _ _ fun c hc ↦ (List.mem_append.1 hc).elim (hl c) (hl' c)
    | zero_left b _ => rw [zero_mul]; exact zero_mem _
    | zero_right a _ => rw [mul_zero]; exact zero_mem _
    | add_left a b c _ _ _ h h' => rw [add_mul]; exact add_mem h h'
    | add_right a b c _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | neg_left a b _ _ h => rw [neg_mul]; exact neg_mem h
    | neg_right a b _ _ h => rw [mul_neg]; exact neg_mem h
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨u, hu, rfl⟩
    · obtain rfl : x = eta K := hx
      simpa using hmon 1 [] (by simp)
    · change sym u ∈ AddSubgroup.closure (⋃ m, unitMonomials v m)
      simpa using hmon 0 [u] (by simpa using hu)
  | zero => exact zero_mem _
  | one => simpa using hmon 0 [] (by simp)
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | mul x y _ _ hx hy => exact hmul x hx y hy

include ht in
/-- **Purity in degree `m`**: a class of `K^{MW}_m` with residue zero is a sum of monomials in
units. -/
theorem mem_closure_unitMonomials {m : ℤ} {x : MilnorWittK K} (hm : x ∈ degree K m)
    (hx : milnorWittResidue v t ht x = 0) :
    x ∈ AddSubgroup.closure (unitMonomials v m) := by
  have h := mem_closure_iUnion_unitMonomials v
    (mem_unitRing_of_milnorWittResidue_eq_zero v t ht hx)
  have key : ∀ y ∈ AddSubgroup.closure (⋃ m, unitMonomials v m),
      MilnorWittK.component m y ∈ AddSubgroup.closure (unitMonomials v m) := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨m', hy⟩ := Set.mem_iUnion.1 hy
      have hd := unitMonomials_subset_degree v m' hy
      rcases eq_or_ne m' m with rfl | hne
      · rw [component_of_mem_degree hd]
        exact AddSubgroup.subset_closure hy
      · rw [component_of_mem_degree_of_ne hne hd]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
  have h' := key x h
  rwa [component_of_mem_degree hm] at h'

include ht in
/-- Serre's map takes the same value on the symbols of two elements whose quotient is a principal
unit. -/
theorem milnorWittTheta_sym_eq_of_div {x y : Kˣ} (h : v ((x : K) / y - 1) < 1) :
    milnorWittTheta v t ht (sym x) = milnorWittTheta v t ht (sym y) := by
  set w : Kˣ := x / y with hw
  rw [← Units.val_div_eq_div_val, ← hw] at h
  have hw1 : v (w : K) = 1 := v.map_eq_one_of_sub_one_lt_one h
  have hwo : v.ord (w : K) = 0 := Valuation.ord_eq_zero_of_eq_one hw1
  have hwr : v.unitPartResidue t ht w = 1 := by
    refine Units.ext ?_
    rw [coe_unitPartResidue_of_ord_eq_zero v t ht hwo ⟨w, hw1.le⟩ rfl, Units.val_one,
      ← sub_eq_zero, ← map_one (residue v.valuationSubring), ← map_sub, residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff]
    exact h
  rw [show x = y * w by rw [hw, mul_div_cancel], sym_mul, map_add, map_add, map_mul _ _ (sym w),
    milnorWittTheta_sym v t ht w, milnorWittThetaUnit_eq_zero v t ht hwo hwr, mul_zero, add_zero,
    add_zero]

end MilnorWitt

/-- **Substitution of the entries** for Milnor–Witt K-theory. -/
theorem milnorWittResidueTheory_substitution :
    (milnorWittResidueTheory.{u}).Substitution := by
  intro F _ n α
  classical
  obtain ⟨α, hα⟩ := (show MilnorWittK.degree F n from α)
  suffices ∃ E : Finset Fˣ, ∀ (K L : Type u) [Field K] [Field L] (φ : F →+* L) (ψ : K →+* L)
      (b : Fˣ → Kˣ), ∃ β ∈ MilnorWittK.degree K n,
      (∀ y : Valuation K ℤᵐ⁰, (∀ a ∈ E, y.ord (b a : K) = 0) →
        ∀ (t : Kˣ) (ht : y.ord (t : K) = 1), milnorWittResidue y t ht β = 0) ∧
      ∀ (q : Valuation L ℤᵐ⁰) (t : Lˣ) (ht : q.ord (t : L) = 1),
        (∀ a ∈ E, q (φ (a : F) / ψ (b a : K) - 1) < 1) →
          milnorWittTheta q t ht (MilnorWittK.map φ α) =
            milnorWittTheta q t ht (MilnorWittK.map ψ β) by
    obtain ⟨E, hE⟩ := this
    refine ⟨E, fun K L _ _ φ ψ b ↦ ?_⟩
    obtain ⟨β, hβ, h1, h2⟩ := hE K L φ ψ b
    refine ⟨(⟨β, hβ⟩ : MilnorWittK.degree K n), fun y hy t ht ↦ ?_, fun q t ht hw m h ↦ ?_⟩
    · exact Subtype.ext ((morelResidue_eq_zero_iff _ _ _ _).2 (h1 y hy t ht))
    · refine Subtype.ext ?_
      change morelResidue q t ht (MilnorWittK.map φ α) = morelResidue q t ht (MilnorWittK.map ψ β)
      rw [morelResidue_apply, morelResidue_apply, milnorWittResidue_apply,
        milnorWittResidue_apply, h2 q t ht hw]
  induction hα using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, l, hl, rfl⟩ := hx
    refine ⟨l.toFinset, fun K L _ _ φ ψ b ↦ ?_⟩
    refine ⟨MilnorWittK.eta K ^ k * ((l.map b).map MilnorWittK.sym).prod,
      MilnorWittK.eta_pow_mul_prod_mem_degree k _ (by rwa [List.length_map]),
      fun y hy t ht ↦ ?_, fun q t ht hw ↦ ?_⟩
    · refine (morelResidue_eq_zero_iff y t ht _).1
        (MilnorWittK.morelResidue_eq_zero_of_mem_symSubring y t ht
          (A := {u | y.ord (u : K) = 0}) (fun _ h ↦ h)
          (MilnorWittK.eta_pow_mul_prod_mem_symSubring k fun c hc ↦ ?_))
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact hy a (List.mem_toFinset.2 ha)
    · have hsym : ∀ a ∈ l, milnorWittTheta q t ht (MilnorWittK.map φ (MilnorWittK.sym a)) =
          milnorWittTheta q t ht (MilnorWittK.map ψ (MilnorWittK.sym (b a))) := by
        intro a ha
        rw [MilnorWittK.map_sym, MilnorWittK.map_sym]
        exact milnorWittTheta_sym_eq_of_div q t ht (hw a (List.mem_toFinset.2 ha))
      simp only [map_mul, map_pow, map_list_prod, List.map_map, MilnorWittK.map_eta]
      exact congrArg (fun z ↦ _ ^ k * List.prod z) (List.map_congr_left hsym)
  | zero =>
    refine ⟨∅, fun K L _ _ φ ψ b ↦ ⟨0, zero_mem _, fun y _ t ht ↦ map_zero _,
      fun q t ht _ ↦ by simp only [map_zero]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨E, hE⟩ := hx
    obtain ⟨E', hE'⟩ := hy
    refine ⟨E ∪ E', fun K L _ _ φ ψ b ↦ ?_⟩
    obtain ⟨β, hβ, h1, h2⟩ := hE K L φ ψ b
    obtain ⟨β', hβ', h1', h2'⟩ := hE' K L φ ψ b
    refine ⟨β + β', add_mem hβ hβ', fun v hv t ht ↦ ?_, fun q t ht hw ↦ ?_⟩
    · rw [map_add, h1 v (fun a ha ↦ hv a (Finset.mem_union_left _ ha)) t ht,
        h1' v (fun a ha ↦ hv a (Finset.mem_union_right _ ha)) t ht, add_zero]
    · rw [map_add, map_add, map_add, map_add,
        h2 q t ht fun a ha ↦ hw a (Finset.mem_union_left _ ha),
        h2' q t ht fun a ha ↦ hw a (Finset.mem_union_right _ ha)]
  | neg x _ hx =>
    obtain ⟨E, hE⟩ := hx
    refine ⟨E, fun K L _ _ φ ψ b ↦ ?_⟩
    obtain ⟨β, hβ, h1, h2⟩ := hE K L φ ψ b
    refine ⟨-β, neg_mem hβ, fun v hv t ht ↦ by rw [map_neg, h1 v hv t ht, neg_zero],
      fun q t ht hw ↦ by rw [map_neg, map_neg, map_neg, map_neg, h2 q t ht hw]⟩

/-- The unit of the residue field at `y₀` which a unit of `A` gives. -/
theorem unitPartResidue_of_isUnit {A F : Type u} [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] (y₀ : HeightOnePoint A) (t : Fˣ)
    (ht : (y₀.valuation F).ord (t : F) = 1) (a : Aˣ) :
    (y₀.valuation F).unitPartResidue t ht (Units.map (algebraMap A F : A →* F) a) =
      Units.map (y₀.toResidueField F : A →* y₀.ResidueField F) a := by
  have ha : (y₀.valuation F).ord (algebraMap A F (a : A)) = 0 :=
    ord_algebraMap_of_isUnit y₀ a.isUnit
  refine Units.ext ?_
  refine (y₀.valuation F).coe_unitPartResidue_eq_residue t ht
    (x := ⟨algebraMap A F a, y₀.valuation_algebraMap_le_one F a⟩) ?_
  rw [Valuation.coe_unitPart,
    show (y₀.valuation F).ord ((Units.map (algebraMap A F : A →* F) a : Fˣ) : F) = 0 from ha,
    neg_zero, zpow_zero, mul_one]
  rfl

/-- A list of units of `κ(y₀)` of order zero for the closed valuation is the image of a list of
units of `A`. -/
theorem exists_list_units_toResidueField {A F : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] (y₀ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (l : List (y₀.ResidueField F)ˣ)
    (hl : ∀ u ∈ l, (y₀.closedValuation F).ord (u : y₀.ResidueField F) = 0) :
    ∃ l' : List Aˣ, l'.map (Units.map (y₀.toResidueField F : A →* y₀.ResidueField F)) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons u l ih =>
    obtain ⟨l', hl'⟩ := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
    obtain ⟨a, ha, e⟩ := exists_isUnit_toResidueField y₀ u (hl u List.mem_cons_self)
    refine ⟨ha.unit :: l', ?_⟩
    rw [List.map_cons, hl']
    exact congrArg (· :: l) (Units.ext e)

section Lifts

open MilnorWittK

variable {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]

/-- A monomial `η^k [a₁] ⋯ [a_r]` in units of `A`, as a class of `F`. -/
def unitMonomial (F : Type u) [Field F] [Algebra A F] (k : ℕ) (l : List Aˣ) : MilnorWittK F :=
  MilnorWittK.eta F ^ k * ((l.map (Units.map (algebraMap A F : A →* F))).map sym).prod

/-- The monomials in units of `A` are classes of units at every point of `A`. -/
theorem unitMonomial_mem_symSubring (y : HeightOnePoint A) (k : ℕ) (l : List Aˣ) :
    unitMonomial F k l ∈ symSubring {u : Fˣ | (y.valuation F).ord (u : F) = 0} := by
  refine eta_pow_mul_prod_mem_symSubring k fun c hc ↦ ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
  exact ord_algebraMap_of_isUnit y a.isUnit

/-- The specialization of a monomial in units of `A` is the monomial in their residues. -/
theorem milnorWittSpecialization_unitMonomial (y : HeightOnePoint A) (t : Fˣ)
    (ht : (y.valuation F).ord (t : F) = 1) (k : ℕ) (l : List Aˣ) :
    milnorWittSpecialization (y.valuation F) t ht (unitMonomial F k l) =
      MilnorWittK.eta _ ^ k * ((l.map (Units.map (y.toResidueField F : A →* y.ResidueField F))).map
        sym).prod := by
  rw [unitMonomial, map_mul, map_pow, map_list_prod, milnorWittSpecialization_eta]
  simp only [List.map_map]
  refine congrArg (fun z ↦ _ ^ k * List.prod z) (List.map_congr_left fun a _ ↦ ?_)
  simp only [Function.comp_apply]
  rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero _ _ _
    (ord_algebraMap_of_isUnit y a.isUnit), SerreExt.fst_C, unitPartResidue_of_isUnit]

/-- **Lifting of unramified classes** for Milnor–Witt K-theory: `[π]` times a lift. -/
theorem milnorWittResidueTheory_lifts : (milnorWittResidueTheory.{u}).Lifts := by
  intro A F _ _ _ _ _ _ _ y₀ _ π hπ m n h β hβ
  set tπ : Fˣ := y₀.unit F π hπ with htπ
  have htord := y₀.ord_unit F π hπ
  obtain ⟨tc, htc⟩ := (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).exists_ord_eq_one
    (y₀.ResidueField F)
  have htc' : (y₀.closedValuation F).ord (tc : y₀.ResidueField F) = 1 := htc
  -- `β` is a sum of monomials in units
  let b : MilnorWittK (y₀.ResidueField F) :=
    (show MilnorWittK.degree (y₀.ResidueField F) m from β).val
  have hb : b ∈ MilnorWittK.degree (y₀.ResidueField F) m :=
    (show MilnorWittK.degree (y₀.ResidueField F) m from β).property
  have h0 : milnorWittResidue (y₀.closedValuation F) tc htc' b = 0 :=
    (morelResidue_eq_zero_iff _ _ _ _).1 (congrArg Subtype.val (hβ tc htc'))
  have hcl := mem_closure_unitMonomials (y₀.closedValuation F) tc htc' hb h0
  suffices ∀ z ∈ AddSubgroup.closure (unitMonomials (y₀.closedValuation F) m),
      ∃ α : MilnorWittK F, ∃ hα : α ∈ MilnorWittK.degree F n,
        (show milnorWittResidueTheory.obj F n from ⟨α, hα⟩) ∈
          (milnorWittResidueTheory.unramifiedTheory n).unramifiedAway F y₀ ∧
          morelResidue (y₀.valuation F) tπ htord α = z by
    obtain ⟨α, hα, hαV, e⟩ := this b hcl
    exact ⟨_, hαV, Subtype.ext e⟩
  intro z hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨k, l, hl, hdeg, rfl⟩ := hz
    obtain ⟨l', rfl⟩ := exists_list_units_toResidueField y₀ l hl
    have hX : unitMonomial F k l' ∈ MilnorWittK.degree F m :=
      eta_pow_mul_prod_mem_degree k _ (by simpa only [List.length_map] using hdeg)
    refine ⟨sym tπ * unitMonomial F k l', h ▸ add_comm 1 m ▸ mul_mem_degree (sym_mem_degree tπ) hX,
      ((milnorWittResidueTheory.unramifiedTheory n).mem_unramifiedAway_iff y₀ _).2 fun y hy t ht ↦
        Subtype.ext (morelResidue_eq_zero_of_mem_symSubring _ t ht (fun _ h ↦ h)
          (mul_mem (sym_mem_symSubring (ord_generator_of_ne hy hπ))
            (unitMonomial_mem_symSubring y k l'))), ?_⟩
    rw [morelResidue_sym_mul_of_mem_symSubring _ tπ htord (fun _ h ↦ h)
      (unitMonomial_mem_symSubring y₀ k l'), milnorWittSpecialization_unitMonomial]
  | zero =>
    exact ⟨0, zero_mem _, zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨α, hα, hαV, e⟩ := ha
    obtain ⟨α', hα', hαV', e'⟩ := hb
    exact ⟨α + α', add_mem hα hα', add_mem hαV hαV', by rw [map_add, e, e']⟩
  | neg a _ ha =>
    obtain ⟨α, hα, hαV, e⟩ := ha
    exact ⟨-α, neg_mem hα, neg_mem hαV, by rw [map_neg, e]⟩

end Lifts

/-! ### Milnor K-theory -/

namespace ResidueTheory

/-- A theory that is the image of a theory with `Substitution`, by a surjection that commutes with
maps and residues, has `Substitution`. -/
theorem Substitution.of_surjective {T T' : ResidueTheory.{u}} (hS : T.Substitution)
    (f : ∀ (F : Type u) [Field F] (n : ℤ), T.obj F n →+ T'.obj F n)
    (hsurj : ∀ (F : Type u) [Field F] (n : ℤ), Function.Surjective (f F n))
    (hmap : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (n : ℤ) (x : T.obj F n),
      f E n (T.map φ n x) = T'.map φ n (f F n x))
    (hres : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
      {m n : ℤ} (h : m + 1 = n) (x : T.obj F n),
      f _ m (T.residue v t ht h x) = T'.residue v t ht h (f F n x)) :
    T'.Substitution := by
  intro F _ n α'
  obtain ⟨α, rfl⟩ := hsurj F n α'
  obtain ⟨E, hE⟩ := hS F n α
  refine ⟨E, fun K L _ _ φ ψ b ↦ ?_⟩
  obtain ⟨β, h1, h2⟩ := hE K L φ ψ b
  refine ⟨f K n β, fun y hy ↦ fun t ht ↦ ?_, fun q t ht hw m h ↦ ?_⟩
  · rw [← hres, h1 y hy t ht, map_zero]
  · rw [← hmap, ← hmap, ← hres, ← hres, h2 q t ht hw m h]

/-- A theory that is the image of a theory with `Lifts`, by a surjection that commutes with
residues, and whose kernel lifts residues, has `Lifts`. -/
theorem Lifts.of_surjective {T T' : ResidueTheory.{u}} (hL : T.Lifts)
    (f : ∀ (F : Type u) [Field F] (n : ℤ), T.obj F n →+ T'.obj F n)
    (hsurj : ∀ (F : Type u) [Field F] (n : ℤ), Function.Surjective (f F n))
    (hres : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
      {m n : ℤ} (h : m + 1 = n) (x : T.obj F n),
      f _ m (T.residue v t ht h x) = T'.residue v t ht h (f F n x))
    (hker : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
      {m n : ℤ} (h : m + 1 = n) (y : T.obj (ResidueField v.valuationSubring) m), f _ m y = 0 →
      ∃ x, f F n x = 0 ∧ T.residue v t ht h x = y) :
    T'.Lifts := by
  intro A F _ _ _ _ _ _ _ y₀ _ π hπ m n h β' hβ'
  obtain ⟨β, rfl⟩ := hsurj _ m β'
  obtain ⟨t, ht⟩ := (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).exists_ord_eq_one (y₀.ResidueField F)
  have ht' : (y₀.closedValuation F).ord (t : y₀.ResidueField F) = 1 := ht
  obtain ⟨x, hx, hxβ⟩ := hker (y₀.closedValuation F) t ht' (sub_add_cancel m 1)
    (T.residue (y₀.closedValuation F) t ht' (sub_add_cancel m 1) β)
    (by rw [hres]; exact (T'.mem_unramified_iff _ t ht' _).1 hβ')
  obtain ⟨α, hα, e⟩ := hL A F y₀ π hπ m n h (x := β - x)
    ((T.mem_unramified_iff _ t ht' _).2 (by rw [map_sub, hxβ, sub_self]))
  refine ⟨f F n α, ((T'.unramifiedTheory n).mem_unramifiedAway_iff y₀ _).2 fun y hy t ht ↦ ?_, ?_⟩
  · have := ((T.unramifiedTheory n).mem_unramifiedAway_iff y₀ _).1 hα y hy t ht
    rw [← hres, this, map_zero]
  · rw [← hres, e, map_sub, hx, sub_zero]

end ResidueTheory

/-- Milnor K-theory satisfies `Substitution`. -/
theorem milnorResidueTheory_substitution : (milnorResidueTheory.{u}).Substitution :=
  milnorWittResidueTheory_substitution.of_surjective (fun F _ n ↦ milnorWittToMilnorDegree F n)
    (fun F _ n ↦ milnorWittToMilnorDegree_surjective F n)
    (fun φ n x ↦ Subtype.ext (MilnorWittK.toMilnor_map φ (show MilnorWittK.degree _ n from x).val))
    (fun v t ht _ _ h x ↦
      Subtype.ext (toMilnor_morelResidue v t ht h (show MilnorWittK.degree _ _ from x).property))

/-- Milnor K-theory satisfies `Lifts`. -/
theorem milnorResidueTheory_lifts : (milnorResidueTheory.{u}).Lifts := by
  refine milnorWittResidueTheory_lifts.of_surjective (fun F _ n ↦ milnorWittToMilnorDegree F n)
    (fun F _ n ↦ milnorWittToMilnorDegree_surjective F n)
    (fun v t ht _ _ h x ↦
      Subtype.ext (toMilnor_morelResidue v t ht h (show MilnorWittK.degree _ _ from x).property)) ?_
  rintro F _ v t ht m n rfl ⟨y, hy⟩ h0
  obtain ⟨z, hz⟩ := MilnorWittK.toMilnor_eq_zero_iff.1 (congrArg Subtype.val h0)
  obtain ⟨z, hzm, rfl⟩ := MilnorWittK.exists_eq_eta_mul_of_mem_degree hy hz
  obtain ⟨x, hx, e⟩ := exists_morelResidue_eq v t ht ⟨z, hzm⟩
  have hd : MilnorWittK.eta F * x ∈ MilnorWittK.degree F (m + 1) := by
    have := MilnorWittK.mul_mem_degree (MilnorWittK.eta_mem_degree (R := F)) hx
    rwa [show (-1 : ℤ) + (m + 1 + 1) = m + 1 by ring] at this
  refine ⟨⟨_, hd⟩, Subtype.ext (MilnorWittK.toMilnor_eta_mul x), Subtype.ext ?_⟩
  exact (morelResidue_eta_mul v t ht x).trans (congrArg _ e)

end AtlasOfSpheres

end
