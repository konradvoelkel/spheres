import AtlasOfSpheres.MorelSymbols
import AtlasOfSpheres.MorelB4Reduction
import AtlasOfSpheres.MilnorExactSequenceHA
import AtlasOfSpheres.MilnorWittExactSequence
import AtlasOfSpheres.MilnorWittB4

/-!
# The axiom (B5) for Milnor–Witt and Milnor K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Substitution and purity for the two K-theories (`MorelSymbols.lean`), and with them the axiom (B5)
for every ring of dimension two with enough models in power series rings
(`ResidueTheory.b5At_of_transversalModel`).
-/

universe u

open TauCeti Polynomial IsLocalRing

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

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

theorem ord_algebraMap_of_isUnit (y : HeightOnePoint A) {a : A} (ha : IsUnit a) :
    (y.valuation F).ord (algebraMap A F a) = 0 :=
  y.ord_algebraMap_eq_zero F fun h ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ha)

theorem ord_generator_of_ne {y y₀ : HeightOnePoint A} (hy : y ≠ y₀) {π : A}
    (hπ : y₀.asIdeal = Ideal.span {π}) : (y.valuation F).ord (algebraMap A F π) = 0 := by
  refine y.ord_algebraMap_eq_zero F fun h ↦ hy (HeightOnePoint.ext ?_)
  refine (y.eq_asIdeal_of_le y₀.asIdeal y₀.asIdeal_ne_bot ?_).symm
  rwa [hπ, Ideal.span_le, Set.singleton_subset_iff]

/-- A unit of the local ring of the closed point of the divisor comes from a unit of `A`. -/
theorem exists_isUnit_toResidueField [IsNoetherianRing A] (y₀ : HeightOnePoint A)
    [IsDiscreteValuationRing (A ⧸ y₀.asIdeal)] (u : (y₀.ResidueField F)ˣ)
    (hu : (y₀.closedValuation F).ord (u : y₀.ResidueField F) = 0) :
    ∃ a : A, IsUnit a ∧ y₀.toResidueField F a = u := by
  set yc := HeightOnePoint.closed (A ⧸ y₀.asIdeal) with hyc
  have h1 : yc.valuation (y₀.ResidueField F) (u : y₀.ResidueField F) = 1 := by
    change y₀.closedValuation F (u : y₀.ResidueField F) = 1
    rw [Valuation.valuation_eq_exp_neg_ord _ ((y₀.closedValuation F).ne_zero_iff.2 u.ne_zero),
      hu, neg_zero, WithZero.exp_zero]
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

include ht in
/-- On classes of units Serre's map is the specialization. -/
theorem milnorWittTheta_of_mem_unitRing {x : MilnorWittK K} (hx : x ∈ R₀) :
    milnorWittTheta v t ht x = SerreExt.C (milnorWittSpecialization v t ht x) := by
  suffices milnorWittTheta v t ht x ∈ (SerreExt.C (D := serreDatum
      (IsLocalRing.ResidueField v.valuationSubring))).range by
    obtain ⟨y, hy⟩ := this
    rw [milnorWittSpecialization_apply, ← hy]
    rfl
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨u, hu, rfl⟩
    · obtain rfl : x = eta K := hx
      exact ⟨eta _, (milnorWittTheta_eta v t ht).symm⟩
    · exact ⟨_, (milnorWittTheta_sym_of_ord_eq_zero v t ht hu).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

include ht in
theorem mem_splitRing_milnorWitt (x : MilnorWittK K) :
    x ∈ (milnorWittSymbolRing K).splitRing v t := by
  induction x using MilnorWittK.induction_on with
  | sym a => exact (milnorWittSymbolRing K).s_mem_splitRing v t ht a
  | eta =>
    exact ⟨eta K, (milnorWittSymbolRing K).c_mem v rfl, 0, zero_mem _, by rw [mul_zero, add_zero]⟩
  | int n => exact intCast_mem _ n
  | add x y hx hy => exact add_mem hx hy
  | mul x y hx hy => exact mul_mem hx hy

include ht in
/-- **Purity for Milnor–Witt K-theory**: a class with residue zero is a class of units. -/
theorem mem_unitRing_of_milnorWittResidue_eq_zero {x : MilnorWittK K}
    (hx : milnorWittResidue v t ht x = 0) : x ∈ R₀ := by
  set R := milnorWittSymbolRing K with hR
  set I := R.idealOfT v t with hI
  set q := I.ringCon.mk' with hq
  have hqI : ∀ a b : R.unitRing v, a - b ∈ I → q a = q b := fun a b h ↦
    (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff I a b).2 h)
  -- lifts of the units of the residue field
  have hsurj := IsLocalRing.surjective_units_map_of_local_ringHom
    (IsLocalRing.residue v.valuationSubring) IsLocalRing.residue_surjective inferInstance
  choose ℓ hℓ using hsurj
  set k : v.valuationSubringˣ → Kˣ := fun u ↦
    Units.map (v.valuationSubring.subtype : v.valuationSubring →* K) u with hk
  have hk0 : ∀ u, v.ord ((k u : Kˣ) : K) = 0 := ord_coe_units_valuationSubring v
  set S : v.valuationSubringˣ → R.unitRing v := fun u ↦ ⟨sym (k u), R.s_mem v (hk0 u)⟩ with hS
  -- symbols of units with the same residue agree modulo the ideal
  have key : ∀ u u' : v.valuationSubringˣ,
      IsLocalRing.residue v.valuationSubring u = IsLocalRing.residue _ (u' : v.valuationSubring) →
        q (S u) = q (S u') := by
    intro u u' h
    set w : Kˣ := k u' / k u with hw
    have hwv : v ((w : K) - 1) < 1 := by
      have h1 : ((u' : v.valuationSubring) - u) ∈ maximalIdeal v.valuationSubring := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← h, sub_self]
      rw [Valuation.mem_maximalIdeal_iff] at h1
      have h2 : v ((k u : Kˣ) : K) = 1 := by
        rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 (k u).ne_zero), hk0, neg_zero,
          WithZero.exp_zero]
      have e : (w : K) - 1 = (((u' : v.valuationSubring) - u : v.valuationSubring) : K) /
          (k u : K) := by
        rw [hw, Units.val_div_eq_div_val, div_sub_one (k u).ne_zero]
        rfl
      rw [e, map_div₀, h2, div_one]
      exact h1
    have hwo : v.ord (w : K) = 0 := by
      rw [hw, Units.val_div_eq_div_val, ord_div v (k u').ne_zero (k u).ne_zero, hk0, hk0,
        sub_zero]
    have hmem := R.s_mem_idealOfT v t ht w hwv hwo
    refine (hqI (S u') (S u) ?_).symm
    have e : S u' - S u = ⟨form (k u), R.f_mem_unitRing v (hk0 u)⟩ *
        ⟨sym w, R.s_mem v hwo⟩ := by
      refine Subtype.ext ?_
      change sym (k u') - sym (k u) = form (k u) * sym w
      have : k u' = k u * w := by rw [hw, mul_div_cancel]
      rw [this, sym_mul_eq_add_form_mul, add_sub_cancel_left]
    rw [e]
    exact I.mul_mem_left _ _ hmem
  set e : I.ringCon.Quotient := q ⟨eta K, R.c_mem v rfl⟩ with he
  set G : (IsLocalRing.ResidueField v.valuationSubring)ˣ → I.ringCon.Quotient :=
    fun a ↦ q (S (ℓ a)) with hG
  have hGu : ∀ (a : (IsLocalRing.ResidueField v.valuationSubring)ˣ) (u : v.valuationSubringˣ),
      IsLocalRing.residue v.valuationSubring u = a → G a = q (S u) := fun a u h ↦
    key _ _ ((congrArg Units.val (hℓ a)).trans h.symm)
  have hres : ∀ a, IsLocalRing.residue v.valuationSubring (ℓ a : v.valuationSubring) = a :=
    fun a ↦ congrArg Units.val (hℓ a)
  have h1 : ∀ a b : (IsLocalRing.ResidueField v.valuationSubring)ˣ,
      (a : IsLocalRing.ResidueField v.valuationSubring) + b = 1 → G a * G b = 0 := by
    intro a b hab
    have hb : IsLocalRing.residue v.valuationSubring (1 - (ℓ a : v.valuationSubring)) = b := by
      rw [map_sub, map_one, hres, ← hab, add_sub_cancel_left]
    have hbu : IsUnit (1 - (ℓ a : v.valuationSubring)) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hb ▸ b.ne_zero)
    rw [hGu b hbu.unit hb, hG]
    change q (S (ℓ a)) * q (S hbu.unit) = 0
    have h0 : S (ℓ a) * S hbu.unit = 0 := by
      refine Subtype.ext ?_
      change sym (k (ℓ a)) * sym (k hbu.unit) = 0
      refine sym_mul_sym_of_add_eq_one ?_
      change ((ℓ a : v.valuationSubring) : K) +
        ((1 - (ℓ a : v.valuationSubring) : v.valuationSubring) : K) = 1
      push_cast
      ring
    rw [← map_mul, h0, map_zero]
  have h2 : ∀ a b : (IsLocalRing.ResidueField v.valuationSubring)ˣ,
      G (a * b) = G a + G b + e * G a * G b := by
    intro a b
    rw [hGu (a * b) (ℓ a * ℓ b) (by rw [Units.val_mul, map_mul, hres, hres, Units.val_mul])]
    change q (S (ℓ a * ℓ b)) = q (S (ℓ a)) + q (S (ℓ b)) +
      q ⟨eta K, _⟩ * q (S (ℓ a)) * q (S (ℓ b))
    have h0 : S (ℓ a * ℓ b) = S (ℓ a) + S (ℓ b) +
        ⟨eta K, R.c_mem v rfl⟩ * S (ℓ a) * S (ℓ b) := by
      refine Subtype.ext ?_
      change sym (k (ℓ a * ℓ b)) = sym (k (ℓ a)) + sym (k (ℓ b)) +
        eta K * sym (k (ℓ a)) * sym (k (ℓ b))
      rw [show k (ℓ a * ℓ b) = k (ℓ a) * k (ℓ b) from map_mul _ _ _, sym_mul]
    rw [h0, map_add, map_add, map_mul, map_mul]
  have h3 : ∀ a, G a * e = e * G a := by
    intro a
    change q (S (ℓ a)) * q ⟨eta K, _⟩ = q ⟨eta K, _⟩ * q (S (ℓ a))
    rw [← map_mul, ← map_mul]
    exact congrArg q (Subtype.ext (sym_mul_eta _))
  have h4 : e * (e * G (-1) + 2) = 0 := by
    rw [hGu (-1) (-1) (by rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg,
      Units.val_one])]
    change q ⟨eta K, _⟩ * (q ⟨eta K, _⟩ * q (S (-1)) + 2) = 0
    have h0 : (⟨eta K, R.c_mem v rfl⟩ : R.unitRing v) *
        (⟨eta K, R.c_mem v rfl⟩ * S (-1) + 2) = 0 := by
      refine Subtype.ext ?_
      change eta K * (eta K * sym (k (-1)) + 2) = 0
      have : k (-1) = -1 := by
        refine Units.ext ?_
        change (((-1 : v.valuationSubringˣ) : v.valuationSubring) : K) = ((-1 : Kˣ) : K)
        simp
      rw [this, eta_mul_hyperbolic]
    rw [← map_ofNat q 2, ← map_mul, ← map_add, ← map_mul, h0, map_zero]
  set g : MilnorWittK (IsLocalRing.ResidueField v.valuationSubring) →+* I.ringCon.Quotient :=
    MilnorWittK.lift G e h1 h2 h3 h4 with hg
  -- `g` inverts the specialization modulo the ideal
  have hgs : ∀ (y : MilnorWittK K) (hy : y ∈ R.unitRing v),
      g (milnorWittSpecialization v t ht y) = q ⟨y, hy⟩ := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨u, hu, rfl⟩
      · obtain rfl : y = eta K := hy
        rw [milnorWittSpecialization_apply, milnorWittTheta_eta]
        exact lift_eta ..
      · have hu1 : v (u : K) = 1 := by
          rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 u.ne_zero), hu, neg_zero,
            WithZero.exp_zero]
        set x₀ : v.valuationSubring := ⟨u, hu1.le⟩ with hx₀
        have hx₀u : IsUnit x₀ := by
          refine IsUnit.of_mul_eq_one (⟨(u : K)⁻¹, ?_⟩ : v.valuationSubring)
            (Subtype.ext (mul_inv_cancel₀ u.ne_zero))
          change v (u : K)⁻¹ ≤ 1
          rw [map_inv₀, hu1, inv_one]
        have e1 : (v.unitPartResidue t ht u : IsLocalRing.ResidueField v.valuationSubring) =
            IsLocalRing.residue v.valuationSubring x₀ := by
          refine v.coe_unitPartResidue_eq_residue t ht (x := x₀) ?_
          rw [Valuation.coe_unitPart, hu, neg_zero, zpow_zero, mul_one]
        have e2 : milnorWittSpecialization v t ht (sym u) =
            sym (v.unitPartResidue t ht u) := by
          rw [milnorWittSpecialization_apply, milnorWittTheta_sym_of_ord_eq_zero v t ht hu]
          rfl
        change g (milnorWittSpecialization v t ht (sym u)) = _
        rw [e2, hg, lift_sym, hGu _ hx₀u.unit e1.symm]
        exact congrArg q (Subtype.ext (congrArg sym (Units.ext rfl)))
    | zero =>
      rw [map_zero, map_zero]
      exact (map_zero q).symm
    | one =>
      rw [map_one, map_one]
      exact (map_one q).symm
    | add a b ha hb iha ihb =>
      rw [map_add, map_add, iha, ihb, ← map_add]
      rfl
    | neg a ha ih =>
      rw [map_neg, map_neg, ih, ← map_neg]
      rfl
    | mul a b ha hb iha ihb =>
      rw [map_mul, map_mul, iha, ihb, ← map_mul]
      rfl
  obtain ⟨r₀, h₀, r₁, h₁, rfl⟩ := mem_splitRing_milnorWitt v t ht x
  change r₀ + sym t * r₁ ∈ R.unitRing v
  have hθ : milnorWittTheta v t ht (r₀ + sym t * r₁) =
      SerreExt.C (milnorWittSpecialization v t ht r₀) +
        SerreExt.X * SerreExt.C (milnorWittSpecialization v t ht r₁) := by
    rw [map_add, map_mul, milnorWittTheta_sym_self, milnorWittTheta_of_mem_unitRing v t ht h₀,
      milnorWittTheta_of_mem_unitRing v t ht h₁]
  have hs : milnorWittSpecialization v t ht r₁ = 0 := by
    have h : milnorWittResidue v t ht (r₀ + sym t * r₁) =
        twist (milnorWittSpecialization v t ht r₁) := by
      rw [milnorWittResidue_apply, hθ, SerreExt.X_mul_C, serreDatum_σ, SerreExt.snd_add,
        SerreExt.snd_mul]
      simp
    have h' := congrArg twist (h.symm.trans hx)
    rwa [twist_twist, map_zero] at h'
  have hmem : (⟨r₁, h₁⟩ : R.unitRing v) ∈ I := by
    have h := hgs r₁ h₁
    rw [hs, map_zero] at h
    have h' : q ⟨r₁, h₁⟩ = q 0 := by rw [← h, map_zero]
    have h'' := (TwoSidedIdeal.rel_iff I _ _).1 ((RingCon.eq _).1 h')
    rwa [sub_zero] at h''
  have h := (R.mem_idealOfT v t _).1 hmem 1 1
  simp only [OneMemClass.coe_one, one_mul, mul_one] at h
  exact add_mem h₀ h

/-- The monomials `η^k [u₁] ⋯ [u_r]` of degree `m` whose entries are units for `v`. -/
def unitMonomials (m : ℤ) : Set (MilnorWittK K) :=
  {x | ∃ (k : ℕ) (l : List Kˣ), (∀ a ∈ l, v.ord (a : K) = 0) ∧ (l.length : ℤ) - k = m ∧
    x = eta K ^ k * (l.map sym).prod}

theorem unitMonomials_subset_degree (m : ℤ) : unitMonomials v m ⊆ degree K m := by
  rintro _ ⟨k, l, -, h, rfl⟩
  exact eta_pow_mul_prod_mem_degree k l h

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
    · have hmem : MilnorWittK.eta K ^ k * ((l.map b).map MilnorWittK.sym).prod ∈
          (milnorWittSymbolRing K).unitRing y := by
        refine mul_mem (pow_mem ((milnorWittSymbolRing K).c_mem y rfl) _)
          (list_prod_mem fun z hz ↦ ?_)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        exact (milnorWittSymbolRing K).s_mem y (hy a (List.mem_toFinset.2 ha))
      rw [milnorWittResidue_apply, milnorWittTheta_of_mem_unitRing y t ht hmem]
      rfl
    · have hsym : ∀ a ∈ l, milnorWittTheta q t ht (MilnorWittK.map φ (MilnorWittK.sym a)) =
          milnorWittTheta q t ht (MilnorWittK.map ψ (MilnorWittK.sym (b a))) := by
        intro a ha
        set x : Lˣ := Units.map (φ : F →* L) a with hx
        set y : Lˣ := Units.map (ψ : K →* L) (b a) with hy
        set w : Lˣ := x / y with hw'
        have hwv : q ((w : L) - 1) < 1 := by
          rw [hw', Units.val_div_eq_div_val]
          exact hw a (List.mem_toFinset.2 ha)
        have hw1 : q (w : L) = 1 := by
          have := q.map_one_add_of_lt hwv
          rwa [add_sub_cancel] at this
        have hwo : q.ord (w : L) = 0 := by
          rw [Valuation.ord_def, hw1, WithZero.log_one, neg_zero]
        have hwr : q.unitPartResidue t ht w = 1 := by
          refine Units.ext ?_
          rw [q.coe_unitPartResidue_eq_residue t ht (x := ⟨w, hw1.le⟩)
            (by rw [Valuation.coe_unitPart, hwo, neg_zero, zpow_zero, mul_one]), Units.val_one,
            ← sub_eq_zero, ← map_one (IsLocalRing.residue q.valuationSubring), ← map_sub,
            IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
          exact hwv
        have h0 : milnorWittTheta q t ht (MilnorWittK.sym w) = 0 := by
          rw [milnorWittTheta_sym_of_ord_eq_zero q t ht hwo, hwr, MilnorWittK.sym_one, map_zero]
        have e : x = y * w := by rw [hw', mul_div_cancel]
        rw [MilnorWittK.map_sym, MilnorWittK.map_sym, ← hx, ← hy, e, MilnorWittK.sym_mul,
          map_add, map_add, map_mul, h0, mul_zero, add_zero, add_zero]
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
theorem unitPartResidue_of_isUnit {A F : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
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

theorem exists_list_units_toResidueField {A F : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [Field F] [Algebra A F] [IsFractionRing A F] (y₀ : HeightOnePoint A)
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
    (show MilnorWittK.degree (y₀.ResidueField F) m from β).1
  have hbm : b ∈ MilnorWittK.degree (y₀.ResidueField F) m :=
    (show MilnorWittK.degree (y₀.ResidueField F) m from β).2
  have h0 : milnorWittResidue (y₀.closedValuation F) tc htc' b = 0 := by
    have e' := congrArg Subtype.val (hβ tc htc')
    exact (morelResidue_eq_zero_iff _ _ _ _).1 e'
  have hcl := mem_closure_unitMonomials (y₀.closedValuation F) tc htc' hbm h0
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
    obtain ⟨l', hl'⟩ := exists_list_units_toResidueField y₀ l hl
    set g : Aˣ →* Fˣ := Units.map (algebraMap A F : A →* F) with hg
    set X : MilnorWittK F := MilnorWittK.twist
      (MilnorWittK.eta F ^ k * ((l'.map g).map MilnorWittK.sym).prod) with hX
    have hXdeg : X ∈ MilnorWittK.degree F m := by
      refine MilnorWittK.twist_mem_degree (MilnorWittK.eta_pow_mul_prod_mem_degree k _ ?_)
      rw [← hdeg, ← hl', List.length_map, List.length_map]
    have hα : X * MilnorWittK.sym tπ ∈ MilnorWittK.degree F n := by
      have := MilnorWittK.mul_mem_degree hXdeg (MilnorWittK.sym_mem_degree tπ)
      rwa [h] at this
    have hXunit : ∀ y : Valuation F ℤᵐ⁰, (∀ a : Aˣ, y.ord (g a : F) = 0) →
        X ∈ (milnorWittSymbolRing F).unitRing y := by
      intro y hy
      have e : X = MilnorWittK.eta F ^ k *
          ((l'.map g).map fun a ↦ MilnorWittK.eps F * MilnorWittK.sym a).prod := by
        rw [hX, map_mul, map_pow, map_list_prod, MilnorWittK.twist_eta, List.map_map]
        exact congrArg (fun z ↦ _ ^ k * List.prod z)
          (List.map_congr_left fun a _ ↦ MilnorWittK.twist_sym a)
      rw [e]
      refine mul_mem (pow_mem ((milnorWittSymbolRing F).c_mem y rfl) _)
        (list_prod_mem fun w hw ↦ ?_)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
      exact mul_mem ((milnorWittSymbolRing F).e_mem_unitRing y)
        ((milnorWittSymbolRing F).s_mem y (hy a))
    have hg0 : ∀ (y : HeightOnePoint A) (a : Aˣ), (y.valuation F).ord (g a : F) = 0 :=
      fun y a ↦ ord_algebraMap_of_isUnit y a.isUnit
    refine ⟨X * MilnorWittK.sym tπ, hα,
      ((milnorWittResidueTheory.unramifiedTheory n).mem_unramifiedAway_iff y₀ _).2 fun y hy t ht ↦
          ?_, ?_⟩
    · have hmem : X * MilnorWittK.sym tπ ∈ (milnorWittSymbolRing F).unitRing (y.valuation F) :=
        mul_mem (hXunit _ (hg0 y))
          ((milnorWittSymbolRing F).s_mem _ (ord_generator_of_ne hy hπ))
      refine Subtype.ext ((morelResidue_eq_zero_iff _ _ _ _).2 ?_)
      change milnorWittResidue (y.valuation F) t ht (X * MilnorWittK.sym tπ) = 0
      rw [milnorWittResidue_apply,
        milnorWittTheta_of_mem_unitRing (y.valuation F) t ht hmem]
      rfl
    · have hθ : ∀ a : Aˣ, milnorWittTheta (y₀.valuation F) tπ htord
          (MilnorWittK.sym (g a)) = SerreExt.C (MilnorWittK.sym
            (Units.map (y₀.toResidueField F : A →* y₀.ResidueField F) a)) := fun a ↦ by
        rw [milnorWittTheta_sym_of_ord_eq_zero _ _ _ (hg0 y₀ a), hg,
          unitPartResidue_of_isUnit]
      have hspec : milnorWittSpecialization (y₀.valuation F) tπ htord X =
          MilnorWittK.twist (MilnorWittK.eta _ ^ k * (l.map MilnorWittK.sym).prod) := by
        have hu := hXunit _ (hg0 y₀)
        have key : milnorWittTheta (y₀.valuation F) tπ htord X =
            SerreExt.C (MilnorWittK.twist
              (MilnorWittK.eta _ ^ k * (l.map MilnorWittK.sym).prod)) := by
          have heps : milnorWittTheta (y₀.valuation F) tπ htord
              (MilnorWittK.eps F) = SerreExt.C (MilnorWittK.eps _) := by
            rw [MilnorWittK.eps, MilnorWittK.eps, MilnorWittK.form, MilnorWittK.form, map_neg,
              map_add, map_one, map_mul, milnorWittTheta_eta,
              milnorWittTheta_sym_of_ord_eq_zero _ _ _
                (SymbolRing.ord_neg_one _), map_neg, map_add, map_one, map_mul]
            have : (y₀.valuation F).unitPartResidue tπ htord (-1) = -1 := by
              have := unitPartResidue_of_isUnit (F := F) y₀ tπ htord (-1 : Aˣ)
              have e1 : Units.map (algebraMap A F : A →* F) (-1) = -1 :=
                Units.ext (by simp)
              have e2 : Units.map (y₀.toResidueField F : A →* y₀.ResidueField F) (-1) = -1 :=
                Units.ext (by simp)
              rwa [e1, e2] at this
            rw [this]
          rw [hX, map_mul (MilnorWittK.twist (R := F)), map_pow, map_list_prod,
            MilnorWittK.twist_eta, map_mul (MilnorWittK.twist (R := y₀.ResidueField F)), map_pow,
            map_list_prod, MilnorWittK.twist_eta, map_mul, map_pow, map_list_prod,
            milnorWittTheta_eta, map_mul SerreExt.C, map_pow, map_list_prod, ← hl']
          simp only [List.map_map]
          refine congrArg (fun z ↦ _ ^ k * List.prod z) (List.map_congr_left fun a _ ↦ ?_)
          simp only [Function.comp_apply, MilnorWittK.twist_sym, map_mul, heps, hθ]
        rw [milnorWittSpecialization_apply, key]
        rfl
      have hres : milnorWittResidue (y₀.valuation F) tπ htord
          (X * MilnorWittK.sym tπ) =
            milnorWittSpecialization (y₀.valuation F) tπ htord X := by
        rw [milnorWittResidue_apply, map_mul, milnorWittTheta_sym_self,
          milnorWittTheta_of_mem_unitRing _ _ _ (hXunit _ (hg0 y₀)), SerreExt.snd_mul]
        simp
      rw [morelResidue_apply, hres, hspec, MilnorWittK.twist_twist]
  | zero =>
    exact ⟨0, zero_mem _, zero_mem _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨α, hα, hαV, e⟩ := ha
    obtain ⟨α', hα', hαV', e'⟩ := hb
    exact ⟨α + α', add_mem hα hα', add_mem hαV hαV', by rw [map_add, e, e']⟩
  | neg a _ ha =>
    obtain ⟨α, hα, hαV, e⟩ := ha
    exact ⟨-α, neg_mem hα, neg_mem hαV, by rw [map_neg, e]⟩

/-! ### Milnor K-theory -/

section Milnor

open MilnorK

variable (K : Type u) [Field K]

/-- The symbols of Milnor K-theory: the forms are `1`. -/
def milnorSymbolRing : SymbolRing K (MilnorK K) where
  s := ofUnit
  f _ := 1
  e := -1
  c := ∅
  c_central _ hx := hx.elim
  e_central y := by rw [neg_one_mul, mul_neg_one]
  f_central _ y := by rw [one_mul, mul_one]
  s_mul a b := by rw [one_mul, ofUnit_mul]
  s_comm a b := by rw [neg_one_mul, ofUnit_mul_ofUnit_comm]
  s_self a := by
    conv_lhs => arg 2; rw [← ofUnit_neg_one_add_ofUnit_neg a]
    rw [mul_add, ofUnit_mul_ofUnit_neg_self, add_zero]
  s_steinberg _ _ h := ofUnit_mul_ofUnit_of_add_eq_one h
  f_mul _ _ := (one_mul _).symm
  f_sq _ := rfl
  f_mem _ := one_mem _
  e_mem := neg_mem (one_mem _)

variable {K}

/-- `{a} ↦ {a} X`, which separates the degrees. -/
def milnorDegreeSeries : MilnorK K →+* Polynomial (MilnorK K) :=
  MilnorK.lift
    { toFun := fun a ↦ Polynomial.C (ofUnit a.toMul) * Polynomial.X
      map_zero' := by rw [toMul_zero, ofUnit_one, map_zero, zero_mul]
      map_add' := fun a b ↦ by rw [toMul_add, ofUnit_mul, map_add, add_mul] }
    fun a b h ↦ by
      change Polynomial.C (ofUnit a) * Polynomial.X * (Polynomial.C (ofUnit b) * Polynomial.X) = 0
      rw [mul_assoc, ← mul_assoc Polynomial.X, Polynomial.X_mul_C, mul_assoc, ← mul_assoc,
        ← map_mul, ofUnit_mul_ofUnit_of_add_eq_one h, map_zero, zero_mul]

theorem milnorDegreeSeries_symbol (l : List Kˣ) :
    milnorDegreeSeries (symbol l) = Polynomial.C (symbol l) * Polynomial.X ^ l.length := by
  induction l with
  | nil => rw [symbol_nil, map_one, map_one, List.length_nil, pow_zero, mul_one]
  | cons a l ih =>
    have h : milnorDegreeSeries (ofUnit a) = Polynomial.C (ofUnit a) * Polynomial.X := by
      rw [milnorDegreeSeries, lift_ofUnit]
      rfl
    rw [symbol_cons, map_mul, h, ih, List.length_cons, pow_succ', map_mul, mul_assoc,
      ← mul_assoc Polynomial.X, Polynomial.X_mul_C, mul_assoc, mul_assoc]

variable (v : Valuation K ℤᵐ⁰)

/-- The symbols of length `k` in units of the valuation ring. -/
def unitSymbols (k : ℕ) : Set (MilnorK K) :=
  {x | ∃ l : List Kˣ, (∀ a ∈ l, v.ord (a : K) = 0) ∧ l.length = k ∧ x = symbol l}

theorem unitSymbols_subset_degree (k : ℕ) : unitSymbols v k ⊆ MilnorK.degree K k := by
  rintro _ ⟨l, -, rfl, rfl⟩
  exact symbol_mem_degree l

local notation "R₀" => SymbolRing.unitRing (milnorSymbolRing K) v

theorem mem_closure_iUnion_unitSymbols {x : MilnorK K} (hx : x ∈ R₀) :
    x ∈ AddSubgroup.closure (⋃ k, unitSymbols v k) := by
  have hmon : ∀ l : List Kˣ, (∀ a ∈ l, v.ord (a : K) = 0) →
      symbol l ∈ AddSubgroup.closure (⋃ k, unitSymbols v k) := fun l hl ↦
    AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨_, l, hl, rfl, rfl⟩)
  have hmul : ∀ a ∈ AddSubgroup.closure (⋃ k, unitSymbols v k),
      ∀ b ∈ AddSubgroup.closure (⋃ k, unitSymbols v k),
      a * b ∈ AddSubgroup.closure (⋃ k, unitSymbols v k) := by
    intro a ha b hb
    induction ha, hb using AddSubgroup.closure_induction₂ with
    | mem a b ha hb =>
      obtain ⟨_, l, hl, -, rfl⟩ := Set.mem_iUnion.1 ha
      obtain ⟨_, l', hl', -, rfl⟩ := Set.mem_iUnion.1 hb
      have e : symbol l * symbol l' = symbol (l ++ l') := by
        simp only [symbol, List.map_append, List.prod_append]
      rw [e]
      exact hmon _ fun c hc ↦ (List.mem_append.1 hc).elim (hl c) (hl' c)
    | zero_left b _ => rw [zero_mul]; exact zero_mem _
    | zero_right a _ => rw [mul_zero]; exact zero_mem _
    | add_left a b c _ _ _ h h' => rw [add_mul]; exact add_mem h h'
    | add_right a b c _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | neg_left a b _ _ h => rw [neg_mul]; exact neg_mem h
    | neg_right a b _ _ h => rw [mul_neg]; exact neg_mem h
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨u, hu, rfl⟩
    · exact hx.elim
    · change ofUnit u ∈ AddSubgroup.closure (⋃ k, unitSymbols v k)
      rw [← symbol_singleton]
      exact hmon [u] (by simpa using hu)
  | zero => exact zero_mem _
  | one => simpa using hmon [] (by simp)
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
  | mul x y _ _ hx hy => exact hmul x hx y hy

theorem coeff_milnorDegreeSeries {k : ℕ} {x : MilnorK K} (hx : x ∈ MilnorK.degree K k) :
    (milnorDegreeSeries x).coeff k = x := by
  change x ∈ Submodule.span ℤ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    rw [milnorDegreeSeries_symbol, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  | zero => rw [map_zero, Polynomial.coeff_zero]
  | add a b _ _ ha hb => rw [map_add, Polynomial.coeff_add, ha, hb]
  | smul n a _ ha => rw [map_zsmul, Polynomial.coeff_smul, ha]

theorem mem_closure_unitSymbols_of_mem_unitRing {k : ℕ} {x : MilnorK K}
    (hk : x ∈ MilnorK.degree K k) (hx : x ∈ R₀) :
    x ∈ AddSubgroup.closure (unitSymbols v k) := by
  have key : ∀ y ∈ AddSubgroup.closure (⋃ j, unitSymbols v j),
      (milnorDegreeSeries y).coeff k ∈ AddSubgroup.closure (unitSymbols v k) := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, l, hl, hlen, rfl⟩ := Set.mem_iUnion.1 hy
      rw [milnorDegreeSeries_symbol, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact AddSubgroup.subset_closure ⟨l, hl, h.symm, rfl⟩
      · exact zero_mem _
    | zero => rw [map_zero, Polynomial.coeff_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, Polynomial.coeff_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg, Polynomial.coeff_neg]; exact neg_mem ha
  have h := key x (mem_closure_iUnion_unitSymbols v hx)
  rwa [coeff_milnorDegreeSeries hk] at h

variable (t : Kˣ) (ht : v.ord (t : K) = 1)

include ht in
/-- On classes of units Serre's map is the specialization. -/
theorem serreMap_of_mem_unitRing {x : MilnorK K} (hx : x ∈ R₀) :
    v.serreMap t ht x = SerreAlgebra.C (v.milnorSpecialization t ht x) := by
  suffices v.serreMap t ht x ∈
      (SerreAlgebra.C (k := IsLocalRing.ResidueField v.valuationSubring)).range by
    obtain ⟨y, hy⟩ := this
    rw [v.milnorSpecialization_apply, ← hy, SerreAlgebra.fst_C]
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨u, hu, rfl⟩
    · exact hx.elim
    · refine ⟨ofUnit (v.unitPartResidue t ht u), ?_⟩
      change _ = v.serreMap t ht (ofUnit u)
      rw [v.serreMap_ofUnit, hu, zero_smul, add_zero]
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

include ht in
/-- **Purity for Milnor K-theory**: a class with residue zero is a class of units. -/
theorem mem_unitRing_of_milnorResidue_eq_zero {k : ℕ} {x : MilnorK K}
    (hk : x ∈ MilnorK.degree K k) (hx : v.milnorResidue t ht x = 0) : x ∈ R₀ := by
  set R := milnorSymbolRing K with hR
  set I := R.idealOfT v t with hI
  set q := I.ringCon.mk' with hq
  have hsurj := IsLocalRing.surjective_units_map_of_local_ringHom
    (IsLocalRing.residue v.valuationSubring) IsLocalRing.residue_surjective inferInstance
  choose ℓ hℓ using hsurj
  set c : v.valuationSubringˣ → Kˣ := fun u ↦
    Units.map (v.valuationSubring.subtype : v.valuationSubring →* K) u with hc
  have hc0 : ∀ u, v.ord ((c u : Kˣ) : K) = 0 := ord_coe_units_valuationSubring v
  set S : v.valuationSubringˣ → R.unitRing v := fun u ↦ ⟨ofUnit (c u), R.s_mem v (hc0 u)⟩ with hS
  have hres : ∀ a, IsLocalRing.residue v.valuationSubring (ℓ a : v.valuationSubring) = a :=
    fun a ↦ congrArg Units.val (hℓ a)
  have key : ∀ u u' : v.valuationSubringˣ,
      IsLocalRing.residue v.valuationSubring u = IsLocalRing.residue _ (u' : v.valuationSubring) →
        q (S u) = q (S u') := by
    intro u u' h
    set w : Kˣ := c u' / c u with hw
    have hwv : v ((w : K) - 1) < 1 := by
      have h1 : ((u' : v.valuationSubring) - u) ∈ maximalIdeal v.valuationSubring := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← h, sub_self]
      rw [Valuation.mem_maximalIdeal_iff] at h1
      have h2 : v ((c u : Kˣ) : K) = 1 := by
        rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 (c u).ne_zero), hc0, neg_zero,
          WithZero.exp_zero]
      have e : (w : K) - 1 = (((u' : v.valuationSubring) - u : v.valuationSubring) : K) /
          (c u : K) := by
        rw [hw, Units.val_div_eq_div_val, div_sub_one (c u).ne_zero]
        rfl
      rw [e, map_div₀, h2, div_one]
      exact h1
    have hwo : v.ord (w : K) = 0 := by
      rw [hw, Units.val_div_eq_div_val, ord_div v (c u').ne_zero (c u).ne_zero, hc0, hc0,
        sub_zero]
    have hmem := R.s_mem_idealOfT v t ht w hwv hwo
    have e : S u' - S u = ⟨ofUnit w, R.s_mem v hwo⟩ := by
      refine Subtype.ext ?_
      change ofUnit (c u') - ofUnit (c u) = ofUnit w
      have : c u' = c u * w := by rw [hw, mul_div_cancel]
      rw [this, ofUnit_mul, add_sub_cancel_left]
    refine ((RingCon.eq _).2 ((TwoSidedIdeal.rel_iff I _ _).2 ?_)).symm
    rw [e]
    exact hmem
  have hGu : ∀ (a : (IsLocalRing.ResidueField v.valuationSubring)ˣ) (u : v.valuationSubringˣ),
      IsLocalRing.residue v.valuationSubring u = a → q (S (ℓ a)) = q (S u) := fun a u h ↦
    key _ _ ((hres a).trans h.symm)
  have hmul : ∀ a b : (IsLocalRing.ResidueField v.valuationSubring)ˣ,
      q (S (ℓ (a * b))) = q (S (ℓ a)) + q (S (ℓ b)) := by
    intro a b
    rw [hGu (a * b) (ℓ a * ℓ b) (by rw [Units.val_mul, map_mul, hres, hres, Units.val_mul]),
      ← map_add]
    refine congrArg q (Subtype.ext ?_)
    change ofUnit (c (ℓ a * ℓ b)) = ofUnit (c (ℓ a)) + ofUnit (c (ℓ b))
    rw [show c (ℓ a * ℓ b) = c (ℓ a) * c (ℓ b) from map_mul _ _ _, ofUnit_mul]
  set G : Additive (IsLocalRing.ResidueField v.valuationSubring)ˣ →+ I.ringCon.Quotient :=
    AddMonoidHom.mk' (fun a ↦ q (S (ℓ a.toMul))) fun a b ↦ hmul a.toMul b.toMul with hG
  have h1 : ∀ a b : (IsLocalRing.ResidueField v.valuationSubring)ˣ,
      (a : IsLocalRing.ResidueField v.valuationSubring) + b = 1 →
        G (.ofMul a) * G (.ofMul b) = 0 := by
    intro a b hab
    have hb : IsLocalRing.residue v.valuationSubring (1 - (ℓ a : v.valuationSubring)) = b := by
      rw [map_sub, map_one, hres, ← hab, add_sub_cancel_left]
    have hbu : IsUnit (1 - (ℓ a : v.valuationSubring)) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hb ▸ b.ne_zero)
    change q (S (ℓ a)) * q (S (ℓ b)) = 0
    rw [hGu b hbu.unit hb]
    have h0 : S (ℓ a) * S hbu.unit = 0 := by
      refine Subtype.ext ?_
      change ofUnit (c (ℓ a)) * ofUnit (c hbu.unit) = 0
      refine ofUnit_mul_ofUnit_of_add_eq_one ?_
      change ((ℓ a : v.valuationSubring) : K) +
        ((1 - (ℓ a : v.valuationSubring) : v.valuationSubring) : K) = 1
      push_cast
      ring
    rw [← map_mul, h0, map_zero]
  set g : MilnorK (IsLocalRing.ResidueField v.valuationSubring) →+* I.ringCon.Quotient :=
    MilnorK.lift G h1 with hg
  have hgs : ∀ (y : MilnorK K) (hy : y ∈ R.unitRing v),
      g (v.milnorSpecialization t ht y) = q ⟨y, hy⟩ := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨u, hu, rfl⟩
      · exact hy.elim
      · have hu1 : v (u : K) = 1 := by
          rw [Valuation.valuation_eq_exp_neg_ord v (v.ne_zero_iff.2 u.ne_zero), hu, neg_zero,
            WithZero.exp_zero]
        set x₀ : v.valuationSubring := ⟨u, hu1.le⟩ with hx₀
        have hx₀u : IsUnit x₀ := by
          refine IsUnit.of_mul_eq_one (⟨(u : K)⁻¹, ?_⟩ : v.valuationSubring)
            (Subtype.ext (mul_inv_cancel₀ u.ne_zero))
          change v (u : K)⁻¹ ≤ 1
          rw [map_inv₀, hu1, inv_one]
        have e1 : (v.unitPartResidue t ht u : IsLocalRing.ResidueField v.valuationSubring) =
            IsLocalRing.residue v.valuationSubring x₀ := by
          refine v.coe_unitPartResidue_eq_residue t ht (x := x₀) ?_
          rw [Valuation.coe_unitPart, hu, neg_zero, zpow_zero, mul_one]
        have e2 : v.milnorSpecialization t ht (ofUnit u) =
            ofUnit (v.unitPartResidue t ht u) := by
          rw [v.milnorSpecialization_apply, v.serreMap_ofUnit, hu, zero_smul, add_zero,
            SerreAlgebra.fst_C]
        change g (v.milnorSpecialization t ht (ofUnit u)) = _
        rw [e2, hg, lift_ofUnit]
        change q (S (ℓ (v.unitPartResidue t ht u))) = _
        rw [hGu _ hx₀u.unit e1.symm]
        exact congrArg q (Subtype.ext (congrArg ofUnit (Units.ext rfl)))
    | zero =>
      rw [map_zero, map_zero]
      exact (map_zero q).symm
    | one =>
      rw [map_one, map_one]
      exact (map_one q).symm
    | add a b ha hb iha ihb =>
      rw [map_add, map_add, iha, ihb, ← map_add]
      rfl
    | neg a ha ih =>
      rw [map_neg, map_neg, ih, ← map_neg]
      rfl
    | mul a b ha hb iha ihb =>
      rw [map_mul, map_mul, iha, ihb, ← map_mul]
      rfl
  have hsplit : ∀ y ∈ MilnorK.degree K k, y ∈ R.splitRing v t := by
    intro y hy
    change y ∈ Submodule.span ℤ _ at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, -, rfl⟩ := hy
      refine list_prod_mem fun z hz ↦ ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
      exact R.s_mem_splitRing v t ht a
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul n a _ ha => exact zsmul_mem ha n
  obtain ⟨r₀, h₀, r₁, h₁, rfl⟩ := hsplit x hk
  change r₀ + ofUnit t * r₁ ∈ R.unitRing v
  have hs : v.milnorSpecialization t ht r₁ = 0 := by
    have h : v.milnorResidue t ht (r₀ + ofUnit t * r₁) =
        involute (v.milnorSpecialization t ht r₁) := by
      rw [v.milnorResidue_apply, map_add, map_mul, serreMap_of_mem_unitRing v t ht h₀,
        serreMap_of_mem_unitRing v t ht h₁, v.serreMap_ofUnit, ht, one_smul,
        v.unitPartResidue_self, ofUnit_one, map_zero, zero_add, SerreAlgebra.X_mul_C,
        SerreAlgebra.snd_add, SerreAlgebra.snd_mul]
      simp
    have h' := congrArg involute (h.symm.trans hx)
    rwa [involute_involute, map_zero] at h'
  have hmem : (⟨r₁, h₁⟩ : R.unitRing v) ∈ I := by
    have h := hgs r₁ h₁
    rw [hs, map_zero] at h
    have h' : q ⟨r₁, h₁⟩ = q 0 := by rw [← h, map_zero]
    have h'' := (TwoSidedIdeal.rel_iff I _ _).1 ((RingCon.eq _).1 h')
    rwa [sub_zero] at h''
  have h := (R.mem_idealOfT v t _).1 hmem 1 1
  simp only [OneMemClass.coe_one, one_mul, mul_one] at h
  exact add_mem h₀ h

include ht in
/-- **Purity in degree `k`**. -/
theorem mem_closure_unitSymbols {k : ℕ} {x : MilnorK K} (hk : x ∈ MilnorK.degree K k)
    (hx : v.milnorResidue t ht x = 0) : x ∈ AddSubgroup.closure (unitSymbols v k) :=
  mem_closure_unitSymbols_of_mem_unitRing v hk
    (mem_unitRing_of_milnorResidue_eq_zero v t ht hk hx)

end Milnor

open MilnorK in
/-- **Substitution of the entries** for Milnor K-theory. -/
theorem milnorResidueTheory_substitution : (milnorResidueTheory.{u}).Substitution := by
  intro F _ n α
  classical
  obtain ⟨γ, hγ⟩ := (show milnorDegree F n from α)
  suffices ∃ E : Finset Fˣ, ∀ (K L : Type u) [Field K] [Field L] (φ : F →+* L) (ψ : K →+* L)
      (b : Fˣ → Kˣ), ∃ β ∈ milnorDegree K n,
      (∀ y : Valuation K ℤᵐ⁰, (∀ a ∈ E, y.ord (b a : K) = 0) →
        ∀ (t : Kˣ) (ht : y.ord (t : K) = 1), y.milnorResidue t ht β = 0) ∧
      ∀ (q : Valuation L ℤᵐ⁰) (t : Lˣ) (ht : q.ord (t : L) = 1),
        (∀ a ∈ E, q (φ (a : F) / ψ (b a : K) - 1) < 1) →
          q.serreMap t ht (MilnorK.map φ γ) = q.serreMap t ht (MilnorK.map ψ β) by
    obtain ⟨E, hE⟩ := this
    refine ⟨E, fun K L _ _ φ ψ b ↦ ?_⟩
    obtain ⟨β, hβ, h1, h2⟩ := hE K L φ ψ b
    refine ⟨(⟨β, hβ⟩ : milnorDegree K n), fun y hy t ht ↦ ?_, fun q t ht hw m h ↦ ?_⟩
    · refine Subtype.ext ?_
      change (_ : ℤ) • y.milnorResidue t ht β = 0
      rw [h1 y hy t ht, smul_zero]
    · refine Subtype.ext ?_
      change (m.negOnePow : ℤ) • q.milnorResidue t ht (MilnorK.map φ γ) =
        (m.negOnePow : ℤ) • q.milnorResidue t ht (MilnorK.map ψ β)
      rw [q.milnorResidue_apply, q.milnorResidue_apply, h2 q t ht hw]
  cases n with
  | negSucc k =>
    have h0 : γ = 0 := (AddSubgroup.mem_bot (G := MilnorK F)).1 hγ
    refine ⟨∅, fun K L _ _ φ ψ b ↦ ⟨0, zero_mem _, ?_, ?_⟩⟩
    · intro y _ t ht
      simp only [y.milnorResidue_apply, map_zero]
      rfl
    · intro q t ht _
      simp only [h0, map_zero]
  | ofNat k =>
    change γ ∈ Submodule.span ℤ _ at hγ
    change ∃ E : Finset Fˣ, ∀ (K L : Type u) [Field K] [Field L] (φ : F →+* L) (ψ : K →+* L)
      (b : Fˣ → Kˣ), ∃ β ∈ MilnorK.degree K k, _
    induction hγ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      refine ⟨l.toFinset, fun K L _ _ φ ψ b ↦ ?_⟩
      refine ⟨symbol (l.map b), ?_, fun y hy t ht ↦ ?_, fun q t ht hw ↦ ?_⟩
      · have := symbol_mem_degree (l.map b)
        rwa [List.length_map, hl] at this
      · refine y.milnorResidue_symbol_of_forall_ord_eq_zero t ht fun c hc ↦ ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        exact hy a (List.mem_toFinset.2 ha)
      · have hsym : ∀ a ∈ l, q.serreMap t ht (MilnorK.map φ (ofUnit a)) =
            q.serreMap t ht (MilnorK.map ψ (ofUnit (b a))) := by
          intro a ha
          set x : Lˣ := Units.map (φ : F →* L) a with hx
          set y : Lˣ := Units.map (ψ : K →* L) (b a) with hy
          set w : Lˣ := x / y with hw'
          have hwv : q ((w : L) - 1) < 1 := by
            rw [hw', Units.val_div_eq_div_val]
            exact hw a (List.mem_toFinset.2 ha)
          have hw1 : q (w : L) = 1 := by
            have := q.map_one_add_of_lt hwv
            rwa [add_sub_cancel] at this
          have hwo : q.ord (w : L) = 0 := by
            rw [Valuation.ord_def, hw1, WithZero.log_one, neg_zero]
          have hwr : q.unitPartResidue t ht w = 1 := by
            refine Units.ext ?_
            rw [q.coe_unitPartResidue_eq_residue t ht (x := ⟨w, hw1.le⟩)
              (by rw [Valuation.coe_unitPart, hwo, neg_zero, zpow_zero, mul_one]), Units.val_one,
              ← sub_eq_zero, ← map_one (IsLocalRing.residue q.valuationSubring), ← map_sub,
              IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
            exact hwv
          have h0 : q.serreMap t ht (ofUnit w) = 0 := by
            rw [q.serreMap_ofUnit, hwo, zero_smul, add_zero, hwr, ofUnit_one, map_zero]
          have e : x = y * w := by rw [hw', mul_div_cancel]
          rw [MilnorK.map_ofUnit, MilnorK.map_ofUnit, ← hx, ← hy, e, ofUnit_mul, map_add, h0,
            add_zero]
        simp only [MilnorK.map_symbol, symbol, List.map_map, map_list_prod]
        refine congrArg List.prod (List.map_congr_left fun a ha ↦ ?_)
        have h := hsym a ha
        rwa [MilnorK.map_ofUnit, MilnorK.map_ofUnit] at h
    | zero =>
      exact ⟨∅, fun K L _ _ φ ψ b ↦ ⟨0, zero_mem _, fun y _ t ht ↦ by
        rw [y.milnorResidue_apply, map_zero]; rfl, fun q t ht _ ↦ by simp only [map_zero]⟩⟩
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
    | smul z x _ hx =>
      obtain ⟨E, hE⟩ := hx
      refine ⟨E, fun K L _ _ φ ψ b ↦ ?_⟩
      obtain ⟨β, hβ, h1, h2⟩ := hE K L φ ψ b
      refine ⟨z • β, zsmul_mem hβ z, fun v hv t ht ↦ by rw [map_zsmul, h1 v hv t ht, smul_zero],
        fun q t ht hw ↦ by rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, h2 q t ht hw]⟩

open MilnorK in
/-- **Lifting of unramified classes** for Milnor K-theory: `{π}` times a lift. -/
theorem milnorResidueTheory_lifts : (milnorResidueTheory.{u}).Lifts := by
  intro A F _ _ _ _ _ _ _ y₀ _ π hπ m n h β hβ
  set tπ : Fˣ := y₀.unit F π hπ with htπ
  have htord := y₀.ord_unit F π hπ
  obtain ⟨tc, htc⟩ := (HeightOnePoint.closed (A ⧸ y₀.asIdeal)).exists_ord_eq_one
    (y₀.ResidueField F)
  have htc' : (y₀.closedValuation F).ord (tc : y₀.ResidueField F) = 1 := htc
  let b : MilnorK (y₀.ResidueField F) := (show milnorDegree (y₀.ResidueField F) m from β).1
  have hbm : b ∈ milnorDegree (y₀.ResidueField F) m :=
    (show milnorDegree (y₀.ResidueField F) m from β).2
  have h0 : (y₀.closedValuation F).milnorResidue tc htc' b = 0 := by
    have e : (_ : ℤ) • (y₀.closedValuation F).milnorResidue tc htc' b = 0 :=
      congrArg Subtype.val (hβ tc htc')
    rwa [← Units.smul_def, smul_eq_zero_iff_eq] at e
  suffices ∃ α : MilnorK F, ∃ hα : α ∈ milnorDegree F n,
      (show milnorResidueTheory.obj F n from ⟨α, hα⟩) ∈
          (milnorResidueTheory.unramifiedTheory n).unramifiedAway F y₀ ∧
        (m.negOnePow : ℤ) • (y₀.valuation F).milnorResidue tπ htord α = b by
    obtain ⟨α, hα, hαV, e⟩ := this
    exact ⟨_, hαV, Subtype.ext e⟩
  cases m with
  | negSucc k =>
    refine ⟨0, zero_mem _, zero_mem _, ?_⟩
    rw [map_zero, smul_zero, (AddSubgroup.mem_bot.1 hbm : b = 0)]
  | ofNat k =>
    obtain rfl : n = Int.ofNat (k + 1) := h.symm
    have hcl := mem_closure_unitSymbols (y₀.closedValuation F) tc htc' (k := k) hbm h0
    suffices ∀ z ∈ AddSubgroup.closure (unitSymbols (y₀.closedValuation F) k),
        ∃ α : MilnorK F, ∃ hα : α ∈ MilnorK.degree F (k + 1),
          (show milnorResidueTheory.obj F (Int.ofNat (k + 1)) from ⟨α, hα⟩) ∈
              (milnorResidueTheory.unramifiedTheory (Int.ofNat (k + 1))).unramifiedAway F y₀ ∧
            ((Int.ofNat k).negOnePow : ℤ) •
              (y₀.valuation F).milnorResidue tπ htord α = z from this b hcl
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨l, hl, hlen, rfl⟩ := hz
      obtain ⟨l', hl'⟩ := exists_list_units_toResidueField y₀ l hl
      set g : Aˣ →* Fˣ := Units.map (algebraMap A F : A →* F) with hg
      set X : MilnorK F := symbol (l'.map g) with hX
      have hXdeg : X ∈ MilnorK.degree F k := by
        have := symbol_mem_degree (l'.map g)
        rwa [List.length_map, ← List.length_map (f := Units.map
          (y₀.toResidueField F : A →* y₀.ResidueField F)), hl', hlen] at this
      have hα : ofUnit tπ * X ∈ MilnorK.degree F (k + 1) :=
        ofUnit_mul_mem_milnorDegree tπ (m := Int.ofNat k) (n := Int.ofNat (k + 1)) rfl hXdeg
      have hg0 : ∀ (y : HeightOnePoint A) (a : Aˣ), (y.valuation F).ord (g a : F) = 0 :=
        fun y a ↦ ord_algebraMap_of_isUnit y a.isUnit
      have hXunit : ∀ y : Valuation F ℤᵐ⁰, (∀ a : Aˣ, y.ord (g a : F) = 0) →
          X ∈ (milnorSymbolRing F).unitRing y := by
        intro y hy
        refine list_prod_mem fun w hw ↦ ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
        exact (milnorSymbolRing F).s_mem y (hy a)
      refine ⟨_, hα, ((milnorResidueTheory.unramifiedTheory _).mem_unramifiedAway_iff y₀ _).2
        fun y hy t ht ↦ ?_, ?_⟩
      · have hmem : ofUnit tπ * X ∈ (milnorSymbolRing F).unitRing (y.valuation F) :=
          mul_mem ((milnorSymbolRing F).s_mem _ (ord_generator_of_ne hy hπ))
            (hXunit _ (hg0 y))
        refine Subtype.ext ?_
        change (_ : ℤ) • (y.valuation F).milnorResidue t ht (ofUnit tπ * X) = 0
        rw [(y.valuation F).milnorResidue_apply,
          serreMap_of_mem_unitRing (y.valuation F) t ht hmem, SerreAlgebra.snd_C, smul_zero]
      · have hspec : (y₀.valuation F).milnorSpecialization tπ htord X = symbol l := by
          rw [(y₀.valuation F).milnorSpecialization_apply, hX,
            (y₀.valuation F).serreMap_symbol_of_forall_ord_eq_zero tπ htord (fun c hc ↦ by
              obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
              exact hg0 y₀ a), SerreAlgebra.fst_C, ← hl', List.map_map]
          refine congrArg symbol (List.map_congr_left fun a _ ↦ ?_)
          exact unitPartResidue_of_isUnit y₀ tπ htord a
        have hres : (y₀.valuation F).milnorResidue tπ htord (ofUnit tπ * X) =
            involute (symbol l) := by
          rw [(y₀.valuation F).milnorResidue_apply, map_mul,
            serreMap_of_mem_unitRing _ _ _ (hXunit _ (hg0 y₀)), hspec,
            (y₀.valuation F).serreMap_ofUnit, htord, one_smul,
            (y₀.valuation F).unitPartResidue_self, ofUnit_one, map_zero, zero_add,
            SerreAlgebra.X_mul_C, SerreAlgebra.snd_mul]
          simp
        have hl : symbol l ∈ MilnorK.degree (y₀.ResidueField F) k := by
          have := symbol_mem_degree l
          rwa [hlen] at this
        have hsign : (-1 : MilnorK (y₀.ResidueField F)) ^ k =
            (((Int.ofNat k).negOnePow : ℤ) : MilnorK (y₀.ResidueField F)) := by
          rw [show (Int.ofNat k) = (k : ℤ) from rfl, Int.coe_negOnePow_natCast]
          push_cast
          rfl
        change ((Int.ofNat k).negOnePow : ℤ) •
          (y₀.valuation F).milnorResidue tπ htord (ofUnit tπ * X) = symbol l
        rw [hres, involute_of_mem_degree hl, hsign, ← zsmul_eq_mul, smul_smul,
          ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    | zero =>
      exact ⟨0, zero_mem _, zero_mem _, by rw [map_zero, smul_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨α, hα, hαV, e⟩ := ha
      obtain ⟨α', hα', hαV', e'⟩ := hb
      exact ⟨α + α', add_mem hα hα', add_mem hαV hαV', by rw [map_add, smul_add, e, e']⟩
    | neg a _ ha =>
      obtain ⟨α, hα, hαV, e⟩ := ha
      exact ⟨-α, neg_mem hα, neg_mem hαV, by rw [map_neg, smul_neg, e]⟩

end AtlasOfSpheres

end
