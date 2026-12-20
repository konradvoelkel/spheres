import AtlasOfSpheres.Theory.Morel.MorelDatum
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittSheaf
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittGrading
import TauCeti.RingTheory.MilnorK.TotalResidue

/-!
# Milnor–Witt and Milnor K-theory as data with residues

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The two instances of `ResidueTheory` (Morel, *`𝔸¹`-algebraic topology over a field*, §1.3 and
§2): all of (B0) to (B3), and the surjectivity of the residues.

* `milnorWittResidueTheory`. Its residue is `morelResidue`, the sign involution
  (`MilnorWittK.twist`) of `milnorWittResidue`: `milnorWittResidue` is the coefficient of `ξ` in
  `s(x) + ∂'(x) ξ`, while the formulas of Morel's Theorem 2.15 and Proposition 2.17 are those of
  the coefficient in `s(x) + ξ ∂(x)`, and `ξ a = twist a · ξ`. The two residues have the same
  kernel, so the unramified classes are those of `MilnorWittSheaf.lean`.
* `milnorResidueTheory`, with `⟨u⟩ = 1`. Its residue is `(-1)^m` times TauCeti's on
  `K^M_{m+1}`, for the same reason.
* In both, the unramified classes are those already defined
  (`milnorWittResidueTheory_mem_unramified_iff`, `milnorResidueTheory_mem_unramified_iff`), and
  the specialization `∂([π]α)` of an unramified class is the usual one
  (`coe_milnorWittResidueTheory_specialization`, `coe_milnorResidueTheory_specialization`).

## Generality

Both instances are `ResidueTheory`s on all fields of a universe `u`; the lemmas on
`milnorWittResidue` and on Milnor K-theory hold for every field `F` with a discrete valuation `v`
and an element `t` of order one.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: §1.3 and §2; Theorem 2.15 and Proposition
2.17. The page of each further result is not recorded here, so without a locator.
-/

universe u

open TauCeti

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-- Along an extension of valuations the ramification index is not negative. -/
theorem ord_algebraMap_nonneg_of_ord_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w] (t : Fˣ)
    (ht : v.ord (t : F) = 1) : 0 ≤ w.ord (algebraMap F E (t : F)) := by
  refine (Valuation.le_one_iff_zero_le_ord w ((_root_.map_ne_zero _).2 t.ne_zero)).1 ?_
  refine (Valuation.HasExtension.val_map_le_one_iff v w _).2 ?_
  exact (Valuation.le_one_iff_zero_le_ord v t.ne_zero).2 (ht ▸ zero_le_one)

/-! ### Milnor–Witt K-theory -/

namespace MilnorWittK

/-- The sign involution `twist` commutes with the maps of Milnor–Witt K-theory induced by ring
homomorphisms. -/
theorem twist_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : MilnorWittK R) :
    twist (map f x) = map f (twist x) := by
  refine RingHom.congr_fun (f := twist.comp (map f)) (g := (map f).comp twist)
    (ringHom_ext (fun a ↦ ?_) ?_) x
  · rw [RingHom.comp_apply, RingHom.comp_apply, map_sym, twist_sym, twist_sym, map_mul, map_eps,
      map_sym]
  · rw [RingHom.comp_apply, RingHom.comp_apply, map_eta, twist_eta, twist_eta, map_eta]

/-- `⟨(-1)ⁱ⟩ = ⟨-1⟩ⁱ`. -/
theorem form_neg_one_pow {R : Type*} [CommRing R] (i : ℕ) :
    form ((-1 : Rˣ) ^ i) = form (-1 : Rˣ) ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, form_one]
  | succ i ih => rw [pow_succ, pow_succ, form_mul, ih]

/-- `e_ε = ∑_{i < e} ⟨(-1)ⁱ⟩` (Morel's definition of `e_ε`). -/
theorem qInt_natCast_eq_sum {R : Type*} [CommRing R] (e : ℕ) :
    qInt R e = ∑ i ∈ Finset.range e, form (-1 : Rˣ) ^ i := by
  induction e with
  | zero => rw [Nat.cast_zero, qInt_zero, Finset.sum_range_zero]
  | succ e ih =>
    rw [geom_sum_succ, ← ih, Nat.cast_add, Nat.cast_one, qInt_add, qInt_one, mul_one, sub_mul,
      one_mul]
    abel

/-- A homomorphism that is surjective on the units is surjective in every degree. -/
theorem degreeMap_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective (Units.map (f : R →* S))) (n : ℤ) :
    Function.Surjective (degreeMap f n) := by
  rintro ⟨y, hy⟩
  suffices h : ∃ x ∈ degree R n, map f x = y by
    obtain ⟨x, hx, e⟩ := h
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨m, l, h, rfl⟩ := hy
    obtain ⟨l', hl'⟩ := List.map_surjective_iff.2 hf l
    refine ⟨eta R ^ m * (l'.map sym).prod,
      eta_pow_mul_prod_mem_degree m l' (by rw [← h, ← hl', List.length_map]), ?_⟩
    rw [map_mul, map_pow, map_eta, map_list_prod, List.map_map, ← hl', List.map_map]
    exact congrArg (fun L ↦ eta S ^ m * L.prod)
      (List.map_congr_left fun a _ ↦ map_sym f a)
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨-a, neg_mem ha, map_neg _ _⟩

end MilnorWittK

section MilnorWitt

open MilnorWittK

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)

/-- **Morel's residue** of Milnor–Witt K-theory, with `∂([π][u₂]⋯[uₙ]) = [ū₂]⋯[ūₙ]`
(Theorem 2.15): the sign involution of `milnorWittResidue`. -/
def morelResidue : MilnorWittK F →+ MilnorWittK (IsLocalRing.ResidueField v.valuationSubring) :=
  (twist : MilnorWittK _ →+* _).toAddMonoidHom.comp (milnorWittResidue v t ht)

/-- Morel's residue is the sign involution of `milnorWittResidue`. -/
theorem morelResidue_apply (x : MilnorWittK F) :
    morelResidue v t ht x = twist (milnorWittResidue v t ht x) :=
  rfl

/-- Morel's residue and `milnorWittResidue` have the same kernel. -/
theorem morelResidue_eq_zero_iff (x : MilnorWittK F) :
    morelResidue v t ht x = 0 ↔ milnorWittResidue v t ht x = 0 := by
  rw [morelResidue_apply]
  exact ⟨fun h ↦ by rw [← twist_twist (milnorWittResidue v t ht x), h, map_zero],
    fun h ↦ by rw [h, map_zero]⟩

/-- A unit of the valuation ring has order zero. -/
theorem ord_coe_units_valuationSubring (u : v.valuationSubringˣ) :
    v.ord ((u : v.valuationSubring) : F) = 0 :=
  v.ord_eq_zero_of_forall_le_one v.valuationSubring.subtype (fun x ↦ x.property) u

include ht in
/-- On classes from the valuation ring, Serre's map is the reduction. -/
theorem milnorWittTheta_map_subtype (x : MilnorWittK v.valuationSubring) :
    milnorWittTheta v t ht (MilnorWittK.map v.valuationSubring.subtype x) =
      SerreExt.C (MilnorWittK.map (IsLocalRing.residue v.valuationSubring) x) := by
  refine RingHom.congr_fun
    (f := (milnorWittTheta v t ht).comp (MilnorWittK.map v.valuationSubring.subtype))
    (g := SerreExt.C.comp (MilnorWittK.map (IsLocalRing.residue v.valuationSubring)))
    (MilnorWittK.ringHom_ext (fun u ↦ ?_) ?_) x
  · set a : Fˣ := Units.map (v.valuationSubring.subtype : v.valuationSubring →* F) u with ha
    have ha0 : v.ord (a : F) = 0 := ord_coe_units_valuationSubring v u
    have e : v.unitPartResidue t ht a =
        Units.map (IsLocalRing.residue v.valuationSubring : v.valuationSubring →* _) u := by
      refine Units.ext (v.coe_unitPartResidue_eq_residue t ht (x := (u : v.valuationSubring)) ?_)
      rw [Valuation.coe_unitPart, ha0, neg_zero, zpow_zero, mul_one]
      rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, map_sym, map_sym, ← ha,
      milnorWittTheta_sym_of_ord_eq_zero v t ht ha0, e]
  · rw [RingHom.comp_apply, RingHom.comp_apply, map_eta, map_eta, milnorWittTheta_eta]

/-- Serre's map on `⟨u⟩` for a unit `u`. -/
theorem milnorWittTheta_form_of_ord_eq_zero {u : Fˣ} (hu : v.ord (u : F) = 0) :
    milnorWittTheta v t ht (form u) = SerreExt.C (form (v.unitPartResidue t ht u)) := by
  rw [form, form, map_add, map_one, map_mul, milnorWittTheta_eta,
    milnorWittTheta_sym_of_ord_eq_zero v t ht hu, map_add, map_one, map_mul]

/-- `∂([u] x) = -⟨-1⟩ [ū] ∂(x)` for a unit `u` (Morel, Proposition 2.17). -/
theorem morelResidue_sym_mul_of_ord_eq_zero {u : Fˣ} (hu : v.ord (u : F) = 0)
    (x : MilnorWittK F) : morelResidue v t ht (sym u * x) =
      -(form (-1) * (sym (v.unitPartResidue t ht u) * morelResidue v t ht x)) := by
  rw [morelResidue_apply, morelResidue_apply, milnorWittResidue_apply, milnorWittResidue_apply,
    map_mul, milnorWittTheta_sym_of_ord_eq_zero v t ht hu, SerreExt.C_mul, map_mul, twist_sym, eps,
    neg_mul, neg_mul, mul_assoc]

/-- `∂(⟨u⟩ x) = ⟨ū⟩ ∂(x)` for a unit `u` (Morel, Proposition 2.17). -/
theorem morelResidue_form_mul_of_ord_eq_zero {u : Fˣ} (hu : v.ord (u : F) = 0)
    (x : MilnorWittK F) : morelResidue v t ht (form u * x) =
      form (v.unitPartResidue t ht u) * morelResidue v t ht x := by
  rw [morelResidue_apply, morelResidue_apply, milnorWittResidue_apply, milnorWittResidue_apply,
    map_mul, milnorWittTheta_form_of_ord_eq_zero v t ht hu, SerreExt.C_mul, map_mul, twist_form]

/-- **The residue along an extension of valuations** of ramification index `e` (Morel, Lemma 2.19):
`∂(x|E) = e_ε ⟨ū⟩ ∂(x)`, where `u` is the unit part of the uniformizer of `F` in `E`. -/
theorem morelResidue_map_algebraMap {E : Type*} [Field E] [Algebra F E] (w : Valuation E ℤᵐ⁰)
    [v.HasExtension w] (s : Eˣ) (hs : w.ord (s : E) = 1) (x : MilnorWittK F) :
    morelResidue w s hs (MilnorWittK.map (algebraMap F E) x) =
      qInt _ (w.ord (algebraMap F E (t : F))) *
        (form (w.unitPartResidue s hs (Units.map (algebraMap F E : F →* E) t)) *
          MilnorWittK.map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
            (IsLocalRing.ResidueField w.valuationSubring)) (morelResidue v t ht x)) := by
  rw [morelResidue_apply, morelResidue_apply, milnorWittResidue_map_algebraMap v w t ht s hs,
    milnorWittResidue_sym, map_mul, map_mul, twist_map, twist_qInt, twist_form]
  conv_rhs => rw [form_mul_comm, ← mul_assoc, qInt_mul_comm, mul_assoc]
  rfl

/-- Morel's residue is onto in every degree: `∂([π] x̃) = x̄`. -/
theorem exists_morelResidue_eq {m : ℤ}
    (y : degree (IsLocalRing.ResidueField v.valuationSubring) m) :
    ∃ x ∈ degree F (m + 1), morelResidue v t ht x = y := by
  obtain ⟨z, hz⟩ := degreeMap_surjective (IsLocalRing.residue v.valuationSubring)
    (IsLocalRing.surjective_units_map_of_local_ringHom _ IsLocalRing.residue_surjective
      inferInstance) m y
  refine ⟨sym t * MilnorWittK.map v.valuationSubring.subtype z, ?_, ?_⟩
  · rw [add_comm]
    exact mul_mem_degree (sym_mem_degree t) (map_mem_degree _ z.property)
  have hz' : MilnorWittK.map (IsLocalRing.residue v.valuationSubring) (z : MilnorWittK _) =
      (y : MilnorWittK _) := by rw [← coe_degreeMap, hz]
  have hres : milnorWittResidue v t ht (sym t * MilnorWittK.map v.valuationSubring.subtype z) =
      twist (y : MilnorWittK _) := by
    rw [milnorWittResidue_apply, map_mul, milnorWittTheta_sym_self,
      milnorWittTheta_map_subtype v t ht, hz', SerreExt.X_mul_C, serreDatum_σ,
      SerreExt.snd_mul]
    simp
  rw [morelResidue_apply, hres, twist_twist]

/-- The residue of a class vanishes outside a finite set of units. -/
theorem exists_finset_milnorWittResidue_eq_zero (x : MilnorWittK F) :
    ∃ S : Finset Fˣ, ∀ (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1),
      (∀ a ∈ S, v.ord (a : F) = 0) → milnorWittResidue v t ht x = 0 := by
  classical
  induction x using MilnorWittK.induction_on with
  | sym a =>
    refine ⟨{a}, fun v t ht h ↦ ?_⟩
    rw [milnorWittResidue_sym, h a (Finset.mem_singleton_self a), qInt_zero, zero_mul]
  | eta => exact ⟨∅, fun v t ht _ ↦ milnorWittResidue_eta v t ht⟩
  | int n =>
    refine ⟨∅, fun v t ht _ ↦ ?_⟩
    rw [milnorWittResidue_apply, map_intCast, ← map_intCast (SerreExt.C (D := serreDatum _)) n]
    rfl
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    refine ⟨S ∪ S', fun v t ht h ↦ ?_⟩
    rw [map_add, hS v t ht fun a ha ↦ h a (Finset.mem_union_left _ ha),
      hS' v t ht fun a ha ↦ h a (Finset.mem_union_right _ ha), add_zero]
  | mul x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    refine ⟨S ∪ S', fun v t ht h ↦ ?_⟩
    have h₁ := hS v t ht fun a ha ↦ h a (Finset.mem_union_left _ ha)
    have h₂ := hS' v t ht fun a ha ↦ h a (Finset.mem_union_right _ ha)
    rw [milnorWittResidue_apply] at h₁ h₂ ⊢
    rw [map_mul, SerreExt.snd_mul, h₁, h₂]
    simp

end MilnorWitt

open MilnorWittK in
/-- **Milnor–Witt K-theory as data with residues** (Morel, Theorem 2.15, Lemma 2.19 and
Proposition 2.17). -/
def milnorWittResidueTheory : ResidueTheory.{u} where
  obj F _ n := AddCommGrpCat.of (degree F n)
  map φ n := degreeMap φ n
  map_id _ _ n := degreeMap_id n
  map_comp g f n := degreeMap_comp g f n
  act {F _ n} a :=
    { toFun := fun x : degree F n ↦ (⟨form a * x, by
        simpa using mul_mem_degree (form_mem_degree a) x.property⟩ : degree F n)
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _) }
  act_one x := Subtype.ext (by
    change form 1 * _ = _
    rw [form_one, one_mul])
  act_mul a b x := Subtype.ext (by
    change form (a * b) * _ = form a * (form b * _)
    rw [form_mul, mul_assoc])
  act_mul_self a x := Subtype.ext (by
    change form (a * a) * _ = _
    rw [form_mul_self, one_mul])
  map_act φ n a x := Subtype.ext (by
    change MilnorWittK.map φ (form a * _) = form _ * MilnorWittK.map φ _
    rw [map_mul, map_form])
  bracket {F _ m n} h a :=
    { toFun := fun x : degree F m ↦ (⟨sym a * x, by
        rw [← h, add_comm]
        exact mul_mem_degree (sym_mem_degree a) x.property⟩ : degree F n)
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _) }
  map_bracket φ m n h a x := Subtype.ext (by
    change MilnorWittK.map φ (sym a * _) = sym _ * MilnorWittK.map φ _
    rw [map_mul, map_sym])
  residue {F _} v t ht {m n} h :=
    { toFun := fun x : degree F n ↦
        (⟨morelResidue v t ht x, by
          have e : m = n - 1 := by omega
          rw [e, morelResidue_apply]
          exact twist_mem_degree (milnorWittResidue_mem_degree v t ht x.property)⟩ :
          degree (IsLocalRing.ResidueField v.valuationSubring) m)
      map_zero' := Subtype.ext (map_zero (morelResidue v t ht))
      map_add' := fun _ _ ↦ Subtype.ext (map_add (morelResidue v t ht) _ _) }
  residue_surjective v t ht m n h y := by
    subst h
    obtain ⟨x, hx, e⟩ := exists_morelResidue_eq v t ht y
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  bracket_mul h a b x := Subtype.ext (by
    change sym (a * b) * _ = sym a * _ + form a * (sym b * _)
    rw [sym_mul_eq_add_form_mul, add_mul, mul_assoc])
  bracket_comm h₁ h₂ a b x := Subtype.ext (by
    change sym a * (sym b * _) = -(form (-1) * (sym b * (sym a * _)))
    rw [← mul_assoc, sym_mul_sym_comm, eps, neg_mul, neg_mul, mul_assoc, mul_assoc])
  finite_residue_ne_zero v t ht hfin m n h x := by
    obtain ⟨S, hS⟩ := exists_finset_milnorWittResidue_eq_zero (x : degree _ n).val
    refine (S.finite_toSet.biUnion fun a _ ↦ hfin a).subset fun i hi ↦ ?_
    by_contra hc
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at hc
    exact hi (Subtype.ext ((morelResidue_eq_zero_iff _ _ _ _).2 (hS _ _ (ht i) fun a ha ↦
      hc a ha)))
  residue_bracket v t ht _ _ _ _ _ a ha x :=
    Subtype.ext (morelResidue_sym_mul_of_ord_eq_zero v t ht ha _)
  residue_act v t ht _ _ _ a ha x :=
    Subtype.ext (morelResidue_form_mul_of_ord_eq_zero v t ht ha _)
  residue_map_algebraMap {F E} _ _ _ v w _ t ht s hs m n h x := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (ord_algebraMap_nonneg_of_ord_eq_one v w t ht)
    refine (morelResidue_map_algebraMap v t ht w s hs _).trans ?_
    rw [he, Int.toNat_natCast, qInt_natCast_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← form_neg_one_pow]
    rfl

/-- **The unramified classes are those of `MilnorWittSheaf.lean`.** -/
theorem milnorWittResidueTheory_mem_unramified_iff {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    {n : ℤ} (α : MilnorWittK.degree F n) :
    (show milnorWittResidueTheory.obj F n from α) ∈ milnorWittResidueTheory.unramified v n ↔
      α ∈ milnorWittUnramified v n := by
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  exact (Subtype.ext_iff.trans (morelResidue_eq_zero_iff v t ht _))

/-- **The specialization of an unramified class** `∂([π]α)` is `milnorWittSpecialization`. -/
theorem coe_milnorWittResidueTheory_specialization {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    (t : Fˣ) (ht : v.ord (t : F) = 1) {n : ℤ} (α : MilnorWittK.degree F n)
    (hα : α ∈ milnorWittUnramified v n) :
    Subtype.val (show MilnorWittK.degree (IsLocalRing.ResidueField v.valuationSubring) n from
      milnorWittResidueTheory.specialization v t ht n α) =
      milnorWittSpecialization v t ht α := by
  change morelResidue v t ht (MilnorWittK.sym t * (α : MilnorWittK F)) = _
  have h : milnorWittTheta v t ht (α : MilnorWittK F) =
      SerreExt.C (milnorWittSpecialization v t ht α) :=
    SerreExt.ext rfl (by rw [SerreExt.snd_C, ← milnorWittResidue_apply]; exact hα t ht)
  rw [morelResidue_apply, milnorWittResidue_apply, map_mul, milnorWittTheta_sym_self, h,
    SerreExt.X_mul_C, MilnorWittK.serreDatum_σ, SerreExt.snd_mul]
  simp [MilnorWittK.twist_twist]

/-! ### Milnor K-theory -/

section Milnor

open MilnorK

/-- `K^M_n(F)` for every integer `n`, as a subgroup of `K^M_*(F)`: zero in negative degrees. -/
def milnorDegree (F : Type*) [Field F] : ℤ → AddSubgroup (MilnorK F)
  | .ofNat m => (MilnorK.degree F m).toAddSubgroup
  | .negSucc _ => ⊥

variable {F : Type*} [Field F]

/-- The map `K^M_*(F) → K^M_*(E)` induced by a homomorphism of fields preserves the degree `n`. -/
theorem map_mem_milnorDegree {E : Type*} [Field E] (φ : F →+* E) {n : ℤ} {x : MilnorK F}
    (hx : x ∈ milnorDegree F n) : MilnorK.map φ x ∈ milnorDegree E n := by
  cases n with
  | ofNat m => exact MilnorK.map_mem_degree φ hx
  | negSucc m =>
    rw [(AddSubgroup.mem_bot.1 hx : x = 0), map_zero]
    exact zero_mem _

/-- Multiplying a class of degree `m` by the symbol `[a]` of a unit gives a class of degree
`m + 1`. -/
theorem ofUnit_mul_mem_milnorDegree (a : Fˣ) {m n : ℤ} (h : m + 1 = n) {x : MilnorK F}
    (hx : x ∈ milnorDegree F m) : ofUnit a * x ∈ milnorDegree F n := by
  cases m with
  | ofNat k =>
    subst h
    have := SetLike.mul_mem_graded (A := MilnorK.degree F) (ofUnit_mem_degree_one a) hx
    rw [add_comm] at this
    exact this
  | negSucc k =>
    rw [(AddSubgroup.mem_bot.1 hx : x = 0), mul_zero]
    exact zero_mem _

variable (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)

/-- For `m + 1 = n`, `(-1)^m` times the residue of a class of degree `n` has degree `m`. -/
theorem negOnePow_smul_milnorResidue_mem {m n : ℤ} (h : m + 1 = n) {x : MilnorK F}
    (hx : x ∈ milnorDegree F n) :
    (m.negOnePow : ℤ) • v.milnorResidue t ht x ∈
      milnorDegree (IsLocalRing.ResidueField v.valuationSubring) m := by
  cases m with
  | ofNat k =>
    subst h
    exact zsmul_mem (K := (milnorDegree _ (Int.ofNat k)))
      (v.milnorResidue_mem_degree t ht (n := k) hx) _
  | negSucc k =>
    have e : v.milnorResidue t ht x = 0 := by
      cases k with
      | zero =>
        obtain rfl : n = Int.ofNat 0 := by
          rw [← h]
          rfl
        exact v.milnorResidue_of_mem_degree_zero t ht hx
      | succ k =>
        obtain rfl : n = Int.negSucc k := by
          rw [← h]
          omega
        rw [(AddSubgroup.mem_bot.1 hx : x = 0), map_zero]
    rw [e, smul_zero]
    exact zero_mem _

/-- Morel's sign on the residue of Milnor K-theory is onto, as TauCeti's residue is. -/
theorem exists_negOnePow_smul_milnorResidue_eq {m : ℤ}
    {y : MilnorK (IsLocalRing.ResidueField v.valuationSubring)}
    (hy : y ∈ milnorDegree (IsLocalRing.ResidueField v.valuationSubring) m) :
    ∃ x ∈ milnorDegree F (m + 1), (m.negOnePow : ℤ) • v.milnorResidue t ht x = y := by
  cases m with
  | ofNat k =>
    obtain ⟨x, hx, e⟩ := v.milnorResidue_surjOn_degree t ht k hy
    refine ⟨((Int.ofNat k).negOnePow : ℤ) • x, zsmul_mem (K := milnorDegree F (Int.ofNat (k + 1)))
      hx _, ?_⟩
    rw [map_zsmul, e, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  | negSucc k =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero, smul_zero, (AddSubgroup.mem_bot.1 hy : y = 0)]

/-- `∂({u} x) = {ū} ∂x` for a unit `u`. -/
theorem milnorResidue_ofUnit_mul_of_ord_eq_zero {a : Fˣ} (ha : v.ord (a : F) = 0)
    (x : MilnorK F) : v.milnorResidue t ht (ofUnit a * x) =
      ofUnit (v.unitPartResidue t ht a) * v.milnorResidue t ht x := by
  rw [v.milnorResidue_apply, v.milnorResidue_apply, map_mul, v.serreMap_ofUnit, ha, zero_smul,
    add_zero, SerreAlgebra.snd_mul]
  simp

end Milnor

open MilnorK in
/-- **Milnor K-theory as data with residues**, with `⟨u⟩ = 1`. -/
def milnorResidueTheory : ResidueTheory.{u} where
  obj F _ n := AddCommGrpCat.of (milnorDegree F n)
  map φ n := AddCommGrpCat.Hom.hom (AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨MilnorK.map φ x, map_mem_milnorDegree φ x.property⟩
      map_zero' := Subtype.ext (map_zero (MilnorK.map φ))
      map_add' := fun _ _ ↦ Subtype.ext (map_add (MilnorK.map φ) _ _) })
  map_id F _ n := AddMonoidHom.ext fun x ↦ Subtype.ext (by
    change MilnorK.map (RingHom.id F) _ = _
    rw [MilnorK.map_id]
    rfl)
  map_comp g f n := AddMonoidHom.ext fun x ↦ Subtype.ext (by
    change MilnorK.map (g.comp f) _ = MilnorK.map g (MilnorK.map f _)
    rw [MilnorK.map_comp]
    rfl)
  act _ := AddMonoidHom.id _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mul_self _ _ := rfl
  map_act _ _ _ _ := rfl
  bracket {F _ m n} h a :=
    { toFun := fun x : milnorDegree F m ↦
        (⟨ofUnit a * x, ofUnit_mul_mem_milnorDegree a h x.property⟩ : milnorDegree F n)
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _) }
  map_bracket φ m n h a x := Subtype.ext (by
    change MilnorK.map φ (ofUnit a * _) = ofUnit _ * MilnorK.map φ _
    rw [map_mul, MilnorK.map_ofUnit])
  residue {F _} v t ht {m n} h :=
    { toFun := fun x : milnorDegree F n ↦
        (⟨(m.negOnePow : ℤ) • v.milnorResidue t ht x,
          negOnePow_smul_milnorResidue_mem v t ht h x.property⟩ :
          milnorDegree (IsLocalRing.ResidueField v.valuationSubring) m)
      map_zero' := Subtype.ext (by
        change (m.negOnePow : ℤ) • v.milnorResidue t ht 0 = 0
        rw [map_zero, smul_zero])
      map_add' := fun a b ↦ Subtype.ext (by
        change (m.negOnePow : ℤ) • v.milnorResidue t ht (a.val + b.val) =
          (m.negOnePow : ℤ) • v.milnorResidue t ht a.val +
            (m.negOnePow : ℤ) • v.milnorResidue t ht b.val
        rw [map_add, smul_add]) }
  residue_surjective v t ht m n h y := by
    subst h
    obtain ⟨x, hx, e⟩ := exists_negOnePow_smul_milnorResidue_eq v t ht y.property
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  bracket_mul h a b x := Subtype.ext (by
    change ofUnit (a * b) * _ = ofUnit a * _ + ofUnit b * _
    rw [ofUnit_mul, add_mul])
  bracket_comm h₁ h₂ a b x := Subtype.ext (by
    change ofUnit a * (ofUnit b * _) = -(ofUnit b * (ofUnit a * _))
    rw [← mul_assoc, ofUnit_mul_ofUnit_comm, neg_mul, mul_assoc])
  finite_residue_ne_zero v t ht hfin m n h x := by
    refine (MilnorK.finite_setOf_milnorResidue_ne_zero v t ht hfin
      (x : milnorDegree _ n).val).subset fun i hi ↦ ?_
    intro h0
    refine hi (Subtype.ext ?_)
    change (m.negOnePow : ℤ) • (v i).milnorResidue (t i) (ht i) _ = 0
    rw [h0, smul_zero]
  residue_bracket v t ht m n p h₁ h₂ a ha x := Subtype.ext (by
    change (n.negOnePow : ℤ) • v.milnorResidue t ht (ofUnit a * _) =
      -(ofUnit (v.unitPartResidue t ht a) *
        ((m.negOnePow : ℤ) • v.milnorResidue t ht _))
    rw [milnorResidue_ofUnit_mul_of_ord_eq_zero v t ht ha, mul_smul_comm,
      show n.negOnePow = -m.negOnePow by rw [← h₁, Int.negOnePow_succ], Units.val_neg,
      neg_smul])
  residue_act v t ht m n h a _ x := rfl
  residue_map_algebraMap {F E} _ _ _ v w _ t ht s hs m n h x := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (ord_algebraMap_nonneg_of_ord_eq_one v w t ht)
    rw [he, Int.toNat_natCast]
    change (m.negOnePow : ℤ) • w.milnorResidue s hs (MilnorK.map (algebraMap F E) _) =
      ∑ _i ∈ Finset.range e, MilnorK.map (algebraMap
        (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField w.valuationSubring))
          ((m.negOnePow : ℤ) • v.milnorResidue t ht _)
    rw [Finset.sum_const, Finset.card_range,
      v.milnorResidue_map_algebraMap w t ht s hs (e := (e : ℤ))
        (fun r ↦ he ▸ Valuation.ord_algebraMap_eq_mul_ord v w t ht r), map_zsmul, natCast_zsmul,
      smul_comm]

/-- **The unramified classes are those of `MilnorUnramified.lean`**, in the degrees `n ≥ 0`. -/
theorem milnorResidueTheory_mem_unramified_iff {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    {n : ℕ} (α : MilnorK.degree F n) :
    (show milnorResidueTheory.obj F n from
        (show milnorDegree F (n : ℤ) from ⟨α.val, α.property⟩)) ∈
      milnorResidueTheory.unramified v n ↔ α ∈ milnorUnramified v n := by
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  refine Subtype.ext_iff.trans ?_
  change (((n : ℤ) - 1).negOnePow : ℤ) • v.milnorResidue t ht (α : MilnorK F) = 0 ↔ _
  rw [← Units.smul_def]
  exact smul_eq_zero_iff_eq _

/-- **The specialization of an unramified class** `∂([π]α)` is TauCeti's `milnorSpecialization`. -/
theorem coe_milnorResidueTheory_specialization {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰)
    (t : Fˣ) (ht : v.ord (t : F) = 1) {n : ℕ} (α : MilnorK.degree F n)
    (hα : α ∈ milnorUnramified v n) :
    Subtype.val (show milnorDegree (IsLocalRing.ResidueField v.valuationSubring) (n : ℤ) from
      milnorResidueTheory.specialization v t ht n
        (show milnorDegree F (n : ℤ) from ⟨α.val, α.property⟩)) =
      v.milnorSpecialization t ht α := by
  change ((n : ℤ).negOnePow : ℤ) • v.milnorResidue t ht (MilnorK.ofUnit t * (α : MilnorK F)) = _
  have hsp := v.milnorSpecialization_mem_degree t ht α.property
  have h : v.serreMap t ht (α : MilnorK F) =
      SerreAlgebra.C (v.milnorSpecialization t ht α) := by
    rw [← v.C_milnorSpecialization_add_C_milnorResidue_mul_X t ht, hα t ht, map_zero, zero_mul,
      add_zero]
  have hX : v.serreMap t ht (MilnorK.ofUnit t) = SerreAlgebra.X := by
    rw [v.serreMap_ofUnit, Valuation.unitPartResidue_self, MilnorK.ofUnit_one, map_zero, zero_add,
      ht, one_smul]
  have hres : v.milnorResidue t ht (MilnorK.ofUnit t * (α : MilnorK F)) =
      (-1) ^ n * v.milnorSpecialization t ht α := by
    rw [v.milnorResidue_apply, map_mul, hX, h, SerreAlgebra.snd_mul]
    simp [MilnorK.involute_of_mem_degree hsp]
  rw [hres, Int.coe_negOnePow_natCast, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end AtlasOfSpheres

end
