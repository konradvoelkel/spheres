import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittExactSequence
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittToMilnor

/-!
# Morel's axiom (HA) for Milnor K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`milnorResidueTheory.HA`: the data with residues of Milnor K-theory satisfy Morel's axiom (HA)
(*`𝔸¹`-algebraic topology over a field*, manuscript, p. 49). It is obtained from Milnor–Witt
K-theory (`milnorWittResidueTheory.HA`, Morel's Theorem 2.24), of which Milnor K-theory is the
quotient by `η`.

* `ResidueTheory.HA.of_surjective`: (HA) passes along a surjective morphism of theories whose
  kernel is the image of an operator of degree `-1` that commutes with the residues.
* `milnorWittToMilnorDegree`, `toMilnor_morelResidue`: the morphism `K^{MW}_n → K^M_n` for every
  integer `n`, and that it commutes with the residues.

Milnor's exact sequence for `F(T)` with TauCeti's residues, the heart of a direct proof for Milnor
K-theory, is in TauCeti (`TauCeti/RingTheory/MilnorK/BassTate.lean`).
-/

universe u

open TauCeti AtlasOfSpheres.MilnorWittK

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-- **(HA) passes to the quotient by an operator** `e` of degree `-1` that commutes with the
residues: `f` is a surjective morphism of theories with kernel the image of `e`. -/
theorem ResidueTheory.HA.of_surjective {T T' : ResidueTheory.{u}} (hHA : T.HA)
    (f : ∀ (F : Type u) [Field F] (n : ℤ), T.obj F n →+ T'.obj F n)
    (hsurj : ∀ (F : Type u) [Field F] (n : ℤ), Function.Surjective (f F n))
    (hmap : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (n : ℤ) (x : T.obj F n),
      f E n (T.map φ n x) = T'.map φ n (f F n x))
    (hbr : ∀ {F : Type u} [Field F] {m n : ℤ} (h : m + 1 = n) (a : Fˣ) (x : T.obj F m),
      f F n (T.bracket h a x) = T'.bracket h a (f F m x))
    (hres : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
      {m n : ℤ} (h : m + 1 = n) (x : T.obj F n),
      f _ m (T.residue v t ht h x) = T'.residue v t ht h (f F n x))
    (e : ∀ (F : Type u) [Field F] {m n : ℤ}, m + 1 = n → (T.obj F n →+ T.obj F m))
    (hker : ∀ (F : Type u) [Field F] {m n : ℤ} (h : m + 1 = n) (x : T.obj F m),
      f F m x = 0 ↔ ∃ y, x = e F h y)
    (he : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)
      {m n p : ℤ} (h : m + 1 = n) (h' : n + 1 = p) (x : T.obj F p),
      T.residue v t ht h (e F h' x) = e _ h (T.residue v t ht h' x)) : T'.HA := by
  have h2 : ∀ (F : Type u) [Field F] {m n : ℤ} (h : m + 1 = n) (α : T'.obj F m),
      T'.residue (tAdic F) (tUnit F) (ord_tAdic_X F) h
        (T'.bracket h (tUnit F) (T'.map RatFunc.C m α)) =
      T'.map (constantResidue (tAdic F) tAdic_C_le_one) m α := by
    intro F _ m n h α
    obtain ⟨a, rfl⟩ := hsurj F m α
    rw [← hmap, ← hmap, ← hHA.residue_bracket_X F h a, hres, hbr]
  refine ⟨fun F _ m n h x hx ↦ ?_, fun F _ m n h y hy ↦ ?_, h2⟩
  · classical
    obtain ⟨x, rfl⟩ := hsurj _ n x
    choose y hy using fun P : MonicIrreducible F ↦
      (hker _ h _).1 ((hres P.valuation P.unit P.ord_unit h x).trans (hx P))
    obtain ⟨z, hz⟩ := hHA.surjective F (rfl : n + 1 = n + 1)
      (fun P ↦ if T.residue P.valuation P.unit P.ord_unit h x = 0 then 0 else y P)
      ((T.finite_residue_ne_zero (fun P : MonicIrreducible F ↦ P.valuation) (fun P ↦ P.unit)
        (fun P ↦ P.ord_unit) MonicIrreducible.finite_setOf_ord_ne_zero h x).subset
          fun P hP h0 ↦ hP (ite_eq_left h0))
    obtain ⟨c, hc⟩ := hHA.exact F h (x - e _ rfl z) fun P ↦ by
      rw [map_sub, he, hz, sub_eq_zero]
      split_ifs with h0
      · rw [h0, map_zero]
      · exact hy P
    refine ⟨f F n c, ?_⟩
    rw [← hmap, hc, map_sub, (hker _ rfl _).2 ⟨z, rfl⟩, sub_zero]
  · classical
    choose y' hy' using fun P : MonicIrreducible F ↦ hsurj _ m (y P)
    obtain ⟨x, hx⟩ := hHA.surjective F h
      (fun P ↦ if y P = 0 then 0 else y' P) (hy.subset fun P hP h0 ↦ hP (ite_eq_left h0))
    refine ⟨f _ n x, fun P ↦ ?_⟩
    rw [← hres, hx]
    split_ifs with h0
    · rw [h0, map_zero]
    · exact hy' P

/-! ### From Milnor–Witt to Milnor K-theory -/

/-- The residue commutes with the multiplication by `η`. -/
theorem morelResidue_eta_mul {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) (x : MilnorWittK F) :
    morelResidue v t ht (eta F * x) = eta _ * morelResidue v t ht x := by
  rw [morelResidue_apply, morelResidue_apply, milnorWittResidue_apply, milnorWittResidue_apply,
    map_mul, milnorWittTheta_eta, SerreExt.C_mul, map_mul, twist_eta]

/-- `K^{MW}_n → K^M_n`, for every integer `n`. -/
def milnorWittToMilnorDegree (F : Type u) [Field F] (n : ℤ) :
    MilnorWittK.degree F n →+ milnorDegree F n where
  toFun x := ⟨MilnorWittK.toMilnor F x, by
    cases n with
    | ofNat k => exact MilnorWittK.toMilnor_mem_degree x.2
    | negSucc k =>
      exact (MilnorWittK.toMilnor_eq_zero_of_mem_degree (Int.negSucc_lt_zero k) x.2) ▸
        zero_mem _⟩
  map_zero' := Subtype.ext (map_zero (MilnorWittK.toMilnor F))
  map_add' _ _ := Subtype.ext (map_add (MilnorWittK.toMilnor F) _ _)

theorem milnorWittToMilnorDegree_surjective (F : Type u) [Field F] (n : ℤ) :
    Function.Surjective (milnorWittToMilnorDegree F n) := by
  rintro ⟨y, hy⟩
  cases n with
  | ofNat k =>
    obtain ⟨x, hx, e⟩ := MilnorWittK.exists_toMilnor_eq_of_mem_degree hy
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  | negSucc k =>
    exact ⟨0, Subtype.ext ((map_zero (MilnorWittK.toMilnor F)).trans
      ((AddSubgroup.mem_bot.1 hy).symm))⟩

/-- The morphism `K^{MW}_* → K^M_*` commutes with the residues of the two theories. -/
theorem toMilnor_morelResidue {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ)
    (ht : v.ord (t : F) = 1) {m n : ℤ} (h : m + 1 = n) {x : MilnorWittK F}
    (hx : x ∈ MilnorWittK.degree F n) :
    MilnorWittK.toMilnor _ (morelResidue v t ht x) =
      (m.negOnePow : ℤ) • v.milnorResidue t ht (MilnorWittK.toMilnor F x) := by
  rw [morelResidue_apply, MilnorWittK.toMilnor_twist, toMilnor_milnorWittResidue]
  have hmem : MilnorWittK.toMilnor F x ∈ milnorDegree F n :=
    (milnorWittToMilnorDegree F n ⟨x, hx⟩).2
  have key := negOnePow_smul_milnorResidue_mem v t ht h hmem
  set y := v.milnorResidue t ht (MilnorWittK.toMilnor F x) with hy
  have hsq : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have e : y = (m.negOnePow : ℤ) • ((m.negOnePow : ℤ) • y) := by rw [smul_smul, hsq, one_smul]
  cases m with
  | ofNat k =>
    have hk : y ∈ MilnorK.degree (IsLocalRing.ResidueField v.valuationSubring) k := by
      rw [e]
      exact zsmul_mem (K := (milnorDegree _ (Int.ofNat k))) key _
    rw [MilnorK.involute_of_mem_degree hk, zsmul_eq_mul, Int.ofNat_eq_natCast,
      Int.coe_negOnePow_natCast]
    norm_cast
  | negSucc k =>
    have h0 : y = 0 := by rw [e, AddSubgroup.mem_bot.1 key, smul_zero]
    rw [h0, map_zero, smul_zero]

/-- **Morel's axiom (HA) for Milnor K-theory**: Milnor's exact sequence for `F(T)`, in every
integer degree, with `∂_(T)([T]α) = α`. -/
theorem milnorResidueTheory.HA : milnorResidueTheory.{u}.HA := by
  refine ResidueTheory.HA.of_surjective milnorWittResidueTheory.HA
    (fun F _ n ↦ milnorWittToMilnorDegree F n)
    (fun F _ n ↦ milnorWittToMilnorDegree_surjective F n)
    (fun φ n x ↦ Subtype.ext (toMilnor_map φ (x : degree _ n).1))
    (fun {F} _ {m n} h a x ↦ Subtype.ext ?_)
    (fun v t ht _ n h x ↦ Subtype.ext (toMilnor_morelResidue v t ht h (x : degree _ n).2))
    (fun F _ m n h ↦
      { toFun := fun x : degree F n ↦ (⟨eta F * x,
          (show -1 + n = m by omega) ▸ mul_mem_degree eta_mem_degree x.2⟩ : degree F m)
        map_zero' := Subtype.ext (mul_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _) })
    (fun F _ m n h x ↦ ⟨fun hx ↦ ?_, ?_⟩)
    (fun v t ht m n p h h' x ↦ Subtype.ext (morelResidue_eta_mul v t ht _))
  · change toMilnor F (sym a * (x : degree F m).1) = MilnorK.ofUnit a * toMilnor F _
    rw [map_mul, toMilnor_sym]
  · subst h
    obtain ⟨y, hy⟩ := toMilnor_eq_zero_iff.1 (congrArg Subtype.val hx)
    obtain ⟨z, hz, e⟩ := exists_eq_eta_mul_of_mem_degree (x : degree F m).2 hy
    exact ⟨(⟨z, hz⟩ : degree F (m + 1)), Subtype.ext e⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (toMilnor_eta_mul _)

end AtlasOfSpheres

end
