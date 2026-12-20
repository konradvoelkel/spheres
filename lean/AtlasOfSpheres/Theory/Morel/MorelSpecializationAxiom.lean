import AtlasOfSpheres.Theory.Morel.MorelSpecializationDatum
import AtlasOfSpheres.Theory.Morel.MorelExactSequence
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittExactSequence
import AtlasOfSpheres.Theory.MilnorWitt.MilnorExactSequenceHA

/-!
# Morel's Lemma 1.38: the axiom (A3) for data with residues

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Lemma 1.38 (*`𝔸¹`-algebraic topology over a field*, manuscript, pp. 49–50) for the
specialization `s_v α = ∂_v^π([π]α)` of the unramified classes.

* `ResidueTheory.specializationOfConstants_of_HA`: (A3) (ii) for every theory with (HA) (ii), by
  Morel's reduction to `E ⊂ E(T)`, `T ↦ π`.
* `ResidueTheory.unramifiedSpecialization_map_of_ord_eq`: (A3) (i) for every theory, for an
  extension of valuations of ramification index one.
* `milnorWittResidueTheory_specializationCommutes`, `milnorResidueTheory_specializationCommutes`:
  (A3) (i) for **every** ramification index, for Milnor–Witt and Milnor K-theory.
* `milnorWittSpecializationTheory n`, `milnorSpecializationTheory n`: the data (D1) to (D3) with
  (A3) of the two theories.

**What is not proved.** (A3) (i) with ramification index greater than one
(`ResidueTheory.SpecializationCommutes`) is not derived here from the axioms of a general
`ResidueTheory`. (B3) determines the residues of `α|_E`, but applied to `[π]α` it gives only
`e_ε` times the wanted identity. The manuscript's proof of Lemma 1.38 treats (A3) (ii) and
extensions of ramification index one. For the two instances the general case follows from their
description by Serre's map (Lemma 2.19).
-/

universe u

open TauCeti Polynomial

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

namespace ResidueTheory

variable (T : ResidueTheory.{u})

/-- **(A3) (i), ramification index one**: specialization commutes with an extension of discrete
valuations under which an element of order one keeps order one. -/
theorem unramifiedSpecialization_map_of_ord_eq {F E : Type u} [Field F] [Field E] [Algebra F E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰) [v.HasExtension w]
    (hv : ∃ t : Fˣ, v.ord (t : F) = 1) (hw : ∃ t : Eˣ, w.ord (t : E) = 1)
    (hord : ∀ r : F, w.ord (algebraMap F E r) = v.ord r) {n : ℤ} (α : T.unramified v n)
    (hα : T.map (algebraMap F E) n α.val ∈ T.unramified w n) :
    T.unramifiedSpecialization w hw n ⟨T.map (algebraMap F E) n α.val, hα⟩ =
      T.map (algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField w.valuationSubring)) n
        (T.unramifiedSpecialization v hv n α) := by
  obtain ⟨t, ht⟩ := hv
  set s : Eˣ := Units.map (algebraMap F E : F →* E) t with hsdef
  have hs : w.ord (s : E) = 1 := by
    change w.ord (algebraMap F E (t : F)) = 1
    rw [hord, ht]
  rw [T.unramifiedSpecialization_eq w _ n s hs, T.unramifiedSpecialization_eq v _ n t ht,
    T.specialization_apply, T.specialization_apply]
  have h := T.residue_map_algebraMap v w t ht s hs (rfl : n + 1 = n + 1)
    (T.bracket (rfl : n + 1 = n + 1) t α.val)
  rw [T.map_bracket, ← hsdef, Valuation.unitPartResidue_self,
    show w.ord (algebraMap F E (t : F)) = 1 from hs, Int.toNat_one, Finset.sum_range_one, pow_zero,
    T.act_one, T.act_one] at h
  exact h

/-- **Morel's Lemma 1.38, (A3) (ii)**: for a field `E` inside the valuation ring, `s_v` on the
classes of `E` is the map of the fields `E → κ(v)`. Only (HA) (ii) is used. -/
theorem specializationOfConstants_of_HA (hHA : T.HA) (n : ℤ) : T.SpecializationOfConstants n := by
  intro E F _ _ v hv ψ x hx
  obtain ⟨t, ht⟩ := hv
  set φ : E →+* F := v.valuationSubring.subtype.comp ψ with hφdef
  have hφ : ∀ a : Eˣ, v.ord (φ a) = 0 := fun a ↦
    Valuation.ord_eq_zero_of_forall_le_one v φ (fun r ↦ (ψ r).property) a
  set f : RatFunc E →+* F := ratFuncEval v φ hφ ht one_pos with hf
  have hfC : f.comp RatFunc.C = φ := ratFuncEval_comp_C _ _ _ _ _
  obtain ⟨κf, hκ, hB⟩ := T.residue_map f (tAdic E) v (tUnit E) (ord_tAdic_X E) t ht 1 one_pos
    (fun r ↦ ord_ratFuncEval _ _ _ _ _ r) (rfl : n + 1 = n + 1)
  have hft : Units.map (f : RatFunc E →* F) (tUnit E) = t :=
    Units.ext (ratFuncEval_X v φ hφ ht one_pos)
  have h := hB (T.bracket (rfl : n + 1 = n + 1) (tUnit E) (T.map RatFunc.C n x))
  rw [T.map_bracket, hft, T.map_map, hfC, Finset.sum_range_one, pow_zero, T.act_one,
    Valuation.unitPartResidue_self, T.act_one, hHA.residue_bracket_X, T.map_map] at h
  rw [T.unramifiedSpecialization_eq v _ n t ht, T.specialization_apply]
  refine h.trans (congrArg (fun g ↦ T.map g n x) (RingHom.ext fun a ↦ ?_))
  have hC : (f (RatFunc.C a) : F) = φ a := RingHom.congr_fun hfC a
  exact hκ ⟨RatFunc.C a, tAdic_C_le_one a⟩ (ψ a) hC.symm

end ResidueTheory

/-! ### Milnor–Witt K-theory -/

section MilnorWitt

open MilnorWittK

/-- **(A3) (i) for Milnor–Witt K-theory**, for every ramification index. -/
theorem milnorWittResidueTheory_specializationCommutes (n : ℤ) :
    milnorWittResidueTheory.{u}.SpecializationCommutes n := by
  intro F E _ _ _ v w _ hv hw α hα
  obtain ⟨t, ht⟩ := hv
  obtain ⟨s, hs⟩ := hw
  rw [milnorWittResidueTheory.unramifiedSpecialization_eq w _ n s hs,
    milnorWittResidueTheory.unramifiedSpecialization_eq v _ n t ht]
  have hα0 : (show degree F n from α.val) ∈ milnorWittUnramified v n := fun t' ht' ↦
    (morelResidue_eq_zero_iff v t' ht' _).1 (congrArg Subtype.val (α.property t' ht'))
  have hα1 : degreeMap (algebraMap F E) n (show degree F n from α.val) ∈
      milnorWittUnramified w n := fun s' hs' ↦
    (morelResidue_eq_zero_iff w s' hs' _).1 (congrArg Subtype.val (hα s' hs'))
  refine Subtype.ext ?_
  refine (coe_milnorWittResidueTheory_specialization w s hs _ hα1).trans ?_
  refine Eq.trans ?_ (congrArg (MilnorWittK.map _)
    (coe_milnorWittResidueTheory_specialization v t ht _ hα0)).symm
  have h : milnorWittTheta v t ht (Subtype.val (show degree F n from α.val)) =
      SerreExt.C (milnorWittSpecialization v t ht (Subtype.val (show degree F n from α.val))) := by
    refine SerreExt.ext rfl ?_
    rw [SerreExt.snd_C, ← milnorWittResidue_apply]
    exact hα0 t ht
  change (milnorWittTheta w s hs (MilnorWittK.map (algebraMap F E) _)).fst = _
  rw [milnorWittTheta_map_algebraMap v w t ht s hs, h, milnorWittThetaExtension_C]
  rfl

/-- **The data (D1) to (D3) with (A3) of Milnor–Witt K-theory** in degree `n`. -/
def milnorWittSpecializationTheory (n : ℤ) : SpecializationTheory.{u} :=
  milnorWittResidueTheory.specializationTheory n
    (milnorWittResidueTheory_specializationCommutes n)
    (milnorWittResidueTheory.specializationOfConstants_of_HA milnorWittResidueTheory.HA n)

end MilnorWitt

/-! ### Milnor K-theory -/

/-- **(A3) (i) for Milnor K-theory**, for every ramification index. -/
theorem milnorResidueTheory_specializationCommutes (n : ℤ) :
    milnorResidueTheory.{u}.SpecializationCommutes n := by
  intro F E _ _ _ v w _ hv hw α hα
  obtain ⟨t, ht⟩ := hv
  obtain ⟨s, hs⟩ := hw
  rw [milnorResidueTheory.unramifiedSpecialization_eq w _ n s hs,
    milnorResidueTheory.unramifiedSpecialization_eq v _ n t ht]
  cases n with
  | negSucc m =>
    have h0 : α.val = 0 := Subtype.ext (AddSubgroup.mem_bot.1
      (show milnorDegree F (Int.negSucc m) from α.val).property)
    obtain rfl : α = 0 := Subtype.ext h0
    have h1 : (⟨milnorResidueTheory.map (algebraMap F E) (Int.negSucc m)
        (0 : milnorResidueTheory.unramified v (Int.negSucc m)).val, hα⟩ :
        milnorResidueTheory.unramified w (Int.negSucc m)) = 0 := Subtype.ext (map_zero _)
    rw [h1]
    simp only [ZeroMemClass.coe_zero, map_zero]
  | ofNat m =>
    obtain ⟨a, ha⟩ := α
    set b : MilnorK.degree F m := ⟨(show milnorDegree F (m : ℤ) from a).val,
      (show milnorDegree F (m : ℤ) from a).property⟩ with hb
    have hbv : b ∈ milnorUnramified v m := (milnorResidueTheory_mem_unramified_iff v b).1 ha
    have hbw : MilnorK.map (algebraMap F E) (b : MilnorK F) ∈ MilnorK.degree E m :=
      MilnorK.map_mem_degree _ b.property
    set c : MilnorK.degree E m := ⟨_, hbw⟩ with hc
    have hcw : c ∈ milnorUnramified w m := (milnorResidueTheory_mem_unramified_iff w c).1 hα
    refine Subtype.ext ?_
    refine (coe_milnorResidueTheory_specialization w s hs c hcw).trans ?_
    refine (milnorSpecialization_map_algebraMap_of_mem_milnorUnramified v w t ht s hs
      hbv).trans ?_
    exact congrArg (MilnorK.map _) (coe_milnorResidueTheory_specialization v t ht b hbv).symm

/-- **The data (D1) to (D3) with (A3) of Milnor K-theory** in degree `n`. -/
def milnorSpecializationTheory (n : ℤ) : SpecializationTheory.{u} :=
  milnorResidueTheory.specializationTheory n
    (milnorResidueTheory_specializationCommutes n)
    (milnorResidueTheory.specializationOfConstants_of_HA milnorResidueTheory.HA n)

end AtlasOfSpheres

end
