import AtlasOfSpheres.MilnorExactSequence
import AtlasOfSpheres.MorelDatumInstances
import AtlasOfSpheres.MorelExactSequence

/-!
# Morel's axiom (HA) for Milnor K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`milnorResidueTheory.HA`: the data with residues of Milnor K-theory satisfy Morel's axiom (HA)
(*`𝔸¹`-algebraic topology over a field*, manuscript, p. 49), by Milnor's exact sequence
(`MilnorExactSequence.lean`). Morel obtains it from the case of Milnor–Witt K-theory
(Theorem 2.24); the proof here is the direct one for Milnor K-theory.

What is left to do here is the translation: the residue of the structure is `(-1)^m` times
TauCeti's on `K^M_{m+1}`, its targets are the residue fields of the `P`-adic valuations instead of
`F[T]/P`, and the degrees are all integers, with zero groups in the negative ones.

`milnorResidueTheory.HA` is a theorem; the property it proves is `ResidueTheory.HA`.
-/

universe u

open TauCeti TauCeti.MilnorK Polynomial

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-- TauCeti's residue `∂_P`, valued in `F[T]/P`, is the residue of the `P`-adic valuation
followed by an isomorphism of its residue field with `F[T]/P`. -/
theorem exists_ringEquiv_ratFuncResidue_eq {F : Type u} [Field F] (P : MonicIrreducible F) :
    ∃ e : IsLocalRing.ResidueField P.valuation.valuationSubring ≃+* F[X] ⧸ Ideal.span {(P : F[X])},
      ∀ x : MilnorK (RatFunc F), ratFuncResidue F P.2.2 x =
        MilnorK.map e.toRingHom (P.valuation.milnorResidue P.unit P.ord_unit x) :=
  ⟨_, fun _ ↦ rfl⟩

theorem map_ringEquiv_injective {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Function.Injective (MilnorK.map e.toRingHom) :=
  Function.LeftInverse.injective (g := MilnorK.map e.symm.toRingHom) fun x ↦ by
    have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext e.symm_apply_apply
    rw [← RingHom.comp_apply, ← MilnorK.map_comp, h, MilnorK.map_id, RingHom.id_apply]

/-- On a constant class the specialization at `T` of `F(T)` is the map to the residue field. -/
theorem milnorSpecialization_tAdic_map_C {F : Type u} [Field F] (α : MilnorK F) :
    (tAdic F).milnorSpecialization (tUnit F) (ord_tAdic_X F)
        (MilnorK.map (RatFunc.C : F →+* RatFunc F) α) =
      MilnorK.map (constantResidue (tAdic F) tAdic_C_le_one) α := by
  refine RingHom.congr_fun
    (f := ((tAdic F).milnorSpecialization (tUnit F) (ord_tAdic_X F)).comp
      (MilnorK.map (RatFunc.C : F →+* RatFunc F)))
    (g := MilnorK.map (constantResidue (tAdic F) tAdic_C_le_one))
    (MilnorK.ringHom_ext fun a ↦ ?_) α
  have ha : (tAdic F).ord (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a : RatFunc F) =
      0 := ord_tAdic_C F a
  have e : (tAdic F).unitPartResidue (tUnit F) (ord_tAdic_X F)
      (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a) =
      Units.map (constantResidue (tAdic F) tAdic_C_le_one).toMonoidHom a := by
    refine Units.ext ((tAdic F).coe_unitPartResidue_eq_residue (tUnit F) (ord_tAdic_X F)
      (x := ⟨RatFunc.C (a : F), tAdic_C_le_one _⟩) ?_)
    rw [Valuation.coe_unitPart, ha, neg_zero, zpow_zero, mul_one]
    rfl
  rw [RingHom.comp_apply, MilnorK.map_ofUnit, MilnorK.map_ofUnit,
    Valuation.milnorSpecialization_ofUnit]
  exact congrArg ofUnit e

/-- **Morel's axiom (HA) for Milnor K-theory**: Milnor's exact sequence for `F(T)`, in every
integer degree, with `∂_(T)([T]α) = α`. -/
theorem milnorResidueTheory.HA : milnorResidueTheory.{u}.HA where
  injective F _ n a b h := Subtype.ext
    (map_ratFunc_C_injective (congrArg Subtype.val h))
  exact F _ m n h x hx := by
    obtain ⟨x, hxn⟩ := x
    cases n with
    | negSucc k =>
      obtain rfl : x = 0 := AddSubgroup.mem_bot.1 hxn
      exact ⟨0, map_zero _⟩
    | ofNat k =>
      have hres : ∀ P : MonicIrreduciblePoly F, ratFuncResidue F P.2.2 x = 0 := fun P ↦ by
        obtain ⟨e, he⟩ := exists_ringEquiv_ratFuncResidue_eq (F := F) P
        have h0 : (m.negOnePow : ℤ) • (MonicIrreducible.valuation P).milnorResidue
            (MonicIrreducible.unit P) (MonicIrreducible.ord_unit P) x = 0 :=
          congrArg Subtype.val (hx P)
        rw [← Units.smul_def, smul_eq_zero_iff_eq] at h0
        rw [he, h0, map_zero]
      obtain ⟨a, ha, e⟩ := exists_map_C_eq_of_ratFuncResidue_eq_zero F k hxn hres
      exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  surjective F _ m n h y hy := by
    cases m with
    | negSucc k =>
      refine ⟨0, fun P ↦ ?_⟩
      rw [map_zero]
      exact (Subtype.ext (AddSubgroup.mem_bot.1 (y P).2)).symm
    | ofNat k =>
      subst h
      choose e he using fun P : MonicIrreducible F ↦ exists_ringEquiv_ratFuncResidue_eq P
      obtain ⟨x, hx, hres⟩ := exists_mem_degree_ratFuncResidue_eq F k
        (fun P ↦ MilnorK.map (e P).toRingHom (((Int.ofNat k).negOnePow : ℤ) • (y P).1))
        (fun P ↦ map_mem_degree _ (zsmul_mem (K := MilnorK.degree _ k) (y P).2 _))
        (hy.subset fun P hP h ↦ hP (by
          rw [h]
          change MilnorK.map _ (_ • (0 : MilnorK _)) = 0
          rw [smul_zero, map_zero]))
      refine ⟨⟨x, hx⟩, fun P ↦ Subtype.ext ?_⟩
      change ((Int.ofNat k).negOnePow : ℤ) • (MonicIrreducible.valuation P).milnorResidue
        (MonicIrreducible.unit P) (MonicIrreducible.ord_unit P) x = (y P).1
      have h0 := map_ringEquiv_injective (e P) ((he P x).symm.trans (hres P))
      rw [h0, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  residue_bracket_X F _ m n h α := by
    obtain ⟨α, hα⟩ := α
    refine Subtype.ext ?_
    change (m.negOnePow : ℤ) • (tAdic F).milnorResidue (tUnit F) (ord_tAdic_X F)
        (ofUnit (tUnit F) * MilnorK.map (RatFunc.C : F →+* RatFunc F) α) =
      MilnorK.map (constantResidue (tAdic F) tAdic_C_le_one) α
    cases m with
    | negSucc k =>
      obtain rfl : α = 0 := AddSubgroup.mem_bot.1 hα
      rw [map_zero, mul_zero, map_zero, smul_zero, map_zero]
    | ofNat k =>
      let β : MilnorK.degree (RatFunc F) k :=
        ⟨MilnorK.map (RatFunc.C : F →+* RatFunc F) α, map_mem_degree _ hα⟩
      have hβ : β ∈ milnorUnramified (tAdic F) k := fun t ht ↦
        Valuation.milnorResidue_map_of_forall_ord_eq_zero _ _ t ht (fun r ↦ ord_tAdic_C F r) α
      -- the residue of the structure on `[T]β` is the specialization of `β`
      have h := coe_milnorResidueTheory_specialization (tAdic F) (tUnit F) (ord_tAdic_X F) β hβ
      exact h.trans (milnorSpecialization_tAdic_map_C α)

end AtlasOfSpheres

end
