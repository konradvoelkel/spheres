import AtlasOfSpheres.Theory.Morel.MorelTheorem146
import AtlasOfSpheres.Theory.Morel.MorelSheafSm
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittSheaf

/-!
# Milnor–Witt and Milnor K-theory on all morphisms of smooth schemes, from (A4) or (B5)

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The end of the first milestone: Morel's unramified sheaves `K^{MW}_n` and `K^M_n` on the smooth
`k`-schemes with **all** morphisms, over a perfect field `k`, from (A4) or (B5)
(*`𝔸¹`-algebraic topology over a field*, manuscript: Theorem 1.46 with Lemma 1.12; §2.2).

* `KMWSmOfA4 k n h`, `KMSmOfA4 k n h`: from the axiom (A4) over `k` alone.
* `KMWSm' k n h5`, `KMSm' k n h5`: from the axiom (B5) over `k` (`B5 k`) alone, which gives (A4)
  by `MorelTheorem146.lean`, at every residue field.
* `restrictFlatKMWSm'Iso`, `restrictFlatKMSm'Iso` (and the `OfA4` forms): on the flat morphisms
  they are the sheaves `KMW k n` and `KM k n` that the atlas uses over a field.
* `valueAt_milnorSymbolSection`: the value of a symbol of global units of Milnor K-theory at a point
  of codimension at most one (`MorelSpecializationSections.lean`) is its evaluation there.

Neither (A4) nor (B5) is assumed here. (B5) is proved in `MorelTransversalModel.lean`, for every
field, and `SmKTheory.lean` defines `KMWSm k n` and `KMSm k n` from it.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

variable (k : Type u) [Field k] [PerfectField k] (n : ℤ)

/-! ### Milnor–Witt K-theory -/

/-- **`K^{MW}_n` on all morphisms of smooth `k`-schemes**, from the axiom (A4) over `k`
(Lemma 1.12). -/
def KMWSmOfA4 (h : (milnorWittSpecializationTheory.{u} n).A4 k) : AbSheaf k :=
  UnramifiedDatum.sheafSm (k := k) ⟨milnorWittSpecializationTheory n, h⟩

/-- On the flat morphisms it is `KMW k n`. -/
def restrictFlatKMWSmOfA4Iso (h : (milnorWittSpecializationTheory.{u} n).A4 k) :
    (AbSheaf.restrictFlat k).obj (KMWSmOfA4 k n h) ≅ KMW k n :=
  UnramifiedDatum.restrictFlatSheafSmIso (k := k) ⟨milnorWittSpecializationTheory n, h⟩ ≪≫
    UnramifiedTheory.sheafCongr (T' := milnorWittTheory n) k
      (fun F _ ↦ AddEquiv.refl (MilnorWittK.degree F n)) (fun _ _ ↦ rfl)
      fun v x ↦ milnorWittResidueTheory_mem_unramified_iff v x

/-- **`K^{MW}_n` on all morphisms of smooth `k`-schemes**, as a function of the axiom (B5). -/
def KMWSm' (h5 : milnorWittResidueTheory.{u}.B5 k) : AbSheaf k :=
  KMWSmOfA4 k n <| milnorWittResidueTheory.a4_of_B5 n
    (milnorWittResidueTheory_specializationCommutes n)
    (milnorWittResidueTheory.specializationOfConstants_of_HA milnorWittResidueTheory.HA n) h5

/-- **On the flat morphisms `KMWSm'` is the sheaf `KMW k n`** the atlas uses over a field. -/
def restrictFlatKMWSm'Iso (h5 : milnorWittResidueTheory.{u}.B5 k) :
    (AbSheaf.restrictFlat k).obj (KMWSm' k n h5) ≅ KMW k n :=
  restrictFlatKMWSmOfA4Iso k n _

/-! ### Milnor K-theory -/

/-- The symbols of global units as sections of Milnor K-theory with its specializations:
`symbolToSections` with the groups in integer degrees. -/
def milnorSymbolSection (X : Scheme.{u}) (m : ℕ) (a : MilnorK.degree Γ(X, ⊤) m) :
    (milnorSpecializationTheory.{u} m).sections X :=
  ⟨fun η ↦ (show milnorDegree (X.residueField η) (m : ℤ) from (symbolToSections X m a).val η),
    fun η y hy h hne ↦ (milnorResidueTheory_mem_unramified_iff _ _).2
      ((symbolToSections X m a).property η y hy h hne)⟩

/-- **The value of a symbol is the symbol of the values**: on the classes of global units the
value at a point of codimension at most one is the evaluation at the point. -/
theorem valueAt_milnorSymbolSection {X : Scheme.{u}} {m : ℕ} (y : X)
    (hy : Order.coheight y = 0 ∨ IsDVRPoint X y) (a : MilnorK.degree Γ(X, ⊤) m) :
    (show milnorDegree (X.residueField y) (m : ℤ) from
      (milnorSpecializationTheory.{u} m).valueAt y hy (milnorSymbolSection X m a)).val =
      MilnorK.map (X.Γevaluation y).hom a := by
  by_cases h0 : Order.coheight y = 0
  · rw [SpecializationTheory.valueAt_of_coheight_eq_zero _ hy h0]
    rfl
  have hy' := hy.resolve_left h0
  obtain ⟨η, hη, h, hne⟩ := hy'.exists_generization
  rw [SpecializationTheory.valueAt_of_isDVRPoint _ hy hy',
    SpecializationTheory.specializeAtPoint_apply _ hy' ⟨η, hη⟩ h hne]
  obtain ⟨t, ht⟩ := exists_ord_generizationValuation_eq_one hy' h hne
  have e : (X.Γevaluation η).hom =
      (generizationHom h).comp (X.presheaf.germ ⊤ y trivial).hom :=
    RingHom.ext fun u ↦ congr($(X.presheaf.germ_stalkSpecializes (U := ⊤) (hy := trivial) h).hom u
      |> (X.residue η).hom).symm
  have hle : ∀ r, generizationValuation hy' h hne ((X.Γevaluation η).hom r) ≤ 1 := fun r ↦ by
    rw [e]
    exact (generizationValuation_le_one_iff hy' h hne _).2 ⟨_, rfl⟩
  have hs := (congrArg Subtype.val (milnorResidueTheory.unramifiedSpecialization_eq _
      (exists_ord_generizationValuation_eq_one hy' h hne) m t ht
      ((milnorSpecializationTheory.{u} m).sectionAt ⟨η, hη⟩ hy' h hne
        (milnorSymbolSection X m a)))).trans
    ((coe_milnorResidueTheory_specialization _ t ht _
      ((symbolToSections X m a).property ⟨η, hη⟩ y hy' h hne)).trans
      (milnorSpecialization_map_of_forall_le_one _ _ hle t ht (a : MilnorK Γ(X, ⊤))))
  refine (congrArg (MilnorK.map (ResidueField.lift
    (SpecializationTheory.pointReduction hy' h hne))) hs).trans ?_
  rw [MilnorK.map_map]
  refine congrArg (fun φ ↦ MilnorK.map φ (a : MilnorK Γ(X, ⊤))) (RingHom.ext fun r ↦ ?_)
  refine (congrArg (SpecializationTheory.pointReduction hy' h hne) (Subtype.ext
    (RingHom.congr_fun e r))).trans (SpecializationTheory.pointReduction_stalk hy' h hne
      ((X.presheaf.germ ⊤ y trivial).hom r))

/-- The sheaf of the theory with residues is `KM k n`, in every degree. -/
def milnorSheafIsoKM :
    (milnorSpecializationTheory.{u} n).toUnramifiedTheory.sheaf k ≅ KM k n := by
  cases n with
  | ofNat m =>
    exact UnramifiedTheory.sheafCongr (T' := milnorTheory m) k
      (fun F _ ↦ AddEquiv.refl (MilnorK.degree F m)) (fun _ _ ↦ rfl)
      fun v x ↦ milnorResidueTheory_mem_unramified_iff v x
  | negSucc m =>
    have h0 : ∀ (F : Type u) [Field F],
        Subsingleton ((milnorSpecializationTheory.{u} (Int.negSucc m)).obj F) := fun F _ ↦
      ⟨fun a b ↦ Subtype.ext <|
        (AddSubgroup.mem_bot.1 (show milnorDegree F (Int.negSucc m) from a).property).trans
          (AddSubgroup.mem_bot.1 (show milnorDegree F (Int.negSucc m) from b).property).symm⟩
    have hs : ∀ X : Scheme.{u}, Subsingleton
        ((milnorSpecializationTheory.{u} (Int.negSucc m)).toUnramifiedTheory.sections X) :=
      fun X ↦ ⟨fun a b ↦ Subtype.ext (funext fun _ ↦ (h0 _).elim _ _)⟩
    let i : (milnorSpecializationTheory.{u} (Int.negSucc m)).toUnramifiedTheory.presheaf k ≅
        (FlatAbSheaf.zero k).obj :=
      NatIso.ofComponents (fun X ↦
        have := hs X.unop.left
        (show (milnorSpecializationTheory.{u} (Int.negSucc m)).toUnramifiedTheory.sections
            X.unop.left ≃+ PUnit.{u + 1} from
          { toFun := fun _ ↦ PUnit.unit
            invFun := fun _ ↦ 0
            left_inv := fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl }).toAddCommGrpIso)
        fun _ ↦ rfl
    exact
      { hom := ObjectProperty.homMk i.hom
        inv := ObjectProperty.homMk i.inv
        hom_inv_id := ObjectProperty.hom_ext _ i.hom_inv_id
        inv_hom_id := ObjectProperty.hom_ext _ i.inv_hom_id }

/-- **`K^M_n` on all morphisms of smooth `k`-schemes**, from the axiom (A4) over `k`
(Lemma 1.12). -/
def KMSmOfA4 (h : (milnorSpecializationTheory.{u} n).A4 k) : AbSheaf k :=
  UnramifiedDatum.sheafSm (k := k) ⟨milnorSpecializationTheory n, h⟩

/-- On the flat morphisms it is `KM k n`. -/
def restrictFlatKMSmOfA4Iso (h : (milnorSpecializationTheory.{u} n).A4 k) :
    (AbSheaf.restrictFlat k).obj (KMSmOfA4 k n h) ≅ KM k n :=
  UnramifiedDatum.restrictFlatSheafSmIso (k := k) ⟨milnorSpecializationTheory n, h⟩ ≪≫
    milnorSheafIsoKM k n

/-- **`K^M_n` on all morphisms of smooth `k`-schemes**, as a function of the axiom (B5). -/
def KMSm' (h5 : milnorResidueTheory.{u}.B5 k) : AbSheaf k :=
  KMSmOfA4 k n <| milnorResidueTheory.a4_of_B5 n
    (milnorResidueTheory_specializationCommutes n)
    (milnorResidueTheory.specializationOfConstants_of_HA milnorResidueTheory.HA n) h5

/-- **On the flat morphisms `KMSm'` is the sheaf `KM k n`** the atlas uses over a field. -/
def restrictFlatKMSm'Iso (h5 : milnorResidueTheory.{u}.B5 k) :
    (AbSheaf.restrictFlat k).obj (KMSm' k n h5) ≅ KM k n :=
  restrictFlatKMSmOfA4Iso k n _

end AtlasOfSpheres

end
