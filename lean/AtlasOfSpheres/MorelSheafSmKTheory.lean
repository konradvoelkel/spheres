import AtlasOfSpheres.MorelTheorem146
import AtlasOfSpheres.MorelSheafSm
import AtlasOfSpheres.MilnorWittSheaf

/-!
# Milnor–Witt and Milnor K-theory on all morphisms of smooth schemes, modulo two statements

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The end of the first milestone: Morel's unramified sheaves `K^{MW}_n` and `K^M_n` on the smooth
`k`-schemes with **all** morphisms, over a perfect field `k`, as functions of what is not yet
proved (*`𝔸¹`-algebraic topology over a field*, manuscript: Theorem 1.46 with Lemma 1.12; §2.2).

* `KMWSmOfA4 k n h`, `KMSmOfA4 k n h`: from the axiom (A4) over `k` alone.
* `KMWSm' k n h143 h5 hfin`, `KMSm' k n h143 h5 hfin`: from Lemma 1.43 (`Lemma143 k`), the axiom
  (B5) (`B5 k`) and (A4) for the local rings with a finite residue field (`A4Finite k`).
* `restrictFlatKMWSm'Iso`, `restrictFlatKMSm'Iso` (and the `OfA4` forms): on the flat morphisms
  they are the sheaves `KMW k n` and `KM k n` that the atlas uses over a field.

**What the three hypotheses are used for.** By `MorelTheorem146.lean`, (B5) alone gives (A4), at
every residue field. So `Lemma143` is not used at all, and `hfin` is used for the rings with a
finite residue field, although (B5) over `k` would give it too. The three arguments are kept
because they are the statements the next steps are to prove; whoever proves (A4) over `k` uses
`KMWSmOfA4`, and `a4_of_B5` of the two theories needs (B5) only.

None of the three statements is proved or assumed here. The placeholders `KMWSm` and `KMSm` of
`Core.lean` stay, and no link between them and these sheaves is stated.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

open scoped WithZero

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### (A4) for finite residue fields -/

/-- **The axiom (A4) over `k` for the local rings with a finite residue field**: `A4At` for every
regular local ring of dimension two that is essentially smooth over `k` and has a finite residue
field, separable over `k` (Morel reaches these through Remark 1.17). -/
def SpecializationTheory.A4Finite (S : SpecializationTheory.{u}) (k : Type u) [Field k] : Prop :=
  ∀ (A F : Type u) [CommRing A] [IsRegularLocalRing A] [Algebra k A] [Algebra.EssFiniteType k A]
    [Algebra.FormallySmooth k A] [Field F] [Algebra A F] [IsFractionRing A F],
    ringKrullDim A = 2 → Algebra.FormallySmooth k (IsLocalRing.ResidueField A) →
      Finite (IsLocalRing.ResidueField A) → S.A4At A F

/-- (A4) over `k` from (B5) over `k` and (A4) for the finite residue fields. -/
theorem ResidueTheory.a4_of_B5_of_a4Finite (T : ResidueTheory.{u}) (n : ℤ)
    (h₁ : T.SpecializationCommutes n) (h₂ : T.SpecializationOfConstants n) {k : Type u} [Field k]
    (h5 : T.B5 k) (hfin : (T.specializationTheory n h₁ h₂).A4Finite k) :
    (T.specializationTheory n h₁ h₂).A4 k := by
  intro A F _ _ _ _ _ _ _ _ hdim hsm
  by_cases h : Finite (IsLocalRing.ResidueField A)
  · exact hfin A F hdim hsm h
  · exact T.a4_of_B5 n h₁ h₂ h5 A F hdim hsm

/-! ### Theories with the same classes have the same sheaf -/

namespace UnramifiedTheory

variable (T T' : UnramifiedTheory.{u}) (e : ∀ (F : Type u) [Field F], T.obj F ≃+ T'.obj F)
  (hmap : ∀ {F E : Type u} [Field F] [Field E] (φ : F →+* E) (x : T.obj F),
    e E (T.map φ x) = T'.map φ (e F x))
  (hunr : ∀ {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) (x : T.obj F),
    x ∈ T.unramified v ↔ e F x ∈ T'.unramified v)

include hunr

/-- The sections of two theories with the same classes. -/
def sectionsCongr (X : Scheme.{u}) : T.sections X ≃+ T'.sections X where
  toFun α := ⟨fun η ↦ e _ (α.1 η), fun η y hy h hne ↦ (hunr _ _).1 (α.2 η y hy h hne)⟩
  invFun β := ⟨fun η ↦ (e _).symm (β.1 η), fun η y hy h hne ↦ (hunr _ _).2 <| by
    rw [AddEquiv.apply_symm_apply]
    exact β.2 η y hy h hne⟩
  left_inv α := Subtype.ext (funext fun η ↦ (e _).symm_apply_apply (α.1 η))
  right_inv β := Subtype.ext (funext fun η ↦ (e _).apply_symm_apply (β.1 η))
  map_add' α β := Subtype.ext (funext fun η ↦ map_add (e _) (α.1 η) (β.1 η))

include hmap

/-- **Two theories with the same classes, maps and unramified classes have the same sheaf.** -/
def sheafCongr (k : Type u) [Field k] : T.sheaf k ≅ T'.sheaf k :=
  let i : T.presheaf k ≅ T'.presheaf k :=
    NatIso.ofComponents (fun X ↦ (sectionsCongr T T' e hunr X.unop.left).toAddCommGrpIso)
      fun f ↦ by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ Subtype.ext (funext fun η ↦ ?_))
        exact hmap _ _
  { hom := ObjectProperty.homMk i.hom
    inv := ObjectProperty.homMk i.inv
    hom_inv_id := ObjectProperty.hom_ext _ i.hom_inv_id
    inv_hom_id := ObjectProperty.hom_ext _ i.inv_hom_id }

end UnramifiedTheory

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
    UnramifiedTheory.sheafCongr (milnorWittSpecializationTheory n).toUnramifiedTheory
      (milnorWittTheory n) (fun F _ ↦ AddEquiv.refl (MilnorWittK.degree F n)) (fun _ _ ↦ rfl)
      (fun v x ↦ milnorWittResidueTheory_mem_unramified_iff v x) k

/-- **`K^{MW}_n` on all morphisms of smooth `k`-schemes**, as a function of Lemma 1.43, the axiom
(B5) and (A4) for finite residue fields. Lemma 1.43 is not used (see the head of this file). -/
def KMWSm' (_h143 : milnorWittResidueTheory.{u}.Lemma143 k)
    (h5 : milnorWittResidueTheory.{u}.B5 k)
    (hfin : (milnorWittSpecializationTheory.{u} n).A4Finite k) : AbSheaf k :=
  KMWSmOfA4 k n <| milnorWittResidueTheory.a4_of_B5_of_a4Finite n
    (milnorWittResidueTheory_specializationCommutes n)
    (milnorWittResidueTheory.specializationOfConstants_of_HA milnorWittResidueTheory.HA n)
    h5 hfin

/-- **On the flat morphisms `KMWSm'` is the sheaf `KMW k n`** the atlas uses over a field. -/
def restrictFlatKMWSm'Iso (h143 : milnorWittResidueTheory.{u}.Lemma143 k)
    (h5 : milnorWittResidueTheory.{u}.B5 k)
    (hfin : (milnorWittSpecializationTheory.{u} n).A4Finite k) :
    (AbSheaf.restrictFlat k).obj (KMWSm' k n h143 h5 hfin) ≅ KMW k n :=
  restrictFlatKMWSmOfA4Iso k n _

/-! ### Milnor K-theory -/

/-- The unramified sections of Milnor K-theory, as in `MilnorSections.lean` and as the sections of
the theory with residues, in the degrees `m ≥ 0`. -/
def milnorSectionsCongr (m : ℕ) (X : Scheme.{u}) :
    (milnorSpecializationTheory.{u} m).toUnramifiedTheory.sections X ≃+
      unramifiedMilnorSections X m where
  toFun α := ⟨fun η ↦ ⟨(show milnorDegree (X.residueField η) (m : ℤ) from α.1 η).1,
      (show milnorDegree (X.residueField η) (m : ℤ) from α.1 η).2⟩,
    fun η y hy h hne ↦ (milnorResidueTheory_mem_unramified_iff _ _).1 (α.2 η y hy h hne)⟩
  invFun β := ⟨fun η ↦ (show milnorDegree (X.residueField η) (m : ℤ) from
      ⟨(β.1 η).1, (β.1 η).2⟩),
    fun η y hy h hne ↦ (milnorResidueTheory_mem_unramified_iff _ (β.1 η)).2
      (β.2 η y hy h hne)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The sheaf of the theory with residues is `KM k n`, in every degree. -/
def milnorSheafIsoKM :
    (milnorSpecializationTheory.{u} n).toUnramifiedTheory.sheaf k ≅ KM k n := by
  cases n with
  | ofNat m =>
    let i : (milnorSpecializationTheory.{u} m).toUnramifiedTheory.presheaf k ≅
        unramifiedMilnorPresheaf k m :=
      NatIso.ofComponents (fun X ↦ (milnorSectionsCongr m X.unop.left).toAddCommGrpIso)
        fun _ ↦ rfl
    exact
      { hom := ObjectProperty.homMk i.hom
        inv := ObjectProperty.homMk i.inv
        hom_inv_id := ObjectProperty.hom_ext _ i.hom_inv_id
        inv_hom_id := ObjectProperty.hom_ext _ i.inv_hom_id }
  | negSucc m =>
    have h0 : ∀ (F : Type u) [Field F],
        Subsingleton ((milnorSpecializationTheory.{u} (Int.negSucc m)).obj F) := fun F _ ↦
      ⟨fun a b ↦ Subtype.ext <|
        (AddSubgroup.mem_bot.1 (show milnorDegree F (Int.negSucc m) from a).2).trans
          (AddSubgroup.mem_bot.1 (show milnorDegree F (Int.negSucc m) from b).2).symm⟩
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

/-- **`K^M_n` on all morphisms of smooth `k`-schemes**, as a function of Lemma 1.43, the axiom
(B5) and (A4) for finite residue fields. Lemma 1.43 is not used (see the head of this file). -/
def KMSm' (_h143 : milnorResidueTheory.{u}.Lemma143 k)
    (h5 : milnorResidueTheory.{u}.B5 k)
    (hfin : (milnorSpecializationTheory.{u} n).A4Finite k) : AbSheaf k :=
  KMSmOfA4 k n <| milnorResidueTheory.a4_of_B5_of_a4Finite n
    (milnorResidueTheory_specializationCommutes n)
    (milnorResidueTheory.specializationOfConstants_of_HA milnorResidueTheory.HA n)
    h5 hfin

/-- **On the flat morphisms `KMSm'` is the sheaf `KM k n`** the atlas uses over a field. -/
def restrictFlatKMSm'Iso (h143 : milnorResidueTheory.{u}.Lemma143 k)
    (h5 : milnorResidueTheory.{u}.B5 k)
    (hfin : (milnorSpecializationTheory.{u} n).A4Finite k) :
    (AbSheaf.restrictFlat k).obj (KMSm' k n h143 h5 hfin) ≅ KM k n :=
  restrictFlatKMSmOfA4Iso k n _

end AtlasOfSpheres

end
