import AtlasOfSpheres.Theory.Conditional.FilteredGroups
import AtlasOfSpheres.Theory.Conditional.PageOrders
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import TauCeti.Algebra.Homology.HomologicalComplex.Double
import TauCeti.Algebra.Homology.SpectralSequence.ZeroDifferentials

/-!
# Pieces of model spectral sequences

A model shows that a list of hypotheses about a spectral sequence does not contradict itself. This
file has the pieces: direct sums, two copies of a group of which one kills the other (`pair`), and
groups that stay for ever (`constant`). The models are in `ThreePrimaryModel.lean` and
`TwoPrimary110Model.lean`.

## Generality

Any abelian group in the place of the class, and the indexing by stem and filtration.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits

noncomputable section

lemma isZero_punit : IsZero (AddCommGrpCat.of PUnit.{1}) := AddCommGrpCat.isZero_of_subsingleton _

lemma subsingleton_of_isZero' {A : AddCommGrpCat.{0}} (h : IsZero A) : Subsingleton A :=
  AddCommGrpCat.subsingleton_of_isZero h

namespace StemSpectralSequence

/-- The direct sum of two spectral sequences. -/
def add (E E' : StemSpectralSequence) : StemSpectralSequence where
  page r hr := E.page r hr ⊞ E'.page r hr
  iso r r' pq hrr' hr :=
    have := preservesBinaryBiproduct_of_preservesBiproduct
      (HomologicalComplex.homologyFunctor AddCommGrpCat (stemShape r) pq) (E.page r hr)
      (E'.page r hr)
    (HomologicalComplex.homologyFunctor _ _ pq).mapBiprod _ _ ≪≫
      biprod.mapIso (E.iso r r' pq) (E'.iso r r' pq) ≪≫
      ((HomologicalComplex.eval _ _ pq).mapBiprod _ _).symm

/-- The groups of a direct sum. -/
def addEquiv (E E' : StemSpectralSequence) (r : ℤ) (x : ℤ × ℤ) (hr : 2 ≤ r) :
    (E.add E').group r x hr ≃+ E.group r x hr × E'.group r x hr :=
  ((HomologicalComplex.eval _ _ x).mapBiprod (E.page r hr) (E'.page r hr) ≪≫
    AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv

/-- A differential of the direct sum is zero if both are. -/
lemma add_diff_eq_zero {E E' : StemSpectralSequence} {r : ℤ} {x y : ℤ × ℤ} (hr : 2 ≤ r)
    (h : E.diff r x y = 0) (h' : E'.diff r x y = 0) : (E.add E').diff r x y = 0 := by
  have h1 : (E.page r hr).d x y = 0 := AddCommGrpCat.hom_ext h
  have h2 : (E'.page r hr).d x y = 0 := AddCommGrpCat.hom_ext h'
  have h3 : (E.page r hr ⊞ E'.page r hr).d x y = 0 := by
    have e : 𝟙 ((E.page r hr ⊞ E'.page r hr).X x) =
        (biprod.fst : E.page r hr ⊞ E'.page r hr ⟶ _).f x ≫
            (biprod.inl : _ ⟶ E.page r hr ⊞ E'.page r hr).f x +
          (biprod.snd : E.page r hr ⊞ E'.page r hr ⟶ _).f x ≫
            (biprod.inr : _ ⟶ E.page r hr ⊞ E'.page r hr).f x := by
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
        ← HomologicalComplex.add_f_apply, biprod.total, HomologicalComplex.id_f]
    rw [← Category.id_comp ((E.page r hr ⊞ E'.page r hr).d x y), e, Preadditive.add_comp,
      Category.assoc, Category.assoc, HomologicalComplex.Hom.comm, HomologicalComplex.Hom.comm,
      h1, h2]
    simp
  exact congrArg AddCommGrpCat.Hom.hom h3

/-- A differential of the direct sum is not zero if the first one is not. -/
lemma add_diff_ne_zero_left {E E' : StemSpectralSequence} {r : ℤ} {x y : ℤ × ℤ} (hr : 2 ≤ r)
    (h : E.diff r x y ≠ 0) : (E.add E').diff r x y ≠ 0 := by
  refine fun h0 ↦ h (congrArg AddCommGrpCat.Hom.hom (?_ : (E.page r hr).d x y = 0))
  have h1 : (E.page r hr ⊞ E'.page r hr).d x y = 0 := AddCommGrpCat.hom_ext h0
  have h2 := (biprod.inl : E.page r hr ⟶ E.page r hr ⊞ E'.page r hr).comm x y
  rw [h1, comp_zero] at h2
  rw [← Category.comp_id ((E.page r hr).d x y), ← HomologicalComplex.id_f, ← biprod.inl_fst,
    HomologicalComplex.comp_f, ← Category.assoc, ← h2, zero_comp]

/-- A differential of the direct sum is not zero if the second one is not. -/
lemma add_diff_ne_zero_right {E E' : StemSpectralSequence} {r : ℤ} {x y : ℤ × ℤ} (hr : 2 ≤ r)
    (h : E'.diff r x y ≠ 0) : (E.add E').diff r x y ≠ 0 := by
  refine fun h0 ↦ h (congrArg AddCommGrpCat.Hom.hom (?_ : (E'.page r hr).d x y = 0))
  have h1 : (E.page r hr ⊞ E'.page r hr).d x y = 0 := AddCommGrpCat.hom_ext h0
  have h2 := (biprod.inr : E'.page r hr ⟶ E.page r hr ⊞ E'.page r hr).comm x y
  rw [h1, comp_zero] at h2
  rw [← Category.comp_id ((E'.page r hr).d x y), ← HomologicalComplex.id_f, ← biprod.inr_snd,
    HomologicalComplex.comp_f, ← Category.assoc, ← h2, zero_comp]

/-- A page without differentials. -/
def zeroPage (X : ℤ × ℤ → AddCommGrpCat.{0}) (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{0} (stemShape r) where
  X := X
  d _ _ := 0

/-- The homology of a page without differentials is the page. -/
def zeroPageIso (X : ℤ × ℤ → AddCommGrpCat.{0}) (r : ℤ) (k : ℤ × ℤ) :
    (zeroPage X r).homology k ≅ X k :=
  (ShortComplex.HomologyData.ofZeros ((zeroPage X r).sc k) rfl rfl).left.homologyIso

variable (A : AddCommGrpCat.{0})

/-- Two copies of $`A`, at $`x` and at $`x + (-1, r_0)`, with an isomorphism as differential. -/
def pairComplex (x : ℤ × ℤ) (r₀ : ℤ) : HomologicalComplex AddCommGrpCat.{0} (stemShape r₀) :=
  HomologicalComplex.double (c := stemShape r₀) (i₀ := x) (i₁ := x + (-1, r₀)) (𝟙 A) rfl

/-- The groups of a pair off the page $`r_0`: the two copies before it, zero after it. -/
def pairX (x : ℤ × ℤ) (r₀ r : ℤ) (k : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if r < r₀ then (pairComplex A x r₀).X k else AddCommGrpCat.of PUnit

/-- The page $`r` of a pair: both copies with no differential before the page $`r_0`, the
isomorphism on it, zero after it. -/
def pairPage (x : ℤ × ℤ) (r₀ r : ℤ) : HomologicalComplex AddCommGrpCat.{0} (stemShape r) :=
  if h : r = r₀ then h ▸ pairComplex A x r₀ else zeroPage (pairX A x r₀ r) r

lemma pairPage_self (x : ℤ × ℤ) (r₀ : ℤ) : pairPage A x r₀ r₀ = pairComplex A x r₀ := by
  rw [pairPage, dite_eq_left rfl]

lemma pairPage_ne (x : ℤ × ℤ) {r₀ r : ℤ} (h : r ≠ r₀) :
    pairPage A x r₀ r = zeroPage (pairX A x r₀ r) r := by
  rw [pairPage, dite_eq_right h]

/-- Up to the page $`r_0` the groups are the same. -/
lemma pairPage_X (x : ℤ × ℤ) {r₀ r : ℤ} (h : r ≤ r₀) (k : ℤ × ℤ) :
    (pairPage A x r₀ r).X k = (pairComplex A x r₀).X k := by
  rcases h.eq_or_lt with rfl | h
  · rw [pairPage_self]
  · rw [pairPage_ne A x h.ne]
    exact ite_eq_left h

/-- After the page $`r_0` the groups are zero. -/
lemma isZero_pairPage_X (x : ℤ × ℤ) {r₀ r : ℤ} (h : r₀ < r) (k : ℤ × ℤ) :
    IsZero ((pairPage A x r₀ r).X k) := by
  rw [pairPage_ne A x h.ne', show (zeroPage (pairX A x r₀ r) r).X k = AddCommGrpCat.of PUnit from
    ite_eq_right h.not_gt]
  exact isZero_punit

/-- The homology of a page of a pair is the next page. -/
lemma nonempty_pairPage_iso (x : ℤ × ℤ) (r₀ r r' : ℤ) (h : r + 1 = r') (k : ℤ × ℤ) :
    Nonempty ((pairPage A x r₀ r).homology k ≅ (pairPage A x r₀ r').X k) := by
  by_cases h0 : r = r₀
  · subst h0
    refine ⟨IsZero.iso ?_ (isZero_pairPage_X A x (by lia) k)⟩
    rw [pairPage_self]
    exact (HomologicalComplex.acyclic_double_of_isIso (𝟙 A) _ (by simp [Prod.ext_iff])
      k).isZero_homology
  · have e : (pairPage A x r₀ r).homology k ≅ (pairPage A x r₀ r).X k := by
      rw [pairPage_ne A x h0]
      exact zeroPageIso _ r k
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact ⟨e ≪≫ eqToIso ((pairPage_X A x h1.le k).trans (pairPage_X A x (by lia) k).symm)⟩
    · exact ⟨e ≪≫ (isZero_pairPage_X A x h1 k).iso (isZero_pairPage_X A x (by lia) k)⟩

/-- *A pair*: a copy of $`A` at $`x` and one at $`x + (-1, r_0)`, with an isomorphism as
$`d_{r_0}`. -/
def pair (x : ℤ × ℤ) (r₀ : ℤ) : StemSpectralSequence where
  page r _ := pairPage A x r₀ r
  iso r r' k h _ := (nonempty_pairPage_iso A x r₀ r r' h k).some

/-- The order of the groups of a pair up to the page $`r_0`. -/
lemma card_pair (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) (h : r ≤ r₀) (k : ℤ × ℤ) :
    Nat.card ((pair A x r₀).group r k) = if k = x ∨ k = x + (-1, r₀) then Nat.card A else 1 := by
  have h1 : Nat.card ((pair A x r₀).group r k) = Nat.card ((pairComplex A x r₀).X k) :=
    congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (pairPage_X A x h k)
  have hne : x ≠ x + (-1, r₀) := by simp [Prod.ext_iff]
  rw [h1]
  split_ifs with hk
  · rcases hk with rfl | rfl
    · exact (Nat.card_congr (HomologicalComplex.doubleXIso₀ (c := stemShape r₀) (𝟙 A)
        rfl).addCommGroupIsoToAddEquiv.toEquiv)
    · exact (Nat.card_congr (HomologicalComplex.doubleXIso₁ (c := stemShape r₀) (𝟙 A)
        rfl hne).addCommGroupIsoToAddEquiv.toEquiv)
  · have := subsingleton_of_isZero' (HomologicalComplex.isZero_double_X
      (c := stemShape r₀) (i₀ := x) (i₁ := x + (-1, r₀)) (𝟙 A) rfl k (by tauto) (by tauto))
    exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩

/-- After the page $`r_0` the groups of a pair are trivial. -/
lemma card_pair_of_lt (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) (h : r₀ < r) (k : ℤ × ℤ) :
    Nat.card ((pair A x r₀).group r k) = 1 := by
  have := subsingleton_of_isZero' (isZero_pairPage_X A x h k)
  exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩

/-- The differential $`d_{r_0}` of a pair is not zero. -/
lemma pair_diff_ne_zero [Nontrivial A] (x : ℤ × ℤ) {r₀ : ℤ} (hr : 2 ≤ r₀) :
    (pair A x r₀).diff r₀ x (x + (-1, r₀)) ≠ 0 := by
  intro h
  have hne : x ≠ x + (-1, r₀) := by simp [Prod.ext_iff]
  have h1 : (pairPage A x r₀ r₀).d x (x + (-1, r₀)) = 0 := AddCommGrpCat.hom_ext h
  rw [pairPage_self, pairComplex, HomologicalComplex.double_d _ _ hne] at h1
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h1
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (congrArg (fun f : A ⟶ A ↦ f.hom a) h1)

/-- *Permanent classes*: a spectral sequence without differentials. -/
def constant (X : ℤ × ℤ → AddCommGrpCat.{0}) : StemSpectralSequence where
  page r _ := zeroPage X r
  iso r _ k _ _ := zeroPageIso X r k

/-- The order of the groups of a direct sum. -/
lemma card_add (E E' : StemSpectralSequence) {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Nat.card ((E.add E').group r x) = Nat.card (E.group r x) * Nat.card (E'.group r x) := by
  rw [Nat.card_congr (addEquiv E E' r x hr).toEquiv, Nat.card_prod]

/-- All groups of the spectral sequence are killed by $`p`. -/
def KilledBy (p : ℕ) (E : StemSpectralSequence) : Prop :=
  ∀ (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) (g : E.group r x), p • g = 0

lemma KilledBy.add {p : ℕ} {E E' : StemSpectralSequence} (h : E.KilledBy p)
    (h' : E'.KilledBy p) : (E.add E').KilledBy p := fun r hr x g ↦ by
  apply (addEquiv E E' r x hr).injective
  rw [map_nsmul, map_zero]
  exact Prod.ext (h r hr x _) (h' r hr x _)

lemma killedBy_pair (x : ℤ × ℤ) (r₀ : ℤ) : (pair A x r₀).KilledBy (Nat.card A) :=
    fun r hr k g ↦ by
  have h : Nat.card ((pair A x r₀).group r k) ∣ Nat.card A := by
    rcases le_or_gt r r₀ with h | h
    · rw [card_pair A x hr h]
      split_ifs
      · exact dvd_rfl
      · exact one_dvd _
    · rw [card_pair_of_lt A x hr h]
      exact one_dvd _
  obtain ⟨m, hm⟩ := h
  rw [hm, mul_comm, mul_nsmul', card_nsmul_eq_zero', nsmul_zero]

end StemSpectralSequence

end

end AtlasOfSpheres.Conditional
