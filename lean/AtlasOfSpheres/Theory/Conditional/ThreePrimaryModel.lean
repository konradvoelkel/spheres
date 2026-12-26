import AtlasOfSpheres.Theory.Conditional.ThreePrimary
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.HomologicalComplex.Double
import TauCeti.Algebra.Homology.SpectralSequence.ZeroDifferentials

/-!
# The hypotheses for the stems 109 and 110 do not contradict each other

From contradictory hypotheses everything follows. This file excludes that for `ThreePrimary.lean`:
there is a spectral sequence with all the properties (`exists_model`). It is a direct sum of simple
pieces, _not_ the Adams–Novikov spectral sequence, so nothing here says that the hypotheses are
true.

The same spectral sequence also converges to $`\mathbb{Z}/9` in the stem 110
(`exists_model_zmod_nine`). So without `Lift110` the hypotheses do not give the group: the input on
extensions is needed, and the theorem does not hide it.

## Main definitions

* `StemSpectralSequence.add`, `StemSpectralSequence.pair`, `StemSpectralSequence.constant`: direct
  sums, two classes of which one kills the other, permanent classes.
* `model`: the surviving classes and four pairs, one for each differential of `PageInputs`.

## Generality

The pieces are general for this indexing; every finite list of classes and differentials between
pairs of them gives a model in the same way.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits

noncomputable section

/-- The group $`\mathbb{Z}/3` as an object. -/
abbrev Z3 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 3)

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

/-- Two classes, at $`x` and at $`x + (-1, r_0)`, with an isomorphism as differential. -/
def pairComplex (x : ℤ × ℤ) (r₀ : ℤ) : HomologicalComplex AddCommGrpCat.{0} (stemShape r₀) :=
  HomologicalComplex.double (c := stemShape r₀) (i₀ := x) (i₁ := x + (-1, r₀)) (𝟙 Z3) rfl

/-- The groups of a pair off the page $`r_0`: the two classes before it, zero after it. -/
def pairX (x : ℤ × ℤ) (r₀ r : ℤ) (k : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if r < r₀ then (pairComplex x r₀).X k else AddCommGrpCat.of PUnit

/-- The page $`r` of a pair: both classes with no differential before the page $`r_0`, the
isomorphism on it, zero after it. -/
def pairPage (x : ℤ × ℤ) (r₀ r : ℤ) : HomologicalComplex AddCommGrpCat.{0} (stemShape r) :=
  if h : r = r₀ then h ▸ pairComplex x r₀ else zeroPage (pairX x r₀ r) r

lemma pairPage_self (x : ℤ × ℤ) (r₀ : ℤ) : pairPage x r₀ r₀ = pairComplex x r₀ := by
  rw [pairPage, dite_eq_left rfl]

lemma pairPage_ne (x : ℤ × ℤ) {r₀ r : ℤ} (h : r ≠ r₀) :
    pairPage x r₀ r = zeroPage (pairX x r₀ r) r := by
  rw [pairPage, dite_eq_right h]

/-- Up to the page $`r_0` the groups are the same. -/
lemma pairPage_X (x : ℤ × ℤ) {r₀ r : ℤ} (h : r ≤ r₀) (k : ℤ × ℤ) :
    (pairPage x r₀ r).X k = (pairComplex x r₀).X k := by
  rcases h.eq_or_lt with rfl | h
  · rw [pairPage_self]
  · rw [pairPage_ne x h.ne]
    exact ite_eq_left h

/-- After the page $`r_0` the groups are zero. -/
lemma isZero_pairPage_X (x : ℤ × ℤ) {r₀ r : ℤ} (h : r₀ < r) (k : ℤ × ℤ) :
    IsZero ((pairPage x r₀ r).X k) := by
  rw [pairPage_ne x h.ne', show (zeroPage (pairX x r₀ r) r).X k = AddCommGrpCat.of PUnit from
    ite_eq_right h.not_gt]
  exact isZero_punit

/-- The homology of a page of a pair is the next page. -/
lemma nonempty_pairPage_iso (x : ℤ × ℤ) (r₀ r r' : ℤ) (h : r + 1 = r') (k : ℤ × ℤ) :
    Nonempty ((pairPage x r₀ r).homology k ≅ (pairPage x r₀ r').X k) := by
  by_cases h0 : r = r₀
  · subst h0
    refine ⟨IsZero.iso ?_ (isZero_pairPage_X x (by lia) k)⟩
    rw [pairPage_self]
    exact (HomologicalComplex.acyclic_double_of_isIso (𝟙 Z3) _ (by simp [Prod.ext_iff])
      k).isZero_homology
  · have e : (pairPage x r₀ r).homology k ≅ (pairPage x r₀ r).X k := by
      rw [pairPage_ne x h0]
      exact zeroPageIso _ r k
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact ⟨e ≪≫ eqToIso ((pairPage_X x h1.le k).trans (pairPage_X x (by lia) k).symm)⟩
    · exact ⟨e ≪≫ (isZero_pairPage_X x h1 k).iso (isZero_pairPage_X x (by lia) k)⟩

/-- *A pair*: a class $`\mathbb{Z}/3` at $`x` and one at $`x + (-1, r_0)`, with an isomorphism as
$`d_{r_0}`. -/
def pair (x : ℤ × ℤ) (r₀ : ℤ) : StemSpectralSequence where
  page r _ := pairPage x r₀ r
  iso r r' k h _ := (nonempty_pairPage_iso x r₀ r r' h k).some

/-- The order of the groups of a pair up to the page $`r_0`. -/
lemma card_pair (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) (h : r ≤ r₀) (k : ℤ × ℤ) :
    Nat.card ((pair x r₀).group r k) = if k = x ∨ k = x + (-1, r₀) then 3 else 1 := by
  have h1 : Nat.card ((pair x r₀).group r k) = Nat.card ((pairComplex x r₀).X k) :=
    congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (pairPage_X x h k)
  have hne : x ≠ x + (-1, r₀) := by simp [Prod.ext_iff]
  rw [h1]
  split_ifs with hk
  · rcases hk with rfl | rfl
    · exact (Nat.card_congr (HomologicalComplex.doubleXIso₀ (c := stemShape r₀) (𝟙 Z3)
        rfl).addCommGroupIsoToAddEquiv.toEquiv).trans (Nat.card_zmod 3)
    · exact (Nat.card_congr (HomologicalComplex.doubleXIso₁ (c := stemShape r₀) (𝟙 Z3)
        rfl hne).addCommGroupIsoToAddEquiv.toEquiv).trans (Nat.card_zmod 3)
  · have := subsingleton_of_isZero' (HomologicalComplex.isZero_double_X
      (c := stemShape r₀) (i₀ := x) (i₁ := x + (-1, r₀)) (𝟙 Z3) rfl k (by tauto) (by tauto))
    exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩

/-- After the page $`r_0` the groups of a pair are trivial. -/
lemma card_pair_of_lt (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) (h : r₀ < r) (k : ℤ × ℤ) :
    Nat.card ((pair x r₀).group r k) = 1 := by
  have := subsingleton_of_isZero' (isZero_pairPage_X x h k)
  exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩

/-- The differential $`d_{r_0}` of a pair is not zero. -/
lemma pair_diff_ne_zero (x : ℤ × ℤ) {r₀ : ℤ} (hr : 2 ≤ r₀) :
    (pair x r₀).diff r₀ x (x + (-1, r₀)) ≠ 0 := by
  intro h
  have hne : x ≠ x + (-1, r₀) := by simp [Prod.ext_iff]
  have h1 : (pairPage x r₀ r₀).d x (x + (-1, r₀)) = 0 := AddCommGrpCat.hom_ext h
  rw [pairPage_self, pairComplex, HomologicalComplex.double_d _ _ hne] at h1
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h1
  have h2 := congrArg (fun f : Z3 ⟶ Z3 ↦ f.hom (1 : ZMod 3)) h1
  exact absurd h2 (by decide : (1 : ZMod 3) ≠ 0)

/-- *Permanent classes*: a spectral sequence without differentials. -/
def constant (X : ℤ × ℤ → AddCommGrpCat.{0}) : StemSpectralSequence where
  page r _ := zeroPage X r
  iso r _ k _ _ := zeroPageIso X r k

/-- The order of the groups of a direct sum. -/
lemma card_add (E E' : StemSpectralSequence) {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Nat.card ((E.add E').group r x) = Nat.card (E.group r x) * Nat.card (E'.group r x) := by
  rw [Nat.card_congr (addEquiv E E' r x hr).toEquiv, Nat.card_prod]

/-- All groups of the spectral sequence are killed by $`3`. -/
def KilledByThree (E : StemSpectralSequence) : Prop :=
  ∀ (r : ℤ) (hr : 2 ≤ r) (x : ℤ × ℤ) (g : E.group r x), 3 • g = 0

lemma KilledByThree.add {E E' : StemSpectralSequence} (h : E.KilledByThree)
    (h' : E'.KilledByThree) : (E.add E').KilledByThree := fun r hr x g ↦ by
  apply (addEquiv E E' r x hr).injective
  rw [map_nsmul, map_zero]
  exact Prod.ext (h r hr x _) (h' r hr x _)

lemma killedByThree_pair (x : ℤ × ℤ) (r₀ : ℤ) : (pair x r₀).KilledByThree := fun r hr k g ↦ by
  have h : Nat.card ((pair x r₀).group r k) ∣ 3 := by
    rcases le_or_gt r r₀ with h | h
    · rw [card_pair x hr h]
      split_ifs <;> norm_num
    · rw [card_pair_of_lt x hr h]
      norm_num
  obtain ⟨m, hm⟩ := h
  rw [hm, mul_comm, mul_nsmul', card_nsmul_eq_zero', nsmul_zero]

end StemSpectralSequence

open StemSpectralSequence

/-! ## The model -/

/-- The classes of the model that survive, with their exponents: $`(\mathbb{Z}/3)^m` at $`x`. -/
def survivors : List ((ℤ × ℤ) × ℕ) :=
  [((107, 1), 4), ((107, 5), 1), ((107, 13), 1), ((108, 4), 1), ((109, 3), 2), ((109, 7), 1),
   ((110, 2), 1), ((110, 6), 1), ((111, 1), 1), ((111, 9), 2)]

/-- The exponent of the surviving group at $`x`. -/
def exponent (x : ℤ × ℤ) : ℕ := (survivors.lookup x).getD 0

/-- The surviving classes, without differentials. -/
def survivorSequence : StemSpectralSequence :=
  constant fun x ↦ AddCommGrpCat.of (Fin (exponent x) → ZMod 3)

/-- *The model*: the surviving classes and four pairs, one for each differential of `PageInputs`. -/
def model : StemSpectralSequence :=
  (((survivorSequence.add (pair (109, 7) 5)).add (pair (108, 12) 5)).add (pair (110, 14) 5)).add
    (pair (111, 13) 9)

lemma card_survivorSequence {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Nat.card (survivorSequence.group r x) = 3 ^ exponent x := by
  change Nat.card (Fin (exponent x) → ZMod 3) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

lemma killedByThree_model : model.KilledByThree := by
  refine .add (.add (.add (.add ?_ ?_) ?_) ?_) ?_
  · intro r hr x g
    exact funext fun i ↦ ZModModule.char_nsmul_eq_zero 3 ((g : Fin (exponent x) → ZMod 3) i)
  all_goals exact killedByThree_pair _ _

/-- The page $`2` of the model has the orders of the table. -/
lemma card_model_two (x : ℤ × ℤ) : Nat.card (model.group 2 x) = orderE2 x := by
  rw [model, card_add _ _ le_rfl, card_add _ _ le_rfl, card_add _ _ le_rfl, card_add _ _ le_rfl,
    card_survivorSequence le_rfl, card_pair _ le_rfl (by lia), card_pair _ le_rfl (by lia),
    card_pair _ le_rfl (by lia), card_pair _ le_rfl (by lia)]
  by_cases hx : ∃ p ∈ tableE2, p.1 = x
  · obtain ⟨p, hp, rfl⟩ := hx
    revert p
    decide
  · push Not at hx
    rw [orderE2_eq_one hx]
    simp only [tableE2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hx
    have h0 : exponent x = 0 := by
      rw [exponent, List.lookup_eq_none_iff.2 fun p hp ↦ ?_]
      · rfl
      · simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Ne.symm, hx]
    rw [h0]
    simp only [Prod.mk_add_mk, Int.reduceAdd]
    grind

/-- On the pages from $`10` on the surviving classes are left. -/
lemma card_model_late {r : ℤ} (hr : 2 ≤ r) (h : 10 ≤ r) (x : ℤ × ℤ) :
    Nat.card (model.group r x) = 3 ^ exponent x := by
  rw [model, card_add _ _ hr, card_add _ _ hr, card_add _ _ hr, card_add _ _ hr,
    card_survivorSequence hr, card_pair_of_lt _ hr (by lia), card_pair_of_lt _ hr (by lia),
    card_pair_of_lt _ hr (by lia), card_pair_of_lt _ hr (by lia)]
  simp only [mul_one]

/-- *The model has all the properties of `PageInputs`.* -/
theorem pageInputs_model : PageInputs model where
  order_E2 _ _ _ _ := card_model_two _
  d5_108_12 := add_diff_ne_zero_left (by lia) (add_diff_ne_zero_left (by lia)
    (add_diff_ne_zero_right (by lia) (pair_diff_ne_zero (108, 12) (by lia))))
  d5_109_7 := add_diff_ne_zero_left (by lia) (add_diff_ne_zero_left (by lia)
    (add_diff_ne_zero_left (by lia) (add_diff_ne_zero_right (by lia)
      (pair_diff_ne_zero (109, 7) (by lia)))))
  d5_110_14 := add_diff_ne_zero_left (by lia) (add_diff_ne_zero_right (by lia)
    (pair_diff_ne_zero (110, 14) (by lia)))
  d9_111_13 := add_diff_ne_zero_right (by lia) (pair_diff_ne_zero (111, 13) (by lia))
  d5_110_2 := by
    refine add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia)
      (add_diff_eq_zero (by lia) rfl ?_) ?_) ?_) ?_
    all_goals
      exact eq_zero_of_card_eq_one _ (.inl ((card_pair _ (by lia) (by lia) _).trans (by decide)))
  d5_111_1 := by
    refine add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia)
      (add_diff_eq_zero (by lia) rfl ?_) ?_) ?_) ?_
    all_goals
      exact eq_zero_of_card_eq_one _ (.inl ((card_pair _ (by lia) (by lia) _).trans (by decide)))

/-- The model converges to every group with a finite filtration whose quotients are killed by $`3`
and have the orders of the surviving classes. -/
def convergesToModel {G : Type*} [AddCommGroup G] {n : ℤ} (F : FiniteFiltration G)
    (h3 : ∀ s (g : F.Gr s), 3 • g = 0) (h : ∀ s, Nat.card (F.Gr s) = 3 ^ exponent (n, s)) :
    ConvergesTo model n G where
  toFiniteFiltration := F
  gr_equiv s := ⟨10, fun r hr h10 ↦ by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨e⟩ := nonempty_addEquiv_of_card (h s) (h3 s)
    obtain ⟨e'⟩ := nonempty_addEquiv_of_card (card_model_late hr h10 (n, s))
      (killedByThree_model r hr (n, s))
    exact ⟨e.trans e'.symm⟩⟩

/-- The exponents of the model in the stems 109 and 110. -/
lemma exponent_eq (s : ℤ) :
    exponent (109, s) = (if s = 3 then 2 else if s = 7 then 1 else 0) ∧
    exponent (110, s) = if s = 2 then 1 else if s = 6 then 1 else 0 := by
  have h0 : ∀ {x : ℤ × ℤ}, (∀ p ∈ survivors, p.1 ≠ x) → exponent x = 0 := fun hx ↦ by
    rw [exponent, List.lookup_eq_none_iff.2 fun p hp ↦ by simpa using (hx p hp).symm]
    rfl
  constructor <;> split_ifs with h1 h2 <;> first
    | (subst h1; rfl)
    | (subst h2; rfl)
    | (refine h0 ?_
       simp only [survivors, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
         ne_eq, Prod.mk.injEq, and_true]
       lia)

/-- The second factor of a product $`A \times \mathbb{Z}/3`. -/
abbrev secondFactor (A : Type*) [AddCommGroup A] : AddSubgroup (A × ZMod 3) := .prod ⊥ ⊤

lemma card_secondFactor (A : Type*) [AddCommGroup A] : Nat.card (secondFactor A) = 3 := by
  rw [Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, AddSubgroup.card_bot,
    AddSubgroup.card_top, Nat.card_zmod]

lemma index_secondFactor (A : Type*) [AddCommGroup A] : (secondFactor A).index = Nat.card A :=
  Nat.eq_of_mul_eq_mul_right (show 0 < 3 by lia) (by
    have h := (secondFactor A).index_mul_card
    rwa [card_secondFactor, Nat.card_prod, Nat.card_zmod] at h)

/-- The model converges to $`A \times \mathbb{Z}/3` with $`A` killed by $`3` in the lower
filtration. -/
def convergesToProd {A : Type*} [AddCommGroup A] [Finite A] (hA : ∀ x : A, 3 • x = 0) {n a b : ℤ}
    (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ s, 3 ^ exponent (n, s) = if s = a then Nat.card A else if s = b then 3 else 1) :
    ConvergesTo model n (A × ZMod 3) :=
  convergesToModel (twoStep (secondFactor A) ha hab)
    (fun s g ↦ by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
      rw [← QuotientAddGroup.mk_nsmul, show 3 • g = 0 from Subtype.ext
        (Prod.ext (hA _) (ZModModule.char_nsmul_eq_zero 3 _)), QuotientAddGroup.mk_zero])
    fun s ↦ by rw [card_gr_twoStep, card_secondFactor, index_secondFactor, h]

/-- *The hypotheses for both stems are consistent.* One spectral sequence has all the properties of
`PageInputs`, converges to $`(\mathbb{Z}/3)^2` in the stem 110 and to $`(\mathbb{Z}/3)^3` in the
stem 109, and has the lifts. -/
theorem exists_model : ∃ E, PageInputs E ∧
    (∃ C : ConvergesTo E 110 (ZMod 3 × ZMod 3), Lift110 C) ∧
    ∃ C : ConvergesTo E 109 ((ZMod 3 × ZMod 3) × ZMod 3), Lifts109 C := by
  refine ⟨model, pageInputs_model, ⟨convergesToProd (a := 2) (b := 6) (by decide) (by lia) (by lia)
    fun s ↦ ?_, (1, 0), by decide, ?_, ?_⟩, convergesToProd (a := 3) (b := 7) (by decide) (by lia)
    (by lia) fun s ↦ ?_, ((1, 0), 0), ((0, 1), 0), by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [(exponent_eq s).2, Nat.card_zmod]
    split_ifs <;> rfl
  · exact AddSubgroup.mem_top _
  · change _ ∉ secondFactor (ZMod 3)
    rw [AddSubgroup.mem_prod]
    exact fun h ↦ absurd (AddSubgroup.mem_bot.1 h.1) (by decide)
  · rw [(exponent_eq s).1, Nat.card_prod, Nat.card_zmod]
    split_ifs <;> rfl
  · exact AddSubgroup.mem_top _
  · exact AddSubgroup.mem_top _
  · change _ ∉ secondFactor (ZMod 3 × ZMod 3)
    rw [AddSubgroup.mem_prod]
    exact fun h ↦ absurd (AddSubgroup.mem_bot.1 h.1) (by decide)
  · change _ ∉ secondFactor (ZMod 3 × ZMod 3) ⊔ _
    let f : (ZMod 3 × ZMod 3) × ZMod 3 →+ ZMod 3 := (AddMonoidHom.snd _ _).comp (.fst _ _)
    have h : secondFactor (ZMod 3 × ZMod 3) ⊔ .zmultiples ((1, 0), 0) ≤ f.ker := by
      refine sup_le (fun g hg ↦ ?_) (AddSubgroup.zmultiples_le_of_mem rfl)
      exact congrArg Prod.snd (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hg).1)
    exact fun h1 ↦ absurd (h h1 : f ((0, 1), 0) = 0) (by decide)

/-- *Without the lift the group is not determined*: the same pages converge to $`\mathbb{Z}/9` in
the stem 110. This happens in nature, in the stem 75 (`exists_filtration_zmod_nine`). -/
theorem exists_model_zmod_nine : ∃ E, PageInputs E ∧ Nonempty (ConvergesTo E 110 (ZMod 9)) := by
  refine ⟨model, pageInputs_model, ⟨convergesToModel
    (twoStep threeInNine (a := 2) (b := 6) (by lia) (by lia)) (fun s g ↦ ?_) fun s ↦ ?_⟩⟩
  · have h := card_nsmul_eq_zero' (x := g)
    rw [card_gr_twoStep, card_threeInNine, index_threeInNine] at h
    split_ifs at h with h1 h2
    · exact h
    · exact h
    · rw [one_nsmul] at h
      rw [h, nsmul_zero]
  · rw [card_gr_twoStep, card_threeInNine, index_threeInNine, (exponent_eq s).2]
    split_ifs <;> rfl

end

end AtlasOfSpheres.Conditional
