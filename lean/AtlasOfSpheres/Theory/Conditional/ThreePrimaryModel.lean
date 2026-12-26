import AtlasOfSpheres.Theory.Conditional.ModelPieces
import AtlasOfSpheres.Theory.Conditional.ThreePrimary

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

* `model`: the surviving classes and four pairs, one for each differential of `PageInputs`.

## Generality

The model is for this one table. Its pieces are general (`ModelPieces.lean`).
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits

noncomputable section

/-- The group $`\mathbb{Z}/3` as an object. -/
abbrev Z3 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 3)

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
  (((survivorSequence.add (pair Z3 (109, 7) 5)).add (pair Z3 (108, 12) 5)).add
    (pair Z3 (110, 14) 5)).add (pair Z3 (111, 13) 9)

lemma card_survivorSequence {r : ℤ} (hr : 2 ≤ r) (x : ℤ × ℤ) :
    Nat.card (survivorSequence.group r x) = 3 ^ exponent x := by
  change Nat.card (Fin (exponent x) → ZMod 3) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

lemma killedBy_model : model.KilledBy 3 := by
  refine .add (.add (.add (.add ?_ ?_) ?_) ?_) ?_
  · intro r hr x g
    exact funext fun i ↦ ZModModule.char_nsmul_eq_zero 3 ((g : Fin (exponent x) → ZMod 3) i)
  all_goals exact Nat.card_zmod 3 ▸ killedBy_pair Z3 _ _

/-- The page $`2` of the model has the orders of the table. -/
lemma card_model_two (x : ℤ × ℤ) : Nat.card (model.group 2 x) = orderE2 x := by
  rw [model, card_add _ _ le_rfl, card_add _ _ le_rfl, card_add _ _ le_rfl, card_add _ _ le_rfl,
    card_survivorSequence le_rfl, card_pair Z3 _ le_rfl (by lia), card_pair Z3 _ le_rfl (by lia),
    card_pair Z3 _ le_rfl (by lia), card_pair Z3 _ le_rfl (by lia)]
  simp only [show Nat.card Z3 = 3 from Nat.card_zmod 3]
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
    card_survivorSequence hr, card_pair_of_lt Z3 _ hr (by lia), card_pair_of_lt Z3 _ hr (by lia),
    card_pair_of_lt Z3 _ hr (by lia), card_pair_of_lt Z3 _ hr (by lia)]
  simp only [mul_one]

/-- *The model has all the properties of `PageInputs`.* -/
theorem pageInputs_model : PageInputs model where
  order_E2 _ _ _ _ := card_model_two _
  d5_108_12 := add_diff_ne_zero_left (by lia) (add_diff_ne_zero_left (by lia)
    (add_diff_ne_zero_right (by lia) (pair_diff_ne_zero Z3 (108, 12) (by lia))))
  d5_109_7 := add_diff_ne_zero_left (by lia) (add_diff_ne_zero_left (by lia)
    (add_diff_ne_zero_left (by lia) (add_diff_ne_zero_right (by lia)
      (pair_diff_ne_zero Z3 (109, 7) (by lia)))))
  d5_110_14 := add_diff_ne_zero_left (by lia) (add_diff_ne_zero_right (by lia)
    (pair_diff_ne_zero Z3 (110, 14) (by lia)))
  d9_111_13 := add_diff_ne_zero_right (by lia) (pair_diff_ne_zero Z3 (111, 13) (by lia))
  d5_110_2 := by
    refine add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia)
      (add_diff_eq_zero (by lia) rfl ?_) ?_) ?_) ?_
    all_goals
      exact eq_zero_of_card_eq_one _ (.inl ((card_pair Z3 _ (by lia) (by lia) _).trans (by decide)))
  d5_111_1 := by
    refine add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia) (add_diff_eq_zero (by lia)
      (add_diff_eq_zero (by lia) rfl ?_) ?_) ?_) ?_
    all_goals
      exact eq_zero_of_card_eq_one _ (.inl ((card_pair Z3 _ (by lia) (by lia) _).trans (by decide)))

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
      (killedBy_model r hr (n, s))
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
