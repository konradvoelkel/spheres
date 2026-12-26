import AtlasOfSpheres.Theory.Conditional.FiltrationPieces
import AtlasOfSpheres.Theory.Conditional.RowsModel
import AtlasOfSpheres.Theory.Conditional.ThreePrimaryModel
import AtlasOfSpheres.Theory.Conditional.ThreePrimaryRange

/-!
# The hypotheses for the stems 109 to 158 do not contradict each other

One spectral sequence has all the properties of `RangeInputs` and converges in each of the 50 stems
to the group of the theorem, with the inputs on extensions (`exists_model_range`). It is a direct
sum of simple pieces, _not_ the Adams–Novikov spectral sequence, so nothing here says that the
hypotheses are true.

The same spectral sequence also converges to $`\mathbb{Z}/9` in the stems 110 and 111
(`exists_model_range_zmod_nine`). So neither the lift in the stem 110 nor the splitting of the image
of $`J` in the stem 111 follows from the table.

## Generality

The model is for this one table.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits StemSpectralSequence RankTable

noncomputable section

/-! ## The spectral sequence -/

/-- A group of order $`3^k` for the place $`x`: cyclic in filtration 1 and at $`(141, 3)`, killed by
$`3` elsewhere. -/
def placeGroup (x : ℤ × ℤ) (k : ℕ) : AddCommGrpCat.{0} :=
  if x.2 = 1 ∨ x = (141, 3) then AddCommGrpCat.of (ZMod (3 ^ k))
  else AddCommGrpCat.of (Fin k → ZMod 3)

lemma card_placeGroup (x : ℤ × ℤ) (k : ℕ) : Nat.card (placeGroup x k) = 3 ^ k := by
  rw [placeGroup]
  split_ifs
  · exact Nat.card_zmod _
  · change Nat.card (Fin k → ZMod 3) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

lemma isAddCyclic_placeGroup {x : ℤ × ℤ} (h : x.2 = 1 ∨ x = (141, 3)) (k : ℕ) :
    IsAddCyclic (placeGroup x k) := by
  rw [placeGroup, ite_eq_left h]
  exact inferInstanceAs (IsAddCyclic (ZMod (3 ^ k)))

lemma killed_placeGroup {x : ℤ × ℤ} (h : ¬ (x.2 = 1 ∨ x = (141, 3))) (k : ℕ) :
    ∀ g : placeGroup x k, 3 • g = 0 := by
  rw [placeGroup, ite_eq_right h]
  exact fun g ↦ funext fun i ↦ ZModModule.char_nsmul_eq_zero 3 ((g : Fin k → ZMod 3) i)

/-- What survives at a place. -/
def leftGroup (x : ℤ × ℤ) : AddCommGrpCat.{0} := placeGroup x (range3.left 32 x)

lemma card_leftGroup (x : ℤ × ℤ) : Nat.card (leftGroup x) = 3 ^ range3.left 32 x :=
  card_placeGroup _ _

/-- Several pairs at one place. -/
def pairs (x : ℤ × ℤ) (r : ℤ) : ℕ → StemSpectralSequence
  | 0 => constant fun _ ↦ AddCommGrpCat.of PUnit
  | k + 1 => (pair Z3 x r).add (pairs x r k)

/-- The model for a list of differentials. -/
def ranksModel (L : List ((ℤ × ℤ × ℤ) × ℕ)) : StemSpectralSequence :=
  L.foldr (fun e E ↦ (pairs e.1.2 e.1.1 e.2).add E) (constant leftGroup)

/-- *The model for the stems 109 to 158.* -/
def rangeModel : StemSpectralSequence := ranksModel ranks3

lemma card_Z3 : Nat.card Z3 = 3 := Nat.card_zmod 3

lemma card_pairs (x : ℤ × ℤ) {r₀ : ℤ} (h : 2 ≤ r₀) (k : ℕ) (y : ℤ × ℤ) :
    Nat.card ((pairs x r₀ k).group 2 y) = 3 ^ if y = x ∨ y = x + (-1, r₀) then k else 0 := by
  induction k with
  | zero =>
    rw [ite_self, pow_zero]
    exact Nat.card_unique (α := PUnit)
  | succ k ih =>
    rw [pairs, card_add _ _ le_rfl, ih, card_pair Z3 x le_rfl h, card_Z3]
    split_ifs <;> ring

lemma card_pairs_of_lt (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) (h : r₀ < r) (k : ℕ) (y : ℤ × ℤ) :
    Nat.card ((pairs x r₀ k).group r y) = 1 := by
  induction k with
  | zero => exact Nat.card_unique (α := PUnit)
  | succ k ih => rw [pairs, card_add _ _ hr, ih, card_pair_of_lt Z3 x hr h]

lemma card_range_pairs (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) (k : ℕ) (y : ℤ × ℤ) :
    Nat.card ((pairs x r₀ k).diff r y (y + (-1, r))).range =
      3 ^ if (r₀, x) = (r, y) then k else 0 := by
  induction k with
  | zero => rw [pairs, card_range_constant _ hr, ite_self, pow_zero]
  | succ k ih =>
    rw [pairs, card_range_add _ _ hr, ih, card_range_pair Z3 x hr rfl, card_Z3]
    simp only [Prod.mk.injEq, eq_comm (a := r₀), eq_comm (a := x)]
    split_ifs <;> ring

lemma killedBy_pairs (x : ℤ × ℤ) (r₀ : ℤ) (k : ℕ) : (pairs x r₀ k).KilledBy 3 := by
  induction k with
  | zero => exact killedBy_constant fun _ _ ↦ rfl
  | succ k ih => exact KilledBy.add (card_Z3 ▸ killedBy_pair Z3 _ _) ih

variable {L : List ((ℤ × ℤ × ℤ) × ℕ)}

lemma card_ranksModel_two (hL : ∀ e ∈ L, 2 ≤ e.1.1 ∧ e.1.1 < 32) (y : ℤ × ℤ) :
    Nat.card ((ranksModel L).group 2 y) =
      3 ^ (({ range3 with ranks := L } : RankTable).used 32 y + range3.left 32 y) := by
  induction L with
  | nil => exact (card_leftGroup y).trans (by simp [used])
  | cons e L ih =>
    rw [ranksModel, List.foldr_cons, card_add _ _ le_rfl, card_pairs _ (hL e (by simp)).1]
    have h := ih fun e he ↦ hL e (by simp [he])
    rw [ranksModel] at h
    rw [h, ← pow_add, ← add_assoc]
    congr 2
    simp only [used, List.map_cons, List.sum_cons, (hL e (by simp)).2, true_and, eq_comm (a := y)]

lemma card_ranksModel_late (hL : ∀ e ∈ L, 2 ≤ e.1.1 ∧ e.1.1 < 32) {r : ℤ} (hr : 2 ≤ r)
    (h32 : 32 ≤ r) (y : ℤ × ℤ) :
    Nat.card ((ranksModel L).group r y) = Nat.card (leftGroup y) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [ranksModel, List.foldr_cons, card_add _ _ hr,
      card_pairs_of_lt _ hr ((hL e (by simp)).2.trans_le h32), one_mul]
    exact ih fun e he ↦ hL e (by simp [he])

lemma card_range_ranksModel {r : ℤ} (hr : 2 ≤ r) (y : ℤ × ℤ) :
    Nat.card ((ranksModel L).diff r y (y + (-1, r))).range =
      3 ^ ({ range3 with ranks := L } : RankTable).rank r y := by
  induction L with
  | nil => exact card_range_constant _ hr _ _
  | cons e L ih =>
    rw [ranksModel, List.foldr_cons, card_range_add _ _ hr, card_range_pairs _ hr]
    rw [ranksModel] at ih
    rw [ih, ← pow_add]
    rfl

/-- A place that no differential touches has the surviving group on every page. -/
lemma nonempty_ranksModel_equiv {r : ℤ} (hr : 2 ≤ r) {y : ℤ × ℤ}
    (h : r < 32 → ∀ e ∈ L, y ≠ e.1.2 ∧ y ≠ e.1.2 + (-1, e.1.1))
    (hL : ∀ e ∈ L, 2 ≤ e.1.1 ∧ e.1.1 < 32) :
    Nonempty ((ranksModel L).group r y ≃+ leftGroup y) := by
  induction L with
  | nil => exact ⟨AddEquiv.refl _⟩
  | cons e L ih =>
    obtain ⟨f⟩ := ih (fun h1 e he ↦ h h1 e (by simp [he])) fun e he ↦ hL e (by simp [he])
    have h1 : Nat.card ((pairs e.1.2 e.1.1 e.2).group r y) = 1 := by
      rcases lt_or_ge r 32 with h32 | h32
      · refine card_eq_one_of_le le_rfl hr ?_
        rw [card_pairs _ (hL e (by simp)).1, ite_eq_right, pow_zero]
        have := h h32 e (by simp)
        tauto
      · exact card_pairs_of_lt _ hr ((hL e (by simp)).2.trans_le h32) _ _
    have := (Nat.card_eq_one_iff_unique.1 h1).1
    have : Unique ((pairs e.1.2 e.1.1 e.2).group r y) := ⟨⟨0⟩, fun a ↦ Subsingleton.elim _ _⟩
    exact ⟨(addEquiv _ _ r y hr).trans (AddEquiv.uniqueProd.trans f)⟩

lemma ranks3_bounds : ∀ e ∈ ranks3, 2 ≤ e.1.1 ∧ e.1.1 < 32 := by decide +kernel

/-- No differential of the table touches filtration 1 or the place $`(141, 3)`. -/
lemma ranks3_avoid : ∀ e ∈ ranks3, ¬ (e.1.2.2 = 1 ∨ e.1.2 = (141, 3)) ∧
    ¬ ((e.1.2 + (-1, e.1.1)).2 = 1 ∨ e.1.2 + (-1, e.1.1) = (141, 3)) := by decide +kernel

/-- A place with a cyclic group that no differential touches is cyclic in the model. -/
lemma isAddCyclic_ranksModel {y : ℤ × ℤ} (hy : y.2 = 1 ∨ y = (141, 3))
    (h : ∀ e ∈ L, y ≠ e.1.2 ∧ y ≠ e.1.2 + (-1, e.1.1))
    (hL : ∀ e ∈ L, 2 ≤ e.1.1 ∧ e.1.1 < 32) : IsAddCyclic ((ranksModel L).group 2 y) := by
  obtain ⟨f⟩ := nonempty_ranksModel_equiv (r := 2) (y := y) le_rfl (fun _ ↦ h) hL
  have : IsAddCyclic (leftGroup y) := isAddCyclic_placeGroup hy _
  exact isAddCyclic_of_surjective f.symm.toAddMonoidHom f.symm.surjective

/-- In filtration 1 and at $`(141, 3)` the model is cyclic. -/
lemma isAddCyclic_rangeModel {y : ℤ × ℤ} (hy : y.2 = 1 ∨ y = (141, 3)) :
    IsAddCyclic (rangeModel.group 2 y) := by
  refine isAddCyclic_ranksModel hy (fun e he ↦ ?_) ranks3_bounds
  have h1 := ranks3_avoid e he
  constructor
  · rintro rfl
    exact h1.1 hy
  · rintro rfl
    exact h1.2 hy

lemma killed_ranksModel {y : ℤ × ℤ} (h : ∀ g : leftGroup y, 3 • g = 0) {r : ℤ} (hr : 2 ≤ r)
    (L : List ((ℤ × ℤ × ℤ) × ℕ)) : ∀ g : (ranksModel L).group r y, 3 • g = 0 := by
  induction L with
  | nil => exact h
  | cons e L ih =>
    change ∀ g : ((pairs e.1.2 e.1.1 e.2).add (ranksModel L)).group r y, 3 • g = 0
    intro g
    apply (addEquiv _ _ r y hr).injective
    rw [map_nsmul, map_zero]
    exact Prod.ext (killedBy_pairs _ _ _ r hr _ _) (ih _)

/-- The differentials of the table take away no more than there is. -/
lemma used_le_length {x : ℤ × ℤ} (h : 108 ≤ x.1) : range3.used 32 x ≤ range3.length x := by
  have h0 : (ranks3.all fun e ↦
      Nat.ble (usedB ranks3 32 e.1.2.1 e.1.2.2) (lengthB lengths3 e.1.2.1 e.1.2.2) &&
      (Int.beq' e.1.2.1 108 || Nat.ble (usedB ranks3 32 (e.1.2.1 + -1) (e.1.2.2 + e.1.1))
        (lengthB lengths3 (e.1.2.1 + -1) (e.1.2.2 + e.1.1)))) = true := by decide +kernel
  by_contra h1
  have h2 : range3.used 32 x ≠ 0 := by lia
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ range3.ranks.map fun e : (ℤ × ℤ × ℤ) × ℕ ↦
      if e.1.1 < 32 ∧ (e.1.2 = x ∨ e.1.2 + (-1, e.1.1) = x) then e.2 else 0, k ≠ 0 := by
    by_contra! h3
    exact h2 (List.sum_eq_zero h3)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
  have h3 := List.all_eq_true.1 h0 e he
  rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, Int.beq'_eq] at h3
  rcases (ite_ne_right_iff.1 hk0).1.2 with h4 | h4
  · have h5 := h3.1
    rw [show ranks3 = range3.ranks from rfl, show lengths3 = range3.lengths from rfl, usedB_eq,
      lengthB_eq] at h5
    subst h4
    exact h1 h5
  · subst h4
    have h5 := h3.2.resolve_left fun h6 ↦ by
      rw [Prod.fst_add, h6] at h
      norm_num at h
    rw [show ranks3 = range3.ranks from rfl, show lengths3 = range3.lengths from rfl, usedB_eq,
      lengthB_eq] at h5
    exact h1 h5

/-- *The model has all the properties of `RangeInputs`.* -/
theorem rangeInputs_model : RangeInputs rangeModel where
  table :=
    { order := fun n s h1 _ ↦ by
        rw [rangeModel, card_ranksModel_two ranks3_bounds]
        change 3 ^ (range3.used 32 (n, s) + range3.left 32 (n, s)) = _
        have := used_le_length (x := (n, s)) (by simpa [range3] using h1)
        rw [left, Nat.add_sub_cancel' this]
      rank := fun e _ hr ↦ card_range_ranksModel hr _
      zero := fun z hz hr ↦ by
        have h0 : range3.rank z.1 z.2 = 0 := by
          have h1 : (zeros3.all fun z ↦ Nat.beq (rankB ranks3 z.1 z.2.1 z.2.2) 0) = true := by
            decide +kernel
          have h2 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h1 z hz)
          rwa [show ranks3 = range3.ranks from rfl, rankB_eq] at h2
        have h1 := card_range_ranksModel (L := ranks3) hr z.2
        change _ = 3 ^ range3.rank z.1 z.2 at h1
        rw [h0, pow_zero] at h1
        exact AddMonoidHom.range_eq_bot_iff.1 (AddSubgroup.card_eq_one.1 h1) }
  killed n s _ _ hs hn := killed_ranksModel (killed_placeGroup (by
    rintro (h1 | h1)
    · exact absurd h1 (by dsimp only; lia)
    · exact hn (h1 ▸ by decide)) _) le_rfl ranks3
  cyclic n _ _ := isAddCyclic_rangeModel (.inl rfl)
  cyclic_141 := isAddCyclic_rangeModel (.inr rfl)

/-- The model converges to every group with a finite filtration whose quotients are the surviving
groups. -/
def convergesToRangeModel {G : Type*} [AddCommGroup G] {n : ℤ} (F : FiniteFiltration G)
    (h : ∀ s, Nonempty (F.Gr s ≃+ leftGroup (n, s))) : ConvergesTo rangeModel n G where
  toFiniteFiltration := F
  gr_equiv s := ⟨32, fun r hr h32 ↦ by
    obtain ⟨e⟩ := h s
    obtain ⟨f⟩ := nonempty_ranksModel_equiv (L := ranks3) hr (y := (n, s))
      (fun h1 ↦ absurd h32 h1.not_ge) ranks3_bounds
    exact ⟨e.trans f.symm⟩⟩

/-! ## The groups -/

/-- The group $`\mathbb{Z}/3` in the filtration $`a`. -/
def oneStep3 {a : ℤ} (ha : 0 ≤ a) : FiniteFiltration (ZMod 3) := twoStep ⊥ ha (lt_add_one a)

lemma card_gr_oneStep3 {a : ℤ} (ha : 0 ≤ a) (s : ℤ) :
    Nat.card ((oneStep3 ha).Gr s) = if s = a then 3 else 1 := by
  rw [oneStep3, card_gr_twoStep, AddSubgroup.index_bot, Nat.card_zmod, AddSubgroup.card_bot,
    ite_self]

/-- The filtration of $`\mathbb{Z}/3^k \oplus (\mathbb{Z}/3)^m` with the cyclic summand in
filtration $`c` and the others in the filtrations of the list. -/
def planFiltration (k : ℕ) {c : ℤ} (hc : 0 ≤ c) {D : List ℤ} (hD : ∀ d ∈ D, 0 ≤ d) :
    FiniteFiltration (ZMod (3 ^ k) × (Fin D.length → ZMod 3)) :=
  (twoStep ⊥ hc (lt_add_one c)).prod
    (.pi fun i ↦ oneStep3 (hD (D.get i) (D.get_mem i)))

lemma prod_ite_eq (s : ℤ) (D : List ℤ) :
    (D.map fun d ↦ if s = d then 3 else 1).prod = 3 ^ D.count s := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    rw [List.map_cons, List.prod_cons, ih, List.count_cons]
    by_cases h : s = d
    · simp [h, pow_succ, mul_comm]
    · simp [h, Ne.symm h]

section Plan

variable (k : ℕ) {c : ℤ} (hc : 0 ≤ c) {D : List ℤ} (hD : ∀ d ∈ D, 0 ≤ d)

lemma card_gr_planFiltration (s : ℤ) : Nat.card ((planFiltration k hc hD).Gr s) =
    (if s = c then 3 ^ k else 1) * 3 ^ D.count s := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by lia)⟩
  rw [planFiltration, FiniteFiltration.card_gr_prod, FiniteFiltration.card_gr_pi, card_gr_twoStep,
    AddSubgroup.index_bot, Nat.card_zmod, AddSubgroup.card_bot, ite_self]
  congr 1
  simp only [card_gr_oneStep3]
  exact (Fin.prod_univ_fun_getElem D fun d ↦ if s = d then 3 else 1).trans (prod_ite_eq s D)

/-- Above the filtration $`c` the first coordinate is zero. -/
lemma fst_eq_zero {s : ℤ} (hs : c < s) {g : ZMod (3 ^ k) × (Fin D.length → ZMod 3)}
    (hg : g ∈ (planFiltration k hc hD).stage s) : g.1 = 0 := by
  have h := (twoStep (⊥ : AddSubgroup (ZMod (3 ^ k))) hc (lt_add_one c)).antitone
    (show c + 1 ≤ s from hs) (AddSubgroup.mem_prod.1 hg).1
  change g.1 ∈ (if c + 1 ≤ c then ⊤ else if c + 1 ≤ c + 1 then ⊥ else ⊥ : AddSubgroup _) at h
  rw [ite_eq_right (by lia), ite_self] at h
  exact AddSubgroup.mem_bot.1 h

/-- The other summands are above the filtration $`c`. -/
lemma mem_stage_succ (hD' : ∀ d ∈ D, c < d) (v : Fin D.length → ZMod 3) :
    ((0, v) : ZMod (3 ^ k) × _) ∈ (planFiltration k hc hD).stage (c + 1) := by
  refine AddSubgroup.mem_prod.2 ⟨zero_mem _, fun i _ ↦ ?_⟩
  change v i ∈ (if c + 1 ≤ D.get i then ⊤ else if c + 1 ≤ D.get i + 1 then ⊥ else ⊥ : AddSubgroup _)
  rw [ite_eq_left (show c + 1 ≤ D.get i from hD' _ (D.get_mem i))]
  exact AddSubgroup.mem_top _

/-- The quotient in the filtration $`c` is cyclic. -/
lemma isAddCyclic_gr (hD' : ∀ d ∈ D, c < d) : IsAddCyclic ((planFiltration k hc hD).Gr c) := by
  set F := planFiltration k hc hD
  have htop : ∀ g, g ∈ F.stage c := fun g ↦ by
    refine AddSubgroup.mem_prod.2 ⟨?_, fun i _ ↦ ?_⟩
    · change g.1 ∈ (if c ≤ c then ⊤ else if c ≤ c + 1 then ⊥ else ⊥ : AddSubgroup _)
      rw [ite_eq_left le_rfl]
      exact AddSubgroup.mem_top _
    · change g.2 i ∈ (if c ≤ D.get i then ⊤ else if c ≤ D.get i + 1 then ⊥ else ⊥ : AddSubgroup _)
      rw [ite_eq_left (hD' _ (D.get_mem i)).le]
      exact AddSubgroup.mem_top _
  let f : ZMod (3 ^ k) →+ F.Gr c := (QuotientAddGroup.mk' _).comp
    ((AddMonoidHom.inl _ _).codRestrict (F.stage c) fun a ↦ htop _)
  refine isAddCyclic_of_surjective f fun g ↦ ?_
  obtain ⟨⟨⟨a, v⟩, hg⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine ⟨a, (QuotientAddGroup.eq (s := (F.stage (c + 1)).addSubgroupOf _)).2 ?_⟩
  have h := mem_stage_succ k hc hD hD' v
  rw [AddSubgroup.mem_addSubgroupOf]
  convert h using 1
  exact Prod.ext (neg_add_cancel a) (by simp)

end Plan

/-- The filtrations of the summands $`\mathbb{Z}/3` in a stem of the model. -/
def places (P : StemPlan) : List ℤ :=
  ((range3.filtrations P.stem).filter fun s ↦ Int.blt' P.cyclic s).flatMap fun s ↦
    List.replicate (range3.leftB 32 P.stem s) s

/-- The numbers in `plans3` against the table, once more: this is a computation. -/
lemma places_check : (plans3.all fun P ↦ Nat.beq (places P).length P.m &&
    Nat.beq (range3.leftB 32 P.stem P.cyclic) P.k &&
    (range3.filtrations P.stem).all (fun s ↦ Int.beq' s P.cyclic ||
      Nat.beq ((places P).count s) (range3.leftB 32 P.stem s)) &&
    (Int.beq' P.cyclic 1 || Int.beq' P.stem 141 && Int.beq' P.cyclic 3) &&
    (Int.beq' P.cyclic 3 || !Int.beq' P.stem 141)) = true := by decide +kernel

/-- In each stem the model converges to the group of the theorem, with the inputs on extensions. -/
theorem exists_convergesTo {P : StemPlan} (hP : P ∈ plans3) :
    ∃ C : ConvergesTo rangeModel P.stem (ZMod (3 ^ P.k) × (Fin P.m → ZMod 3)),
      Extensions 3 P C := by
  have h0 := List.all_eq_true.1 places_check P hP
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.beq_eq, Int.beq'_eq, leftB_eq,
    Bool.not_eq_true'] at h0
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h0
  have hD' : ∀ d ∈ places P, P.cyclic < d ∧ d ∈ range3.filtrations P.stem := fun d hd ↦ by
    obtain ⟨s, hs, hd⟩ := List.mem_flatMap.1 hd
    obtain rfl := List.eq_of_mem_replicate hd
    rw [List.mem_filter, Int.blt'_eq_true] at hs
    exact ⟨hs.2, hs.1⟩
  have hc : 1 ≤ P.cyclic := (cyclic_plans3 P hP).1
  have hD : ∀ d ∈ places P, 0 ≤ d := fun d hd ↦ by
    have := (hD' d hd).1
    lia
  have h6 : ∀ s, s ≠ P.cyclic → (places P).count s = range3.left 32 (P.stem, s) := fun s hs ↦ by
    by_cases h7 : s ∈ range3.filtrations P.stem
    · exact (h3 s h7).resolve_left hs
    · rw [left_eq_zero h7]
      exact List.count_eq_zero.2 fun h8 ↦ h7 (hD' s h8).2
  have h7 : (places P).count P.cyclic = 0 :=
    List.count_eq_zero.2 fun h8 ↦ (hD' _ h8).1.false
  have : NeZero (3 ^ P.k) := ⟨pow_ne_zero _ (by lia)⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← h1]
  let F := planFiltration P.k (by lia : 0 ≤ P.cyclic) hD
  have h8 : ∀ s, P.cyclic < s → F.stage s ≤ killedBy _ 3 := fun s hs g hg ↦ by
    refine Prod.ext ?_ (funext fun i ↦ ZModModule.char_nsmul_eq_zero 3 (g.2 i))
    change 3 • g.1 = 0
    rw [fst_eq_zero P.k _ hD hs hg, nsmul_zero]
  refine ⟨convergesToRangeModel F fun s ↦ ?_, fun s hs ↦ ?_, fun _ _ ↦ ⟨(1, 0), ?_, ?_⟩⟩
  · by_cases hs : s = P.cyclic
    · subst hs
      have h9 : IsAddCyclic (F.Gr P.cyclic) := isAddCyclic_gr P.k _ hD fun d hd ↦ (hD' d hd).1
      have h10 : IsAddCyclic (leftGroup (P.stem, P.cyclic)) := isAddCyclic_placeGroup (by
        rcases h4 with h4 | ⟨h4, h11⟩
        · exact .inl h4
        · exact .inr (Prod.ext h4 h11)) _
      refine ⟨addEquivOfAddCyclicCardEq ?_⟩
      rw [card_gr_planFiltration, card_leftGroup, h7, ite_eq_left rfl, h2, pow_zero, mul_one]
    · have h9 : Nat.card (F.Gr s) = 3 ^ range3.left 32 (P.stem, s) := by
        rw [card_gr_planFiltration, ite_eq_right hs, one_mul, h6 s hs]
      by_cases h10 : s = 1 ∨ (P.stem, s) = (141, 3)
      · -- there is nothing in this filtration
        have h11 : range3.left 32 (P.stem, s) = 0 := by
          rcases h10 with rfl | h10
          · rcases h4 with h4 | ⟨h4, -⟩
            · exact absurd h4.symm hs
            · rw [h4, ← leftB_eq]
              decide +kernel
          · obtain ⟨h12, h13⟩ := Prod.mk.inj h10
            rcases h5 with h5 | h5
            · exact absurd (h13.trans h5.symm) hs
            · rw [← Bool.not_eq_true, Int.beq'_eq] at h5
              exact absurd h12 h5
        have h12 := card_leftGroup (P.stem, s)
        rw [h11, pow_zero] at h9 h12
        have := (Nat.card_eq_one_iff_unique.1 h9).1
        have := (Nat.card_eq_one_iff_unique.1 h12).1
        exact ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _,
          fun _ ↦ Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
      · obtain ⟨e⟩ := nonempty_addEquiv_of_card h9 fun g ↦ by
          rcases lt_or_gt_of_ne hs with h11 | h11
          · have h12 : (places P).count s = 0 :=
              List.count_eq_zero.2 fun h13 ↦ h11.not_gt (hD' s h13).1
            rw [← h6 s hs, h12, pow_zero] at h9
            have := (Nat.card_eq_one_iff_unique.1 h9).1
            exact Subsingleton.elim _ _
          · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
            rw [← QuotientAddGroup.mk_nsmul, show 3 • g = 0 from Subtype.ext (h8 s h11 g.2),
              QuotientAddGroup.mk_zero]
        obtain ⟨e'⟩ := nonempty_addEquiv_of_card (card_leftGroup (P.stem, s))
          (killed_placeGroup h10 _)
        exact ⟨e.trans e'.symm⟩
  · refine le_sup_of_le_right (h8 s ?_)
    have h9 : (plans3.all fun P ↦ P.lifts.all fun s ↦ Int.blt' P.cyclic s) = true := by
      decide +kernel
    simpa using List.all_eq_true.1 (List.all_eq_true.1 h9 P hP) s hs
  · exact Prod.ext (by simp [← Nat.cast_smul_eq_nsmul (ZMod (3 ^ P.k))]) (nsmul_zero _)
  · refine (AddSubgroup.eq_top_iff' _).2 fun g ↦ ?_
    have h9 : g = (0, g.2) + g.1.val • ((1, 0) : ZMod (3 ^ P.k) × _) :=
      Prod.ext (by simp) (by simp)
    rw [h9]
    exact add_mem (AddSubgroup.mem_sup_left (mem_stage_succ P.k _ hD (fun d hd ↦ (hD' d hd).1) _))
      (AddSubgroup.mem_sup_right (nsmul_mem (AddSubgroup.mem_zmultiples _) _))

/-- *The hypotheses for all 50 stems are consistent.* -/
theorem exists_model_range : ∃ E, RangeInputs E ∧ ∀ P ∈ plans3,
    ∃ C : ConvergesTo E P.stem (ZMod (3 ^ P.k) × (Fin P.m → ZMod 3)), Extensions 3 P C :=
  ⟨rangeModel, rangeInputs_model, fun _ hP ↦ exists_convergesTo hP⟩

/-- *Without the inputs on extensions the groups are not determined*: the same pages converge to
$`\mathbb{Z}/9` in the stem 110, where a lift is missing, and in the stem 111, where the image of
$`J` does not split off. -/
theorem exists_model_range_zmod_nine : ∃ E, RangeInputs E ∧
    Nonempty (ConvergesTo E 110 (ZMod 9)) ∧ Nonempty (ConvergesTo E 111 (ZMod 9)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ (n a b : ℤ) (ha : 0 ≤ a) (hab : a < b),
      (∀ s ∈ range3.filtrations n, range3.left 32 (n, s) = if s = a ∨ s = b then 1 else 0) →
      a ∈ range3.filtrations n → b ∈ range3.filtrations n →
      Nonempty (ConvergesTo rangeModel n (ZMod 9)) := by
    intro n a b ha hab h h1 h2
    refine ⟨convergesToRangeModel (twoStep threeInNine ha hab) fun s ↦ ?_⟩
    have h3 : range3.left 32 (n, s) = if s = a ∨ s = b then 1 else 0 := by
      by_cases h4 : s ∈ range3.filtrations n
      · exact h s h4
      · rw [left_eq_zero h4, ite_eq_right]
        rintro (rfl | rfl)
        exacts [h4 h1, h4 h2]
    have h4 : Nat.card ((twoStep threeInNine ha hab).Gr s) = 3 ^ range3.left 32 (n, s) := by
      rw [card_gr_twoStep, card_threeInNine, index_threeInNine, h3]
      split_ifs <;> simp_all
    have h5 : ∀ {A : Type} [AddCommGroup A], Nat.card A = 3 ^ range3.left 32 (n, s) →
        ∀ g : A, 3 • g = 0 := fun hA g ↦ by
      have h6 := card_nsmul_eq_zero' (x := g)
      rw [hA, h3] at h6
      split_ifs at h6
      · exact h6
      · rw [pow_zero, one_nsmul] at h6
        rw [h6, nsmul_zero]
    obtain ⟨e⟩ := nonempty_addEquiv_of_card h4 (h5 h4)
    obtain ⟨e'⟩ := nonempty_addEquiv_of_card (card_leftGroup (n, s)) (h5 (card_leftGroup _))
    exact ⟨e.trans e'.symm⟩
  exact ⟨rangeModel, rangeInputs_model, key 110 2 6 (by lia) (by lia) (by decide +kernel)
    (by decide +kernel) (by decide +kernel), key 111 1 9 (by lia) (by lia) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

end

end AtlasOfSpheres.Conditional
