import AtlasOfSpheres.Theory.Conditional.FiltrationPieces
import AtlasOfSpheres.Theory.Conditional.Reader
import AtlasOfSpheres.Theory.Conditional.RowsModel

/-!
# The hypotheses of the reader do not contradict each other

For a `StemTable` whose doubles can be arranged in chains there is a spectral sequence and a group
with all the properties `StemTable.Hypotheses` (`StemTable.exists_model`). So a theorem of
`CompleteStems.lean` is never true for the empty reason that its hypotheses exclude each other.

The group of the model is $`\bigoplus \mathbb{Z}/2^{l}`, one summand for each chain, where $`l` is
the number of classes in it. If the doubles do not form one tower, this need not be the group in
nature: in the stem 45 it is not.

The models are built from the tables; they are _not_ the Adams spectral sequence, and nothing here
says that the hypotheses are true.

## Generality

Any table with an arrangement in chains, which `decide` checks (`StemTable.Arranged`).
-/

namespace AtlasOfSpheres.Conditional

open FiniteFiltration

/-! ## A cyclic group with one class in each filtration of a list -/

/-- The number of entries of a list below $`t`. -/
def below (l : List ℤ) (t : ℤ) : ℕ := l.countP (· < t)

lemma below_le_length (l : List ℤ) (t : ℤ) : below l t ≤ l.length := List.countP_le_length

lemma below_mono (l : List ℤ) {s t : ℤ} (h : s ≤ t) : below l s ≤ below l t :=
  List.countP_mono_left fun x _ hx ↦ by simp only [decide_eq_true_eq] at hx ⊢; lia

lemma below_succ (l : List ℤ) (t : ℤ) : below l (t + 1) = below l t + l.count t := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [below, List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq] at ih ⊢
    rw [ih]
    split_ifs <;> lia

/-- In an increasing list $`p` entries are below the entry number $`p`. -/
lemma below_getElem {l : List ℤ} (hl : l.Pairwise (· < ·)) {p : ℕ} (hp : p < l.length) :
    below l l[p] = p := by
  induction l generalizing p with
  | nil => simp at hp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    rcases p with _ | p
    · refine List.countP_eq_zero.2 fun y hy ↦ ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · simpa using (hl.1 y hy).le
    · have hp' : p < l.length := by simpa using hp
      have h1 : x < l[p] := hl.1 _ (List.getElem_mem hp')
      have h2 := ih hl.2 hp'
      simp only [below] at h2
      simp [below, h1, h2]

lemma count_le_one {l : List ℤ} (hl : l.Pairwise (· < ·)) (t : ℤ) : l.count t ≤ 1 :=
  List.nodup_iff_count_le_one.1 (hl.imp fun h ↦ h.ne) t

lemma card_zmultiples_two_pow {n c : ℕ} (hc : c ≤ n) :
    Nat.card (AddSubgroup.zmultiples ((2 ^ c : ℕ) : ZMod (2 ^ n))) = 2 ^ (n - c) := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by positivity),
    Nat.gcd_eq_right (pow_dvd_pow 2 hc), Nat.pow_div hc two_pos]

/-- The group $`\mathbb{Z}/2^n` with one class in each of the $`n` filtrations of a list. -/
def chainFiltration (l : List ℤ) (h0 : ∀ x ∈ l, 0 ≤ x) :
    FiniteFiltration (ZMod (2 ^ l.length)) where
  stage t := AddSubgroup.zmultiples ((2 ^ below l t : ℕ) : ZMod (2 ^ l.length))
  antitone s t h := by
    refine AddSubgroup.zmultiples_le_of_mem ?_
    obtain ⟨d, hd⟩ := pow_dvd_pow 2 (below_mono l h)
    rw [hd, mul_comm, Nat.cast_mul, ← nsmul_eq_mul]
    exact nsmul_mem (AddSubgroup.mem_zmultiples _) d
  stage_zero := by
    have : below l 0 = 0 := List.countP_eq_zero.2 fun x hx ↦ by simpa using h0 x hx
    rw [this, pow_zero, Nat.cast_one]
    exact (AddSubgroup.eq_top_iff' _).2 fun x ↦
      AddSubgroup.mem_zmultiples_iff.2 ⟨x.val, by simp⟩
  exists_stage_eq_bot := by
    refine ⟨l.sum + 1, ?_⟩
    have : below l (l.sum + 1) = l.length := List.countP_eq_length.2 fun x hx ↦ by
      have := List.single_le_sum h0 x hx
      simp only [decide_eq_true_eq]
      lia
    rw [this, ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot]

lemma card_gr_chain {l : List ℤ} (h0 : ∀ x ∈ l, 0 ≤ x) (t : ℤ) :
    Nat.card ((chainFiltration l h0).Gr t) = 2 ^ l.count t := by
  have : NeZero (2 ^ l.length) := ⟨by positivity⟩
  apply card_gr_of_card_stage
  have h1 := below_succ l t
  have h2 := below_le_length l (t + 1)
  change Nat.card (AddSubgroup.zmultiples _) = _ * Nat.card (AddSubgroup.zmultiples _)
  rw [card_zmultiples_two_pow (below_le_length l t), card_zmultiples_two_pow h2, ← pow_add]
  congr 1
  lia

lemma doubling_chain {l : List ℤ} (h0 : ∀ x ∈ l, 0 ≤ x) (hl : l.Pairwise (· < ·)) :
    (chainFiltration l h0).Doubling := fun t g hg ↦ by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
  rw [smul_comm]
  refine zsmul_mem ?_ m
  have h1 : below l (t + 1) ≤ below l t + 1 := by
    rw [below_succ]
    exact Nat.add_le_add_left (count_le_one hl t) _
  obtain ⟨d, hd⟩ := pow_dvd_pow 2 h1
  have : (2 • ((2 ^ below l t : ℕ) : ZMod (2 ^ l.length))) =
      d • ((2 ^ below l (t + 1) : ℕ) : ZMod (2 ^ l.length)) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← pow_succ', hd, mul_comm]
  rw [this]
  exact nsmul_mem (AddSubgroup.mem_zmultiples _) d

/-- The class number $`p` has the generator $`2^p`. -/
lemma two_pow_mem {l : List ℤ} (h0 : ∀ x ∈ l, 0 ≤ x) (hl : l.Pairwise (· < ·)) {p : ℕ}
    (hp : p < l.length) :
    ((2 ^ p : ℕ) : ZMod (2 ^ l.length)) ∈ (chainFiltration l h0).stage l[p] := by
  change _ ∈ AddSubgroup.zmultiples _
  rw [below_getElem hl hp]
  exact AddSubgroup.mem_zmultiples _

lemma two_pow_not_mem {l : List ℤ} (h0 : ∀ x ∈ l, 0 ≤ x) (hl : l.Pairwise (· < ·)) {p : ℕ}
    (hp : p < l.length) :
    ((2 ^ p : ℕ) : ZMod (2 ^ l.length)) ∉ (chainFiltration l h0).stage (l[p] + 1) := by
  have : NeZero (2 ^ l.length) := ⟨by positivity⟩
  have hb : below l (l[p] + 1) = p + 1 := by
    rw [below_succ, below_getElem hl hp]
    exact congrArg _ (le_antisymm (count_le_one hl _)
      (List.count_pos_iff.2 (List.getElem_mem hp)))
  intro h
  have h1 := AddSubgroup.card_dvd_of_le (AddSubgroup.zmultiples_le_of_mem h)
  change _ ∣ Nat.card (AddSubgroup.zmultiples _) at h1
  rw [hb, card_zmultiples_two_pow hp.le, card_zmultiples_two_pow hp,
    Nat.pow_dvd_pow_iff_le_right (by lia)] at h1
  lia

/-! ## The model of a table -/

/-- A product over a list counts the entries with a value. -/
lemma prod_ite_eq_two_pow {α : Type*} (L : List α) (f : α → ℤ) (t : ℤ) :
    ∏ i : Fin L.length, (if t = f L[i] then 2 else 1) = 2 ^ L.countP (fun x ↦ f x = t) := by
  refine (Fin.prod_univ_fun_getElem L fun x ↦ if t = f x then 2 else 1).trans ?_
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.countP_cons, ih, decide_eq_true_eq]
    by_cases h : t = f x
    · simp [h, pow_succ']
    · simp [h, Ne.symm h]

namespace StemTable

/-- *An arrangement of a table in chains.* Each entry of `cs` is a chain, the list of the
filtrations of its classes, with the target of its row for $`i`; `pl` gives for each double the
number of its chain and its place there. -/
def Arranged (T : StemTable) (cs : List (List ℤ × ℤ)) (pl : List (ℕ × ℕ)) : Prop :=
  (∀ c ∈ cs, c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2) ∧
    T.image.map (fun x ↦ x.1 + x.2) = cs.map (·.2) ∧
    ((T.rows.filter (·.2 = .permanent)).map (·.1)).Perm (cs.map (·.1)).flatten ∧
    (∀ k < T.doubles.length,
      (cs.getD (pl.getD k (0, 0)).1 ([], 0)).1[(pl.getD k (0, 0)).2]? =
          some (T.doubles.getD k (0, 0)).1 ∧
        (cs.getD (pl.getD k (0, 0)).1 ([], 0)).1[(pl.getD k (0, 0)).2 + 1]? =
          some ((T.doubles.getD k (0, 0)).1 + (T.doubles.getD k (0, 0)).2)) ∧
    ∀ k < T.doubles.length - 1,
      (T.doubles.getD (k + 1) (0, 0)).1 =
          (T.doubles.getD k (0, 0)).1 + (T.doubles.getD k (0, 0)).2 →
        pl.getD (k + 1) (0, 0) = ((pl.getD k (0, 0)).1, (pl.getD k (0, 0)).2 + 1)

instance (T : StemTable) (cs : List (List ℤ × ℤ)) (pl : List (ℕ × ℕ)) :
    Decidable (T.Arranged cs pl) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

section Model

variable {cs : List (List ℤ × ℤ)}
  (hc : ∀ c ∈ cs, c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2)

/-- The group of the model: one cyclic summand for each chain. -/
abbrev Model (cs : List (List ℤ × ℤ)) : Type := ∀ c : Fin cs.length, ZMod (2 ^ cs[c].1.length)

/-- Its filtration. -/
def modelFiltration : FiniteFiltration (Model cs) :=
  FiniteFiltration.pi fun c ↦ chainFiltration cs[c].1 (hc _ (List.getElem_mem c.2)).2.1

instance (l : List ℤ) : NeZero (2 ^ l.length) := ⟨by positivity⟩

lemma card_gr_model (t : ℤ) :
    Nat.card ((modelFiltration hc).Gr t) = 2 ^ (cs.map (·.1)).flatten.count t := by
  rw [modelFiltration, card_gr_pi]
  simp only [card_gr_chain]
  rw [Finset.prod_pow_eq_pow_sum, List.count_flatten, List.map_map]
  exact congrArg _ (Fin.sum_univ_fun_getElem cs fun x ↦ x.1.count t)

lemma doubling_model : (modelFiltration hc).Doubling := fun t g hg c hu ↦
  doubling_chain _ (hc _ (List.getElem_mem c.2)).1 t (g c) (hg c hu)

/-- The element $`2^p` in the summand number $`c`. -/
def unit (cs : List (List ℤ × ℤ)) (x : ℕ × ℕ) : Model cs :=
  fun c ↦ if c.1 = x.1 then ((2 ^ x.2 : ℕ) : ZMod _) else 0

lemma two_nsmul_unit (x : ℕ × ℕ) : 2 • unit cs x = unit cs (x.1, x.2 + 1) := by
  funext c
  simp only [unit, Pi.smul_apply]
  split_ifs
  · rw [nsmul_eq_mul, ← Nat.cast_mul, pow_succ']
  · exact smul_zero _

lemma unit_mem {x : ℕ × ℕ} {t : ℤ} (h : (cs.getD x.1 ([], 0)).1[x.2]? = some t) :
    unit cs x ∈ (modelFiltration hc).stage t := by
  intro c _
  obtain ⟨c, h1⟩ := c
  simp only [unit]
  split_ifs with h2
  · subst h2
    rw [List.getD_eq_getElem _ _ h1, List.getElem?_eq_some_iff] at h
    obtain ⟨h3, rfl⟩ := h
    exact two_pow_mem _ (hc _ (List.getElem_mem h1)).1 h3
  · exact AddSubgroup.zero_mem ((chainFiltration _ _).stage t)

lemma unit_not_mem {x : ℕ × ℕ} {t : ℤ} (h : (cs.getD x.1 ([], 0)).1[x.2]? = some t) :
    unit cs x ∉ (modelFiltration hc).stage (t + 1) := by
  intro hx
  have h1 : x.1 < cs.length := by
    by_contra h1
    rw [List.getD_eq_default _ _ (not_lt.1 h1)] at h
    simp at h
  have h2 := hx ⟨x.1, h1⟩ trivial
  simp only [unit, ite_true] at h2
  rw [List.getD_eq_getElem _ _ h1, List.getElem?_eq_some_iff] at h
  obtain ⟨h3, rfl⟩ := h
  exact two_pow_not_mem _ (hc _ (List.getElem_mem h1)).1 h3 h2

/-- The map $`i` of the model: reduction modulo $`2` in each summand. -/
def modelMap : Model cs →+ (Fin cs.length → ZMod 2) :=
  AddMonoidHom.pi fun c ↦ (ZMod.castHom
    (dvd_pow_self 2 (List.length_pos_iff.2 (hc _ (List.getElem_mem c.2)).2.2.1).ne')
    (ZMod 2)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ c)

lemma modelMap_surjective : Function.Surjective (modelMap hc) := fun y ↦ by
  choose x hx using fun c : Fin cs.length ↦ ZMod.castHom_surjective
    (dvd_pow_self 2 (List.length_pos_iff.2 (hc _ (List.getElem_mem c.2)).2.2.1).ne') (y c)
  exact ⟨x, funext hx⟩

lemma modelMap_eq_zero (y : Model cs) : modelMap hc y = 0 ↔ ∃ z, 2 • z = y := by
  constructor
  · intro h
    have h1 : ∀ c, 2 ∣ (y c).val := fun c ↦ by
      have h2 : ZMod.castHom (dvd_pow_self 2
        (List.length_pos_iff.2 (hc _ (List.getElem_mem c.2)).2.2.1).ne') (ZMod 2) (y c) = 0 :=
        congrFun h c
      rw [← ZMod.natCast_zmod_val (y c), map_natCast] at h2
      exact (ZMod.natCast_eq_zero_iff _ _).1 h2
    choose d hd using h1
    refine ⟨fun c ↦ (d c : ZMod _), funext fun c ↦ ?_⟩
    rw [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, ← hd c, ZMod.natCast_zmod_val]
  · rintro ⟨z, rfl⟩
    rw [map_nsmul]
    exact funext fun c ↦ ZModModule.char_nsmul_eq_zero 2 _

/-- The filtration of $`\pi_n(S/2)` in the model. -/
def modelCofibre : FiniteFiltration (Fin cs.length → ZMod 2) :=
  FiniteFiltration.pi fun c ↦ oneStep (hc _ (List.getElem_mem c.2)).2.2.2

/-- The rows for $`i` hold in the model. -/
def modelCofibreRows {L : List (ℤ × ℤ)} (hL : L.map (fun x ↦ x.1 + x.2) = cs.map (·.2)) :
    CofibreRows L (Model cs) where
  P := Fin cs.length → ZMod 2
  D := modelCofibre hc
  i := modelMap hc
  exact := modelMap_eq_zero hc
  reading t := by
    rw [AddMonoidHom.range_eq_top.2 (modelMap_surjective hc)]
    exact ⟨{
      Z := (modelCofibre hc).Gr t
      symbol := AddMonoidHom.id _
      R := ⊤
      card_R := by
        rw [AddSubgroup.card_top, modelCofibre, card_gr_pi]
        simp only [card_gr_oneStep]
        refine (prod_ite_eq_two_pow cs (·.2) t).trans (congrArg _ ?_)
        have h1 := congrArg (List.countP (· = (t : ℤ))) hL
        rw [List.countP_map, List.countP_map] at h1
        exact h1.symm
      row := fun b _ ↦ by rw [classes_top]; trivial
      not_hit := fun _ _ h ↦ h }⟩

end Model

/-- *The hypotheses of the reader do not contradict each other*, for every table that has an
arrangement in chains. The group is the sum of the cyclic groups of the chains. -/
theorem exists_model {T : StemTable} (h : T.Fits) {cs : List (List ℤ × ℤ)} {pl : List (ℕ × ℕ)}
    (ha : T.Arranged cs pl) : ∃ E, Nonempty (T.Hypotheses E (Model cs)) := by
  obtain ⟨hc, him, hrows, hd, hn⟩ := ha
  have hcard (s : ℤ) : Nat.card ((modelFiltration hc).Gr s) =
      2 ^ T.rows.count (s, .permanent) := by
    rw [card_gr_model, ← hrows.count_eq, List.count, List.countP_map, List.countP_filter,
      List.count]
    refine congrArg _ (List.countP_congr fun x _ ↦ ?_)
    obtain ⟨a, b⟩ := x
    simp
  refine ⟨rowsModel T.stem T.rows, ⟨{
    rows := hasRows_rowsModel _ _ fun x hx ↦ (h.1 x hx).1
    conv := convergesToRowsModel (fun x hx ↦ (h.1 x hx).1) (fun x hx ↦ (h.1 x hx).2.1)
      (modelFiltration hc) (Doubling.gr (doubling_model hc)) hcard
    cofibre := modelCofibreRows hc him
    tower := {
      z := fun k ↦ unit cs (pl.getD k (0, 0))
      mem := fun k hk ↦ ?_
      double_mem := fun k hk ↦ ?_
      double_not_mem := fun k hk ↦ ?_
      next := fun k hk hl ↦ ?_ }
    two_nsmul := doubling_model hc }⟩⟩
  · have := (hd k hk).1
    rw [List.getD_eq_getElem T.doubles _ hk] at this
    exact unit_mem hc this
  · have := (hd k hk).2
    rw [List.getD_eq_getElem T.doubles _ hk] at this
    rw [two_nsmul_unit]
    exact unit_mem hc this
  · have := (hd k hk).2
    rw [List.getD_eq_getElem T.doubles _ hk] at this
    rw [two_nsmul_unit]
    exact unit_not_mem hc this
  · have := hn k (by lia)
    rw [List.getD_eq_getElem T.doubles _ hk, List.getD_eq_getElem T.doubles _ (by lia)] at this
    rw [two_nsmul_unit, this hl, sub_self]
    exact zero_mem _

end StemTable

end AtlasOfSpheres.Conditional
