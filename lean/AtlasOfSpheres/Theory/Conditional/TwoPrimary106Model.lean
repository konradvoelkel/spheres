import AtlasOfSpheres.Theory.Conditional.TwoPrimary105Model
import AtlasOfSpheres.Theory.Conditional.TwoPrimary106

/-!
# The hypotheses for the stem 106 at 2: models of the orders 2⁴, 2⁵ and 2⁶

* `exists_model_stem106Two`: all hypotheses of `Stem106Two` hold together in a model, for each of
  the three groups that the theorem allows. So they do not contradict each other, and they do not
  decide the order.

The models are not the Adams spectral sequence. The classes that are not left in the end are not in
them.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-- The lists of the filtrations from $`10` on: with or without $`12` and $`15`. -/
def lists106 : List (List ℤ) := [[10, 54], [10, 12, 54], [10, 12, 15, 54]]

variable {l : List ℤ}

lemma nonneg106l (hl : l ∈ lists106) : ∀ x ∈ l, 0 ≤ x := by
  revert l
  decide

lemma nonneg107l (hl : l ∈ lists106) : ∀ x ∈ (5 :: l), 0 ≤ x :=
  List.forall_mem_cons.2 ⟨by lia, nonneg106l hl⟩

/-- $`2\mathbb{Z}/4`. -/
def twoFour : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples 2

lemma card_twoFour : Nat.card twoFour = 2 := by
  rw [twoFour, Nat.card_zmultiples]
  exact addOrderOf_eq_prime (by decide) (by decide)

lemma index_twoFour : twoFour.index = 2 := by
  have h := twoFour.card_mul_index
  rw [card_twoFour, Nat.card_zmod] at h
  lia

/-- The group $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^k`, with $`\mathbb{Z}/4` in the filtrations $`6`
and $`8`. -/
def filtration106 (hl : l ∈ lists106) : FiniteFiltration (ZMod 4 × Coord l) :=
  (twoStep twoFour (by lia : (0 : ℤ) ≤ 6) (by lia : (6 : ℤ) < 8)).prod
    (coordFiltration l (nonneg106l hl))

lemma card_gr_106 (hl : l ∈ lists106) (s : ℤ) : Nat.card ((filtration106 hl).Gr s) =
    (if s = 6 then 2 else if s = 8 then 2 else 1) * 2 ^ l.count s := by
  rw [filtration106, FiniteFiltration.card_gr_prod, card_gr_twoStep,
    card_gr_coord, card_twoFour, index_twoFour]

lemma mem_106 (hl : l ∈ lists106) {s : ℤ} {x : ZMod 4 × Coord l} :
    x ∈ (filtration106 hl).stage s ↔
      (x.1 ∈ if s ≤ 6 then (⊤ : AddSubgroup (ZMod 4)) else if s ≤ 8 then twoFour else ⊥) ∧
        x.2 ∈ (coordFiltration l (nonneg106l hl)).stage s := Iff.rfl

/-- The sphere in the stem $`106`. -/
def sphere106 (hl : l ∈ lists106) : ConvergingStem 106 := realizeOnly 106 (filtration106 hl)

/-- $`S/2` in the stem $`107`. -/
def moore107 (hl : l ∈ lists106) : ConvergingStem 107 :=
  realizeOnly 107 (coordFiltration (5 :: l) (nonneg107l hl))

/-! ## The maps -/

/-- The map $`S \to C\sigma` on the groups: $`\mathbb{Z}/4 \to \mathbb{Z}/2` onto the first
class. -/
def iHomSigma (l : List ℤ) : ZMod 4 × Coord l →+ Coord [6, 11] where
  toFun x c := if c.1 = 0 then ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.1 else 0
  map_zero' := funext fun c ↦ (congrArg (ite _ · _) (map_zero _)).trans (ite_self _)
  map_add' x y := funext fun c ↦ by
    change (if c.1 = 0 then ZMod.castHom _ (ZMod 2) (x.1 + y.1) else 0) =
      (if c.1 = 0 then ZMod.castHom _ (ZMod 2) x.1 else 0) +
        if c.1 = 0 then ZMod.castHom _ (ZMod 2) y.1 else 0
    split_ifs
    · exact map_add _ _ _
    · exact (add_zero 0).symm

lemma cast_twoFour : ∀ a ∈ twoFour, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0 := by
  rintro _ ⟨k, rfl⟩
  change ZMod.castHom _ (ZMod 2) (k • (2 : ZMod 4)) = 0
  rw [map_zsmul, show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 by decide, smul_zero]

lemma iHomSigma_mem (hl : l ∈ lists106) (s : ℤ) (x : ZMod 4 × Coord l)
    (hx : x ∈ (filtration106 hl).stage s) :
    iHomSigma l x ∈ (coordFiltration [6, 11] nonnegT).stage s := by
  refine (mem_coord nonnegT).2 fun c hc ↦ ?_
  change (if c.1 = 0 then ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.1 else 0) = 0
  split_ifs with h
  · obtain rfl : c = 0 := Fin.ext h
    have h6 : ¬ s ≤ 6 := not_le.2 hc
    have h1 := ((mem_106 hl).1 hx).1
    rw [ite_eq_right h6] at h1
    refine cast_twoFour _ ?_
    split_ifs at h1
    · exact h1
    · rw [AddSubgroup.mem_bot.1 h1]
      exact zero_mem _
  · rfl

/-- The map $`S \to C\sigma`. -/
def iSigma106 (hl : l ∈ lists106) : sphere106 hl ⟶ cSigma106 :=
  modelHom (N := none) 106 le_rfl (card_none 2 le_rfl) (iHomSigma l) (iHomSigma_mem hl)

lemma exact_iSigma (l : List ℤ) (y : Coord [6, 11])
    (hy : coordMap (pick [6, 11] [8, 11] [.none, some 1]) y = 0) : ∃ z, iHomSigma l z = y := by
  have h1 : y 1 = 0 := congrFun hy 1
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) (y 0)
  refine ⟨(a, 0), funext fun c ↦ ?_⟩
  change (if c.1 = 0 then ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a else 0) = y c
  match c with
  | 0 => exact ha
  | 1 => exact h1.symm

/-- The inclusion $`\mathbb{Z}/2 \to \mathbb{Z}/4`. -/
def double4 : ZMod 2 →+ ZMod 4 := ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩

/-- The map to the top cell on the groups: the class in filtration $`5` goes to the double of
$`C_1`. -/
def qHom107 (l : List ℤ) : Coord (5 :: l) →+ ZMod 4 × Coord l where
  toFun v := (double4 (v ⟨0, Nat.succ_pos _⟩), fun c ↦ v c.succ)
  map_zero' := Prod.ext (map_zero _) rfl
  map_add' _ _ := Prod.ext (map_add _ _ _) rfl

lemma double4_mem : ∀ a, double4 a ∈ twoFour := fun a ↦ by
  have h : ∀ a, double4 a = 0 ∨ double4 a = 2 := by decide +kernel
  rcases h a with h | h <;> rw [h]
  · exact zero_mem _
  · exact AddSubgroup.mem_zmultiples _

lemma qHom107_mem (hl : l ∈ lists106) (s : ℤ) (v : Coord (5 :: l))
    (hv : v ∈ (coordFiltration (5 :: l) (nonneg107l hl)).stage s) :
    qHom107 l v ∈ (filtration106 hl).stage (s + 0) := by
  rw [add_zero]
  have h := (mem_coord _).1 hv
  refine (mem_106 hl).2 ⟨?_, (mem_coord _).2 fun c hc ↦ h c.succ hc⟩
  change double4 (v ⟨0, Nat.succ_pos _⟩) ∈ _
  split_ifs with h1 h2
  · trivial
  · exact double4_mem _
  · rw [h ⟨0, Nat.succ_pos _⟩ (by change (5 : ℤ) < s; lia), map_zero]
    exact zero_mem _

/-- The map to the top cell. -/
def qMap107 (hl : l ∈ lists106) : ShiftMap (moore107 hl) (sphere106 hl) 0 :=
  ShiftMap.ofRaises 107 106 (qHom107 l) (qHom107_mem hl)

lemma two_double4 : ∀ a, 2 • double4 a = 0 := by decide +kernel

lemma exists_double4 : ∀ a : ZMod 4, 2 • a = 0 → ∃ b, double4 b = a := by decide +kernel

lemma two_q_107 (l : List ℤ) (v : Coord (5 :: l)) : 2 • qHom107 l v = 0 :=
  Prod.ext (two_double4 _) (two_nsmul_coord _)

lemma exact_107 (l : List ℤ) (y : ZMod 4 × Coord l) (hy : 2 • y = 0) :
    ∃ v, qHom107 l v = y := by
  obtain ⟨b, hb⟩ := exists_double4 y.1 (congrArg Prod.fst hy)
  exact ⟨Fin.cons b y.2, Prod.ext hb rfl⟩

/-! ## The model -/

lemma card_page_106 (hl : l ∈ lists106) {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group (sphere106 hl).E r (106, s)) =
      (if s = 6 then 2 else if s = 8 then 2 else 1) * 2 ^ l.count s :=
  (card_realizeOnly_page hr s).trans (card_gr_106 hl s)

lemma card_page_107 (hl : l ∈ lists106) {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group (moore107 hl).E r (107, s)) = 2 ^ (5 :: l).count s :=
  (card_realizeOnly_page hr s).trans (card_gr_coord _ s)

lemma mem_lists106 (hl : l ∈ lists106) : (∀ s ∈ l, s ∈ [(10 : ℤ), 12, 15, 54]) ∧
    (∀ s, l.count s ≤ 1) ∧ 10 ∈ l ∧ 54 ∈ l := by
  have h : ∀ l ∈ lists106, (∀ s ∈ l, s ∈ [(10 : ℤ), 12, 15, 54]) ∧ l.Nodup ∧ 10 ∈ l ∧ 54 ∈ l := by
    decide
  obtain ⟨h1, h2, h3⟩ := h l hl
  exact ⟨h1, List.nodup_iff_count_le_one.1 h2, h3⟩

lemma count_eq_zero (hl : l ∈ lists106) {s : ℤ} (hs : s ∉ [(10 : ℤ), 12, 15, 54]) :
    l.count s = 0 := List.count_eq_zero.2 fun h ↦ hs ((mem_lists106 hl).1 s h)

lemma count_cons_eq_zero (hl : l ∈ lists106) {s : ℤ} (hs : s ∉ [(10 : ℤ), 12, 15, 54])
    (h5 : s ≠ 5) : (5 :: l).count s = 0 := by
  rw [List.count_cons_of_ne (Ne.symm h5), count_eq_zero hl hs]

/-- Nothing is hit in the model. -/
lemma eq_zero_of_mem_106 (hl : l ∈ lists106) {s : ℤ}
    {b : ((sphere106 hl).E.page 2 le_rfl).X (106, s)}
    (hb : b ∈ boundaries (sphere106 hl).E (106, s)) : b = 0 := by
  have h := boundaries_realizeOnly (n := 106) (D := filtration106 hl) (106, s)
  exact AddSubgroup.mem_bot.1 (h.le hb)

/-- In one filtration the element of $`S/2` gives everything. -/
lemma lines_106 (hl : l ∈ lists106) (s : ℤ) (hs : s ∈ [(10 : ℤ), 12, 15, 54]) :
    ∃ a ∈ permanentCycles (moore107 hl).E (107, s),
      ∀ b ∈ permanentCycles (sphere106 hl).E (106, s + 0),
        b ∈ boundaries (sphere106 hl).E (106, s + 0) ∨
          b - (qMap107 hl).page s a ∈ boundaries (sphere106 hl).E (106, s + 0) := by
  have h6 : s ≠ 6 ∧ s ≠ 8 := by
    revert s
    decide
  have hc : ∀ t, t = s → Nat.card (StemSpectralSequence.group (sphere106 hl).E 2 (106, t)) =
      2 ^ l.count s := by
    rintro t rfl
    rw [card_page_106 hl le_rfl, ite_eq_right h6.1, ite_eq_right h6.2, one_mul]
  by_cases hm : s ∈ l
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hx : basis (5 :: l) (k + 1) ∈ (coordFiltration (5 :: l) (nonneg107l hl)).stage l[k] :=
      basis_mem _ fun c hc h ↦ by
        have : (5 :: l)[c] = l[k] := by
          have hc' : c = ⟨k + 1, by simpa using hk⟩ := Fin.ext h
          subst hc'
          rfl
        exact absurd hc (by rw [this]; exact lt_irrefl _)
    obtain ⟨a, ha⟩ := exists_detectsAt (X := moore107 hl) (isFinite_only 107 _)
      ((stage_realizeOnly 107 _ _).ge hx)
    refine ⟨a, mem_permanentCycles ha, fun b _ ↦ ?_⟩
    have hd := (qMap107 hl).detects ha
    have h0 : (qMap107 hl).page l[k] a ≠ 0 := fun h0 ↦ by
      rw [h0] at hd
      have h1 := (mem_stage_succ_iff (X := sphere106 hl) (isFinite_only 106 _) hd).2 (zero_mem _)
      have h2 := ((mem_106 hl).1 ((stage_realizeOnly 106 _ _).le h1)).2
      have h3 := (mem_coord _).1 h2 ⟨k, hk⟩ (by change l[k] < l[k] + 0 + 1; lia)
      have h4 : (qHom107 l (basis (5 :: l) (k + 1))).2 ⟨k, hk⟩ = 1 := ite_eq_left rfl
      exact absurd (h4.symm.trans h3) (by decide)
    have h2 : Nat.card (StemSpectralSequence.group (sphere106 hl).E 2 (106, l[k] + 0)) = 2 := by
      rw [hc _ (add_zero _), le_antisymm ((mem_lists106 hl).2.1 _) (List.count_pos_iff.2 hm),
        pow_one]
    by_cases hb : b = 0
    · exact .inl (hb ▸ zero_mem _)
    · refine .inr ?_
      rw [((Nat.card_eq_two_iff' (0 : StemSpectralSequence.group (sphere106 hl).E 2
        (106, l[k] + 0) le_rfl)).1 h2).unique hb h0, sub_self]
      exact zero_mem _
  · refine ⟨0, zero_mem _, fun b _ ↦ .inl ?_⟩
    rw [eq_zero_of_card_one ((hc _ (add_zero _)).trans (by
      rw [List.count_eq_zero.2 hm, pow_zero])) b]
    exact zero_mem _

/-- *The hypotheses for the stem $`106` at $`2` do not contradict each other, and they do not decide
the order*: each of the three groups has a model. -/
theorem exists_model_stem106Two (hl : l ∈ lists106) :
    Nonempty (Stem106Two (ZMod 4 × Coord l)) := by
  obtain ⟨-, -, h10, h54⟩ := mem_lists106 hl
  -- the element on the class in filtration 5 of `S/2`
  let h : Coord (5 :: l) := basis (5 :: l) 0
  have hq : qHom107 l h = (2, 0) := Prod.ext (by decide +kernel : double4 1 = 2)
    (funext fun c ↦ (ite_eq_right (Nat.succ_ne_zero c.1) : basis (5 :: l) 0 c.succ = 0))
  have h2 : (2 : ZMod 4) ∈ twoFour := AddSubgroup.mem_zmultiples _
  -- an element in a given filtration
  have he : ∀ s ∈ l, ∃ x ∈ (filtration106 hl).stage s, x ∉ (filtration106 hl).stage (s + 1) := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    refine ⟨(0, basis l k), (mem_106 hl).2 ⟨zero_mem _, basis_mem _ fun c hc h ↦ ?_⟩,
      fun hx ↦ basis_not_mem (h := nonneg106l hl) ⟨k, hk⟩ (lt_add_one l[k])
        ((mem_106 hl).1 hx).2⟩
    obtain rfl : c = ⟨k, hk⟩ := Fin.ext h
    exact lt_irrefl _ hc
  exact ⟨{
    S := sphere106 hl
    finite_S := isFinite_only 106 _
    equiv := AddEquiv.refl _
    finite_106 := fun s ↦ Nat.finite_of_card_ne_zero (by
      rw [card_page_106 hl le_rfl]
      split_ifs <;> positivity)
    card_low := fun s _ h6 ↦ by
      rw [card_page_106 hl le_rfl, ite_eq_right (by lia), ite_eq_right (by lia),
        count_eq_zero hl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; lia)]
      rfl
    card_6 := by
      rw [card_page_106 hl le_rfl, count_eq_zero hl (by decide)]
      rfl
    not_hit_6 := fun a ha ↦ eq_zero_of_mem_106 hl ha
    P := stem98
    R := Coord list105
    σ := σ105
    lift := liftModel (iSigma106 hl) (exact_iSigma l)
    gone := fun s h7 hs ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
      rw [card_page_106 hl (by lia), ite_eq_right (by lia), ite_eq_right hs.1,
        count_eq_zero hl (by simp only [List.mem_cons, List.not_mem_nil, or_false]; lia)]
      rfl
    card_8 := by
      rw [card_page_106 hl le_rfl, count_eq_zero hl (by decide)]
      rfl
    M := moore107 hl
    finite_M := isFinite_only 107 _
    q := qMap107 hl
    two_q := two_q_107 l
    exact := exact_107 l
    finite_107 := fun s ↦ Nat.finite_of_card_ne_zero (by
      rw [card_page_107 hl le_rfl]
      positivity)
    card_M_low := fun s _ h5 ↦ by
      rw [card_page_107 hl le_rfl, count_cons_eq_zero hl
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; lia) (by lia), pow_zero]
    card_M_5 := by
      rw [card_page_107 hl le_rfl, List.count_cons_self, count_eq_zero hl (by decide)]
      rfl
    card_M_6 := by
      rw [card_page_107 hl (by lia), count_cons_eq_zero hl (by decide) (by lia), pow_zero]
    h := h
    h_mem := (stage_realizeOnly 107 _ 5).ge (basis_mem 0 fun c hc h0 ↦ by
      obtain rfl : c = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
      exact lt_irrefl _ hc)
    h_not_mem := fun hh ↦ basis_not_mem (h := nonneg107l hl) (s := 6) ⟨0, Nat.succ_pos _⟩
      (by change (5 : ℤ) < 6; lia) ((stage_realizeOnly 107 _ 6).le hh)
    q_h_mem := (stage_realizeOnly 106 _ 8).ge (by
      change qHom107 l h ∈ _
      rw [hq]
      exact (mem_106 hl).2 ⟨h2, zero_mem _⟩)
    q_h_not_mem := fun hh ↦ by
      have h1 : qHom107 l h ∈ (filtration106 hl).stage 9 := (stage_realizeOnly 106 _ 9).le hh
      rw [hq] at h1
      exact absurd (AddSubgroup.mem_bot.1 ((mem_106 hl).1 h1).1) (by decide : (2 : ZMod 4) ≠ 0)
    lines := lines_106 hl
    ten := by
      obtain ⟨x, hx, hx'⟩ := he 10 h10
      obtain ⟨b, hb⟩ := exists_detectsAt (X := sphere106 hl) (isFinite_only 106 _)
        ((stage_realizeOnly 106 _ 10).ge hx)
      exact ⟨b, mem_permanentCycles hb, fun h ↦ hx' ((stage_realizeOnly 106 _ _).le
        ((mem_stage_succ_iff (X := sphere106 hl) (isFinite_only 106 _) hb).2 h))⟩
    high := by
      obtain ⟨x, hx, hx'⟩ := he 54 h54
      exact ⟨x, (stage_realizeOnly 106 _ 54).ge hx, fun h0 ↦ hx' (h0 ▸ zero_mem _)⟩ }⟩

end AtlasOfSpheres.Conditional
