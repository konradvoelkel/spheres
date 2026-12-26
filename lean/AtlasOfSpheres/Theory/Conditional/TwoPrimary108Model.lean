import AtlasOfSpheres.Theory.Conditional.TwoPrimary108
import AtlasOfSpheres.Theory.Conditional.TwoPrimary109Model

/-!
# The hypotheses for the stem 108 at 2 do not contradict each other

* `exists_model_stem108Two`: all hypotheses of `Stem108Two` hold together in a model. One spectral
  sequence has the tables of the stems $`108` and $`109`.
* `exists_rows108_permanent`: the table alone allows that the class in filtration $`7` is a
  permanent cycle, and then the order is not $`2^3`. So the lemma of `DoublingLemma.lean` is needed.

The model is not the Adams spectral sequence. In it `DoublingStep.reads` holds because no class
at $`(108, 7)` is a permanent cycle, so the model does not test how a class is read in the tower.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-! ## Rows in a neighbouring stem -/

/-- A sequence that is zero in a stem has the empty table there. -/
lemma hasRows_nil {E : StemSpectralSequence} {n : ℤ}
    (h : ∀ r (hr : 2 ≤ r) s, Nat.card (E.group r (n, s)) = 1) : HasRows E n [] :=
  ⟨fun s ↦ h 2 le_rfl s, fun r hr s ↦ card_range_eq_one hr (.inl (h r hr s)),
    fun r hr s ↦ card_range_eq_one hr (.inr (h r hr s))⟩

/-- A pair is zero in the other stems. -/
lemma card_pair_other {x : ℤ × ℤ} {r₀ r n s : ℤ} (hr : 2 ≤ r) (h1 : n ≠ x.1) (h2 : n ≠ x.1 - 1) :
    Nat.card ((pair Z2 x r₀).group r (n, s)) = 1 := by
  rcases le_or_gt r r₀ with h | h
  · refine (card_pair Z2 x hr h _).trans (ite_eq_right ?_)
    rintro (rfl | h3)
    · exact h1 rfl
    · exact h2 (congrArg Prod.fst h3)
  · exact card_pair_of_lt Z2 x hr h _

/-- The line in the stem $`n + 1` for a line in the stem $`n`. -/
def above (x : Row) : Option Row := (x.2.into x.1).map fun y ↦ (y.1, .supports y.2)

/-- *The table one stem higher*: the sources of the differentials that hit something. -/
lemma hasRows_above (n : ℤ) (L : List Row) (hL : ∀ x ∈ L, x.2.Alive 2) :
    HasRows (rowsModel n L) (n + 1) (L.filterMap above) := by
  induction L with
  | nil => exact hasRows_rowsModel (n + 1) [] (by simp)
  | cons x L ih =>
    have ih := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    have hx := hL x List.mem_cons_self
    obtain ⟨t, f⟩ := x
    rcases f with _ | u | u
    · refine HasRows.add (L := []) (hasRows_nil fun r hr s ↦ ?_) ih
      exact (card_single _ _).trans (ite_eq_right (by simp))
    · exact HasRows.add (L := [(t - u, .supports u)])
        (hasRows_rowPiece (n + 1) (t - u, .supports u) hx) ih
    · exact HasRows.add (L := []) (hasRows_nil fun r hr s ↦
        card_pair_other hr (by simp) (by simp; lia)) ih

/-- *The table one stem lower* is empty, if all lines are hit. -/
lemma hasRows_below (n : ℤ) (L : List Row) (hL : ∀ x ∈ L, ∃ r, x.2 = .hit r) :
    HasRows (rowsModel (n + 1) L) n [] := by
  induction L with
  | nil => exact hasRows_rowsModel n [] (by simp)
  | cons x L ih =>
    obtain ⟨t, f⟩ := x
    obtain ⟨u, rfl⟩ : ∃ r, f = .hit r := hL _ List.mem_cons_self
    exact HasRows.add (L := []) (hasRows_nil fun r hr s ↦
      card_pair_other hr (by simp; lia) (by simp))
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))

/-! ## A source with more classes -/

/-- *The rows of a map stay right* if the source gets more classes that are gone on late pages. -/
def ConvergingStem.MapRows.moreClasses {P : Type} [AddCommGroup P] {n : ℤ} {D : FiniteFiltration P}
    {Y : ConvergingStem n} {φ : realizeOnly n D ⟶ Y} {L : List (ℤ × ℤ)} {t : ℕ}
    (M : MapRows φ L t) {N : StemSpectralSequence} {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1) :
    MapRows (modelHom (F := D) (D := D) n hb hN (AddMonoidHom.id P) (fun _ _ h ↦ h) ≫ φ) L t where
  R := M.R
  card_R := M.card_R
  J := M.J
  J_eq_bot := M.J_eq_bot
  row c hc := by
    obtain ⟨a, -, ha⟩ := M.row c hc
    obtain ⟨p, hp, hap⟩ := exists_detects_realizeOnly (t : ℤ) a
    obtain ⟨a', ha'⟩ := Detects.exists_of_mem_step (X := realize n N hb hN D) (x := (n, (t : ℤ)))
      (Set.mem_singleton _) ((step_realize (t : ℤ)).ge hp)
    have h1 := ha'.map (modelHom (F := D) (D := D) n hb hN (AddMonoidHom.id P) (fun _ _ h ↦ h))
    have h2 := sub_eq_zero.1 (eq_zero_of_detects_realizeOnly (Detects.sub hap h1)
      ((congrArg (· ∈ D.stage (t + 1)) (sub_self p)).mpr (zero_mem _)))
    refine ⟨a', mem_permanentCycles ha', ?_⟩
    rw [h2] at ha
    exact ha
  jump := M.jump
  not_hit := M.not_hit

/-! ## The model for 108 -/

/-- The three permanent classes. -/
def chains108 : List (List ℤ × ℤ) := [([6], 6), ([10], 10), ([13], 13)]

lemma chains108_ok : ∀ c ∈ chains108,
    c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2 := by decide +kernel

/-- The group of the model. -/
abbrev Model108 : Type := StemTable.Model chains108

/-- Its filtration. -/
def filtration108 : FiniteFiltration Model108 := StemTable.modelFiltration chains108_ok

lemma two_nsmul_model108 (y : Model108) : 2 • y = 0 := by
  funext c
  fin_cases c <;> exact ZModModule.char_nsmul_eq_zero 2 (_ : ZMod 2)

/-- The lines of the stem $`108` that are not permanent, without the target of $`D_{11}`. -/
def gone108 : List Row := (otherRows (rows108 4)).erase (10, .hit 5)

/-- The lines of the stem $`109` that are hit. -/
def hit109 : List Row := rows109.filter fun x ↦ match x.2 with
  | .hit _ => true
  | _ => false

/-- The permanent lines of the stem $`109`. -/
def permanent109 : List Row := rows109.filter (·.2 = .permanent)

/-- The groups of the permanent lines of the stem $`109`. -/
def permanentGroups (x : ℤ × ℤ) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (Fin (if x.1 = 109 then permanent109.countP (·.1 = x.2) else 0) → ZMod 2)

/-- Everything that is gone on late pages. -/
def others108 : StemSpectralSequence := (openPair.add (rowsModel 108 gone108)).add
  (rowsModel 109 hit109)

lemma card_others108 (x : ℤ × ℤ) : Nat.card (others108.group 200 x) = 1 := by
  refine (card_add _ _ (by lia) x).trans ?_
  refine (congrArg₂ (· * ·) ((card_add _ _ (by lia) x).trans (congrArg₂ (· * ·)
    (card_pair_of_lt Z2 (109, 5) (by lia) (by lia) x)
    (card_rowsModel_late 108 (by lia) gone108 (by decide +kernel) x)))
    (card_rowsModel_late 109 (by lia) hit109 (by decide +kernel) x)).trans rfl

/-- The Adams spectral sequence of the model. -/
def sphere108 : ConvergingStem 108 :=
  realizeIn 108 filtration108 others108 (by lia) card_others108 permanentGroups

/-- The model has the table of the stem $`108`. -/
lemma hasRows_sphere108 : HasRows sphere108.E 108 (rows108 4) := by
  have h1 : HasRows openPair 108 [(10, .hit 5)] :=
    hasRows_rowPiece 108 (10, .hit 5) (by decide +kernel)
  have h2 := hasRows_rowsModel 108 gone108 (by decide +kernel)
  have h3 : HasRows (rowsModel 109 hit109) 108 [] := hasRows_below 108 hit109 fun x hx ↦ by
    have := (List.mem_filter.1 hx).2
    obtain ⟨s, f⟩ := x
    rcases f with _ | u | u <;> simp_all
  have h4 := hasRows_graded 108 filtration108 ((rows108 4).filter (·.2 = .permanent))
    (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2) fun s ↦ by
      rw [filtration108, StemTable.card_gr_model, ← (show (((rows108 4).filter
        (·.2 = .permanent)).map (·.1)).Perm (chains108.map (·.1)).flatten by
          decide +kernel).count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn 108 filtration108 permanentGroups) 108
      ((rows108 4).filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A)
        (gradedInX_eq (Y := permanentGroups) filtration108 (x := (108, s)) rfl)).trans
          (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (((h1.add h2).add h3).add h5).perm (by decide +kernel)

/-- *The same model has the table of the stem $`109`.* -/
lemma hasRows_sphere108_109 : HasRows sphere108.E 109 rows109 := by
  have h1 : HasRows openPair 109 [(5, .supports 5)] :=
    hasRows_rowPiece 109 (5, .supports 5) (by decide +kernel)
  have h2 : HasRows (rowsModel 108 gone108) 109 (gone108.filterMap above) :=
    hasRows_above 108 gone108 (by decide +kernel)
  have h3 := hasRows_rowsModel 109 hit109 (by decide +kernel)
  have hc : ∀ (s : ℤ) (f : Fate), f ≠ .permanent → permanent109.count (s, f) = 0 := fun s f hf ↦
    List.count_eq_zero.2 fun h ↦ hf (by simpa using (List.mem_filter.1 h).2)
  have h4 : HasRows (gradedIn 108 filtration108 permanentGroups) 109 permanent109 := by
    refine ⟨fun s ↦ ?_, fun r hr s ↦ (card_range_constant _ hr _ _).trans ?_,
      fun r hr s ↦ (card_range_constant _ hr _ _).trans ?_⟩
    · have h : gradedInX 108 filtration108 permanentGroups (109, s) = permanentGroups (109, s) :=
        ite_eq_right (show (109 : ℤ) ≠ 108 by decide)
      refine (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) h).trans ?_
      change Nat.card (Fin (if (109 : ℤ) = 109 then _ else 0) → ZMod 2) = _
      rw [ite_eq_left rfl, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    · rw [hc s _ (by simp), pow_zero]
    · rw [hc s _ (by simp), pow_zero]
  exact (((h1.add h2).add h3).add h4).perm (by decide +kernel)

/-- The facts over $`\mathbb{C}`, as in the model for $`109`. -/
def overC108 : OverC sphere108.E where
  M := openPair
  T := openPair
  ρ := inlHom _ _ ≫ inlHom _ _ ≫ inlHom _ _
  q := 𝟙 _
  card_M := overC109.card_M
  card_M_108_8 := overC109.card_M_108_8
  ρ_injective x _ := (injective_inlHom _ _ le_rfl x).comp
    ((injective_inlHom _ _ le_rfl x).comp (injective_inlHom _ _ le_rfl x))
  q_injective := fun _ _ h ↦ h
  card_T := overC109.card_T
  diff_T := overC109.diff_T

/-- The class of $`S/2` over $`h_0x_{107,7}`, with its $`d_5`. -/
def moorePair : StemSpectralSequence := pair Z2 (107, 8) 5

lemma card_moorePair (x : ℤ × ℤ) : Nat.card (moorePair.group 6 x) = 1 :=
  card_pair_of_lt Z2 (107, 8) (by lia) (by lia) x

/-- The Adams spectral sequence of $`S/2` in the model. -/
def moore108 : ConvergingStem 108 := realize 108 moorePair (by lia) card_moorePair filtration108

/-- The map to the sphere: the identity on the group. -/
def lift108 : moore108 ⟶ sphere108 :=
  modelHom 108 (by lia) card_moorePair (AddMonoidHom.id Model108) (fun _ _ h ↦ h) ≫
    modelHom (N := none) 108 le_rfl (card_none 2 le_rfl) (AddMonoidHom.id Model108)
      (fun _ _ h ↦ h) ≫
    intoIn 108 filtration108 others108 (by lia) card_others108 permanentGroups

lemma onGroups_lift108 (y : Model108) : onGroups lift108 y = y := rfl

lemma card_moore108 : Nat.card (StemSpectralSequence.group moore108.E 2 (107, 8)) = 2 := by
  refine (card_add moorePair (graded filtration108) le_rfl _).trans ?_
  have h1 : Nat.card (moorePair.group 2 (107, 8)) = 2 :=
    (card_pair Z2 (107, 8) le_rfl (by lia) (107, 8)).trans
      ((ite_eq_left (.inl rfl)).trans (Nat.card_zmod 2))
  have h2 : Nat.card ((graded filtration108).group 2 (107, 8)) = 1 := by
    have h3 := card_add none (graded filtration108) le_rfl (107, 8)
    rw [card_none 2 le_rfl, one_mul] at h3
    refine h3.symm.trans ((card_realizeOnly (n := 107) (D := filtration108) 8).trans ?_)
    rw [filtration108, StemTable.card_gr_model]
    decide +kernel
  rw [h1, h2]

lemma diff_moore108 : StemSpectralSequence.diff moore108.E 5 (107, 8) (106, 13) ≠ 0 := by
  intro h0
  have h : Nat.card (StemSpectralSequence.diff moore108.E 5 (107, 8) (106, 13)).range = 2 := by
    refine (card_range_add moorePair (graded filtration108) (show (2 : ℤ) ≤ 5 by lia) _ _).trans ?_
    refine (congrArg₂ (· * ·) ((card_range_pair Z2 (107, 8) (show (2 : ℤ) ≤ 5 by lia) rfl).trans
      ((ite_eq_left ⟨rfl, rfl⟩).trans (Nat.card_zmod 2)))
      (card_range_constant _ (show (2 : ℤ) ≤ 5 by lia) _ _)).trans rfl
  rw [h0, AddMonoidHom.range_zero, AddSubgroup.card_bot] at h
  exact absurd h (by decide)

/-- No class at $`(108, 7)` is a permanent cycle in the model. -/
lemma eq_zero_108_7 {c : (sphere108.E.page 2 le_rfl).X (108, 7)}
    (hc : c ∈ permanentCycles sphere108.E (108, 7)) : c = 0 := by
  refine eq_zero_of_mem_permanentCycles ((hasRows_sphere108.card_two 7).trans ?_) (r := 4)
    (by lia) (fun h0 ↦ ?_) hc
  · decide +kernel
  · have h := hasRows_sphere108.card_out 4 (by lia) 7
    rw [show (rows108 4).count (7, .supports 4) = 1 by decide +kernel] at h
    exact card_range_ne_one (f := StemSpectralSequence.diff sphere108.E 4 (108, 7) (107, 11))
      (fun h1 ↦ by
        have h2 : Nat.card (StemSpectralSequence.diff sphere108.E 4 (108, 7) (107, 11)).range = 2 :=
          h
        rw [h1, AddMonoidHom.range_zero, AddSubgroup.card_bot] at h2
        exact absurd h2 (by decide))
      ((congrArg (fun f : _ →+ _ ↦ Nat.card f.range) h0).trans (by
        rw [AddMonoidHom.range_zero, AddSubgroup.card_bot]))

/-- The tower of the model: the boundary of the lift has order $`4`. -/
def step108 : DoublingStep sphere108.E moore108.E (108, 7) (107, 8) where
  A := PUnit
  Q₀ := ZMod 4
  Q₁ := ZMod 4
  L := PUnit
  B₀ := ZMod 4
  B₁ := ZMod 4
  δ₀ := AddMonoidHom.id _
  δ₁ := AddMonoidHom.id _
  m := AddMonoidHom.id _
  m' := AddMonoidHom.id _
  j := 0
  k := 0
  i := nsmulAddMonoidHom 2
  comm _ := rfl
  i_m' _ := rfl
  δ₁_j _ := rfl
  i_δ₁_k _ := nsmul_zero 2
  a := 1
  reads c hc h0 := absurd (eq_zero_108_7 hc) h0
  lifts h := absurd h (by decide)

/-- *The hypotheses for the stem $`108` at $`2` do not contradict each other.* -/
theorem exists_model_stem108Two : Nonempty (Stem108Two Model108) := by
  have ht : ∀ t : ℕ, targets lifts108 t ≠ 0 → t = 6 ∨ t = 13 := by
    intro t h
    obtain ⟨x, hx, h1⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h)
    simp only [lifts108, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hx h1
    rcases hx with rfl | rfl <;> simp at h1 <;> lia
  exact ⟨{
    map := {
      X := moore108
      Y := sphere108
      φ := lift108
      finite_Y := isFinite_realizeIn
      e := AddEquiv.refl _
      exact := fun y ↦ ⟨fun _ ↦ ⟨y, onGroups_lift108 y⟩, fun _ ↦ two_nsmul_model108 y⟩
      rows := fun t ↦ (modelLiftRows (AddMonoidHom.id Model108) (fun _ _ h ↦ h) lifts108 t
        (fun h ↦ by
          rw [filtration108, StemTable.card_gr_model]
          rcases ht t h with rfl | rfl <;> decide +kernel)
        fun _ p hp ↦ ⟨p, hp, (congrArg (· ∈ filtration108.stage (t + 1)) (sub_self p)).mpr
          (zero_mem _)⟩).moreClasses (by lia) card_moorePair }
    ten := {
      J := permanentCycles sphere108.E (108, 10)
      row := fun b hb ↦ ⟨0, zero_mem _, by rwa [map_zero, sub_zero]⟩
      jump := fun b hb ↦ Detects.exists_of_mem (X := sphere108) (x := (108, 10))
        (Set.mem_singleton _) hb }
    card_two := hasRows_sphere108.card_two
    card_out := fun r hr s _ ↦ hasRows_sphere108.card_out r hr s
    rows_109 := ⟨hasRows_sphere108_109.card_two,
      fun r hr s _ ↦ hasRows_sphere108_109.card_out r hr s,
      hasRows_sphere108_109.card_in⟩
    overC := overC108
    step := step108
    card_moore := card_moore108
    diff_moore := diff_moore108 }⟩

/-- *The table does not decide the class in filtration $`7`.* There is a spectral sequence with
the table of the stem $`108`, but for the open line, in which all differentials on that class are
zero. In a group to which it converges, $`F^7/F^8` would have order $`2`. -/
theorem exists_rows108_permanent : ∃ E : StemSpectralSequence,
    HasRowsExcept E 108 (rows108 4) 7 4 ∧
      ∀ r (hr : 2 ≤ r), E.diff r (108, 7) (107, 7 + r) = 0 := by
  have h := hasRows_rowsModel 108 ((7, .permanent) :: rest108) (by decide +kernel)
  refine ⟨_, h.hasRowsExcept (fun s ↦ ?_) (fun r s ↦ ?_) (fun r s hs ↦ ?_), fun r hr ↦ ?_⟩
  · rw [rows108, List.countP_cons, List.countP_cons]
  · rw [rows108, List.count_cons, List.count_cons]
    simp
  · rw [rows108, List.count_cons, List.count_cons]
    have : ¬ ((7, Fate.supports 4) : Row) = (s, .supports r) := fun h ↦ by
      simp only [Prod.mk.injEq, Fate.supports.injEq] at h
      exact absurd (hs h.1.symm) (by lia)
    simp [this]
  · by_contra hd
    refine card_range_ne_one hd ((h.card_out r hr 7).trans ?_)
    rw [List.count_eq_zero.2, pow_zero]
    have : ∀ x ∈ (7, Fate.permanent) :: rest108, x.1 = 7 → x.2 = .permanent := by decide +kernel
    exact fun hx ↦ by simpa using this _ hx rfl

end AtlasOfSpheres.Conditional
