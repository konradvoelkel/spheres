import AtlasOfSpheres.Theory.Conditional.TwoPrimary96Model

/-!
# A model of a stem from its table and its chains

The models of the single stems are all made in the same way: a sum of cyclic groups, one for each
chain of permanent classes under the product with $`2`, and small pieces for the other lines of the
table. Here this is done once.

* `ChainFit`: *the chains use every permanent line of the table exactly once.*
* `ChainFit.sphere`, `ChainFit.hasRows`: the model of the stem, and that it has the table.
* `ChainFit.q`: the map from the model of $`S/2` to the top cell; its group is that of the elements
  killed by $`2`.

The model is not the Adams spectral sequence.

## Generality

Any table and any chains, in any stem.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-- *The chains `cs` fit the table `R`.* -/
structure ChainFit (R : List Row) (cs : List (List ℤ × ℤ)) : Prop where
  /-- The chains go up and begin at $`0` or later. -/
  ok : ∀ c ∈ cs, c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2
  /-- The other lines are there on the page $`2`. -/
  alive : ∀ x ∈ otherRows R, x.2.Alive 2
  /-- They are gone on the page $`200`. -/
  late : ∀ x ∈ otherRows R, ¬ x.2.Alive 200
  /-- The chains use every permanent line once. -/
  perm : ((R.filter (·.2 = .permanent)).map (·.1)).Perm (cs.map (·.1)).flatten
  /-- Every line is permanent or not. -/
  split : (otherRows R ++ R.filter (·.2 = .permanent)).Perm R

namespace ChainFit

variable {R : List Row} {cs : List (List ℤ × ℤ)} (h : ChainFit R cs) (n : ℤ)

/-- The filtration of the group of the model. -/
def filt : FiniteFiltration (Model cs) := modelFiltration h.ok

lemma mem_filt {t : ℤ} {y : Model cs} : y ∈ h.filt.stage t ↔
    ∀ c : Fin cs.length, 2 ^ below cs[c].1 t ∣ (y c).val :=
  mem_model_iff h.ok

include h in
lemma card_others (x : ℤ × ℤ) : Nat.card ((rowsModel n (otherRows R)).group 200 x) = 1 :=
  card_rowsModel_late n (by lia) (otherRows R) h.late x

/-- The Adams spectral sequence of the model. -/
def sphere : ConvergingStem n :=
  realizeIn n h.filt (rowsModel n (otherRows R)) (by lia) (h.card_others n)

lemma isFinite : (h.sphere n).IsFinite := isFinite_realizeIn

/-- *The model has the table.* -/
theorem hasRows : HasRows (h.sphere n).E n R := by
  have h1 := hasRows_rowsModel n (otherRows R) h.alive
  have h4 := hasRows_graded n h.filt
    (R.filter (·.2 = .permanent)) (fun x hx ↦ by simpa using (List.mem_filter.1 hx).2)
    fun s ↦ by
      rw [filt, StemTable.card_gr_model, ← h.perm.count_eq, List.count, List.countP_map]
      rfl
  have h5 : HasRows (gradedIn n h.filt) n (R.filter (·.2 = .permanent)) :=
    ⟨fun s ↦ (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq
        (n := n) (Y := fun _ ↦ AddCommGrpCat.of PUnit) h.filt (x := (n, s)) rfl)).trans
        (h4.card_two s),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_out r hr s)),
      fun r hr s ↦ (card_range_constant _ hr _ _).trans
        ((card_range_constant _ hr _ _).symm.trans (h4.card_in r hr s))⟩
  exact (h1.add h5).perm h.split

lemma stage_iff {s : ℤ} {y : Model cs} :
    y ∈ (filtration (h.isFinite n)).stage s ↔ y ∈ h.filt.stage s :=
  ⟨fun h1 ↦ (step_realizeIn s).le h1, fun h1 ↦ (step_realizeIn s).ge h1⟩

/-- $`2` raises the filtration in the model. -/
lemma raises (s : ℤ) (x : Model cs) (hx : x ∈ (filtration (h.isFinite n)).stage s) :
    2 • x ∈ (filtration (h.isFinite n)).stage (s + 1) :=
  (h.stage_iff n).2 (doubling_model h.ok s x ((h.stage_iff n).1 hx))

/-- $`S/2` in the stem $`m` of the model. -/
def moore (m : ℤ) : ConvergingStem m := realizeOnly m (killedFiltration h.filt)

/-- The map to the top cell. -/
def q (m : ℤ) : ShiftMap (h.moore m) (h.sphere n) 0 :=
  (ShiftMap.ofRaises m n (killedBy (Model cs) 2).subtype (D := h.filt) fun s y hy ↦ by
    rw [add_zero]
    exact hy).comp (intoIn n h.filt (rowsModel n (otherRows R)) (by lia) (h.card_others n))

/-- In a filtration without extensions every class comes from $`S/2`. -/
lemma lines (m : ℤ) {s : ℤ} (hs : ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)),
    2 ^ below cs[c].1 s ∣ a.val → ∃ w : ZMod (2 ^ cs[c].1.length), 2 • w = 0 ∧
      2 ^ below cs[c].1 s ∣ w.val ∧ 2 ^ below cs[c].1 (s + 1) ∣ (a - w).val) :
    ∀ b ∈ permanentCycles (h.sphere n).E (n, s + 0), ∃ a ∈ permanentCycles (h.moore m).E (m, s),
      b - (h.q n m).page s a ∈ boundaries (h.sphere n).E (n, s + 0) :=
  exists_page_of_hom (isFinite_only m _) (h.isFinite n) (h.q n m) fun (y : Model cs) hy ↦ by
    choose w h2 h3 h4 using fun c ↦ hs c (y c) (h.mem_filt.1 ((h.stage_iff n).1 hy) c)
    let w' : killedBy (Model cs) 2 := ⟨w, funext h2⟩
    have hw : w' ∈ (killedFiltration h.filt).stage s := h.mem_filt.2 h3
    exact ⟨w', (stage_realizeOnly m _ s).ge hw, (h.stage_iff n).2 (h.mem_filt.2 h4)⟩

/-- A generator of a chain is detected in its filtration. -/
lemma exists_detects {x : ℕ × ℕ} {t : ℤ} (hx : (cs.getD x.1 ([], 0)).1[x.2]? = some t) :
    ∃ d, DetectsAt (X := h.sphere n) t d (unit cs x) :=
  exists_detectsAt (h.isFinite n) ((h.stage_iff n).2 (unit_mem h.ok hx))

end ChainFit

end AtlasOfSpheres.Conditional
