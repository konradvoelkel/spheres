import AtlasOfSpheres.Theory.Conditional.ChainModel
import AtlasOfSpheres.Theory.Conditional.TopCell

/-!
# The hypotheses of the reader for the top cell do not contradict each other

* `TopCellTable.exists_model`: *if chains fit the lists, the hypotheses hold in a model*, the sum of
  the cyclic groups of the chains.

The model is not the Adams spectral sequence. The group of $`S/2` is that of the elements killed by
$`2`.

## Generality

Any lists whose doubles are the steps of the first chain.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

namespace TopCellTable

/-- *The chains fit the lists.* All conditions are computations. -/
structure ChainsFit (T : TopCellTable) (cs : List (List ℤ × ℤ)) : Prop extends
    ChainFit T.rows cs where
  /-- Every element in the listed filtrations is killed by $`2`, up to higher filtration. -/
  coord : ∀ s ∈ T.lifts, ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)),
    2 ^ below cs[c].1 s ∣ a.val → ∃ w : ZMod (2 ^ cs[c].1.length), 2 • w = 0 ∧
      2 ^ below cs[c].1 (s + 1) ∣ (a - w).val
  /-- The first chain has the sources of the doubles. -/
  source : ∀ k, (hk : k < T.doubles.length) →
    (cs.getD 0 ([], 0)).1[k]? = some T.doubles[k].1
  /-- The first chain has the targets of the doubles. -/
  target : ∀ k, (hk : k < T.doubles.length) →
    (cs.getD 0 ([], 0)).1[k + 1]? = some (T.doubles[k].1 + T.doubles[k].2)

instance (T : TopCellTable) (cs : List (List ℤ × ℤ)) : Decidable (T.ChainsFit cs) :=
  decidable_of_iff (((∀ c ∈ cs, c.1.Pairwise (· < ·) ∧ (∀ x ∈ c.1, 0 ≤ x) ∧ c.1 ≠ [] ∧ 0 ≤ c.2) ∧
    (∀ x ∈ otherRows T.rows, x.2.Alive 2) ∧ (∀ x ∈ otherRows T.rows, ¬ x.2.Alive 200) ∧
    ((T.rows.filter (·.2 = .permanent)).map (·.1)).Perm (cs.map (·.1)).flatten ∧
    (otherRows T.rows ++ T.rows.filter (·.2 = .permanent)).Perm T.rows) ∧
    (∀ s ∈ T.lifts, ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)),
      2 ^ below cs[c].1 s ∣ a.val → ∃ w : ZMod (2 ^ cs[c].1.length), 2 • w = 0 ∧
        2 ^ below cs[c].1 (s + 1) ∣ (a - w).val) ∧
    (∀ k, (hk : k < T.doubles.length) → (cs.getD 0 ([], 0)).1[k]? = some T.doubles[k].1) ∧
    (∀ k, (hk : k < T.doubles.length) →
      (cs.getD 0 ([], 0)).1[k + 1]? = some (T.doubles[k].1 + T.doubles[k].2)))
    ⟨fun ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ ↦ ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩,
      fun h ↦ ⟨⟨h.ok, h.alive, h.late, h.perm, h.split⟩, h.coord, h.source, h.target⟩⟩

/-- The hypotheses in a model. -/
def modelHypotheses {T : TopCellTable} {cs : List (List ℤ × ℤ)} (h : T.ChainsFit cs) :
    T.Hypotheses (Model cs) where
  S := h.sphere T.stem
  finite_S := h.isFinite T.stem
  equiv := AddEquiv.refl _
  raises := h.raises T.stem
  rows := h.hasRows T.stem
  M := killedBy (Model cs) 2
  q := (killedBy (Model cs) 2).subtype
  two_q := fun x ↦ x.2
  lifts := fun s hs (y : Model cs) hy ↦ by
    choose w h2 h4 using fun c ↦ h.coord s hs c (y c)
      (h.mem_filt.1 ((h.stage_iff T.stem).1 hy) c)
    exact ⟨⟨w, funext h2⟩, (h.stage_iff T.stem).2 (h.mem_filt.2 h4)⟩
  tower :=
    { z := fun k ↦ unit cs (0, k)
      mem := fun k hk ↦ (h.stage_iff T.stem).2 (unit_mem h.ok (h.source k hk))
      double_mem := fun k hk ↦ (h.stage_iff T.stem).2
        ((congrArg (· ∈ h.filt.stage _) (two_nsmul_unit (0, k))).mpr
          (unit_mem h.ok (h.target k hk)))
      double_not_mem := fun k hk h1 ↦ unit_not_mem h.ok (h.target k hk)
        ((congrArg (· ∈ h.filt.stage _) (two_nsmul_unit (0, k))).mp ((h.stage_iff T.stem).1 h1))
      next := fun k hk _ ↦ (congrArg (· ∈ (filtration (h.isFinite T.stem)).stage _)
        (sub_eq_zero.2 (two_nsmul_unit (cs := cs) (0, k)))).mpr (zero_mem _) }

/-- *The hypotheses hold in a model.* -/
theorem exists_model {T : TopCellTable} {cs : List (List ℤ × ℤ)} (h : T.ChainsFit cs) :
    Nonempty (T.Hypotheses (Model cs)) := ⟨modelHypotheses h⟩

/-- *The hypotheses with one more element hold in a model*: the element is a unit vector. -/
theorem exists_model_plus {T : TopCellTable} {cs : List (List ℤ × ℤ)} (h : T.ChainsFit cs) {t : ℕ}
    (i : ℕ) (hi : (cs.getD i ([], 0)).1[0]? = some (t : ℤ)) (h2 : 2 • unit cs (i, 0) = 0) :
    Nonempty (T.HypothesesPlus t (Model cs)) :=
  ⟨{ toHypotheses := modelHypotheses h
     u := unit cs (i, 0)
     u_mem := (h.stage_iff T.stem).2 (unit_mem h.ok hi)
     u_not_mem := fun h1 ↦ unit_not_mem h.ok hi ((h.stage_iff T.stem).1 h1)
     two_u := h2 }⟩

end TopCellTable

end AtlasOfSpheres.Conditional
