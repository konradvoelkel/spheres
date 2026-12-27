import AtlasOfSpheres.Theory.Conditional.JSummand
import AtlasOfSpheres.Theory.Conditional.TopCellModel

/-!
# The hypotheses of the reader with the image of $`J` do not contradict each other

* `JTable.exists_model`: *if chains fit the lists, the hypotheses hold in a model*, the sum of the
  cyclic groups of the chains. One chain is the image of $`J`, and the $`e`-invariant is the
  projection to its summand.

The model is not the Adams spectral sequence.

## Generality

Any lists whose doubles are the steps of the first chain.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

namespace JTable

/-- *The chains fit the lists*, and the chain `j` is the image of $`J`. All conditions are
computations. -/
structure ChainsFit (T : JTable) (cs : List (List ℤ × ℤ)) (j : Fin cs.length) : Prop extends
    TopCellTable.ChainsFit T.toTopCellTable cs where
  /-- The filtrations of the image of $`J`. -/
  image : cs[j].1 = (List.range T.length).map fun k ↦ (T.start : ℤ) + (k : ℕ)
  /-- All other chains end below the image of $`J`. -/
  below_start : ∀ c : Fin cs.length, c ≠ j → below cs[c].1 T.start = cs[c].1.length

/-- The chain is not empty. -/
lemma ChainsFit.length_pos {T : JTable} {cs : List (List ℤ × ℤ)} {j : Fin cs.length}
    (h : T.ChainsFit cs j) : 0 < T.length := by
  have h1 := (h.ok _ (List.getElem_mem j.2)).2.2.1
  rw [show cs[(j : ℕ)] = cs[j] from rfl, h.image] at h1
  exact Nat.pos_of_ne_zero fun h2 ↦ h1 (by simp [h2])

/-- The multiplications by $`2` in the chain of the image of $`J`. -/
def jTower {T : JTable} {cs : List (List ℤ × ℤ)} {j : Fin cs.length} (h : T.ChainsFit cs j) :
    (filtration (h.isFinite T.stem)).Tower T.steps := by
  have key : ∀ k < T.length, (cs.getD j ([], 0)).1[k]? = some ((T.start : ℤ) + k) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ j.2, show cs[(j : ℕ)] = cs[j] from rfl, h.image]
    simp [hk]
  have hl : ∀ k, k < T.steps.length → k + 1 < T.length := fun k hk ↦ by
    simp only [steps, List.length_map, List.length_range] at hk
    lia
  have hs : ∀ k (hk : k < T.steps.length), T.steps[k] = ((T.start : ℤ) + k, 1) := fun k hk ↦ by
    simp [steps]
  refine
    { z := fun k ↦ unit cs (j, k)
      mem := fun k hk ↦ (h.stage_iff T.stem).2 (unit_mem h.ok ?_)
      double_mem := fun k hk ↦ (h.stage_iff T.stem).2
        ((congrArg (· ∈ h.filt.stage _) (two_nsmul_unit (↑j, k))).mpr (unit_mem h.ok ?_))
      double_not_mem := fun k hk h1 ↦ unit_not_mem h.ok (t := (T.start : ℤ) + (k + 1 : ℕ)) ?_
        ((congrArg (· ∈ h.filt.stage _) (two_nsmul_unit (↑j, k))).mp (?_))
      next := fun k hk _ ↦ (congrArg (· ∈ (filtration (h.isFinite T.stem)).stage _)
        (sub_eq_zero.2 (two_nsmul_unit (cs := cs) (↑j, k)))).mpr (zero_mem _) }
  · rw [hs k hk]
    exact key k (by have := hl k hk; lia)
  · rw [hs k hk]
    exact_mod_cast key (k + 1) (hl k hk)
  · exact key (k + 1) (hl k hk)
  · have h2 := (h.stage_iff T.stem).1 h1
    rw [hs k hk] at h2
    exact_mod_cast h2

/-- *The hypotheses hold in a model*, whose group is that of the chains with its filtration. -/
theorem exists_model_group {T : JTable} {cs : List (List ℤ × ℤ)} {j : Fin cs.length}
    (h : T.ChainsFit cs j) : ∃ (H : T.Hypotheses (Model cs)) (f : Model cs ≃+ H.S.Group),
      ∀ s x, f x ∈ (filtration H.finite_S).stage s ↔ x ∈ h.filt.stage s := by
  have len : cs[j].1.length = T.length := by rw [h.image, List.length_map, List.length_range]
  obtain ⟨H, f, hf, e, he, ⟨t⟩⟩ : ∃ (H : T.toTopCellTable.Hypotheses (Model cs))
      (f : Model cs ≃+ H.S.Group),
      (∀ s x, f x ∈ (filtration H.finite_S).stage s ↔ x ∈ h.filt.stage s) ∧
      ∃ e : H.S.Group →+ ZMod (2 ^ T.length),
        (∀ y ∈ (filtration H.finite_S).stage T.start, e y = 0 → y = 0) ∧
          Nonempty ((filtration H.finite_S).Tower T.steps) := by
    refine ⟨TopCellTable.modelHypotheses h.toChainsFit, AddEquiv.refl _,
      fun _ _ ↦ h.stage_iff T.stem,
      (ZMod.ringEquivCongr (congrArg (2 ^ ·) len)).toAddEquiv.toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun c : Fin cs.length ↦ ZMod (2 ^ cs[c].1.length)) j), ?_, ⟨?_⟩⟩
    swap
    · exact jTower h
    intro (y : Model cs) hy h0
    have h1 := h.mem_filt.1 ((h.stage_iff T.stem).1 hy)
    refine funext fun c ↦ ?_
    by_cases hc : c = j
    · subst hc
      exact (EmbeddingLike.map_eq_zero_iff (f := ZMod.ringEquivCongr _)).1 h0
    · have h2 := h1 c
      rw [h.below_start c hc] at h2
      exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _))
  exact ⟨{
    toLifts := H.toLifts
    e := e
    e_top := fun y hy ↦ he y ((filtration H.finite_S).antitone (by have := h.length_pos; lia) hy)
    jTower := t
    tower := H.tower }, f, hf⟩

/-- *The hypotheses hold in a model.* -/
theorem exists_model {T : JTable} {cs : List (List ℤ × ℤ)} {j : Fin cs.length}
    (h : T.ChainsFit cs j) : Nonempty (T.Hypotheses (Model cs)) :=
  let ⟨H, _⟩ := exists_model_group h
  ⟨H⟩

end JTable

end AtlasOfSpheres.Conditional
