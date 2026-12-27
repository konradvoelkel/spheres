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
  /-- The length of the image of $`J`. -/
  len : cs[j].1.length = T.length
  /-- All other chains end below the image of $`J`. -/
  below_start : ∀ c : Fin cs.length, c ≠ j → below cs[c].1 T.start = cs[c].1.length

/-- *The hypotheses hold in a model.* -/
theorem exists_model {T : JTable} {cs : List (List ℤ × ℤ)} {j : Fin cs.length}
    (h : T.ChainsFit cs j) : Nonempty (T.Hypotheses (Model cs)) := by
  obtain ⟨H, hH⟩ : ∃ H : T.toTopCellTable.Hypotheses (Model cs),
      ∃ e : H.S.Group →+ ZMod (2 ^ T.length),
        ∀ y ∈ (filtration H.finite_S).stage T.start, e y = 0 → y = 0 := by
    refine ⟨TopCellTable.modelHypotheses h.toChainsFit,
      (ZMod.ringEquivCongr (congrArg (2 ^ ·) h.len)).toAddEquiv.toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun c : Fin cs.length ↦ ZMod (2 ^ cs[c].1.length)) j), ?_⟩
    intro (y : Model cs) hy h0
    have h1 := h.mem_filt.1 ((h.stage_iff T.stem).1 hy)
    refine funext fun c ↦ ?_
    by_cases hc : c = j
    · subst hc
      exact (EmbeddingLike.map_eq_zero_iff (f := ZMod.ringEquivCongr _)).1 h0
    · have h2 := h1 c
      rw [h.below_start c hc] at h2
      exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _))
  obtain ⟨e, he⟩ := hH
  exact ⟨{ toLifts := H.toLifts, e := e, e_injective := he, tower := H.tower }⟩

end JTable

end AtlasOfSpheres.Conditional
