/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.TwoRows

/-!
# Converging spectral sequences with two rows `d` apart

Let `E` be a cohomological spectral sequence starting on the page `2` whose page `2` vanishes
outside the rows `q = 0` and `q = d`, for some `d ≥ 1`. A differential of the page `r` changes the
row by `r - 1`, so only the differential `d_{d+1}` of the page `d + 1` can join the two rows:

* the pages `2, …, d + 1` agree on the two rows
  (`CategoryTheory.SpectralSequence.pageXIsoPageTwoOfTwoRowsApart`);
* `E` degenerates at the page `d + 2`
  (`CategoryTheory.SpectralSequence.degeneratesAt_of_twoRowsApart`).

If `E` converges in degree `n + 1` to a filtered object `H (n + 1)`, with the cohomological
bidegree assignment, the graded pieces `gr^p H^{n+1}` vanish for `p ∉ {n + 1 - d, n + 1}`, so the
filtration is `H^{n+1} = F^{n+1-d} ⊇ F^{n+2-d} = ⋯ = F^{n+1} ⊇ F^{n+2} = 0`, with
`F^{n+1} ≅ E_{d+2}^{n+1,0}` and `H^{n+1} / F^{n+1} ≅ E_{d+2}^{n+1-d,d}`. Splicing the cokernel of
`d_{d+1}`, the short exact sequence `0 ⟶ F^{n+1} ⟶ H^{n+1} ⟶ H^{n+1} / F^{n+1} ⟶ 0` and the
kernel of `d_{d+1}` gives the exact sequence
`E_{d+1}^{n-d,d} ⟶ E_{d+1}^{n+1,0} ⟶ H^{n+1} ⟶ E_{d+1}^{n+1-d,d} ⟶ E_{d+1}^{n+2,0}`
(`CategoryTheory.SpectralSequence.Convergence.twoRowsApart_exact`), whose outer maps are
`d_{d+1}`. Convergence in two consecutive degrees splices two of them
(`CategoryTheory.SpectralSequence.Convergence.twoRowsApart_exact_splice`). For `d = 1` this is
TauCeti's `CategoryTheory.SpectralSequence.Convergence.twoRows_exact`.

This is the algebra behind the Gysin and Wang sequences: the Serre spectral sequence of a fibration
whose fibre has the homology of `S^d` lives in the rows `0` and `d`.

## Main declarations

* `CategoryTheory.FilteredObject.isIso_stepMap_of_forall_isZero_gr`: the map `F^q ⟶ F^p` is an
  isomorphism when the graded pieces `gr^r` vanish for `p ≤ r < q`.
* `CategoryTheory.SpectralSequence.degeneratesAt_of_twoRowsApart`: degeneration at the page
  `d + 2`.
* `CategoryTheory.SpectralSequence.pageXIsoPageTwoOfTwoRowsApart`: `E_{d+1} ≅ E_2` on the two rows.
* `CategoryTheory.SpectralSequence.Convergence.twoRowsApartToAbutment`: the edge map
  `E_{d+1}^{n+1,0} ↠ E_{d+2}^{n+1,0} ≅ F^{n+1} H^{n+1} ↪ H^{n+1}`.
* `CategoryTheory.SpectralSequence.Convergence.twoRowsApartFromAbutment`: the edge map
  `H^{n+1} ↠ H^{n+1} / F^{n+1} ≅ E_{d+2}^{n+1-d,d} ↪ E_{d+1}^{n+1-d,d}`.
* `CategoryTheory.SpectralSequence.Convergence.twoRowsApart_exact`: the exact sequence.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Example 5.C (the Gysin sequence) and Example 5.D (the Wang sequence).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter III.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C] [Abelian C] (F : FilteredObject C ℤᵒᵖ)

/-- If the graded pieces `gr^r` vanish for `p ≤ r < q`, the map `F^q ⟶ F^p` between the steps is
an isomorphism. -/
lemma isIso_stepMap_of_forall_isZero_gr {p q : ℤ} (hpq : p ≤ q)
    (h : ∀ r, p ≤ r → r < q → IsZero ((gr r).obj F)) :
    IsIso (F.stepMap (homOfLE hpq).op) := by
  induction q, hpq using Int.leInduction with
  | base =>
    rw [show (homOfLE (le_refl p)).op = 𝟙 (op p) from rfl, stepMap_id]
    infer_instance
  | succ q hpq ih =>
    have : IsIso (F.stepMap (homOfLE (Int.le_add_one (le_refl q))).op) :=
      ((F.shortExact_grShortComplex q).isIso_f_iff).2 (h q hpq (by lia))
    have := ih fun r hpr hrq ↦ h r hpr (by lia)
    rw [show (homOfLE (hpq.trans (Int.le_add_one (le_refl q)))).op =
      (homOfLE (Int.le_add_one (le_refl q))).op ≫ (homOfLE hpq).op from rfl, stepMap_comp]
    infer_instance

end CategoryTheory.FilteredObject

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]

/-- The relation of the complex shape of the page `r` of a cohomological spectral sequence, from
the two coordinates. -/
lemma up'_rel_of_eq {r p q p' q' : ℤ} (hp : p + r = p') (hq : q + (1 - r) = q') :
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel (p, q) (p', q') := by
  subst hp hq
  rfl

/-- A differential of the page `r` of a cohomological spectral sequence changes the row by
`1 - r`. -/
lemma snd_eq_of_up'_rel {r : ℤ} {pq pq' : ℤ × ℤ}
    (h : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq') : pq'.2 = pq.2 + 1 - r := by
  have h' : pq + (r, 1 - r) = pq' := h
  subst h'
  simp only [Prod.snd_add]
  lia

variable {E : SpectralSequence C (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2} {d : ℤ}
  (hd : 1 ≤ d)
  (hE : ∀ pq : ℤ × ℤ, pq.2 ≠ 0 → pq.2 ≠ d → IsZero ((E.page 2 le_rfl).X pq))

include hd hE

/-- **Degeneration with two rows `d` apart.** If the page `2` of a cohomological spectral sequence
vanishes outside the rows `0` and `d ≥ 1`, the spectral sequence degenerates at the page `d + 2`: a
differential of the page `r ≥ d + 2` changes the row by `r - 1 > d`, so one of its ends lies
outside the two rows. -/
lemma degeneratesAt_of_twoRowsApart : E.DegeneratesAt (d + 2) := by
  refine (E.degeneratesAt_iff (d + 2)).2 fun r hr pq pq' ↦ ?_
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · have h₂ := snd_eq_of_up'_rel hrel
    refine E.page_d_eq_zero_of_le le_rfl ?_ r (by lia)
    by_cases hq : pq.2 = 0 ∨ pq.2 = d
    · exact Or.inr (hE _ (by lia) (by lia))
    · exact Or.inl (hE _ (by lia) (by lia))
  · exact HomologicalComplex.shape _ _ _ hrel

/-- **The pages `2, …, d + 1` agree on two rows `d` apart.** If the page `2` of a cohomological
spectral sequence vanishes outside the rows `0` and `d ≥ 1`, then on these rows the page `d + 1` is
the page `2`: a differential of a page `2 ≤ s ≤ d` at a position of one of the rows has its other
end strictly between the rows or outside them. -/
noncomputable def pageXIsoPageTwoOfTwoRowsApart (pq : ℤ × ℤ) (hpq : pq.2 = 0 ∨ pq.2 = d) :
    (E.page (d + 1)).X pq ≅ (E.page 2 le_rfl).X pq :=
  E.pageXIsoOfLEOfIsZeroOfLT le_rfl (d + 1) (by lia) fun s hs hsd pq' hrel ↦ by
    have h₂ : pq'.2 = pq.2 + 1 - s ∨ pq.2 = pq'.2 + 1 - s :=
      hrel.imp snd_eq_of_up'_rel snd_eq_of_up'_rel
    exact hE pq' (by lia) (by lia)

variable {I : Set ℤ} {H : ℤ → FilteredObject C ℤᵒᵖ}

namespace WeakConvergence

variable (V : E.WeakConvergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ}
  (hn : n + 1 ∈ I)

include V hn

/-- `WeakConvergence.grIsoPageXOfStabilisesAt` at the position `(p, n + 1 - p)` and the page
`d + 2`, where the spectral sequence degenerates by `degeneratesAt_of_twoRowsApart`. -/
private noncomputable def grIsoPageXOfTwoRowsApart (p : ℤ) :
    (FilteredObject.gr p).obj (H (n + 1)) ≅ (E.page (d + 2)).X (p, n + 1 - p) :=
  (FilteredObject.gr p).mapIso (eqToIso (by
      simp only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel])) ≪≫
    V.grIsoPageXOfStabilisesAt (p, n + 1 - p)
      (by simpa only [TauCeti.BidegreeAssignment.cohomological_deg, add_sub_cancel] using hn)
      (d + 2) (by lia) ((degeneratesAt_of_twoRowsApart hd hE).stabilisesAt _)

/-- In a weakly converging spectral sequence with two rows `d` apart, the graded pieces
`gr^p H^{n+1}` vanish outside `p ∈ {n + 1 - d, n + 1}`. -/
lemma isZero_gr_of_twoRowsApart (p : ℤ) (hp₀ : p ≠ n + 1 - d) (hp₁ : p ≠ n + 1) :
    IsZero ((FilteredObject.gr p).obj (H (n + 1))) :=
  (E.isZero_page_X_of_le le_rfl (hE (p, n + 1 - p) (by simp only; lia) (by simp only; lia))
    (d + 2) (by lia)).of_iso (V.grIsoPageXOfTwoRowsApart hd hE hn p)

end WeakConvergence

namespace Convergence

variable (V : E.Convergence (TauCeti.BidegreeAssignment.cohomological 2) I H) {n : ℤ}
  (hn : n + 1 ∈ I)

include V hn

/-- In a converging spectral sequence with two rows `d` apart, the step `F^{n+1-d} H^{n+1}` is the
whole abutment. -/
lemma step_eq_top_of_twoRowsApart : (H (n + 1)).step (op (n + 1 - d)) = ⊤ :=
  (V.isExhaustive _ hn).step_eq_top_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_twoRowsApart hd hE hn p (by lia) (by lia)

/-- In a converging spectral sequence with two rows `d` apart, the step `F^{n+2} H^{n+1}` is
zero. -/
lemma step_add_two_eq_bot_of_twoRowsApart : (H (n + 1)).step (op (n + 1 + 1)) = ⊥ :=
  (V.isSeparated _ hn).step_eq_bot_of_forall_isZero_gr fun p hp ↦
    V.toWeakConvergence.isZero_gr_of_twoRowsApart hd hE hn p (by lia) (by lia)

/-- In a converging spectral sequence with two rows `d` apart, the map
`F^{n+1} H^{n+1} ⟶ F^{n+2-d} H^{n+1}` is an isomorphism: the graded pieces in between vanish. -/
lemma isIso_stepMap_of_twoRowsApart :
    IsIso ((H (n + 1)).stepMap (homOfLE (show n + 1 - d + 1 ≤ n + 1 by lia)).op) :=
  (H (n + 1)).isIso_stepMap_of_forall_isZero_gr _ fun p hp hp' ↦
    V.toWeakConvergence.isZero_gr_of_twoRowsApart hd hE hn p (by lia) (by lia)

/-- The identification `E_{d+2}^{n+1,0} ≅ F^{n+1} H^{n+1}` in a spectral sequence with two rows `d`
apart converging in degree `n + 1`: the step `F^{n+2} H^{n+1}` vanishes, so `F^{n+1} H^{n+1}` is
the graded piece `gr^{n+1} H^{n+1}`. -/
noncomputable def pageXIsoStepOfTwoRowsApart :
    (E.page (d + 2)).X (n + 1, 0) ≅ (H (n + 1)).filtration.obj (op (n + 1)) :=
  eqToIso (by rw [sub_self]) ≪≫
    (V.toWeakConvergence.grIsoPageXOfTwoRowsApart hd hE hn (n + 1)).symm ≪≫
    (H (n + 1)).grIsoOfStepEqBot (n + 1) (V.step_add_two_eq_bot_of_twoRowsApart hd hE hn)

/-- The identification `H^{n+1} / F^{n+1} H^{n+1} ≅ E_{d+2}^{n+1-d,d}` in a spectral sequence with
two rows `d` apart converging in degree `n + 1`: the step `F^{n+1}` is the step `F^{n+2-d}`, and
`F^{n+1-d}` is everything, so the quotient is the graded piece `gr^{n+1-d} H^{n+1}`. -/
noncomputable def cokernelIsoPageXOfTwoRowsApart :
    cokernel ((H (n + 1)).stepι (op (n + 1))) ≅ (E.page (d + 2)).X (n + 1 - d, d) :=
  have := V.isIso_stepMap_of_twoRowsApart hd hE hn
  cokernelIsoOfEq
      ((H (n + 1)).stepMap_stepι (homOfLE (show n + 1 - d + 1 ≤ n + 1 by lia)).op).symm ≪≫
    cokernelEpiComp _ _ ≪≫
    ((H (n + 1)).grIsoOfStepEqTop (n + 1 - d) (V.step_eq_top_of_twoRowsApart hd hE hn)).symm ≪≫
    V.toWeakConvergence.grIsoPageXOfTwoRowsApart hd hE hn (n + 1 - d) ≪≫
    eqToIso (by rw [sub_sub_cancel])

/-- **The edge map from the bottom row.** In a spectral sequence with two rows `d` apart converging
in degree `n + 1`, the composite `E_{d+1}^{n+1,0} ↠ E_{d+2}^{n+1,0} ≅ F^{n+1} H^{n+1} ↪ H^{n+1}`. -/
noncomputable def twoRowsApartToAbutment : (E.page (d + 1)).X (n + 1, 0) ⟶ (H (n + 1)).X :=
  E.pageXToNextPageX (d + 1) (d + 2) (by lia) (by lia) (pq := (n + 1, 0))
      (pq' := (n + 1 + (d + 1), -d)) (ComplexShape.next_eq' _ (up'_rel_of_eq rfl (by lia)))
      ((E.isZero_page_X_of_le le_rfl (hE _ (by simp only; lia) (by simp only; lia)) (d + 1)
        (by lia)).eq_of_tgt _ _) ≫
    (V.pageXIsoStepOfTwoRowsApart hd hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1))

/-- `twoRowsApartToAbutment` is `pageXToNextPageX` from the page `d + 1` to the page `d + 2`,
followed by `pageXIsoStepOfTwoRowsApart` and the inclusion of the step `F^{n+1} H^{n+1}`. -/
theorem twoRowsApartToAbutment_def :
    V.twoRowsApartToAbutment hd hE hn =
      E.pageXToNextPageX (d + 1) (d + 2) (by lia) (by lia) (pq := (n + 1, 0))
          (pq' := (n + 1 + (d + 1), -d)) (ComplexShape.next_eq' _ (up'_rel_of_eq rfl (by lia)))
          ((E.isZero_page_X_of_le le_rfl (hE _ (by simp only; lia) (by simp only; lia)) (d + 1)
            (by lia)).eq_of_tgt _ _) ≫
        (V.pageXIsoStepOfTwoRowsApart hd hE hn).hom ≫ (H (n + 1)).stepι (op (n + 1)) :=
  (rfl)

/-- A differential of the page `d + 1` arriving at `(n + 1, 0)`, followed by
`twoRowsApartToAbutment`, is zero. -/
@[reassoc (attr := simp)]
lemma d_twoRowsApartToAbutment (pq : ℤ × ℤ) :
    (E.page (d + 1)).d pq (n + 1, 0) ≫ V.twoRowsApartToAbutment hd hE hn = 0 := by
  simp [twoRowsApartToAbutment_def]

/-- **The edge map to the top row.** In a spectral sequence with two rows `d` apart converging in
degree `n + 1`, the composite
`H^{n+1} ↠ H^{n+1} / F^{n+1} H^{n+1} ≅ E_{d+2}^{n+1-d,d} ↪ E_{d+1}^{n+1-d,d}`. -/
noncomputable def twoRowsApartFromAbutment :
    (H (n + 1)).X ⟶ (E.page (d + 1)).X (n + 1 - d, d) :=
  cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫ (V.cokernelIsoPageXOfTwoRowsApart hd hE hn).hom ≫
    E.nextPageXToPageX (d + 1) (d + 2) (by lia) (by lia) (pq₀ := (n + 1 - d - (d + 1), 2 * d))
      (pq := (n + 1 - d, d)) (ComplexShape.prev_eq' _ (up'_rel_of_eq (by lia) (by lia)))
      ((E.isZero_page_X_of_le le_rfl (hE _ (by simp only; lia) (by simp only; lia)) (d + 1)
        (by lia)).eq_of_src _ _)

/-- `twoRowsApartFromAbutment` is the projection onto `H^{n+1} / F^{n+1} H^{n+1}` followed by
`cokernelIsoPageXOfTwoRowsApart` and `nextPageXToPageX` from the page `d + 2` to the page
`d + 1`. -/
theorem twoRowsApartFromAbutment_def :
    V.twoRowsApartFromAbutment hd hE hn =
      cokernel.π ((H (n + 1)).stepι (op (n + 1))) ≫
        (V.cokernelIsoPageXOfTwoRowsApart hd hE hn).hom ≫
        E.nextPageXToPageX (d + 1) (d + 2) (by lia) (by lia)
          (pq₀ := (n + 1 - d - (d + 1), 2 * d)) (pq := (n + 1 - d, d))
          (ComplexShape.prev_eq' _ (up'_rel_of_eq (by lia) (by lia)))
          ((E.isZero_page_X_of_le le_rfl (hE _ (by simp only; lia) (by simp only; lia)) (d + 1)
            (by lia)).eq_of_src _ _) :=
  (rfl)

/-- `twoRowsApartToAbutment` followed by `twoRowsApartFromAbutment` is zero. -/
@[reassoc (attr := simp)]
lemma twoRowsApartToAbutment_twoRowsApartFromAbutment :
    V.twoRowsApartToAbutment hd hE hn ≫ V.twoRowsApartFromAbutment hd hE hn = 0 := by
  simp [twoRowsApartToAbutment_def, twoRowsApartFromAbutment_def]

/-- `twoRowsApartFromAbutment`, followed by a differential of the page `d + 1` leaving
`(n + 1 - d, d)`, is zero. -/
@[reassoc (attr := simp)]
lemma twoRowsApartFromAbutment_d (pq : ℤ × ℤ) :
    V.twoRowsApartFromAbutment hd hE hn ≫ (E.page (d + 1)).d (n + 1 - d, d) pq = 0 := by
  simp [twoRowsApartFromAbutment_def]

/-- Exactness at `E_{d+1}^{n+1,0}`: the differential `d_{d+1} : E_{d+1}^{p,d} ⟶ E_{d+1}^{n+1,0}`
(with `p + d + 1 = n + 1`) followed by `twoRowsApartToAbutment` is exact. -/
lemma twoRowsApart_exact_d_toAbutment (p : ℤ) (hp : p + (d + 1) = n + 1) :
    (ShortComplex.mk ((E.page (d + 1)).d (p, d) (n + 1, 0)) (V.twoRowsApartToAbutment hd hE hn)
      (V.d_twoRowsApartToAbutment hd hE hn _)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) _ _ _ (Category.id_comp _).symm
    (V.twoRowsApartToAbutment_def hd hE hn) _
    (E.exact_d_pageXToNextPageX (d + 1) (d + 2) (by lia) (by lia) (pq := (n + 1, 0))
      (pq' := (n + 1 + (d + 1), -d)) (ComplexShape.next_eq' _ (up'_rel_of_eq rfl (by lia)))
      ((E.isZero_page_X_of_le le_rfl (hE _ (by simp only; lia) (by simp only; lia)) (d + 1)
        (by lia)).eq_of_tgt _ _)
      (ComplexShape.prev_eq' _ (up'_rel_of_eq (p := p) (q := d) hp (by lia))))

/-- Exactness at `H^{n+1}`: `twoRowsApartToAbutment` followed by `twoRowsApartFromAbutment` is
exact. -/
lemma twoRowsApart_exact_toAbutment_fromAbutment :
    (ShortComplex.mk (V.twoRowsApartToAbutment hd hE hn) (V.twoRowsApartFromAbutment hd hE hn)
      (V.twoRowsApartToAbutment_twoRowsApartFromAbutment hd hE hn)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ _
    ((V.twoRowsApartToAbutment_def hd hE hn).trans (Category.assoc _ _ _).symm)
    (V.twoRowsApartFromAbutment_def hd hE hn) _ (ShortComplex.cokernelSequence_exact _)

/-- Exactness at `E_{d+1}^{n+1-d,d}`: `twoRowsApartFromAbutment` followed by the differential
`d_{d+1} : E_{d+1}^{n+1-d,d} ⟶ E_{d+1}^{q,0}` (with `n + 2 = q`) is exact. -/
lemma twoRowsApart_exact_fromAbutment_d (q : ℤ) (hq : n + 2 = q) :
    (ShortComplex.mk (V.twoRowsApartFromAbutment hd hE hn)
      ((E.page (d + 1)).d (n + 1 - d, d) (q, 0)) (V.twoRowsApartFromAbutment_d hd hE hn _)).Exact :=
  ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ _ _ _ (𝟙 _)
    ((V.twoRowsApartFromAbutment_def hd hE hn).trans (Category.assoc _ _ _).symm)
    (Category.comp_id _).symm _
    (E.exact_nextPageXToPageX_d (d + 1) (d + 2) (by lia) (by lia)
      (pq₀ := (n + 1 - d - (d + 1), 2 * d)) (pq := (n + 1 - d, d))
      (ComplexShape.prev_eq' _ (up'_rel_of_eq (by lia) (by lia)))
      ((E.isZero_page_X_of_le le_rfl (hE _ (by simp only; lia) (by simp only; lia)) (d + 1)
        (by lia)).eq_of_src _ _)
      (ComplexShape.next_eq' _ (up'_rel_of_eq (p' := q) (q' := 0) (by lia) (by lia))))

/-- **Two rows `d` apart.** In a cohomological spectral sequence whose page `2` vanishes outside
the rows `0` and `d ≥ 1`, converging in degree `n + 1`, the sequence
`E_{d+1}^{n-d,d} ⟶ E_{d+1}^{n+1,0} ⟶ H^{n+1} ⟶ E_{d+1}^{n+1-d,d} ⟶ E_{d+1}^{n+2,0}`, whose outer
maps are the differentials `d_{d+1}` and whose middle maps are `twoRowsApartToAbutment` and
`twoRowsApartFromAbutment`, is exact. The objects of the page `d + 1` on the two rows are those of
the page `2` (`pageXIsoPageTwoOfTwoRowsApart`). -/
theorem twoRowsApart_exact :
    (ComposableArrows.mk₄ ((E.page (d + 1)).d (n - d, d) (n + 1, 0))
      (V.twoRowsApartToAbutment hd hE hn) (V.twoRowsApartFromAbutment hd hE hn)
      ((E.page (d + 1)).d (n + 1 - d, d) (n + 2, 0))).Exact :=
  ComposableArrows.exact_of_δ₀
    (ComposableArrows.exact₂_mk _ (V.d_twoRowsApartToAbutment hd hE hn _)
      (V.twoRowsApart_exact_d_toAbutment hd hE hn _ (by lia)))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (V.twoRowsApartToAbutment_twoRowsApartFromAbutment hd hE hn)
      (V.twoRowsApart_exact_toAbutment_fromAbutment hd hE hn))
      (ComposableArrows.exact₂_mk _ (V.twoRowsApartFromAbutment_d hd hE hn _)
        (V.twoRowsApart_exact_fromAbutment_d hd hE hn _ rfl)))

/-- **Splicing two rows `d` apart.** In a spectral sequence with two rows `d` apart converging in
degrees `n + 1` and `n + 2`, the exact sequences of `twoRowsApart_exact` in these degrees share the
differential `d_{d+1} : E_{d+1}^{n+1-d,d} ⟶ E_{d+1}^{n+2,0}` and splice into one exact sequence of
length eight. -/
theorem twoRowsApart_exact_splice (hn' : n + 1 + 1 ∈ I) :
    (((ComposableArrows.mk₅ (V.twoRowsApartFromAbutment hd hE hn)
      ((E.page (d + 1)).d (n + 1 - d, d) (n + 1 + 1, 0)) (V.twoRowsApartToAbutment hd hE hn')
      (V.twoRowsApartFromAbutment hd hE hn')
      ((E.page (d + 1)).d (n + 1 + 1 - d, d) (n + 1 + 2, 0))).precomp
        (V.twoRowsApartToAbutment hd hE hn)).precomp
      ((E.page (d + 1)).d (n - d, d) (n + 1, 0))).Exact :=
  ComposableArrows.exact_of_δ₀
    (ComposableArrows.exact₂_mk _ (V.d_twoRowsApartToAbutment hd hE hn _)
      (V.twoRowsApart_exact_d_toAbutment hd hE hn _ (by lia)))
    (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
      (V.twoRowsApartToAbutment_twoRowsApartFromAbutment hd hE hn)
      (V.twoRowsApart_exact_toAbutment_fromAbutment hd hE hn))
      (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
        (V.twoRowsApartFromAbutment_d hd hE hn _)
          (V.twoRowsApart_exact_fromAbutment_d hd hE hn _ (by lia)))
        (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
          (V.d_twoRowsApartToAbutment hd hE hn' _)
          (V.twoRowsApart_exact_d_toAbutment hd hE hn' _ (by lia)))
          (ComposableArrows.exact_of_δ₀ (ComposableArrows.exact₂_mk _
            (V.twoRowsApartToAbutment_twoRowsApartFromAbutment hd hE hn')
            (V.twoRowsApart_exact_toAbutment_fromAbutment hd hE hn'))
            (ComposableArrows.exact₂_mk _ (V.twoRowsApartFromAbutment_d hd hE hn' _)
              (V.twoRowsApart_exact_fromAbutment_d hd hE hn' _ (by lia)))))))

end Convergence

end CategoryTheory.SpectralSequence
