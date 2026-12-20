/-
Copyright (c) 2026 The Atlas of Spheres contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Atlas of Spheres contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Basic

/-!
# Shifting the filtration of the abutment of a converging spectral sequence

A decreasingly filtered object `F` (a `FilteredObject C ℤᵒᵖ`) can be renumbered by an integer `k`:
the filtered object `F.shiftFil k` has the same underlying object and the step `F^{p+k}` as its
step `p` (`CategoryTheory.FilteredObject.shiftFil_step`). Its graded pieces are those of `F`, moved
by `k` (`CategoryTheory.FilteredObject.shiftFilGrIso`), and it is exhaustive or separated exactly
when `F` is.

A spectral sequence converging with respect to a bidegree assignment `A` then converges, with the
same limit pages, with respect to every assignment `A'` with the same total degree whose filtration
degree differs from that of `A` by a function `k` of the total degree, to the abutment renumbered
by `k` in each degree (`CategoryTheory.SpectralSequence.WeakConvergence.shiftFil`,
`CategoryTheory.SpectralSequence.Convergence.shiftFil`). This is what a reindexing
(`CategoryTheory.SpectralSequence.Convergence.reindex`) leaves to be done when the pulled-back
assignment is not the standard one: reindexing the spectral sequence of an increasing filtration
into the classical cohomological positions gives the filtration degree `2p + q + 1` at `(p, q)`,
and the shift by `k n = n + 1` turns it into the standard `p`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

variable {C : Type*} [Category* C]

/-- **Renumbering a decreasing filtration.** The filtered object with the same underlying object as
`F` whose step `p` is the step `p + k` of `F`. -/
abbrev shiftFil (F : FilteredObject C ℤᵒᵖ) (k : ℤ) : FilteredObject C ℤᵒᵖ where
  X := F.X
  filtration := ⟨(Monotone.functor (f := fun p : ℤ ↦ p + k) fun _ _ h ↦ by lia).op ⋙
    F.filtration.toMonoOver⟩

variable (F : FilteredObject C ℤᵒᵖ) (k : ℤ)

/-- The inclusion of the step `p` of `F.shiftFil k` is that of the step `p + k` of `F`. -/
@[simp]
lemma shiftFil_stepι (p : ℤ) : (F.shiftFil k).stepι (op p) = F.stepι (op (p + k)) := by
  rw [← filtration_ι_app, ← filtration_ι_app]
  rfl

/-- The transition maps of `F.shiftFil k` are those of `F`, between the steps moved by `k`. -/
lemma shiftFil_stepMap {p q : ℤ} (h : p ≤ q) :
    (F.shiftFil k).stepMap (homOfLE h).op = F.stepMap (homOfLE (by lia : p + k ≤ q + k)).op := by
  rw [← filtrationDiagram_map, ← filtrationDiagram_map]
  rfl

/-- The step `p` of `F.shiftFil k` is the step `p + k` of `F`. -/
@[simp]
lemma shiftFil_step (p : ℤ) : (F.shiftFil k).step (op p) = F.step (op (p + k)) := by
  rw [← mk_stepι, ← mk_stepι]
  simp only [shiftFil_stepι]

/-- A renumbered filtration has the same steps. -/
lemma range_shiftFil_step : Set.range (F.shiftFil k).step = Set.range F.step := by
  ext S
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨op (p.unop + k), (F.shiftFil_step k p.unop).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨op (p.unop - k), ?_⟩
    rw [shiftFil_step, sub_add_cancel]

/-- A renumbered filtration is exhaustive exactly when the filtration is. -/
lemma isExhaustive_shiftFil_iff : (F.shiftFil k).IsExhaustive ↔ F.IsExhaustive := by
  simp only [isExhaustive_iff]
  refine forall_congr' fun S ↦ imp_congr_left ?_
  rw [← Set.forall_mem_range (f := (F.shiftFil k).step) (p := (· ≤ S)), range_shiftFil_step,
    Set.forall_mem_range]

/-- A renumbered filtration is separated exactly when the filtration is. -/
lemma isSeparated_shiftFil_iff [HasZeroObject C] :
    (F.shiftFil k).IsSeparated ↔ F.IsSeparated := by
  simp only [isSeparated_iff]
  refine forall_congr' fun S ↦ imp_congr_left ?_
  rw [← Set.forall_mem_range (f := (F.shiftFil k).step) (p := (S ≤ ·)), range_shiftFil_step,
    Set.forall_mem_range]

section GradedPiece

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The graded piece `p` of a decreasing filtration is the cokernel of the inclusion of any step
numbered `p + 1`. -/
noncomputable def grIsoCokernel (p q : ℤ) (h : p + 1 = q) :
    (gr p).obj F ≅ cokernel (F.stepMap (homOfLE (h ▸ Int.le_add_one le_rfl : p ≤ q)).op) := by
  subst h
  exact Iso.refl _

/-- **The graded pieces of a renumbered filtration.** The graded piece `p` of `F.shiftFil k` is the
graded piece `p + k` of `F`. -/
noncomputable def shiftFilGrIso (p : ℤ) : (gr p).obj (F.shiftFil k) ≅ (gr (p + k)).obj F :=
  cokernelIsoOfEq (f := (F.shiftFil k).stepMap (homOfLE (Int.le_add_one le_rfl)).op)
      (g := F.stepMap (homOfLE (by lia : p + k ≤ p + 1 + k)).op) (F.shiftFil_stepMap k _) ≪≫
    (F.grIsoCokernel (p + k) (p + 1 + k) (by lia)).symm

end GradedPiece

end CategoryTheory.FilteredObject

namespace CategoryTheory.SpectralSequence

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E : SpectralSequence C c r₀} {A A' : TauCeti.BidegreeAssignment c r₀} {I : Set ℤ}
  {H : ℤ → FilteredObject C ℤᵒᵖ} (k : ℤ → ℤ) (hdeg : ∀ j, A'.deg j = A.deg j)
  (hfil : ∀ j, A.fil j = A'.fil j + k (A.deg j))

include hdeg hfil in
/-- **Weak convergence with a renumbered filtration.** If `E` converges weakly to `H` with respect
to `A`, and `A'` has the total degrees of `A` and the filtration degrees of `A` lowered by
`k (A.deg j)`, then `E` converges weakly with respect to `A'` to the abutment whose filtration in
degree `n` is that of `H n` renumbered by `k n`. -/
noncomputable def WeakConvergence.shiftFil (V : E.WeakConvergence A I H) :
    E.WeakConvergence A' I (fun n ↦ (H n).shiftFil (k n)) where
  hasLimitPageAt j hj := V.hasLimitPageAt j (hdeg j ▸ hj)
  comparison j hj := V.comparison j (hdeg j ▸ hj) ≪≫ eqToIso (by rw [hfil j, hdeg j]) ≪≫
    ((H (A'.deg j)).shiftFilGrIso (k (A'.deg j)) (A'.fil j)).symm
  isZero_gr n hn s hs := (V.isZero_gr n hn (s + k n) fun ⟨j, hj, hj'⟩ ↦ hs
      ⟨j, by rw [hfil j, hj'] at hj; lia, (hdeg j).trans hj'⟩).of_iso
    ((H n).shiftFilGrIso (k n) s)

include hdeg hfil in
/-- **Convergence with a renumbered filtration.** The form of `WeakConvergence.shiftFil` for
convergence: a renumbered filtration is exhaustive and separated when the filtration is. -/
noncomputable def Convergence.shiftFil (V : E.Convergence A I H) :
    E.Convergence A' I (fun n ↦ (H n).shiftFil (k n)) where
  toWeakConvergence := V.toWeakConvergence.shiftFil k hdeg hfil
  isExhaustive n hn := ((H n).isExhaustive_shiftFil_iff (k n)).2 (V.isExhaustive n hn)
  isSeparated n hn := ((H n).isSeparated_shiftFil_iff (k n)).2 (V.isSeparated n hn)

end CategoryTheory.SpectralSequence
