import AtlasOfSpheres.Theory.Conditional.PageElements
import AtlasOfSpheres.Theory.Conditional.TwoPrimary101
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the whole stem 101

*Conditional.* The 2-primary part of the stem $`101` is $`(\mathbb{Z}/2)^7`, and the whole stem is
this and $`(\mathbb{Z}/3)^2`, if the hypotheses below hold. They are not proved in Lean, so nothing
here proves the stem.

`TwoPrimary101.lean` leaves two groups, because $`h_2x_{98,14}` in filtration $`15` could be
divisible by $`2`. It is not, if its image in $`S/2` is not hit. The table leaves two differentials
that could hit it, a $`d_7` and a $`d_8`. Both are excluded in a larger complex $`W`, with cells in
the dimensions $`0, 1, 3, 7, 15` attached by $`2, \eta, \nu, \sigma`.

* `ToW`: the facts about $`S/2`, $`W` and the map between them.
* `ToW.injective`: on every page up to $`8` the map is injective at $`(101, 15)`.
* `ToW.diff_seven`, `ToW.diff_eight`: *the two open differentials are zero.*
* `Stem101TwoWhole.two_nsmul_eq_zero`: no element of the stem is divisible by $`2`.
* `twoPrimary_stableStem_101_whole`, `stableStem_101`: the conclusions.

## Generality

Only this stem.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `C2_AdamsE2_ss.csv`,
  `CW_2_eta_nu_sigma_AdamsE2_ss.csv` and the maps between them. That a $`d_3` in $`W` is zero has
  an argument of ours, which nobody has refereed.
* O. Nakamura, _Some differentials in the mod 3 Adams spectral sequence_ (1975), Table B, for the
  prime $`3`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The comparison -/

/-- *The facts about $`S/2` and $`W`.* `P` is the Adams spectral sequence of $`S/2`. -/
structure ToW (P : StemSpectralSequence) where
  /-- The Adams spectral sequence of the complex $`W` (standard). -/
  W : StemSpectralSequence
  /-- The map $`S/2 \to W` (standard). -/
  q : P ⟶ W
  /-- The differentials of $`S/2` into $`(101, 15)` are zero, but for the $`d_7` and the $`d_8`,
  which are open (table). -/
  diff_P : ∀ r (hr : 2 ≤ r), r ≠ 7 → r ≠ 8 → P.diff r ((101, 15) - (-1, r)) (101, 15) = 0
  /-- No class at $`(101, 15)` goes to zero in $`W` (computed from the maps). -/
  q_injective : Function.Injective (mapAt q 2 (101, 15))
  /-- No $`d_2`, $`d_4`, $`d_5` or $`d_6` arrives at $`(101, 15)` in $`W` (table). -/
  diff_W : ∀ r (hr : 2 ≤ r), r ≤ 6 → r ≠ 3 → W.diff r ((101, 15) - (-1, r)) (101, 15) = 0
  /-- Nor does a $`d_3`, which is open in the table (ours). -/
  diff_W_three : W.diff 3 (102, 12) (101, 15) = 0
  /-- *Nor does a $`d_7`* (table), the main step: $`h_3x_{95,7}` is there the product of $`f_1` with
  a permanent cycle in $`(62, 4)`. -/
  diff_W_seven : W.diff 7 (102, 8) (101, 15) = 0
  /-- At $`(102, 7)` in $`S/2` each class is, up to a permanent cycle, one whose image is hit by a
  $`d_2` in $`W` (two tables, and the maps). -/
  seven : ∀ a : (P.page 2 le_rfl).X (102, 7), ∃ p ∈ permanentCycles P (102, 7),
    mapAt q 2 (102, 7) le_rfl (a - p) ∈ (W.diff 2 (103, 5) (102, 7) le_rfl).range

namespace ToW

variable {P : StemSpectralSequence} (K : ToW P)
include K

/-- *The class stays*: up to the page $`8` the map is injective at $`(101, 15)`. -/
theorem injective {r : ℤ} (hr : 2 ≤ r) (h8 : r ≤ 8) :
    Function.Injective (mapAt K.q r (101, 15)) := by
  induction r, hr using Int.leInduction with
  | base => exact K.q_injective
  | succ s hs ih =>
    refine injective_succ K.q hs (w := (101, 15) - (-1, s)) (sub_add_cancel _ _) (ih (by lia)) ?_
    by_cases h6 : s ≤ 6
    · by_cases h3 : s = 3
      · subst h3; exact K.diff_W_three
      · exact K.diff_W s hs h6 h3
    · obtain rfl : s = 7 := by lia
      exact K.diff_W_seven

/-- *The open $`d_7` is zero*, because its image in $`W` is. -/
theorem diff_seven : P.diff 7 (102, 8) (101, 15) = 0 :=
  diff_eq_zero_of_injective K.q (by lia) (K.injective (by lia) (by lia)) K.diff_W_seven

/-- *The open $`d_8` is zero*, because its source goes to a class that is hit. -/
theorem diff_eight : P.diff 8 (102, 7) (101, 15) = 0 :=
  diff_eq_zero_of_page_two K.q (by lia) (K.injective (by lia) le_rfl) fun a ↦ by
    obtain ⟨p, hp, h⟩ := K.seven a
    exact ⟨p, hp, range_diff_two_le (by lia) h⟩

/-- *Nothing hits $`(101, 15)` in $`S/2`.* -/
theorem diff_eq_zero (r : ℤ) (hr : 2 ≤ r) :
    P.diff r ((101, 15) - (-1, r)) (101, 15) = 0 := by
  by_cases h7 : r = 7
  · subst h7; exact K.diff_seven
  by_cases h8 : r = 8
  · subst h8; exact K.diff_eight
  exact K.diff_P r hr h7 h8

end ToW

/-! ## The stem at 2 -/

/-- *The hypotheses for the stem $`101` at $`2`*: those of `Stem101Two`, and the comparison with
$`W`. -/
structure Stem101TwoWhole (G : Type*) [AddCommGroup G] extends Stem101Two G where
  /-- The Adams spectral sequence of $`S/2` (standard). -/
  Y : ConvergingStem 101
  /-- The map $`S \to S/2`, as a map of converging spectral sequences (standard). -/
  φ : S ⟶ Y
  /-- Exactness (standard). -/
  φ_two : ∀ x, onGroups φ (2 • x) = 0
  /-- The class $`h_2x_{98,14}` does not go to zero (table). -/
  φ_injective : Function.Injective (onPageTwo φ 15)
  /-- The comparison with $`W`. -/
  toW : ToW Y.E

namespace Stem101TwoWhole

variable {G : Type*} [AddCommGroup G] (H : Stem101TwoWhole G)
include H

/-- *No element of the stem is divisible by $`2`.* -/
theorem two_nsmul_eq_zero (x : H.S.Group) : 2 • x = 0 := by
  have h15 := H.two_nsmul_mem x
  obtain ⟨a, ha⟩ := exists_detectsAt H.finite_S h15
  -- the class of `2x` is zero, since its image in `S/2` is hit only if it is zero
  have h0 : a = 0 := by
    by_contra hne
    refine Detects.map_ne_zero (X := H.S) (Y := H.Y) (x := (101, 15)) ha H.φ (fun hb ↦ hne ?_)
      (H.φ_two x)
    exact H.φ_injective ((eq_zero_of_mem_boundaries H.toW.diff_eq_zero hb).trans
      (map_zero _).symm)
  have h16 : 2 • x ∈ H.F.stage (15 + 1) :=
    (mem_stage_succ_iff H.finite_S ha).2 (h0 ▸ zero_mem _)
  rw [show (15 + 1 : ℤ) = 16 from rfl, H.stage_16] at h16
  exact h16

/-- *The group*: $`(\mathbb{Z}/2)^7`. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 7 → ZMod 2)) :=
  (nonempty_addEquiv_of_card (p := 2) H.card_eq H.two_nsmul_eq_zero).map H.equiv.symm.trans

end Stem101TwoWhole

/-- *Conditional: the 2-primary part of the stem $`101` is $`(\mathbb{Z}/2)^7`*, the statement of
`classical_stable_pi_101_two_primary`, if the hypotheses `Stem101TwoWhole` hold. -/
theorem twoPrimary_stableStem_101_whole (H : Stem101TwoWhole (TwoPrimaryStem 101)) :
    Nonempty (TwoPrimaryStem 101 ≃+ (Fin 7 → ZMod 2)) := H.nonempty_addEquiv

/-- *Conditional: $`\pi^s_{101}` is $`(\mathbb{Z}/2)^7 \oplus (\mathbb{Z}/3)^2`*, if the hypotheses
at $`2` hold and the odd part is as in the tables. -/
theorem stableStem_101 (h : HasOddPart (StableStem 101) (ZMod 3 × ZMod 3))
    (H : Stem101TwoWhole (TwoPrimaryStem 101)) :
    Nonempty (StableStem 101 ≃+
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_101_whole H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 7)
    (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (f.prodCongr (AddEquiv.refl _))⟩

end AtlasOfSpheres.Conditional
