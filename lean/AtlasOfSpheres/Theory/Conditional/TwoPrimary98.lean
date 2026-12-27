import AtlasOfSpheres.Theory.Conditional.OneExtension
import AtlasOfSpheres.Theory.Conditional.TopCell

/-!
# Conditional: the stem 98 at 2 is one of two groups

*Conditional.* The 2-primary part of the stem $`98` is $`(\mathbb{Z}/2)^6` or
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`, if the hypotheses below hold. They are not proved in Lean,
so nothing here proves the stem. They do not decide between the two groups
(`TwoPrimary98Model.lean`).

The table leaves seven classes and one differential open, on $`M_1h_2` in $`(99, 7)`. It hits one of
the seven, and we know two candidates: $`d_7(M_1h_2) = e_0gA` in the filtration $`14`, or
$`d_8(M_1h_2) = h_0^3h_3x_{91,11}` in the filtration $`15`. We do not know which one, and *the
theorem holds in both cases*. In each case all classes that are left but $`h_2x_{95,7}`, in the
filtration $`8`, detect an element of order $`2`. So $`2\pi` has at most two elements.

* `table98Seven`, `table98Eight`: the lists in the two cases.
* `twoPrimary_stableStem_98`: the theorem.

## Generality

Only this stem.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
-/

namespace AtlasOfSpheres.Conditional

open TauCeti

/-- *The first case*, $`d_7(M_1h_2) = e_0gA`. The line (14, hit 7) says this; all others are
lines of the table. That `doubles` is empty says nothing: `Lifts` does not use this list. -/
def table98Seven : TopCellTable where
  stem := 98
  rows := [(6, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2), (9, .supports 3),
    (10, .hit 3), (10, .supports 3), (11, .permanent), (11, .supports 6), (12, .hit 3),
    (12, .supports 2), (13, .supports 2), (14, .hit 7), (14, .permanent), (14, .supports 2),
    (15, .permanent), (18, .supports 2), (19, .hit 7), (21, .supports 2), (22, .hit 2),
    (22, .supports 4), (24, .supports 2), (25, .hit 2), (25, .supports 2), (25, .supports 4),
    (26, .hit 2), (26, .supports 2), (27, .hit 3), (28, .hit 3), (31, .hit 4), (34, .supports 4),
    (37, .supports 2), (40, .hit 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .supports 2), (50, .permanent)]
  lifts := [6, 11, 14, 15, 50]
  doubles := []

/-- *The second case*, $`d_8(M_1h_2) = h_0^3h_3x_{91,11}`. The line (15, hit 8) says
this; all others are lines of the table. -/
def table98Eight : TopCellTable where
  stem := 98
  rows := [(6, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2), (9, .supports 3),
    (10, .hit 3), (10, .supports 3), (11, .permanent), (11, .supports 6), (12, .hit 3),
    (12, .supports 2), (13, .supports 2), (14, .permanent), (14, .permanent), (14, .supports 2),
    (15, .hit 8), (18, .supports 2), (19, .hit 7), (21, .supports 2), (22, .hit 2),
    (22, .supports 4), (24, .supports 2), (25, .hit 2), (25, .supports 2), (25, .supports 4),
    (26, .hit 2), (26, .supports 2), (27, .hit 3), (28, .hit 3), (31, .hit 4), (34, .supports 4),
    (37, .supports 2), (40, .hit 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .supports 2), (50, .permanent)]
  lifts := [6, 11, 14, 50]
  doubles := []

/-- *The hypotheses for the stem $`98` at $`2`*: the lists of one of the two cases are right. -/
def Stem98Two (G : Type) [AddCommGroup G] : Prop :=
  Nonempty (table98Seven.Lifts G) ∨ Nonempty (table98Eight.Lifts G)

/-- *One of two groups*, from lists with six permanent lines, five of them in the listed
filtrations. -/
theorem TopCellTable.Lifts.nonempty_addEquiv_or {T : TopCellTable} {G : Type*} [AddCommGroup G]
    {n : ℕ} (h : T.Sound) (h1 : T.permanents = n + 2) (h2 : T.permanents = T.lifted + 1)
    (H : T.Lifts G) :
    Nonempty (G ≃+ (Fin (n + 2) → ZMod 2)) ∨ Nonempty (G ≃+ (Fin n → ZMod 2) × ZMod 4) :=
  (nonempty_or_of_card_multiples_le ((card_eq h H).trans (by rw [h1]))
    (card_multiples_le h h2 H)).imp (·.map H.equiv.symm.trans) (·.map H.equiv.symm.trans)

/-- *Conditional: the 2-primary part of the stem $`98` is $`(\mathbb{Z}/2)^6` or
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`*, if the hypotheses `Stem98Two` hold. -/
theorem twoPrimary_stableStem_98 (H : Stem98Two (TwoPrimaryStem 98)) :
    Nonempty (TwoPrimaryStem 98 ≃+ (Fin 6 → ZMod 2)) ∨
      Nonempty (TwoPrimaryStem 98 ≃+ (Fin 4 → ZMod 2) × ZMod 4) := by
  obtain ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩ := H
  · exact H.nonempty_addEquiv_or (n := 4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact H.nonempty_addEquiv_or (n := 4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end AtlasOfSpheres.Conditional
