import AtlasOfSpheres.Theory.Conditional.JSummandModel
import AtlasOfSpheres.Theory.Conditional.OneExtension

/-!
# Conditional: the stem 123 at 2 is one of three groups

*Conditional.* The 2-primary part of the stem $`123` is $`K \oplus \mathbb{Z}/8` with
$`K = (\mathbb{Z}/2)^2`, $`(\mathbb{Z}/2)^3` or $`\mathbb{Z}/2 \oplus \mathbb{Z}/4`, if the
hypotheses below hold. They are not proved in Lean, so nothing here proves the stem.

The table leaves one differential open, on a class in $`(123, 9)`. It can only be a $`d_{12}` onto
the class in $`(122, 21)`. *The theorem holds in both cases.* The steps:

* The summand $`\mathbb{Z}/8` is the image of $`J` (`JTable.exists_addEquiv`).
* The two classes in the filtrations $`17` and $`18` come from the top cell of $`S/2`, so they
  detect elements of order $`2`. If the open class supports the $`d_{12}`, they are all that is left, and
  $`K = (\mathbb{Z}/2)^2`. Otherwise $`2K` has at most two elements.

## Generality

Only this stem.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
* J. F. Adams, _On the groups $`J(X)`, IV_, Theorems 1.5 and 1.6.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-- *The first case*: the open class supports a $`d_{12}`. The line (9, supports 12) says this; all
others are lines of the table. That `doubles` is empty says nothing: `Splitting` does not use this
list. -/
def jTable123Twelve : JTable where
  stem := 123
  rows := [(8, .supports 3), (9, .supports 12), (9, .supports 3), (10, .hit 2), (10, .hit 3),
    (10, .supports 2), (11, .hit 2), (11, .hit 5), (11, .supports 7), (11, .supports 3),
    (11, .supports 2), (12, .hit 3), (12, .hit 3), (12, .hit 5), (13, .hit 2), (13, .supports 3),
    (13, .supports 3), (14, .hit 2), (14, .supports 3), (14, .supports 3), (15, .hit 4),
    (15, .hit 5), (15, .supports 3), (16, .hit 2), (16, .hit 2), (16, .hit 3), (17, .hit 2),
    (17, .hit 2), (17, .permanent), (17, .supports 2), (18, .hit 2), (18, .permanent),
    (18, .supports 2), (19, .hit 2), (19, .hit 2), (19, .hit 3), (19, .supports 3),
    (20, .supports 3), (23, .supports 2), (24, .hit 2), (24, .hit 2), (24, .supports 4),
    (26, .supports 2), (26, .supports 2), (27, .hit 2), (27, .hit 2), (27, .supports 4),
    (27, .supports 2), (28, .hit 2), (28, .supports 2), (29, .hit 3), (29, .supports 2),
    (29, .supports 2), (30, .hit 2), (30, .hit 3), (30, .supports 2), (31, .supports 2),
    (32, .supports 2), (32, .supports 2), (33, .hit 2), (33, .hit 4), (33, .supports 2),
    (34, .supports 3), (35, .supports 4), (36, .hit 2), (36, .supports 2), (37, .supports 3),
    (39, .supports 4), (42, .hit 2), (42, .hit 4), (43, .hit 2), (44, .hit 2), (45, .hit 4),
    (48, .supports 4), (51, .supports 2), (52, .supports 2), (53, .hit 3), (61, .permanent),
    (62, .permanent), (63, .permanent)]
  lifts := [17, 18, 63]
  doubles := []
  start := 61
  length := 3

/-- *The second case*: the open class is permanent. -/
def jTable123Permanent : JTable where
  stem := 123
  rows := [(8, .supports 3), (9, .permanent), (9, .supports 3), (10, .hit 2), (10, .hit 3),
    (10, .supports 2), (11, .hit 2), (11, .hit 5), (11, .supports 7), (11, .supports 3),
    (11, .supports 2), (12, .hit 3), (12, .hit 3), (12, .hit 5), (13, .hit 2), (13, .supports 3),
    (13, .supports 3), (14, .hit 2), (14, .supports 3), (14, .supports 3), (15, .hit 4),
    (15, .hit 5), (15, .supports 3), (16, .hit 2), (16, .hit 2), (16, .hit 3), (17, .hit 2),
    (17, .hit 2), (17, .permanent), (17, .supports 2), (18, .hit 2), (18, .permanent),
    (18, .supports 2), (19, .hit 2), (19, .hit 2), (19, .hit 3), (19, .supports 3),
    (20, .supports 3), (23, .supports 2), (24, .hit 2), (24, .hit 2), (24, .supports 4),
    (26, .supports 2), (26, .supports 2), (27, .hit 2), (27, .hit 2), (27, .supports 4),
    (27, .supports 2), (28, .hit 2), (28, .supports 2), (29, .hit 3), (29, .supports 2),
    (29, .supports 2), (30, .hit 2), (30, .hit 3), (30, .supports 2), (31, .supports 2),
    (32, .supports 2), (32, .supports 2), (33, .hit 2), (33, .hit 4), (33, .supports 2),
    (34, .supports 3), (35, .supports 4), (36, .hit 2), (36, .supports 2), (37, .supports 3),
    (39, .supports 4), (42, .hit 2), (42, .hit 4), (43, .hit 2), (44, .hit 2), (45, .hit 4),
    (48, .supports 4), (51, .supports 2), (52, .supports 2), (53, .hit 3), (61, .permanent),
    (62, .permanent), (63, .permanent)]
  lifts := [17, 18, 63]
  doubles := []
  start := 61
  length := 3

/-- *The hypotheses for the stem $`123` at $`2`*: the lists of one of the two cases are right. -/
def Stem123Two (G : Type) [AddCommGroup G] : Prop :=
  Nonempty (jTable123Twelve.Splitting G) ∨ Nonempty (jTable123Permanent.Splitting G)

/-- *The group*, if the hypotheses hold. -/
theorem Stem123Two.nonempty_addEquiv {G : Type} [AddCommGroup G] (H : Stem123Two G) :
    Nonempty (G ≃+ (Fin 2 → ZMod 2) × ZMod 8) ∨ Nonempty (G ≃+ (Fin 3 → ZMod 2) × ZMod 8) ∨
      Nonempty (G ≃+ ((Fin 1 → ZMod 2) × ZMod 4) × ZMod 8) := by
  obtain ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩ := H
  · obtain ⟨K, _, ⟨f⟩, h1, h2⟩ := JTable.exists_addEquiv (T := jTable123Twelve)
      (by decide +kernel) (n := 2) (m := 0) (by decide +kernel) (by decide +kernel) H
    have : Finite K := Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
    have : Subsingleton (multiples K 2) := Finite.card_le_one_iff_subsingleton.1 (by simpa using h2)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g⟩ := nonempty_addEquiv_of_card (p := 2) h1 fun x ↦
      congrArg Subtype.val (Subsingleton.elim (⟨2 • x, x, rfl⟩ : multiples K 2) 0)
    exact .inl ⟨f.trans (g.prodCongr (AddEquiv.refl _))⟩
  · obtain ⟨K, _, ⟨f⟩, h1, h2⟩ := JTable.exists_addEquiv (T := jTable123Permanent)
      (by decide +kernel) (n := 3) (m := 1) (by decide +kernel) (by decide +kernel) H
    exact .inr ((nonempty_or_of_card_multiples_le (n := 1) h1 (by simpa using h2)).imp
      (fun ⟨g⟩ ↦ ⟨f.trans (g.prodCongr (AddEquiv.refl _))⟩)
      fun ⟨g⟩ ↦ ⟨f.trans (g.prodCongr (AddEquiv.refl _))⟩)

/-- *Conditional: the 2-primary part of the stem $`123` is one of three groups*,
$`(\mathbb{Z}/2)^2 \oplus \mathbb{Z}/8`, $`(\mathbb{Z}/2)^3 \oplus \mathbb{Z}/8` or
$`\mathbb{Z}/2 \oplus \mathbb{Z}/4 \oplus \mathbb{Z}/8`, if the hypotheses `Stem123Two` hold. -/
theorem twoPrimary_stableStem_123 (H : Stem123Two (TwoPrimaryStem 123)) :
    Nonempty (TwoPrimaryStem 123 ≃+ (Fin 2 → ZMod 2) × ZMod 8) ∨
      Nonempty (TwoPrimaryStem 123 ≃+ (Fin 3 → ZMod 2) × ZMod 8) ∨
        Nonempty (TwoPrimaryStem 123 ≃+ ((Fin 1 → ZMod 2) × ZMod 4) × ZMod 8) :=
  H.nonempty_addEquiv

/-! ## The models -/

/-- The chains of the three models: one for the first case, two for the second. -/
def modelChains123 : Fin 3 → List (List ℤ × ℤ) :=
  ![[([17], 0), ([18], 0), ([61, 62, 63], 0)],
    [([9], 0), ([17], 0), ([18], 0), ([61, 62, 63], 0)],
    [([9, 17], 0), ([18], 0), ([61, 62, 63], 0)]]

/-- *The hypotheses for the stem $`123` do not contradict each other, and do not decide between the
three groups*: for each group there is a model. The models are not the Adams spectral sequence. -/
theorem exists_model_stem123Two (i : Fin 3) : Stem123Two (Model (modelChains123 i)) := by
  fin_cases i
  · exact .inl <| (JTable.exists_model (T := jTable123Twelve)
      (cs := modelChains123 0) (j := ⟨2, by decide⟩)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩).map (·.toSplitting)
  · exact .inr <| (JTable.exists_model (T := jTable123Permanent)
      (cs := modelChains123 1) (j := ⟨3, by decide⟩)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩).map (·.toSplitting)
  · exact .inr <| (JTable.exists_model (T := jTable123Permanent)
      (cs := modelChains123 2) (j := ⟨2, by decide⟩)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩).map (·.toSplitting)

end AtlasOfSpheres.Conditional
