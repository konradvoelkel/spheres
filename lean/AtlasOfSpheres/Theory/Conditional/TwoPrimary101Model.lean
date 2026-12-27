import AtlasOfSpheres.Theory.Conditional.ChainModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary101

/-!
# Two models for the stem 101 at 2

* `stem101Two_undecided`: *the hypotheses hold in a model of exponent $`2` and in a model with an
  element of order $`4`.* So they do not contradict each other, and they do not decide the group.

In the second model twice an element of filtration $`7` is the element on $`h_2x_{98,14}`, in
filtration $`15`.

The models are not the Adams spectral sequence. The group of $`S/2` is the quotient by the doubles.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-- The quotient by the doubles, for $`S/2`. -/
abbrev ModTwo (G : Type) [AddCommGroup G] : Type := G ⧸ multiples G 2

/-- The map to the quotient by the doubles. -/
abbrev toModTwo (G : Type) [AddCommGroup G] : G →+ ModTwo G := QuotientAddGroup.mk' _

lemma toModTwo_eq_zero {G : Type} [AddCommGroup G] {y : G} :
    toModTwo G y = 0 ↔ ∃ x, 2 • x = y :=
  QuotientAddGroup.eq_zero_iff y

/-- What the chains need for `Stem101Two`. -/
structure Fit101 (cs : List (List ℤ × ℤ)) : Prop extends ChainFit rows101 cs where
  /-- No double has filtration exactly $`9`, $`11` or $`14`. -/
  coord : ∀ s ∈ [(9 : ℤ), 11, 14], ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)),
    2 ^ below cs[c].1 s ∣ (2 • a).val → 2 ^ below cs[c].1 (s + 1) ∣ (2 • a).val

/-- The model from its chains. -/
def Fit101.hypotheses {cs : List (List ℤ × ℤ)} (h : Fit101 cs) : Stem101Two (Model cs) where
  S := h.sphere 101
  finite_S := h.isFinite 101
  equiv := AddEquiv.refl _
  raises := h.raises 101
  card_two := (h.hasRows 101).card_two
  card_out := fun r hr s _ ↦ (h.hasRows 101).card_out r hr s
  card_in := (h.hasRows 101).card_in
  seven := fun r hr h9 ↦ ((h.hasRows 101).card_out r hr 7).trans (by
    rw [count_seven h9, pow_zero])
  P := ModTwo (Model cs)
  i := toModTwo (Model cs)
  i_two := fun x ↦ toModTwo_eq_zero.2 ⟨x, rfl⟩
  i_ne_zero := fun s hs (y : Model cs) hy hy' h0 ↦ by
    obtain ⟨x, rfl⟩ := toModTwo_eq_zero.1 h0
    exact hy' ((h.stage_iff 101).2 (h.mem_filt.2 fun c ↦
      h.coord s hs c (x c) (h.mem_filt.1 ((h.stage_iff 101).1 hy) c)))

theorem Fit101.nonempty {cs : List (List ℤ × ℤ)} (h : Fit101 cs) :
    Nonempty (Stem101Two (Model cs)) := ⟨h.hypotheses⟩

/-- All seven classes in chains of length one. -/
def elementary101 : List (List ℤ × ℤ) :=
  [([7], 0), ([7], 0), ([9], 0), ([9], 0), ([11], 0), ([14], 0), ([15], 0)]

lemma elementary101_fit : Fit101 elementary101 where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel

lemma exists_model_elementary101 : Nonempty (Stem101Two (Model elementary101)) :=
  elementary101_fit.nonempty

/-- The filtrations $`7` and $`15` in one chain. -/
def extended101 : List (List ℤ × ℤ) :=
  [([7, 15], 0), ([7], 0), ([9], 0), ([9], 0), ([11], 0), ([14], 0)]

lemma extended101_fit : Fit101 extended101 where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel

lemma exists_model_extended101 : Nonempty (Stem101Two (Model extended101)) :=
  extended101_fit.nonempty

lemma elementary101_two : ∀ (c : Fin elementary101.length)
    (a : ZMod (2 ^ elementary101[c].1.length)), 2 • a = 0 := by decide +kernel

/-- *The hypotheses `Stem101Two` do not decide the group*: they hold for a group of exponent $`2`,
and also for a group with an element of order $`4`. In particular they do not contradict each
other. -/
theorem stem101Two_undecided :
    (∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem101Two G) ∧ ∀ x : G, 2 • x = 0) ∧
      ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem101Two G) ∧ ∃ x : G, 2 • x ≠ 0 :=
  ⟨⟨Model elementary101, inferInstance, exists_model_elementary101,
      fun x ↦ funext fun c ↦ elementary101_two c (x c)⟩,
    ⟨Model extended101, inferInstance, exists_model_extended101, unit extended101 (0, 0), fun h ↦
      absurd (congrFun h ⟨0, by decide⟩) (by decide +kernel)⟩⟩

end AtlasOfSpheres.Conditional
