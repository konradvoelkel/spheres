import AtlasOfSpheres.Theory.Conditional.TopCellModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary98

/-!
# Models for the stem 98 at 2

* `table98Seven_undecided`, `table98Eight_undecided`: *in each of the two cases the hypotheses hold
  in a model of exponent $`2` and in a model with an element of order $`4`.* So they do not
  contradict each other, and they do not decide the group.

In the models with an element of order $`4` twice the element on $`h_2x_{95,7}`, in the filtration
$`8`, is an element on the class that $`M_1h_2` does not hit, in the filtration $`15` or $`14`.

The models are not the Adams spectral sequence.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemTable

/-- The chains of a model. -/
def elementary98Seven : List (List ℤ × ℤ) :=
  [([6], 0), ([8], 0), ([11], 0), ([14], 0), ([15], 0), ([50], 0)]

lemma elementary98Seven_fit : table98Seven.ChainsFit elementary98Seven where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide
  target := by decide

/-- The chains of a model. -/
def extended98Seven : List (List ℤ × ℤ) :=
  [([8, 15], 0), ([6], 0), ([11], 0), ([14], 0), ([50], 0)]

lemma extended98Seven_fit : table98Seven.ChainsFit extended98Seven where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide
  target := by decide

lemma elementary98Seven_two : ∀ (c : Fin elementary98Seven.length)
    (a : ZMod (2 ^ elementary98Seven[c].1.length)), 2 • a = 0 := by decide +kernel

/-- *The hypotheses do not decide the group.* -/
theorem table98Seven_undecided :
    (∃ (G : Type) (_ : AddCommGroup G), Nonempty (table98Seven.Lifts G) ∧ ∀ x : G, 2 • x = 0) ∧
      ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table98Seven.Lifts G) ∧ ∃ x : G, 2 • x ≠ 0 :=
  ⟨⟨Model elementary98Seven, inferInstance,
      (TopCellTable.exists_model elementary98Seven_fit).map (·.toLifts),
      fun x ↦ funext fun c ↦ elementary98Seven_two c (x c)⟩,
    ⟨Model extended98Seven, inferInstance,
      (TopCellTable.exists_model extended98Seven_fit).map (·.toLifts), unit extended98Seven (0, 0),
      fun h ↦ absurd (congrFun h ⟨0, by decide⟩) (by decide +kernel)⟩⟩

/-- The chains of a model. -/
def elementary98Eight : List (List ℤ × ℤ) :=
  [([6], 0), ([8], 0), ([11], 0), ([14], 0), ([14], 0), ([50], 0)]

lemma elementary98Eight_fit : table98Eight.ChainsFit elementary98Eight where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide
  target := by decide

/-- The chains of a model. -/
def extended98Eight : List (List ℤ × ℤ) :=
  [([8, 14], 0), ([6], 0), ([11], 0), ([14], 0), ([50], 0)]

lemma extended98Eight_fit : table98Eight.ChainsFit extended98Eight where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide
  target := by decide

lemma elementary98Eight_two : ∀ (c : Fin elementary98Eight.length)
    (a : ZMod (2 ^ elementary98Eight[c].1.length)), 2 • a = 0 := by decide +kernel

/-- *The hypotheses do not decide the group.* -/
theorem table98Eight_undecided :
    (∃ (G : Type) (_ : AddCommGroup G), Nonempty (table98Eight.Lifts G) ∧ ∀ x : G, 2 • x = 0) ∧
      ∃ (G : Type) (_ : AddCommGroup G), Nonempty (table98Eight.Lifts G) ∧ ∃ x : G, 2 • x ≠ 0 :=
  ⟨⟨Model elementary98Eight, inferInstance,
      (TopCellTable.exists_model elementary98Eight_fit).map (·.toLifts),
      fun x ↦ funext fun c ↦ elementary98Eight_two c (x c)⟩,
    ⟨Model extended98Eight, inferInstance,
      (TopCellTable.exists_model extended98Eight_fit).map (·.toLifts), unit extended98Eight (0, 0),
      fun h ↦ absurd (congrFun h ⟨0, by decide⟩) (by decide +kernel)⟩⟩

end AtlasOfSpheres.Conditional
