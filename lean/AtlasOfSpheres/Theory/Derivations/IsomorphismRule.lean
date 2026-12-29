import AtlasOfSpheres.TauCeti

/-!
# Derived values: the check of a certificate for an isomorphism rule

The atlas has values that no source states: a program carries them from cells that a source states. Here the program
writes down what it did, and Lean checks it, so that the program need not be trusted.

A certificate for an isomorphism rule is two lists. The first has the claims that are cited: the group
$`\pi_i(S^n)` is this one. The second has the steps: the number of a cited claim, and the claim that follows from it by
the rule. The check is a Boolean function that the kernel computes.

* `Value`, `Claim`: a value as the program writes it, and a value of a cell. `Claim.Holds` is the statement that the
  generated files make for a table cell.
* `IsoRule`: two spheres and the least degree from which their homotopy groups agree.
* `IsoRule.holds_of_check`: *if the rule holds, the certificate passes the check and the cited claims hold, then every
  derived claim holds.*

The theorem says nothing about the cited claims. They are its hypotheses. A wrong value that is cited and carried
passes the check; it is stopped where the cited claims are proved from the statements of the atlas
(`AtlasOfSpheres/Derived/HopfIsomorphism.lean`).

## Generality

The rule is any isomorphism between the homotopy groups of two spheres in the same degree; the atlas has one, by the Hopf
fibration. The values are the finitely generated abelian groups in the notation of the atlas. Another kind of
derivation needs a check of its own; `Value` serves all that do not change the notation of a group.
-/

namespace AtlasOfSpheres.Derivation

/-! ## Values and claims -/

/-- A finitely generated abelian group in the notation of the atlas: $`0`, $`\mathbb{Z}`, $`\mathbb{Z}/n` and sums. -/
inductive Value
  /-- The group $`0`. -/
  | zero
  /-- The group $`\mathbb{Z}`. -/
  | int
  /-- The group $`\mathbb{Z}/n`. -/
  | mod (n : ℕ)
  /-- The sum of two groups. -/
  | sum (a b : Value)
  deriving DecidableEq

/-- The group that a value denotes. -/
def Value.Group : Value → Type
  | zero => Unit
  | int => ℤ
  | mod n => ZMod n
  | sum a b => a.Group × b.Group

/-- The group that a value denotes is an abelian group. -/
instance Value.instAddCommGroupGroup : (v : Value) → AddCommGroup v.Group
  | zero => inferInstanceAs (AddCommGroup Unit)
  | int => inferInstanceAs (AddCommGroup ℤ)
  | mod n => inferInstanceAs (AddCommGroup (ZMod n))
  | sum a b =>
    letI := instAddCommGroupGroup a
    letI := instAddCommGroupGroup b
    inferInstanceAs (AddCommGroup (a.Group × b.Group))

/-- A value for the cell $`\pi_i(S^n)`. -/
structure Claim where
  /-- The dimension of the sphere. -/
  n : ℕ
  /-- The degree of the homotopy group. -/
  i : ℕ
  /-- The group that is claimed. -/
  value : Value
  deriving DecidableEq

/-- The claim is true: $`i \geq 1`, and $`\pi_i(S^n)` is isomorphic to the group. -/
def Claim.Holds (c : Claim) : Prop :=
  ∃ _ : NeZero c.i, Nonempty (Additive (SpherePi c.n c.i) ≃+ c.value.Group)

/-! ## The rule, the certificate and its check -/

/-- An isomorphism rule: two spheres, and a degree from which on their homotopy groups agree. -/
structure IsoRule where
  /-- The dimension of the first sphere. -/
  first : ℕ
  /-- The dimension of the second sphere. -/
  second : ℕ
  /-- The least degree of the rule. -/
  least : ℕ

/-- The rule is true: $`\pi_i(S^m) \cong \pi_i(S^n)` from its least degree on. -/
def IsoRule.Holds (r : IsoRule) : Prop :=
  ∀ (i : ℕ) [NeZero i], r.least ≤ i →
    Nonempty (Additive (SpherePi r.first i) ≃+ Additive (SpherePi r.second i))

/-- One step of a derivation: which of the cited claims it starts from, and what it concludes. -/
structure Step where
  /-- The number of the cited claim, counted from $`0`. -/
  premise : ℕ
  /-- The derived claim. -/
  conclusion : Claim

/-- The rule leads from one claim to the other: the two spheres are those of the rule, in either order, the degree is
the same and in its range, and the values are the same. -/
def IsoRule.leads (r : IsoRule) (a b : Claim) : Bool :=
  (a.n == r.first && b.n == r.second || a.n == r.second && b.n == r.first) &&
    a.i == b.i && r.least ≤ a.i && a.value == b.value

/-- The check of a certificate: every step starts from a cited claim, and the rule leads from there to its
conclusion. -/
def IsoRule.check (r : IsoRule) (cited : List Claim) (steps : List Step) : Bool :=
  steps.all fun s ↦ cited[s.premise]?.any fun c ↦ r.leads c s.conclusion

/-- What a true rule leads to from a true claim is true. -/
theorem IsoRule.holds_of_leads {r : IsoRule} (hr : r.Holds) {a b : Claim}
    (h : r.leads a b = true) (ha : a.Holds) : b.Holds := by
  obtain ⟨n, i, v⟩ := a
  obtain ⟨n', i', v'⟩ := b
  simp only [leads, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, rfl⟩, hi⟩, rfl⟩ := h
  obtain ⟨_, ⟨e⟩⟩ := ha
  obtain ⟨f⟩ := hr i hi
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hn
  · exact ⟨‹_›, ⟨f.symm.trans e⟩⟩
  · exact ⟨‹_›, ⟨f.trans e⟩⟩

/-- *A certificate that passes the check derives only true claims from true ones.*

Proof: every step starts from a cited claim, which holds, and the rule leads from there to the conclusion
(`IsoRule.holds_of_leads`). -/
theorem IsoRule.holds_of_check {r : IsoRule} (hr : r.Holds) {cited : List Claim}
    {steps : List Step} (h : r.check cited steps = true) (hc : ∀ c ∈ cited, c.Holds) :
    ∀ s ∈ steps, s.conclusion.Holds := by
  intro s hs
  have hs := List.all_eq_true.1 h s hs
  cases hget : cited[s.premise]? with
  | none => simp [hget] at hs
  | some c => exact holds_of_leads hr (by simpa [hget] using hs) (hc c (List.mem_of_getElem? hget))

/-! ## Certificates that are refused

One right step for the rule $`\pi_i(S^2) \cong \pi_i(S^3)`, $`i \geq 3`, and then the same with one thing wrong. -/

section Refused

/-- The rule of the examples. -/
private def r : IsoRule := ⟨2, 3, 3⟩

/-- The cited claims of the examples: $`\pi_5(S^3) = \mathbb{Z}/2` and, false, $`\pi_2(S^3) = \mathbb{Z}`. -/
private def claims : List Claim := [⟨3, 5, .mod 2⟩, ⟨3, 2, .int⟩]

example : r.check claims [⟨0, 2, 5, .mod 2⟩] = true := by decide

/-! Another value; another degree; a sphere that is not in the rule; the same sphere again; a degree below the range; a
claim that is not in the list. -/

example : r.check claims [⟨0, 2, 5, .mod 4⟩] = false := by decide

example : r.check claims [⟨0, 2, 6, .mod 2⟩] = false := by decide

example : r.check claims [⟨0, 4, 5, .mod 2⟩] = false := by decide

example : r.check claims [⟨0, 3, 5, .mod 2⟩] = false := by decide

example : r.check claims [⟨1, 2, 2, .int⟩] = false := by decide

example : r.check claims [⟨2, 2, 5, .mod 2⟩] = false := by decide

/-! One wrong step among right ones is enough. -/

example : r.check claims [⟨0, 2, 5, .mod 2⟩, ⟨0, 2, 5, .zero⟩] = false := by decide

end Refused

end AtlasOfSpheres.Derivation
