import AtlasOfSpheres.Theory.Conditional.ChainModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary98

/-!
# Two models for the stem 98 at 2

* `stem98Two_undecided`: *the hypotheses hold in a model of exponent $`2` and in a model with an
  element of order $`4`.* So they do not contradict each other, and they do not decide the group.

In the second model twice the element on $`h_2x_{95,7}`, in filtration $`8`, is the element on
$`e_0gA`, in filtration $`14`. That is the one question that is open for this stem.

The models are not the Adams spectral sequence.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-- What the chains need for `Stem98Two`; `p` is the place of the class $`e_0gA`. -/
structure Fit98 (cs : List (List ℤ × ℤ)) (p : ℕ × ℕ) : Prop extends ChainFit rows98 cs where
  /-- The class $`x_{98,14}` is the chain number $`3`. -/
  three : 3 < cs.length
  /-- The chain of $`e_0gA`. -/
  lt : p.1 < cs.length
  /-- The place of $`x_{98,14}`. -/
  f : (cs.getD 3 ([], 0)).1[0]? = some 14
  /-- The place of $`e_0gA`. -/
  g : (cs.getD p.1 ([], 0)).1[p.2]? = some 14
  /-- $`x_{98,14}` detects an element of order $`2`. -/
  two_f : 2 • unit cs (3, 0) = 0
  /-- $`e_0gA` detects an element of order $`2`. -/
  two_g : 2 • unit cs p = 0
  /-- Three filtrations without extensions. -/
  coord : ∀ s ∈ [(6 : ℤ), 11, 50], ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)),
    2 ^ below cs[c].1 s ∣ a.val → ∃ w : ZMod (2 ^ cs[c].1.length), 2 • w = 0 ∧
      2 ^ below cs[c].1 s ∣ w.val ∧ 2 ^ below cs[c].1 (s + 1) ∣ (a - w).val
  /-- The two classes span the filtration $`14`. -/
  span : ∀ (c : Fin cs.length) (a : ZMod (2 ^ cs[c].1.length)), 2 ^ below cs[c].1 14 ∣ a.val →
    ∀ k l : Fin 2, (c.1 = 3 → k.1 = a.val % 2) → (c.1 = p.1 → l.1 = a.val / 2 ^ p.2 % 2) →
      2 ^ below cs[c].1 (14 + 1) ∣ (a - (k.1 • (if c.1 = 3 then ((2 ^ 0 : ℕ) : ZMod _) else 0) +
        l.1 • (if c.1 = p.1 then ((2 ^ p.2 : ℕ) : ZMod _) else 0))).val

/-- The model from its chains. -/
theorem Fit98.nonempty {cs : List (List ℤ × ℤ)} {p : ℕ × ℕ} (h : Fit98 cs p) :
    Nonempty (Stem98Two (Model cs)) := by
  obtain ⟨f, hf⟩ := h.toChainFit.exists_detects 98 (x := (3, 0)) h.f
  obtain ⟨g, hg⟩ := h.toChainFit.exists_detects 98 (x := p) h.g
  exact ⟨{
    S := h.sphere 98
    finite_S := h.isFinite 98
    equiv := AddEquiv.refl _
    card_two := (h.hasRows 98).card_two
    card_out := (h.hasRows 98).card_out
    card_in := fun r hr s _ ↦ (h.hasRows 98).card_in r hr s
    seven := fun r hr s _ _ ↦ (h.hasRows 98).card_in r hr s
    M := h.moore 99
    q := h.q 98 99
    two_q := fun x ↦ x.2
    lines := fun s hs ↦ h.lines 98 99 (h.coord s hs)
    v := ⟨unit cs (3, 0), h.two_f⟩
    f := f
    detects_f := hf
    w := ⟨unit cs p, h.two_g⟩
    g := g
    detects_g := hg
    span := fun b hb ↦ by
      obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := h.sphere 98) (x := (98, 14))
        (Set.mem_singleton _) hb
      let y' : Model cs := y
      refine ⟨(y' ⟨3, h.three⟩).val % 2, (y' ⟨p.1, h.lt⟩).val / 2 ^ p.2 % 2,
        (mem_stage_succ_iff (X := h.sphere 98) (h.isFinite 98) (Detects.sub hy
          (Detects.add (detectsAt_nsmul hf _) (detectsAt_nsmul hg _)))).1
            ((h.stage_iff 98).2 (h.mem_filt.2 fun c ↦ ?_))⟩
      refine h.span c (y' c) (h.mem_filt.1 ((h.stage_iff 98).1
        (ConvergingStem.mem_stage (h.isFinite 98) hy)) c)
        ⟨_, Nat.mod_lt _ (by lia)⟩ ⟨_, Nat.mod_lt _ (by lia)⟩ (fun hc ↦ ?_) fun hc ↦ ?_
      · obtain rfl : c = ⟨3, h.three⟩ := Fin.ext hc
        rfl
      · obtain rfl : c = ⟨p.1, h.lt⟩ := Fin.ext hc
        rfl }⟩

/-- All six classes in chains of length one. -/
def elementary98 : List (List ℤ × ℤ) :=
  [([6], 0), ([8], 0), ([11], 0), ([14], 0), ([14], 0), ([50], 0)]

lemma elementary98_fit : Fit98 elementary98 (4, 0) where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  three := by decide
  lt := by decide
  f := rfl
  g := rfl
  two_f := (two_nsmul_unit _).trans (by decide +kernel)
  two_g := (two_nsmul_unit _).trans (by decide +kernel)
  coord := by decide +kernel
  span := by decide +kernel

lemma exists_model_elementary98 : Nonempty (Stem98Two (Model elementary98)) :=
  elementary98_fit.nonempty

/-- The filtrations $`8` and $`14` in one chain. -/
def extended98 : List (List ℤ × ℤ) :=
  [([6], 0), ([8, 14], 0), ([11], 0), ([14], 0), ([50], 0)]

lemma extended98_fit : Fit98 extended98 (1, 1) where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  three := by decide
  lt := by decide
  f := rfl
  g := rfl
  two_f := (two_nsmul_unit _).trans (by decide +kernel)
  two_g := (two_nsmul_unit _).trans (by decide +kernel)
  coord := by decide +kernel
  span := by decide +kernel

lemma exists_model_extended98 : Nonempty (Stem98Two (Model extended98)) :=
  extended98_fit.nonempty

lemma elementary98_two : ∀ (c : Fin elementary98.length)
    (a : ZMod (2 ^ elementary98[c].1.length)), 2 • a = 0 := by decide +kernel

/-- *The hypotheses `Stem98Two` do not decide the group*: they hold for a group of exponent $`2`,
and also for a group with an element of order $`4`. In particular they do not contradict each
other. -/
theorem stem98Two_undecided :
    (∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem98Two G) ∧ ∀ x : G, 2 • x = 0) ∧
      ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem98Two G) ∧ ∃ x : G, 2 • x ≠ 0 :=
  ⟨⟨Model elementary98, inferInstance, exists_model_elementary98,
      fun x ↦ funext fun c ↦ elementary98_two c (x c)⟩,
    ⟨Model extended98, inferInstance, exists_model_extended98, unit extended98 (1, 0), fun h ↦
      absurd (congrFun h ⟨1, by decide⟩) (by decide +kernel)⟩⟩

end AtlasOfSpheres.Conditional
